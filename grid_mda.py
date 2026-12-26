"""最优矩形网格 MDA。详见 README.md 及 证明.md。"""

import argparse
import csv
import json
from pathlib import Path

from fields import Field, prime_power


def grid_edges(m, n):
    """端点按黑、白顺序。"""
    for i in range(m):
        for j in range(n):
            if (i + j) % 2 == 0:
                for a, b in ((i-1, j), (i+1, j), (i, j-1), (i, j+1)):
                    if 0 <= a < m and 0 <= b < n:
                        yield i * n + j, a * n + b


def compact_labels(vertices):
    keys = [((i + j) % 4, j % 2, i // 4 if (i + j) % 2 == 0 else j // 2)
            for i, j in vertices]
    tables = [{key: k for k, key in enumerate(sorted({z for z in keys if z[0] % 2 == a}))}
              for a in (0, 1)]
    return [tables[z[0] % 2][z] for z in keys]


def size_at(v, base, symbol):
    return v // base + int(symbol < v % base)


def offset(v, base, symbol):
    return (v // base) * symbol + min(symbol, v % base)


class Grid:
    def __init__(self, m, n, d, p, q, h=None, levels=None):
        if any(type(z) is not int or z < 2 for z in (m, n, p, q)):
            raise ValueError("m,n,p,q 必须是至少 2 的整数")
        if type(d) is not int or not 1 <= d < min(p, q):
            raise ValueError("要求 1 ≤ d < min(p,q)")
        self.m, self.n, self.d = m, n, d
        self.p, self.q = p, q
        self.F, self.G = Field(p), Field(q)
        self.vertices = [(i, j) for i in range(m) for j in range(n)]
        self.side = [(i + j) % 2 for i, j in self.vertices]
        self.edges = list(grid_edges(m, n))
        self.h = h
        if h is None:
            self.labels = compact_labels(self.vertices)
        else:
            if prime_power(h)[1] != 1 or h == 2 or h <= d:
                raise ValueError("h 须为大于 d 的奇素数")
            if min(p, q) < 4 or m > 4*h or n > 2*h:
                raise ValueError("不同列构造要求 p,q ≥ 4，m ≤ 4h，n ≤ 2h")
            self.labels = [2 * (((i+j) % 4) // 2) + j % 2 for i, j in self.vertices]
            self.coords = [(((i+j) // 4) % h, j // 2) for i, j in self.vertices]
            self.kappa = next(c for c in range(2, h) if pow(c, (h-1)//2, h) != 1)
        self.need = [1 + max(z for z, s in zip(self.labels, self.side) if s == a)
                     for a in (0, 1)]
        if p < self.need[0] or q < self.need[1]:
            raise ValueError(f"此方向的黑、白标签分别需要至少 {self.need[0]}, {self.need[1]} 个域元素")
        self.P, self.Q = p * (h or 1), q * (h or 1)
        self.base = [(self.P, self.Q)[s] for s in self.side]
        if levels is None:
            self.v = self.base.copy()
        else:
            if (not isinstance(levels, list) or len(levels) != m or
                    any(not isinstance(row, list) or len(row) != n for row in levels)):
                raise ValueError("levels 必须是 m 行 n 列的整数矩阵")
            self.v = [z for row in levels for z in row]
            if any(type(z) is not int or z < b for z, b in zip(self.v, self.base)):
                raise ValueError("每个目标水平数须至少为对应的基础水平数")
        self.peak = max(self.edges, key=lambda e: self.v[e[0]] * self.v[e[1]])
        a, b = self.peak
        self.pw = self.v[a] * self.v[b]
        self.N = (d + 1) * self.pw
        self.lift = self.v != self.base
        self.constant = all(v % b == 0 for v, b in zip(self.v, self.base))
        # 不等长细分时，先检查整张基础表，避免输出部分结果。
        if not self.constant:
            for block, row in enumerate(self.base_rows()):
                widths = self.widths(row)
                cap = widths[a] * widths[b]
                if any(widths[i]*widths[j] > cap for i, j in self.edges):
                    raise ValueError(f"基础行 {block+1} 不满足逐行最大边条件，不能据此判定存在性")

    def base_rows(self):
        F, G, h = self.F, self.G, self.h
        for t in range(self.d + 1):
            delta = [(F, G)[s].mul(c, t) for c, s in zip(self.labels, self.side)]
            for x in range(self.p):
                for y in range(self.q):
                    coarse = [G.add(y, z) if s else F.add(x, z)
                              for s, z in zip(self.side, delta)]
                    if h is None:
                        yield coarse
                        continue
                    e = int(t == 1 and x == 0)
                    parts = [z*h + ((t*J + self.kappa*e*I) if s else (t*I + e*J)) % h
                             for z, s, (I, J) in zip(coarse, self.side, self.coords)]
                    for u in range(h):
                        for w in range(h):
                            yield [z - z % h + (z + (w if s else u)) % h
                                   for z, s in zip(parts, self.side)]

    def widths(self, row):
        return [size_at(v, b, c) for v, b, c in zip(self.v, self.base, row)]

    def rows(self):
        if not self.lift:
            yield from self.base_rows()
            return
        a, b = self.peak
        for row in self.base_rows():
            widths = self.widths(row)
            starts = [offset(v, k, c) for v, k, c in zip(self.v, self.base, row)]
            cap = widths[a] * widths[b]
            for r in range(cap):
                yield [start + (r % u if s else r * u // cap)
                       for start, u, s in zip(starts, widths, self.side)]

    def write_csv(self, stream):
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(f"r{i}c{j}/{v}" for (i, j), v in zip(self.vertices, self.v))
        writer.writerows(self.rows())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path, help="含 m,n,d,p,q 及可选 h,levels 的 JSON")
    parser.add_argument("-o", "--out", type=Path, help="写出新的 CSV。省略时只检查条件并报告规模")
    args = parser.parse_args()
    try:
        spec = json.loads(args.config.read_text(encoding="utf-8-sig"))
        grid = Grid(**spec)
        if args.out:
            with args.out.open("x", encoding="utf-8", newline="") as f:
                grid.write_csv(f)
    except (TypeError, ValueError, OSError) as exc:
        parser.error(str(exc))
    print(f"{grid.m}×{grid.n}  d={grid.d}  P={grid.P}  Q={grid.Q}  "
          f"边数={len(grid.edges)}  PW={grid.pw}  N={grid.N}  "
          f"实际水平数={sorted(set(grid.v))}")
    if args.out:
        print(f"已写入 {args.out}")


if __name__ == "__main__":
    main()
