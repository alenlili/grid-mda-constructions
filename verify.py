"""独立读取 CSV 验证最优网格 MDA。只需 d 和数据表，不读取构造参数。"""

import argparse
import csv
import re
from itertools import combinations, product
from pathlib import Path


def read_table(stream):
    raw = csv.reader(stream)
    header = next(raw, [])
    fields = [re.fullmatch(r"r(\d+)c(\d+)/(\d+)", item) for item in header]
    if not fields or not all(fields):
        raise ValueError("应有 r行c列/水平数 格式的表头")
    coords = [(int(z[1]), int(z[2])) for z in fields]
    levels = [int(z[3]) for z in fields]
    m, n = max(i for i, j in coords)+1, max(j for i, j in coords)+1
    if (min(m, n) < 2 or min(levels) < 2 or len(fields) != m*n
            or coords != list(product(range(m), range(n)))):
        raise ValueError("网格坐标或水平数无效")
    # 只连右方和下方节点，端点顺序始终为行优先编号升序。
    edges = []
    for i, j in coords:
        k = i*n + j
        if j+1 < n:
            edges.append((k, k+1))
        if i+1 < m:
            edges.append((k, k+n))

    def rows():
        for r, line in enumerate(raw, 1):
            row = list(map(int, line))
            if len(row) != m*n or any(a < 0 or a >= v for a, v in zip(row, levels)):
                raise ValueError(f"第 {r} 个测试行长度错误或取值越界")
            yield row

    return levels, edges, rows()


def raw_definition(levels, edges, rows, d, expected):
    # 从完整合法交互全集开始，包括在表中从未出现的交互。
    masks = {(i,j,a,b): 0 for i,j in edges
             for a in range(levels[i]) for b in range(levels[j])}
    count = 0
    for count, row in enumerate(rows, 1):
        for i, j in edges:
            masks[i,j,row[i],row[j]] |= 1 << (count-1)
    if count != expected:
        raise ValueError(f"实际 {count} 行，下界 {expected} 行")
    failures = set()
    for s in range(d+1):
        for faults in combinations(masks, s):
            union = 0
            for item in faults:
                union |= masks[item]
            for target, support in masks.items():
                if ((support & union) == support) != (target in faults):
                    raise ValueError(f"定义 2.1 失败，T={target}，F={faults}")
            if union in failures:
                raise ValueError(f"两个故障集合的失败行并集相同，F={faults}")
            failures.add(union)
    return {"fault_sets": len(failures), "iff_checks": len(masks)*len(failures)}


def layers(levels, edges, rows, d, pw, require_distinct):
    # supports[i][a] 为目前见过的第 i 列取值 a 的行号位集。
    supports = [[0]*v for v in levels]
    sizes = [levels[i]*levels[j] for i,j in edges]
    for layer in range(d+1):
        previous = (1 << (layer*pw))-1
        seen = [0]*len(edges)
        for local in range(pw):
            r = layer*pw + local
            row = next(rows, None)
            if row is None:
                raise ValueError(f"只读到 {r} 行，少于下界")
            same = [column[z] & previous for column,z in zip(supports, row)]
            hit = 0
            for k,(i,j) in enumerate(edges):
                both = same[i] & same[j]
                if hit & both:
                    prior = (hit & both).bit_length()
                    raise ValueError(f"跨层的第 {prior}, {r+1} 行至少在两条边上相同，分层证书失败")
                hit |= both
                seen[k] |= 1 << (row[i]*levels[j] + row[j])
            for column,z in zip(supports, row):
                column[z] |= 1 << r
        for edge, bits, size in zip(edges, seen, sizes):
            if bits.bit_count() != size:
                raise ValueError(f"第 {layer+1} 层在边 {edge} 上未全覆盖")
    if next(rows, None) is not None:
        raise ValueError("行数超过下界")
    if require_distinct:
        # 已全覆盖。两个列可借符号置换互换，当且仅当它们划分出的行集族相同。
        partitions = {}
        for i, column in enumerate(supports):
            key = frozenset(column)
            if key in partitions:
                raise ValueError(f"列 {partitions[key]} 与 {i} 等价")
            partitions[key] = i
    return {"layers": d+1, "cross_pairs": (d+1)*d//2 * pw**2,
            "distinct_checked": require_distinct}


def check(stream, d, method="layers", distinct=False):
    levels, edges, rows = read_table(stream)
    if type(d) is not int or not 1 <= d < min(levels):
        raise ValueError("要求 1 ≤ d < 最小水平数")
    sizes = [levels[i]*levels[j] for i,j in edges]
    pw = max(sizes)
    count = (d+1)*pw
    record = {"nodes": len(levels), "edges": len(edges), "d": d, "PW": pw,
              "N": count, "interactions": sum(sizes)}
    if method == "exact" and not distinct:
        record.update(raw_definition(levels, edges, rows, d, count))
    elif method == "layers":
        record.update(layers(levels, edges, rows, d, pw, distinct))
    else:
        raise ValueError("--distinct 仅与 layers 模式合用")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("--d", type=int, required=True)
    parser.add_argument("--method", choices=("layers", "exact"), default="layers")
    parser.add_argument("--distinct", action="store_true", help="附加检查列在取值重命名下两两不等价")
    args = parser.parse_args()
    try:
        with args.table.open(encoding="utf-8-sig", newline="") as f:
            result = check(f, args.d, args.method, args.distinct)
    except (ValueError, OSError, csv.Error) as exc:
        parser.error(str(exc))
    print("PASS", *[f"{k}={v}" for k,v in result.items()])


if __name__ == "__main__":
    main()
