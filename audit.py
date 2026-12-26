"""批量复核。以 CSV 文本流隔开构造器与核验器，不在磁盘展开大表。"""

import io
import json
from collections import Counter
from pathlib import Path

from grid_mda import Grid
from verify import check


def lines(grid):
    yield ",".join(f"r{i}c{j}/{v}" for (i,j),v in zip(grid.vertices, grid.v)) + "\n"
    for row in grid.rows():
        yield ",".join(map(str, row)) + "\n"


def run():
    totals = Counter()

    def audit(g, kind, exact=False, show=False):
        r = check(lines(g), g.d, distinct=g.h is not None)
        totals[kind] += 1
        totals["row_pairs"] += r["cross_pairs"]
        if exact:
            info = check(lines(g), g.d, method="exact")
            totals["exact"] += 1
            totals["iff_checks"] += info["iff_checks"]
            r.update(info)
        if show:
            print(g.m, g.n, kind, r, flush=True)

    base = Path(__file__).resolve().parent / "examples"
    for name in ("small", "split", "remote", "distinct", "square"):
        g = Grid(**json.loads((base/f"{name}.json").read_text(encoding="utf-8")))
        audit(g, "examples", exact=name in ("small", "split"), show=True)
        if name in ("small", "split"):
            out = io.StringIO()
            g.write_csv(out)
            if (base/f"{name}.csv").read_text(encoding="utf-8") != out.getvalue():
                raise ValueError(f"交付示例 {name} 与生成结果不同")

    for m in range(2, 10):
        for n in range(2, 10):
            p = next(z for z in (4, 8, 16) if z >= 4*((m+3)//4))
            q = next(z for z in (5, 9, 13, 17, 23) if z >= 4*((n+1)//2))
            for d in sorted({1, 2, min(p,q)-1}):
                audit(Grid(m,n,d,p,q), "rectangles", exact=(m <= 4 and n <= 4 and d == 1))

    for h,p,q in ((3,4,5), (5,5,7), (7,7,8)):
        for d in range(1, h):
            audit(Grid(4*h,2*h,d,p,q,h), "distinct", show=d==h-1)

    for m,n,p,q in ((2,2,2,3), (2,3,3,4), (3,3,3,4), (3,4,4,7), (4,5,4,11)):
        for d in (1,2) if p>2 else (1,):
            for a in range(1,5):
                v = [[(p if (i+j)%2 == 0 else q)*(1+(i+2*j+a*i*j)%a)
                      for j in range(n)] for i in range(m)]
                audit(Grid(m,n,d,p,q,levels=v), "multiples")
    for z in range(4,11):
        for w in range(5,10):
            v = [[z,w,3],[4,3,4],[3,4,3]]
            audit(Grid(3,3,2,3,4,levels=v), "uneven")

    audit(Grid(16,16,15,16,32), "large", show=True)
    print("PASS", dict(totals))


if __name__ == "__main__":
    run()
