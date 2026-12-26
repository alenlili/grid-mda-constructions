"""Order-free independent check of the examples using a bounded set-cover search."""
import io
import json
from pathlib import Path
from itertools import combinations
from functools import lru_cache

from grid_mda import Grid

def witness(table, levels, m, n, d):
    # Build the incidence relation from distances, independently of the generator.
    edges = [(i, j) for i, j in combinations(range(m*n), 2)
             if abs(i//n-j//n) + abs(i%n-j%n) == 1]
    assert len(table) == (d+1)*max(levels[i]*levels[j] for i,j in edges)
    assert all(len(r)==len(levels) and all(0 <= a < z for a,z in zip(r,levels)) for r in table)
    cover = {(i,j,a,b):set() for i,j in edges for a in range(levels[i]) for b in range(levels[j])}
    at = []
    for r,row in enumerate(table):
        at.append([(i,j,row[i],row[j]) for i,j in edges])
        for t in at[r]:
            cover[t].add(r)
    for target,s in cover.items():
        if not s:
            return (target, ())
        others = {u for r in s for u in at[r] if u!=target}
        size = max(len(s & cover[u]) for u in others)
        if d*size < len(s):
            continue
        @lru_cache(None)
        def visit(rem, budget):
            if not rem:
                return ()
            if len(rem)>budget*size:
                return None
            for u in at[min(rem)]:
                if u!=target:
                    rest = visit(rem-cover[u], budget-1)
                    if rest is not None:
                        return (u,)+rest
            return None
        faults = visit(frozenset(s),d)
        visit.cache_clear()
        if faults is not None:
            return target,faults
    print("certified",m,n,d,len(table),len(cover),flush=True)

def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for item in sorted((Path(__file__).parent/"examples").glob("*.json")):
        g=Grid(**json.loads(item.read_text(encoding="utf-8")))
        rows=list(g.rows())
        if item.with_suffix(".csv").exists():
            csv_text=io.StringIO()
            g.write_csv(csv_text)
            assert item.with_suffix(".csv").read_text(encoding="utf-8")==csv_text.getvalue()
        assert witness(rows[::-1],g.v,g.m,g.n,g.d) is None
    for g in (Grid(2,2,3,4,5,levels=[[7,8],[5,4]]),Grid(4,3,2,4,9),
              Grid(5,3,2,4,5,3,levels=[[13,17,12],[15,12,15],[12,15,12],[15,12,15],[12,15,12]])):
        assert witness(list(g.rows()),g.v,g.m,g.n,g.d) is None
    # Every interaction retains its multiplicity but layers now collide.
    g=Grid(2,2,3,4,5)
    rows=list(g.rows())
    rows[-g.pw:]=rows[:g.pw]
    result=witness(rows,g.v,g.m,g.n,g.d)
    assert result and result[0] not in result[1] and len(result[1])<=g.d
    print("expected counterexample",result)

if __name__=="__main__":
    run()
