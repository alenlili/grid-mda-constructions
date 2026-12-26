"""小表全枚举、反例和行顺序独立性。"""

import csv
import io
import unittest

from grid_mda import Grid
from verify import check


def table(g):
    f = io.StringIO()
    g.write_csv(f)
    return f.getvalue().splitlines(keepends=True)


class VerificationTests(unittest.TestCase):
    def test_tiny(self):
        data = table(Grid(3, 3, 2, 3, 4))
        self.assertEqual(check(data, 2, "exact")["fault_sets"], 1+144+144*143//2)
        self.assertEqual(check(data, 2)["cross_pairs"], 3*12**2)
        with self.assertRaisesRegex(ValueError, "等价"):
            check(data, 2, distinct=True)

    def test_permutation(self):
        data = table(Grid(2, 2, 1, 2, 3))
        data[1], data[7] = data[7], data[1]
        check(data, 1, "exact")
        with self.assertRaises(ValueError):
            check(data, 1)

    def test_false_cover(self):
        data = table(Grid(3, 3, 2, 3, 4))
        # 每层仍覆盖，每个交互仍出现三次。最后一层复制第一层使 d=2 失败。
        data[-12:] = data[1:13]
        with self.assertRaisesRegex(ValueError, "定义 2.1"):
            check(data, 2, "exact")
        with self.assertRaisesRegex(ValueError, "跨层"):
            check(data, 2)

    def test_malformed(self):
        data = table(Grid(2, 2, 1, 2, 3))
        for broken in (data[:-1], data+[data[-1]], data[:1]+["2,0,0,0\n"]+data[2:],
                       ["r0c1/2,r0c0/3,r1c0/3,r1c1/2\n"]+data[1:]):
            for method in ("layers", "exact"):
                with self.assertRaises(ValueError):
                    check(broken, 1, method)

    def test_nonsimple(self):
        data = table(Grid(3,3,2,3,4,levels=[[7,5,3],[4,3,4],[3,4,3]]))
        rows = list(csv.reader(data[1:]))
        self.assertEqual(rows[0][4:7], rows[1][4:7])
        self.assertEqual(rows[0][7:], rows[1][7:])
        check(data, 2)
        check(data, 2, "exact")

    def test_distinct(self):
        for d in (1, 2):
            check(table(Grid(12,6,d,4,5,3)), d, distinct=True)

    def test_lifted_distinct(self):
        v = [[12 if (i+j)%2 == 0 else 15 for j in range(6)] for i in range(12)]
        v[0][0], v[0][1] = 13, 17
        result = check(table(Grid(12,6,2,4,5,3,levels=v)), 2, distinct=True)
        self.assertEqual(result["N"], 663)
        v = [[3,4,6], [8,9,12], [15,16,18]]
        result = check(table(Grid(3,3,2,3,4,levels=v)), 2, distinct=True)
        self.assertEqual(result["N"], 864)

    def test_other_exact_cases(self):
        # 含两坐标的表，以及一次允许三个故障的全枚举。
        for g in (Grid(3,3,1,4,5,3), Grid(2,2,3,4,5)):
            data = table(g)
            check(data, g.d, distinct=g.h is not None)
            check(data, g.d, "exact")

    def test_readme_example(self):
        data = table(Grid(3,3,2,3,4))
        rows = list(csv.reader(data[1:]))
        supports = {}
        for r, row in enumerate(rows, 1):
            for i in range(9):
                for j in range(i+1,9):
                    if abs(i//3-j//3) + abs(i%3-j%3) == 1:
                        key = (i,j,int(row[i]),int(row[j]))
                        supports.setdefault(key, set()).add(r)
        self.assertEqual(len(supports), 144)
        self.assertEqual(supports[0,1,0,0], {1,14,27})
        self.assertEqual(supports[4,7,0,0], {1,20,34})
        self.assertEqual(supports[3,6,1,1], {6,14,34})
        decoded = {k for k, s in supports.items() if s <= {1,14,20,27,34}}
        self.assertEqual(decoded, {(0,1,0,0), (4,7,0,0)})
