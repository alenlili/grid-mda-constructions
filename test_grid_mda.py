"""构造所用条件和编号的边界。"""

import unittest

from grid_mda import Grid, offset, size_at


class GridTests(unittest.TestCase):
    def test_label_bounds(self):
        for m in range(2, 19):
            for n in range(2, 18):
                g = Grid(m, n, 1, 23, 37)
                self.assertLessEqual(g.need[0], 4*((m+3)//4))
                self.assertLessEqual(g.need[1], 2*n)
                self.assertEqual(len(g.edges), 2*m*n-m-n)
                self.assertEqual(len({(g.labels[i], g.labels[j]) for i,j in g.edges}),
                                 len(g.edges))

    def test_splitting(self):
        for b in range(2, 13):
            for v in range(b, 5*b+1):
                values = [offset(v, b, c) + r for c in range(b)
                          for r in range(size_at(v, b, c))]
                self.assertEqual(values, list(range(v)))

    def test_tiny(self):
        g = Grid(3, 3, 2, 3, 4)
        self.assertEqual(g.need, [3, 4])
        self.assertEqual(len(list(g.rows())), 36)

    def test_exclusions(self):
        for spec in [(1,3,1,3,4), (3,3,3,3,4), (3,3,1,3,3), (3,3,2,3,4,3),
                     (5,7,2,4,5,3), (4,4,3,4,5,3), (3,3,1,4,5,9),
                     (3,3,1,4,5,2), (3,3,1,4,5,3,[[8]])]:
            with self.assertRaises(ValueError):
                Grid(*spec)
        with self.assertRaisesRegex(ValueError, "4, 6"):
            Grid(3, 4, 2, 4, 5)
        # 两个非相邻的最大黑点具有不同斜率，细分长度不能逐行同时最大。
        with self.assertRaisesRegex(ValueError, "逐行最大边"):
            Grid(3, 3, 2, 3, 4, levels=[[4,4,4], [4,3,4], [3,4,3]])
