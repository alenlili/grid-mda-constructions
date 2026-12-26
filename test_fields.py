"""有限域回归检查。"""

import unittest

from fields import Field


class FieldTests(unittest.TestCase):
    def test_prime_powers(self):
        for size in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49, 64, 81, 125):
            f = Field(size)
            all_values = set(range(size))
            for x in range(size):
                self.assertEqual({f.add(x, y) for y in all_values}, all_values)
                if x:
                    self.assertEqual({f.mul(x, y) for y in all_values}, all_values)
                for y in (0, 1, size - 1):
                    for z in (1, size // 2):
                        self.assertEqual(f.mul(x, f.add(y, z)),
                                         f.add(f.mul(x, y), f.mul(x, z)))

    def test_non_fields(self):
        for size in (1, 6, 10, 12, 18, 36):
            with self.assertRaises(ValueError):
                Field(size)
