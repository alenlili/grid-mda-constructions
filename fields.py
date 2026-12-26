"""小型有限域。系数按低次在前的 p 进制位编码，仅用 Python 标准库。"""

from functools import lru_cache
from math import isqrt


def prime_power(q):
    if type(q) is not int or q < 2:
        raise ValueError("域阶必须是至少 2 的素数幂")
    p = next((i for i in range(2, isqrt(q) + 1) if q % i == 0), q)
    rest, k = q, 0
    while rest % p == 0:
        rest //= p
        k += 1
    if rest != 1:
        raise ValueError(f"{q} 不是素数幂")
    return p, k


def digits(x, p, size):
    a = []
    for _ in range(size):
        x, r = divmod(x, p)
        a.append(r)
    return a


def encode(a, p):
    x = 0
    for c in reversed(a):
        x = x * p + c % p
    return x


def remainder(a, f, p):
    """f 首一。返回多项式 a 除以 f 的余式，长度固定为 deg f。"""
    a = list(a)
    k = len(f) - 1
    for j in range(len(a) - 1, k - 1, -1):
        c = a[j] % p
        if c:
            for i in range(k):
                a[j - k + i] = (a[j - k + i] - c * f[i]) % p
    return a[:k]


@lru_cache(maxsize=32)
def irreducible(p, k):
    # 可约的 k 次多项式必有次数不超过 k//2 的首一因子。
    for i in range(1, p**k):
        if i % p == 0:
            continue
        f = digits(i, p, k) + [1]
        if all(any(remainder(f, digits(j, p, b) + [1], p))
               for b in range(1, k // 2 + 1)
               for j in range(1, p**b) if j % p):
            return tuple(f)
    raise ArithmeticError("未找到不可约多项式")


class Field:
    def __init__(self, order):
        self.order = order
        self.p, self.k = prime_power(order)
        self.modulus = irreducible(self.p, self.k) if self.k > 1 else None

    def add(self, a, b):
        if self.k == 1:
            return (a + b) % self.p
        if self.p == 2:
            return a ^ b
        x, y = (digits(z, self.p, self.k) for z in (a, b))
        return encode([i + j for i, j in zip(x, y)], self.p)

    def mul(self, a, b):
        if self.k == 1:
            return a * b % self.p
        x, y = (digits(z, self.p, self.k) for z in (a, b))
        ab = [0] * (2 * self.k - 1)
        for i, c in enumerate(x):
            for j, e in enumerate(y):
                ab[i + j] += c * e
        return encode(remainder(ab, self.modulus, self.p), self.p)
