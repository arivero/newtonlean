"""Integer enclosures of the two limiting slopes. See research/KeplerEscape.md.
This supplements the Lean box checks. No external packages or floating point.
"""
from fractions import Fraction as Q

SCALE = 10**32


def root(z):
    """Enclose the positive cube root of the rational z on the fixed grid."""
    low, high = 0, SCALE
    while high**3 * z.denominator < z.numerator * SCALE**3:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if mid**3 * z.denominator < z.numerator * SCALE**3:
            low = mid
        else:
            high = mid
    return low, high


def incoming(s):
    f = root(Q(9, 2)/s * (s+Q(1, 15))**3)
    w = root(1/(1000*s**4))
    return f, w


def enclose(k, odd, tail):
    # First M tends to infinity at the fixed point s=k or k+1/2.
    s = Q(2*k+odd, 2)
    (lo, hi), (_, corr) = incoming(s)
    (a, b), (delta, _) = incoming(s+1)
    slow, fast = lo-b, hi-a+corr-delta
    hi += corr
    for _ in range(k + 1 + odd + tail):
        assert lo <= hi and slow <= fast and (lo > 0 or hi < 0)
        numerator = -SCALE**3 if lo > 0 else SCALE**3
        slow += numerator // lo**2
        fast -= (-numerator) // hi**2
        lo += slow
        hi += fast
    if not odd:
        lo, hi, slow, fast = -hi, -lo, -fast, -slow
    w = 1 if odd else 4
    r = Q(lo, SCALE)
    low = Q(slow, SCALE) - 1/r**2 - 1/(w*r)
    high = Q(fast, SCALE)
    assert r > 0 and w < low <= high
    return (low, high) if odd else (-high, -low)


if __name__ == '__main__':
    for odd in (0, 1):
        a, b = enclose(250000, odd, 250000)
        print('odd' if odd else 'even', a*10**6 // 1, -((-b)*10**6 // 1),
              'in millionths')
