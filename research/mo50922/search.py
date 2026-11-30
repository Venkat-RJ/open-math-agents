"""Enumerate the rational lifts in John Ramsden's conic-pencil question."""
import argparse
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt


def rationals(height, positive=False):
    for den in range(1, height+1):
        for num in range(1 if positive else -height, height+1):
            if gcd(num, den) == 1:
                yield F(num, den)


def roots(r):
    if r < 0:
        return ()
    n, d = isqrt(r.numerator), isqrt(r.denominator)
    if n*n != r.numerator or d*d != r.denominator:
        return ()
    return (F(n,d), -F(n,d)) if n else (F(0),)


def conic(b, t):
    s = (1-b**4)/t
    return ((s-t)/(2*b*b), (s+t)/2)


def lifts(b, c, d):
    return product(roots(b*b+d-b*b*c), roots(b*b-d-b*b*c))


def signed_squarefree_divisors(n):
    """Trial division suffices for small fibres. The time depends on factoring |n|."""
    factors, left, prime = [], abs(n), 2
    while prime*prime <= left:
        if left % prime == 0:
            factors.append(prime)
            while left % prime == 0:
                left //= prime
        prime = 3 if prime == 2 else prime + 2
    if left > 1:
        factors.append(left)
    divs = [1]
    for p in factors:
        divs += [d*p for d in divs]
    return divs + [-d for d in divs]


def search(b, height):
    if b == 0:
        return
    if b*b == 1:
        for u in rationals(height):
            for s in (F(1), F(-1)):
                yield s,u
                if abs(u) != 1:
                    yield u,s
        return
    m,n = b.numerator,b.denominator
    N = m**4-n**4
    for d in signed_squarefree_divisors(N):
        for u in rationals(height, positive=True):
            t = F(d)*u*u/(n*n)
            yield from lifts(b,*conic(b,t))


def check():
    checked, conic_tests = 0, 0
    vals = tuple(rationals(7))
    for b in rationals(4):
        brute = {(x,y) for x,y in product(vals,repeat=2) if x*x*y*y+1 == b*b*(x*x+y*y)}
        if b == 0 or b*b == 1:
            assert set(search(b,7)) == brute
        else:
            for x,y in brute:
                t=x*x-b*b
                assert (x,y) in lifts(b,*conic(b,t))
                checked += 1
            for t in vals:
                if not t:
                    continue
                c,d=conic(b,t)
                assert d*d-b**4*c*c == 1-b**4
                for x,y in lifts(b,c,d):
                    assert x*x*y*y+1 == b*b*(x*x+y*y)
                conic_tests += 1
            for x,y in search(b,8):
                assert x*x*y*y+1 == b*b*(x*x+y*y)
    k=F(1,3)
    x,w=F(1),F(1)
    for j in range(4):
        assert (1+k*k)*w*w == 1+k*k*x**4
        def ord3(n):
            c=0
            while n%3==0:
                c+=1
                n//=3
            return c
        assert ord3(x.numerator)-ord3(x.denominator)==-j
        u=k*x*x
        P=3+6*u*u-u**4
        Q=3*u**4+6*u*u-1
        W=u**8+28*u**6+6*u**4+28*u*u+1
        x,w=x*P/Q,w*W/Q**2
    print(f'{checked} rational surface points round-tripped; {conic_tests} conic parameters checked; four exact iterates checked at slope 1/3.')


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('b', nargs='?', type=F, help='rational z coordinate, such as 2/3')
    cli.add_argument('--height', type=int, default=10, help='maximum of numerator and denominator of the positive square factor u; bounds the free coordinate at b=±1')
    cli.add_argument('--check', action='store_true')
    args=cli.parse_args()
    if args.check:
        check()
    elif args.b is None or args.height < 1:
        cli.error('supply a rational coordinate and a positive height')
    else:
        for x,y in search(args.b,args.height):
            print(x,y,args.b)
