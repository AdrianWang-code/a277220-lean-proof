"""Exact finite checks and symbolic coefficient checks for PROOF.zh.md."""
import sympy as S
from math import comb

x, p = S.symbols('x p')
def coeffs(f):
    return list(reversed(S.Poly(S.expand(f), x).all_coeffs()))
def q(n, c):
    return 10*n*n - 15*n + c

n = x + 20
def poly(n, c):
    return (10*n*n*((2*p+4)*n+2*p+2)*q(n-1,c)
            -100*p*n*n*n*(n-1)**2
            -(n+2)*(p+4)*q(n-1,c)*q(n,c))

for c, sign in [(20, 1), (32, -1)]:
    for z in [S.Rational(8,5), S.Rational(9,5)]:
        assert all(v > 0 for v in coeffs(sign*poly(n,c).subs(p,z)))

n = x + 59
assert all(v > 0 for v in coeffs(q(n,20)*(n-1)**2-q(n-1,32)*n*n-(n-1)**2))
assert all(v > 0 for v in coeffs((2*n+1)*q(n-1,20)*n*n-2*n*q(n,32)*(n-1)**2))

def catalan(j):
    return comb(2*j,j)//(j+1)

F=[0,1]
for j in range(2, 65):
    F.append(F[-2]+F[-1])
a=[sum(comb(n,k)*catalan(n-k)*F[k] for k in range(n+1)) for n in range(65)]
for n in range(2,64):
    assert a[n]**2 < a[n-1]*a[n+1]
    assert n*a[n-1]*a[n+1] < (n+1)*a[n]**2

def mod(f):
    return S.rem(S.expand(f),p*p-p-1,p)
def b(n):
    return mod(sum(comb(n,j)*catalan(j)*p**(n-j) for j in range(n+1)))
b19,b20=b(19),b(20)
assert b19==525416825757+850051218980*p
assert b20==2738394501261+4430529313065*p
scale=mod((p+4)*b19)
for positive in [mod(3610*b20-q(19,20)*scale),
                 mod(q(19,32)*scale-3610*b20),
                 mod(64*b19-5**19)]:
    assert all(v>0 for v in S.Poly(positive,p).all_coeffs())

assert 6400*64**2*7**63 < 10**63
assert 7*65**2 < 10*64**2
print("PASS: 62 exact cases, both polynomial induction bounds and both separation bounds.")
