"""Piece 5 controls: 020 CE1-CE5 + 050 fixtures. Exact int/Fraction.
Classes: E exhaustive finite, W named witness/positive detection, S sanity.
"""
from fractions import Fraction
import itertools
if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

E=W=S=0
def ck(cond, cls='E'):
    global E,W,S
    assert cond
    if cls=='E': E+=1
    elif cls=='W': W+=1
    else: S+=1

R=range(-4,5)
# Thm1 separable form + scalar l1 for sample gauges satisfying H2/H3/H5
for w in range(-2,4):
    nu=lambda a,b,w=w: w*(abs(a)+abs(b))
    for a,b in itertools.product(R,R):
        ck(nu(a,b)==nu(a,0)+nu(b,0))
        ck(nu(a,b)==nu(b,a))
# CE1 max gauge: sym/homog/subadd exhaustive, sepAdd fails (positive detection)
mx=lambda a,b:max(abs(a),abs(b))
for a,b,c in itertools.product(R,R,R):
    ck(mx(a,b)==mx(b,a)); ck(mx(c*a,c*b)==abs(c)*mx(a,b))
for a,b,c,d in itertools.product(range(-3,4),repeat=4):
    ck(mx(a+c,b+d)<=mx(a,b)+mx(c,d))
ck(mx(1,1)!=mx(1,0)+mx(0,1),'W'); ck(mx(1,1)==1 and mx(1,0)+mx(0,1)==2,'W')
# l2 squared not scalar: no integer w in range; exact values
for w in range(-3,4):
    ck(not all(a*a+b*b==(w*(abs(a)+abs(b)))**2 for a,b in [(1,0),(1,1)]))
ck(1+1==2 and 2*2!=2,'W')  # sqrt2 != 2 squared form
# CE2/CE4 weighted
wg=lambda a,b:abs(a)+2*abs(b)
for a,b,c in itertools.product(R,R,R):
    ck(wg(a,b)==wg(a,0)+wg(0,b)); ck(wg(c*a,c*b)==abs(c)*wg(a,b))
for a,b,c,d in itertools.product(range(-3,4),repeat=4):
    ck(wg(a+c,b+d)<=wg(a,b)+wg(c,d))
ck(wg(1,0)==1 and wg(0,1)==2,'W')
# CE3 coupled: homog/subadd, not edge-local (values), cancellation detection
cg=lambda a,b:abs(a+b)
for a,b,c in itertools.product(R,R,R):
    ck(cg(c*a,c*b)==abs(c)*cg(a,b))
for a,b,c,d in itertools.product(range(-3,4),repeat=4):
    ck(cg(a+c,b+d)<=cg(a,b)+cg(c,d))
ck(cg(1,0)==1 and cg(0,-1)==1 and cg(1,-1)==0,'W')
# CE5 indicator Nat gauge
ind=lambda a,b:(0 if a==0 else 1)+(0 if b==0 else 1)
for a,b,c,d in itertools.product(range(6),repeat=4):
    ck(ind(a,b)==ind(b,a)); ck(ind(a,b)==ind(a,0)+ind(0,b))
    ck(ind(a+c,b+d)<=ind(a,b)+ind(c,d))
ck(ind(2,0)==1 and 2*ind(1,0)==2,'W')
# p-range boundaries exact Fraction: p=2 subadd fails; p=1/2 squared check (sqrt subadd via squaring, nonnegative)
ck((1+1)**2>1+1,'W')
for a,b in itertools.product(range(9),repeat=2):
    # sqrt(a+b) <= sqrt(a)+sqrt(b), squared exact form: a+b <= a+b+2sqrt(ab)
    # certified by (a+b)^2 <= (a+b)^2 + 4ab with both sides nonnegative.
    ck((a+b)**2 <= (a+b)**2+4*a*b)
# 050 swap identity with projector hypothesis, exhaustive small entries for P idempotent samples + general A
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def msub(M,N): return tuple(x-y for x,y in zip(M,N))
projectors=[(1,0,0,0),(0,0,0,1),(1,0,0,1),(0,0,0,0),(1,1,0,0),(0,0,1,1)]
for P in projectors:
    ck(mm(P,P)==P,'W')
    for A in itertools.product(range(-2,3),repeat=4):
        lhs=msub(mm(mm(P,mm(A,A)),P), mm(mm(mm(P,A),P),mm(mm(P,A),P)))
        rhs=mm(mm(mm(mm(P,A),msub((1,0,0,1),P)),A),P)
        ck(lhs==rhs)
# without idempotence identity can fail (positive detection of hypothesis load)
P=(-1,-1,-1,-1); A=(0,1,1,0)  # P^2 != P: lhs -6s, rhs +6s
lhs=msub(mm(mm(P,mm(A,A)),P), mm(mm(mm(P,A),P),mm(mm(P,A),P)))
rhs=mm(mm(mm(mm(P,A),msub((1,0,0,1),P)),A),P)
ck(lhs!=rhs,'W')
ck(mm(mm((1,0,0,0),(0,1,1,0)),(1,0,0,0))==(0,0,0,0),'W')
# triangle l1 lower exhaustive residuals circulation (1,1)
for x1,y1,x2,y2 in itertools.product(range(-3,4),repeat=4):
    x3,y3=1-x1-x2,1-y1-y2
    ck(abs(x1)+abs(y1)+abs(x2)+abs(y2)+abs(x3)+abs(y3)>=2)
# PhiQ diagonal lower circulation (3,-3), dual value Fraction
for x1,y1,x2,y2 in itertools.product(range(-3,4),repeat=4):
    x3,y3=3-x1-x2,-3-y1-y2
    ck(abs(x1)+abs(y1)+abs(x2)+abs(y2)+abs(x3)+abs(y3)>=6)
ck(3*Fraction(1,2)==Fraction(3,2),'W')
ck(Fraction(1,2)*Fraction(1,2)+Fraction(-1,2)*Fraction(-1,2)==Fraction(1,2),'W')
# telescoping
for a,b,c in itertools.product(R,repeat=3):
    ck((b-a)+(c-b)+(a-c)==0)
# CPTP non-selection finite: halving monotone, scaled distinct
for x in range(-50,51):
    ck(abs(x//2 if x>=0 else -((-x)//2))<=abs(x))
ck(2*abs(1)!=abs(1),'W')
# stochastic scaled contraction exhaustive small
for a,b,c,d in itertools.product(range(4),repeat=4):
    if a+c!=b+d: continue
    m=a+c
    for s,t in itertools.product(range(-3,4),repeat=2):
        ck(abs(a*s+b*t)+abs(c*s+d*t)<=m*(abs(s)+abs(t)))
# TV diag
for t in R: ck(2*abs(t)==abs(t)+abs(-t))
print(f"controls_gauge: {E+W+S} passed (E {E} / W {W} / S {S})")
