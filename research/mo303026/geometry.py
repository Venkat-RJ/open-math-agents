"""Exact distances for the graph-paper Cairo pentagons in the source."""
from fractions import Fraction
from functools import cache
from itertools import product

def rot(p,t):
    x,y=p
    return ((x,y),(-y,x),(-x,-y),(y,-x))[t%4]

BASE=((-1,0),(1,0),(2,2),(0,3),(-2,2))

def polygon(t):
    i,j,b=t
    rr=(i+j)%2+2*b
    return tuple((4*i+x,4*j+y) for x,y in [rot(p,rr) for p in BASE])

def point_dist2(p,q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2

def point_edge2(p,a,b):
    dx,dy=b[0]-a[0],b[1]-a[1]
    px,py=p[0]-a[0],p[1]-a[1]
    xy=px*dx+py*dy
    norm=dx*dx+dy*dy
    if xy<=0:
        return point_dist2(p,a)
    if xy>=norm:
        return point_dist2(p,b)
    return Fraction((px*dy-py*dx)**2,norm)

@cache
def tile_distances(parity,bit,i,j,b):
    # A translation of any pair to one of these two base centers is orientation preserving.
    P=polygon((parity,0,bit))
    Q=polygon((i+parity,j,b))
    far=max(point_dist2(p,q) for p in P for q in Q)
    near=min(point_edge2(p,Q[a-1],Q[a]) for p in P for a in range(5))
    near=min(near,min(point_edge2(q,P[a-1],P[a]) for q in Q for a in range(5)))
    return near,far

def bounds(a,b):
    return tile_distances((a[0]+a[1])%2,a[2],b[0]-a[0],b[1]-a[1],b[2])

def conflicts(a,b,r2,closed=False):
    lo,hi=bounds(a,b)
    return lo<=r2<=hi if closed else lo<r2<hi

def neighbors(a,r2,closed=False):
    from math import isqrt
    extent=(isqrt(int(r2))+7)//4+1
    for dx,dy,bit in product(range(-extent,extent+1),range(-extent,extent+1),range(2)):
        b=(a[0]+dx,a[1]+dy,bit)
        if a!=b and conflicts(a,b,r2,closed):
            yield b

def graph(positions,r2,closed=False):
    vertices=set(positions)
    return {a:set(neighbors(a,r2,closed))&vertices for a in vertices}
