"""Compare reduced simplicial homology of both nerves over independent fields."""
from collections import Counter
from itertools import combinations
from random import Random

def subsets(mask):
    result = mask
    while result:
        yield result
        result = (result-1) & mask
    yield 0

def complex_of_facets(facets):
    return set().union(*[set(subsets(f)) for f in facets])

def rank_mod(columns, prime):
    pivots = {}
    for raw in columns:
        col = {i:v%prime for i,v in raw.items() if v%prime}
        while col:
            lead = max(col)
            coefficient = col[lead]
            if lead not in pivots:
                inv = pow(coefficient, -1, prime)
                pivots[lead] = {i:(v*inv)%prime for i,v in col.items()}
                break
            for i, v in pivots[lead].items():
                c = (col.get(i,0)-coefficient*v)%prime
                if c:
                    col[i] = c
                else:
                    col.pop(i,None)
    return len(pivots)

def betti(faces, prime):
    groups = {}
    for face in sorted(faces):
        groups.setdefault(face.bit_count(), []).append(face)
    ranks = {0:0}
    for size in range(1,max(groups)+1):
        index = {v:i for i,v in enumerate(groups[size-1])}
        boundaries = []
        for face in groups[size]:
            c = {}
            for j,b in enumerate(bits(face)):
                c[index[face^b]] = (-1)**j
            boundaries.append(c)
        ranks[size] = rank_mod(boundaries,prime)
    return {k-1:b for k,g in groups.items() if (b:=len(g)-ranks[k]-ranks.get(k+1,0))}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def check(n,s,family,with_nerve):
    universe = (1<<n)-1
    special = 1<<(max(q for q in range(2,n+1) if all(q%d for d in range(2,q)))-1)
    assert all((f & special) and not f&1 for f in family)
    first = [t|1 for t in subsets(universe^1) if t.bit_count()==s-1]
    rows = first+family
    target = sum(t.bit_count()==s-1 and any(t&f==t for f in family)
                 for t in subsets(universe^special^1))
    expected = {s-1:target} if target else {}
    dual = complex_of_facets(rows)
    for prime in (2,3):
        assert betti(dual, prime)==expected,(n,s,family,prime)
    if with_nerve:
        columns = [sum(1<<i for i,f in enumerate(rows) if f & point) for point in bits(universe)]
        nerve = complex_of_facets(columns)
        for prime in (2,3):
            assert betti(nerve, prime)==expected,(n,s,family,prime)
    return target

def main():
    tests = Counter()
    for n in (3,4,5,6):
        p = max(q for q in range(2,n+1) if all(q%d for d in range(2,q)))
        universe = (1<<n)-1
        choices = [x for x in subsets(universe^1) if x&(1<<(p-1))]
        rng=Random(425205+n)
        if n<=5:
            families=([choices[i] for i in range(len(choices)) if mask&(1<<i)]
                      for mask in range(1,1<<len(choices)))
        else:
            families=(rng.sample(choices,rng.randint(1,len(choices))) for _ in range(80))
        for family in families:
            for s in range(2,n):
                test_nerve = n<=4 or (n==5 and len(family)<=3) or (n==6 and s==2 and len(family)<=3)
                check(n,s,family,test_nerve)
                tests['dual']+=1
                tests['nerve']+=test_nerve
    assert check(4,3,[0b0110],True)==0
    assert check(4,3,[0b1110],True)==1
    print(f"{tests['dual']} dual complexes and {tests['nerve']} original nerves, both over F2 and F3")
    print('The two four-point comparison families have second Betti numbers 0 and 1.')

if __name__=='__main__':
    main()
