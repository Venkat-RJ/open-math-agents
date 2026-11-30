"""Verify the twelve-sector construction with Python's standard library."""
from itertools import product

TILES = [(3,-2,4),(3,-1,4),(4,-2,5),(4,-1,7),(5,1,6),(6,-2,7),
         (6,-1,7),(6,1,3),(7,2,8),(8,-2,5),(8,-1,5),(8,2,3)]
TEMPLATES = [((-1,-2),(-2,),(1,),(-1,-2),(2,),(2,)),
             ((-1,-2),(1,),(1,),(-1,-2),(-1,),(2,))]

def main():
    states = sorted({start for start, _, _ in TILES})
    paths = [(s, s, ()) for s in states]
    for _ in range(6):
        paths = [(start, target, word + (rim,)) for start, current, word in paths
                 for source, rim, target in TILES if source == current]
    closed = [word for start, end, word in paths if start == end]
    allowed = [word[i:]+word[:i] for template in TEMPLATES
               for word in product(*template) for i in range(6)]
    assert len(set(TILES)) == 12
    assert len(paths) == 208
    assert len(closed) == len(set(closed)) == 48
    assert len(allowed) == len(set(allowed)) == 48
    assert set(allowed) == set(closed)
    print('12 triangles, 208 six-step walks, 48 closed walks, 48 permitted rim words')

if __name__ == '__main__':
    main()
