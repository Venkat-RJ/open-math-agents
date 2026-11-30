"""Find and certify a forbidden polygon in every enumerated square-symmetry class."""
import argparse
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path

from check_faces import differences, faces
from minima import symmetry_key


@lru_cache(maxsize=200000)
def witness(points):
    for perm in permutations(points[1:]):
        if perm[0] > perm[-1]:
            continue
        polygon = (points[0],) + perm
        bounded = faces(polygon)
        if bounded:
            values = differences(bounded)
            if not values or 0 in values:
                return polygon
    return None


def find_bad(points):
    for size in range(5,len(points)+1):
        for subset in combinations(points,size):
            x,y=subset[0]
            shifted=tuple((a-x,b-y) for a,b in subset)
            polygon=witness(shifted)
            if polygon:
                return tuple((a+x,b+y) for a,b in polygon)
    return None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('side',type=int)
    parser.add_argument('sites',type=Path)
    parser.add_argument('certificates',type=Path)
    args=parser.parse_args()
    classes=set()
    count=0
    for line in args.sites.read_text().splitlines():
        count+=1
        points=[divmod(int(i),args.side+1) for i in line.split()]
        classes.add(symmetry_key(points,args.side))
    rejected=0
    with args.certificates.open('w') as handle:
        for key in sorted(classes):
            walk=find_bad(key)
            if walk:
                assert set(walk).issubset(key)
                areas=differences(faces(walk))
                assert not areas or 0 in areas
                rejected+=1
            print(json.dumps([key,walk],separators=(',',':')),file=handle)
    print(f'side {args.side}: {count} configurations, {len(classes)} symmetry classes, {rejected} rejected by an explicit certified polygon',flush=True)


if __name__=='__main__':
    main()
