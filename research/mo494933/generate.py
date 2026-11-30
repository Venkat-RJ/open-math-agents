"""Generate every labeled totally balanced hypergraph, once, as JSON lines."""
from argparse import ArgumentParser
from itertools import combinations, permutations
import json
import sys


def cycle_constraints(n):
    edges = range(1 << n)
    constraints = set()
    for length in range(3, n + 1):
        for vertices in combinations(range(n), length):
            selected = sum(1 << i for i in vertices)
            for ordered in permutations(vertices[1:]):
                cycle = (vertices[0], *ordered)
                if cycle[1] > cycle[-1]:
                    continue
                pairs = [(1 << u) | (1 << v)
                         for u, v in zip(cycle, cycle[1:] + cycle[:1])]
                columns = [[e for e in edges if e & selected == pair] for pair in pairs]
                masks = [0]
                for choices in columns:
                    masks = [mask | (1 << e) for mask in masks for e in choices]
                constraints.update(masks)
    return constraints


def enumerate_masks(n, allow_empty=False, count_only=False):
    if n < 0:
        raise ValueError('n must be nonnegative')
    constraints = cycle_constraints(n)
    active = sorted({e for mask in constraints for e in range(1 << n) if mask >> e & 1})
    free = sorted(set(range(0 if allow_empty else 1, 1 << n)) - set(active))
    last = {e: [] for e in active}
    for mask in constraints:
        last[mask.bit_length() - 1].append(mask)

    def search(i, mask):
        if i == len(active):
            if count_only:
                yield 1 << len(free)
            else:
                for pick in range(1 << len(free)):
                    yield mask | sum(1 << e for j, e in enumerate(free) if pick >> j & 1)
            return
        e = active[i]
        yield from search(i + 1, mask)
        more = mask | (1 << e)
        if all(more & bad != bad for bad in last[e]):
            yield from search(i + 1, more)

    yield from search(0, 0)


def hyperedges(n, mask):
    return [[v for v in range(n) if e >> v & 1]
            for e in range(1 << n) if mask >> e & 1]


def to_dot(n, family):
    lines = ['graph incidence {', '  rankdir=LR;']
    lines.extend(f'  v{v} [shape=circle,label="{v}"];' for v in range(n))
    for i, edge in enumerate(family):
        lines.append(f'  e{i} [shape=box,label="e{i}"];')
        lines.extend(f'  e{i} -- v{v};' for v in edge)
    return '\n'.join(lines + ['}'])


def to_svg(n, family):
    height = max(90, 48*max(n, len(family)) + 24)
    def row(index, count):
        return (index + 0.5) * (height - 20) / max(1, count) + 10
    lines = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 {height}">',
             '<title>Hypergraph incidence diagram</title>',
             '<rect width="100%" height="100%" fill="white"/>']
    for i, edge in enumerate(family):
        lines.extend(f'<line x1="78" y1="{row(v,n)}" x2="280" y2="{row(i,len(family))}" stroke="#64748b" stroke-width="2"/>'
                     for v in edge)
    for v in range(n):
        y = row(v,n)
        lines += [f'<circle cx="78" cy="{y}" r="16" fill="#eff6ff" stroke="#1e3a8a"/>',
                  f'<text x="78" y="{y+5}" text-anchor="middle" font-family="sans-serif">{v}</text>']
    for i, edge in enumerate(family):
        y = row(i,len(family))
        lines += [f'<rect x="280" y="{y-16}" width="70" height="32" rx="4" fill="#f0fdf4" stroke="#166534"/>',
                  f'<text x="315" y="{y+5}" text-anchor="middle" font-family="sans-serif">e{i}</text>']
    return '\n'.join(lines + ['</svg>'])


if __name__ == '__main__':
    args = ArgumentParser(description=__doc__)
    args.add_argument('n', type=int)
    args.add_argument('--allow-empty-edge', action='store_true')
    args.add_argument('--count', action='store_true', help='print just the count')
    mode = args.add_mutually_exclusive_group()
    mode.add_argument('--dot', type=int, metavar='MASK', help='write an incidence diagram in DOT format')
    mode.add_argument('--svg', type=int, metavar='MASK', help='write an SVG incidence diagram')
    opt = args.parse_args()
    if opt.n < 0:
        args.error('the vertex count must be nonnegative')
    diagram = opt.svg if opt.svg is not None else opt.dot
    if diagram is not None:
        if not 0 <= diagram < (1 << (1 << opt.n)):
            args.error('mask out of range')
        if diagram & 1 and not opt.allow_empty_edge:
            args.error('mask includes the empty edge; pass --allow-empty-edge')
        if any(diagram & bad == bad for bad in cycle_constraints(opt.n)):
            args.error('this hypergraph contains a special cycle')
        draw = to_svg if opt.svg is not None else to_dot
        print(draw(opt.n, hyperedges(opt.n, diagram)))
    elif opt.count:
        print(sum(enumerate_masks(opt.n, opt.allow_empty_edge, True)))
    else:
        try:
            for mask in enumerate_masks(opt.n, opt.allow_empty_edge):
                print(json.dumps({'mask':str(mask),'edges':hyperedges(opt.n,mask)},separators=(',',':')))
        except BrokenPipeError:
            sys.stdout = open('/dev/null','w')
