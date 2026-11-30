"""Search for, or independently replay, central-vacancy peg solitaire solutions."""
import argparse
from functools import lru_cache
from pathlib import Path
import random
import re

CENTER = (0, 0)
DIRECTIONS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def rectangle(left, right, bottom, top):
    return {(x, y) for x in range(left, right + 1) for y in range(bottom, top + 1)}


def board(n):
    radius = 2 * n + 1
    return {p for p in rectangle(-radius, radius, -radius, radius) if min(map(abs, p)) <= n}


def unpack(n, code):
    radius = 2 * n + 1
    x, y = divmod(code // 4, 2 * radius + 1)
    return x - radius, y - radius, *DIRECTIONS[code % 4]


def sites(move):
    x, y, dx, dy = move
    return tuple((x + i * dx, y + i * dy) for i in range(3))


def stored_moves(n):
    text = Path(__file__).with_name(f'Win{n}.lean').read_text()
    numbers = text.split('([', 1)[1].split('] : List', 1)[0]
    return [unpack(n, int(code)) for code in re.findall(r'\d+', numbers)]


def replay(cells, pegs, moves):
    pegs = set(pegs)
    for move in moves:
        a, b, c = sites(move)
        if move[2:] not in DIRECTIONS or a not in pegs or b not in pegs or c in pegs or c not in cells:
            raise ValueError(f'Illegal jump {move}')
        pegs.symmetric_difference_update((a, b, c))
    return pegs


@lru_cache(maxsize=None)
def local_solution(cells, start, tile):
    """Clear one full tile, restoring every other participating cell."""
    index = {p: 1 << i for i, p in enumerate(cells)}
    mask = lambda points: sum(index[p] for p in points)
    transitions = []
    for x, y in cells:
        for dx, dy in DIRECTIONS:
            move = x, y, dx, dy
            points = sites(move)
            if all(p in index for p in points):
                a, b, c = (index[p] for p in points)
                transitions.append((a | b, c, a | b | c, move))

    def layers(initial, depth, backwards):
        result = [{initial: None}]
        for _ in range(depth):
            following = {}
            for state in result[-1]:
                for ab, c, change, move in transitions:
                    if state & change == (c if backwards else ab):
                        following.setdefault(state ^ change, (state, move))
            result.append(following)
        return result

    def traceback(history, state):
        moves = []
        for layer in reversed(history[1:]):
            state, move = layer[state]
            moves.append(move)
        return moves

    depth = len(tile)
    forward = layers(mask(start), depth // 2, False)
    backward = layers(mask(set(start) - set(tile)), depth - depth // 2, True)
    common = forward[-1].keys() & backward[-1].keys()
    if common:
        mid = min(common)
        return traceback(forward, mid)[::-1] + traceback(backward, mid)
    return None


def clear_tile(cells, pegs, tile):
    xs, ys = zip(*tile)
    left, right, bottom, top = min(xs), max(xs), min(ys), max(ys)

    def normalize(points):
        return tuple(sorted((x - left, y - bottom) for x, y in points))

    for m in (1, 2):
        collars = [(m, 0, 0, 0), (0, m, 0, 0), (0, 0, m, 0), (0, 0, 0, m),
                   (m, m, 0, 0), (0, 0, m, m), (1, 0, 1, 0), (1, 0, 0, 1),
                   (0, 1, 0, 1), (0, 1, 1, 0), (1, 1, 1, 1), (m, m, m, m)]
        for a, b, c, d in collars:
            patch = cells & rectangle(left-a, right+b, bottom-c, top+d)
            occupied = patch & pegs
            if occupied == patch or occupied == tile:
                continue
            moves = local_solution(normalize(patch), normalize(occupied), normalize(tile))
            if moves:
                return [(x+left, y+bottom, dx, dy) for x, y, dx, dy in moves]
    return None


def connected(points):
    seed = next(iter(points))
    queue, seen = [seed], {seed}
    for x, y in queue:
        for dx, dy in DIRECTIONS:
            neighbor = x+dx, y+dy
            if neighbor in points and neighbor not in seen:
                seen.add(neighbor)
                queue.append(neighbor)
    return len(seen) == len(points)


def search(n, seed):
    if n < 1 or n % 3 != 1:
        return None
    core, cells = board(1), board(n)
    remaining = cells - core
    coordinates = range(-2*n-2, 2*n+3, 3)
    tiles = [tile for x in coordinates for y in coordinates
             if (tile := remaining & rectangle(x, x+2, y, y+2))]
    random.Random(seed).shuffle(tiles)
    pegs, moves = cells - {CENTER}, []
    for core_move in [None] + stored_moves(1):
        if core_move is not None:
            pegs = replay(cells, pegs, [core_move])
            moves.append(core_move)
        while tiles:
            for i, tile in enumerate(tiles):
                if connected((pegs - tile) | core):
                    local = clear_tile(cells, pegs, tile)
                    if local:
                        pegs = replay(cells, pegs, local)
                        moves.extend(local)
                        del tiles[i]
                        break
            else:
                break
    return moves if pegs == {CENTER} else None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--search', action='store_true')
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()
    cells = board(args.n)
    moves = search(args.n, args.seed) if args.search else stored_moves(args.n)
    if moves is None:
        raise SystemExit('Search ended without a witness.')
    assert replay(cells, cells - {CENTER}, moves) == {CENTER}
    assert len(moves) == len(cells) - 2
    print(f'n={args.n}: {len(cells)} holes, {len(moves)} verified jumps, survivor at (0,0)')
