"""Turn a clique color-sorting instance into a half-length, nonadjacent-swap instance."""

def reduce_clique(source, target, budget):
    """Encode a colored clique instance as a positive-integer sorting instance."""
    if budget < 0 or len(source) != len(target):
        raise ValueError("expected a nonnegative budget and two color lists of equal length")
    if any(color < 0 for color in (*source, *target)):
        raise ValueError("colors must be nonnegative integers")
    if sorted(source) != sorted(target):
        return [2, 1]

    order = sorted(range(len(target)), key=target.__getitem__)
    word = [source[index] for index in order]
    size = len(word)
    count = size - min(budget, size)
    offset = 4 * count + 1
    expanded = [item + offset for pair in zip(word, sorted(word)) for item in pair]
    pads = [4 * i + item for i in range(count) for item in (4, 3, 1, 2)]
    return pads + expanded


def reduce_sorting(source, budget):
    """Specialize the clique transformation to an already ordered target."""
    return reduce_clique(source, sorted(source), budget)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('budget', type=int)
    parser.add_argument('colors', nargs='*', type=int)
    args = parser.parse_args()
    print(json.dumps(reduce_sorting(args.colors, args.budget)))
