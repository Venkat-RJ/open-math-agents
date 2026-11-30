"""Compare the proposed transformation with exact breadth-first distances."""
from collections import deque
from functools import cache
from itertools import product

from reduce import reduce_clique


@cache
def distances(target, restricted):
    size = len(target)
    swaps = [(i, j) for i in range(size) for j in range(i + 1 + int(restricted), size)]
    pending = deque([target])
    cost = {target: 0}
    while pending:
        word = pending.popleft()
        for i, j in swaps:
            if word[i] == word[j]:
                continue
            other = list(word)
            other[i], other[j] = other[j], other[i]
            other = tuple(other)
            if other not in cost:
                cost[other] = cost[word] + 1
                pending.append(other)
    return cost


def main():
    cases = 0
    expanded_targets = {}
    for size in range(4):
        words = list(product(range(3), repeat=size))
        for source in words:
            for target in words:
                original_cost = distances(target, False).get(source)
                for budget in range(size + 2):
                    output = tuple(reduce_clique(source, target, budget))
                    if len(output) > 9:
                        continue
                    sorted_output = tuple(sorted(output))
                    possible = distances(sorted_output, True)
                    expanded_targets[sorted_output] = len(possible)
                    actual = possible.get(output)
                    expected = original_cost is not None and original_cost <= budget
                    assert (actual is not None and actual <= len(output) // 2) == expected
                    if original_cost is not None:
                        assert actual == original_cost + 3 * max(0, size - budget)
                    cases += 1
    print(f"{cases} instances, {len(expanded_targets)} expanded target components, "
          f"{sum(expanded_targets.values())} reachable expanded arrays")


if __name__ == "__main__":
    main()
