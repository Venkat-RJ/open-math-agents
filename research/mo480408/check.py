"""Exhaustive small checks and an independent Fourier calculation."""
from cmath import exp, pi
from itertools import combinations
from random import Random

def signed(generators):
    result = {0}
    for w in generators:
        result = {x + digit*w for x in result for digit in (-1,0,1)}
    return result

def diff3(values):
    three = {x+y+z for x in values for y in values for z in values}
    return {a-b for a in three for b in three}

def avoids(values, a, b):
    return all(x<a or b<x for x in values)

def verify():
    intervals = 0
    for subset_size in range(1,6):
        for weights in combinations(range(1,10),subset_size):
            sums = signed(weights)
            total = 0
            largest_spacing = 0
            for w in weights:
                largest_spacing = max(largest_spacing,w-2*total)
                total += w
            ordered = sorted(sums)
            assert max(b-a for a,b in zip(ordered,ordered[1:])) == largest_spacing
            for resolution in range(4):
                radius = 0
                stop = 0
                while stop<len(weights) and weights[stop]<=2*radius+resolution+1:
                    radius += weights[stop]
                    stop += 1
                centers = signed(weights[stop:])
                for a in range(-total-1,total+2):
                    b = a+resolution
                    assert avoids(sums,a,b) == all(c+radius<a or c-radius>b for c in centers)
                    intervals += 1
    print(intervals,'signed-window decisions matched direct enumeration')
    rng = Random(480408)
    fourier_trials = 0
    for _ in range(90):
        values = sorted(rng.sample(range(1,25),rng.randint(1,4)))
        differences = diff3(values)
        for m in (1,2,3,4):
            coarse = {x//m for x in values}
            paving = {m*q+r for q in coarse for r in range(m)}
            predicted = {q*m+s for q in diff3(coarse) for s in range(-3*(m-1),3*(m-1)+1)}
            assert predicted == diff3(paving)
        modulus = 211
        for h in (1,2,3,4):
            center = next((t for t in range(h,25-h+1) if avoids(differences,t-h+1,t+h-1)),None)
            if center is None:
                continue
            alpha = len(values)/modulus
            scores = []
            for k in range(1,modulus):
                unit = exp(2j*pi*k/modulus)
                a_hat = sum(unit**x for x in values)/len(values)
                interval_hat = sum(unit**x for x in range(h))/h
                scores.append(abs(a_hat)**4 * abs(interval_hat)**2 * (-(unit**center).real))
            assert max(scores)+1e-10 >= alpha/(1-alpha)
            fourier_trials += 1
    assert fourier_trials>0
    print('360 exact block-completion checks;',fourier_trials,'Fourier witness checks')

if __name__ == '__main__':
    verify()
