"""Exact avoidance and single-seam counts by a marked-edge transfer matrix."""
from math import factorial, exp

# The trace of [[1, 2z], [1, z]]^n counts a factor 2 at the start of each run.
prev, row = [2], [1, 1]
small = {7: (46, 20), 9: (3106, 1000), 11: (315862, 77548)}
print('N   P(A)          N*(P(A)/exp(-2)-1)  N*P(only seam)/exp(-2)')
for n in range(2, 1002):
    prev, row = row, [1, *(row[j]+row[j-1]+prev[j-1] for j in range(1,n)), 1]
    if n not in {4, 6, *small, 10, 13, 15, 21, 31, 51, 96, 101, 496, 501, 996, 1001}:
        continue
    # A proper edge set contracts to a directed circle. The full cycle has two orientations.
    avoiding = 2*(-1)**n
    one = -n*avoiding
    fact = 1
    for k in reversed(range(n)):
        term = (-1)**k*row[k]*fact
        avoiding += term
        one -= k*term
        fact *= n-k
    seam, rem = divmod(one, n)
    assert not rem and min(avoiding, seam) >= 0
    if n in small:
        assert (avoiding, seam) == small[n]
    p, q = avoiding/factorial(n-1), seam/factorial(n-1)
    print(f'{n:4d} {p:.10f} {n*(p/exp(-2)-1):16.9f} {n*q/exp(-2):22.9f}')
    if n in small:
        print(f'  exact cyclic words: avoidance {avoiding}, sole modular gap at the seam {seam}')
print('Small counts agree with the independent permutation census.')
