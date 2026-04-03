#!/usr/bin/env python3
"""
Computational exploration of Erdos Problem 68:
Is sum_{n>=2} 1/(n!-1) irrational?
"""

from mpmath import mp, mpf, factorial, fsum, pslq, pi, e, euler, log, sqrt, fraction
import json

# ============================================================
# Part 1: High-precision computation of S = sum_{n>=2} 1/(n!-1)
# ============================================================
mp.dps = 1500  # 1500 decimal digits

print("=" * 70)
print("Part 1: High-precision computation of S = sum_{n>=2} 1/(n!-1)")
print("=" * 70)

# Compute using exact rational arithmetic first, then convert
# sum of 1/(n! - 1) for n = 2, 3, ...
S = mpf(0)
terms_used = 0
partial_sums = []

for n in range(2, 500):
    denom = factorial(n) - 1
    term = mpf(1) / denom
    S += term
    terms_used += 1
    partial_sums.append(float(S))
    if term < mpf(10) ** (-mp.dps - 50):
        print(f"Converged at n={n}, term magnitude ~ 10^({int(mp.log10(term))})")
        break

print(f"Used {terms_used} terms")
print(f"\nFirst 300 digits of S:")
s_str = mp.nstr(S, 300)
print(s_str)

# ============================================================
# Part 2: Continued Fraction Expansion
# ============================================================
print("\n" + "=" * 70)
print("Part 2: Continued Fraction Expansion")
print("=" * 70)

# mpmath's cf function
cf_terms = []
temp = S
for i in range(200):
    a = int(mp.floor(temp))
    cf_terms.append(a)
    frac_part = temp - a
    if frac_part < mpf(10) ** (-mp.dps + 10):
        break
    temp = mpf(1) / frac_part

print(f"First 100 continued fraction terms:")
print(cf_terms[:100])
print(f"\nTotal CF terms computed: {len(cf_terms)}")

# Analyze CF terms for patterns
print("\nCF term statistics:")
print(f"  Largest CF term so far: {max(cf_terms)}")
print(f"  Average CF term: {sum(cf_terms)/len(cf_terms):.2f}")

# Check for unusually large terms (which would suggest irrationality)
large_terms = [(i, t) for i, t in enumerate(cf_terms) if t > 100]
print(f"  Terms > 100: {large_terms[:20]}")

# ============================================================
# Part 3: Verify the equivalent form
# ============================================================
print("\n" + "=" * 70)
print("Part 3: Verify equivalent form sum_{k>=1} sum_{n>=2} 1/(n!)^k")
print("=" * 70)

# We have 1/(n!-1) = 1/n! * 1/(1 - 1/n!) = sum_{k=1}^{infty} 1/(n!)^k
S2 = mpf(0)
for n in range(2, 500):
    for k in range(1, 500):
        term = mpf(1) / (factorial(n) ** k)
        if term < mpf(10) ** (-mp.dps - 50):
            break
        S2 += term
    if mpf(1) / (factorial(n) - 1) < mpf(10) ** (-mp.dps - 50):
        break

diff = abs(S - S2)
print(f"S - S2 = {mp.nstr(diff, 50)}")
print(f"Match to 1400+ digits: {diff < mpf(10)**(-1400)}")

# ============================================================
# Part 4: PSLQ algorithm - check for rational linear dependencies
# ============================================================
print("\n" + "=" * 70)
print("Part 4: PSLQ - Check for rational linear dependencies")
print("=" * 70)

# Check if S is rational p/q with small q
# PSLQ looks for integer relation: a0*S + a1*1 = 0 would mean S = -a1/a0
mp.dps = 200

# Re-compute at this precision
S_check = mpf(0)
for n in range(2, 300):
    denom = factorial(n) - 1
    term = mpf(1) / denom
    S_check += term
    if term < mpf(10) ** (-210):
        break

# Check if S = p/q for small q
print("Checking if S is rational with small denominator...")
for q in range(1, 1000):
    p = round(float(S_check * q))
    if abs(S_check - mpf(p)/mpf(q)) < mpf(10)**(-100):
        print(f"  FOUND: S ≈ {p}/{q}")
        break
else:
    print("  No rational representation found with denominator < 1000")

# PSLQ: check if [S, 1] satisfies an integer relation
print("\nPSLQ for [S, 1]:")
relation = pslq([S_check, mpf(1)])
print(f"  Result: {relation}")

# PSLQ: check if S relates to pi, e, euler-mascheroni
print("\nPSLQ for [S, pi, e, euler, 1]:")
relation2 = pslq([S_check, pi, e, euler, mpf(1)])
print(f"  Result: {relation2}")

# PSLQ: check if S relates to e alone
print("\nPSLQ for [S, e, 1]:")
relation3 = pslq([S_check, e, mpf(1)])
print(f"  Result: {relation3}")

# PSLQ: check if S relates to pi
print("\nPSLQ for [S, pi, 1]:")
relation4 = pslq([S_check, pi, mpf(1)])
print(f"  Result: {relation4}")

# ============================================================
# Part 5: Irrationality criterion analysis
# ============================================================
print("\n" + "=" * 70)
print("Part 5: Irrationality Criterion Analysis")
print("=" * 70)

# Borel's theorem: if a_n grows fast enough, sum 1/a_n is irrational
# Criterion: if sum 1/a_n converges and the partial denominators grow
# faster than any geometric sequence, the sum is irrational.

# Look at the denominators a_n = n! - 1
print("Growth of denominators a_n = n! - 1:")
for n in range(2, 20):
    a_n = int(factorial(n)) - 1
    ratio = float(factorial(n+1) - 1) / float(factorial(n) - 1) if n < 19 else 0
    print(f"  n={n}: a_n = {a_n}, a_(n+1)/a_n ≈ {ratio:.4f}")

# ============================================================
# Part 6: Fast convergence analysis
# ============================================================
print("\n" + "=" * 70)
print("Part 6: Fast Convergence Analysis")
print("=" * 70)

# The sum converges extremely fast. After N terms, the remainder is bounded by:
# R_N < sum_{n>N} 1/(n!-1) < sum_{n>N} 2/n! < 2/(N! * (1 - 1/(N+1)))
# which is approximately 2/(N!)

print("Remainder bounds after N terms:")
for N in [5, 10, 15, 20, 25]:
    remainder = mpf(0)
    for n in range(N+1, 200):
        denom = factorial(n) - 1
        term = mpf(1) / denom
        remainder += term
        if term < mpf(10) ** (-300):
            break
    bound = mpf(2) / factorial(N)
    print(f"  N={N}: actual remainder ~ 10^({int(mp.log10(remainder))}), bound 2/{N}! ~ 10^({int(mp.log10(bound))})")

# ============================================================
# Part 7: Niven's criterion check
# ============================================================
print("\n" + "=" * 70)
print("Part 7: Rationality test via denominators of partial sums")
print("=" * 70)

# Compute partial sums as exact fractions and check denominators
from fractions import Fraction

partial = Fraction(0)
denoms = []
for n in range(2, 30):
    partial += Fraction(1, int(factorial(n)) - 1)
    d = partial.denominator
    denoms.append(d)
    if n <= 15:
        print(f"  n={n}: partial sum = {partial.numerator}/{partial.denominator}")
        print(f"         denominator has {len(str(d))} digits")

print(f"\nGrowth of denominator sizes:")
for i, d in enumerate(denoms):
    print(f"  n={i+2}: denominator has {len(str(d))} digits")
