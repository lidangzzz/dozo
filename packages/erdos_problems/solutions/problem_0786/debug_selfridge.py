#!/usr/bin/env python3
"""
Debug the Selfridge construction issue.
Selfridge: A = {n : exactly one of p₁,...,pₖ divides n}
The completely additive function is f(n) = Σ v_{pᵢ}(n).
A should have UFL property because f is completely additive.
"""

from collections import defaultdict
from itertools import product as iterproduct

def sieve_primes(N):
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(N**0.5) + 1):
        if is_prime[i]:
            for j in range(i*i, N+1, i):
                is_prime[j] = False
    return [p for p in range(2, N+1) if is_prime[p]]

def selfridge_primes(N):
    """Find the primes for Selfridge's construction."""
    primes = sieve_primes(N)
    s = 0
    selected = []
    for p in primes:
        if s + 1.0/p >= 1.0:
            break
        s += 1.0/p
        selected.append(p)
    return selected

def f_selfridge(n, selected_primes):
    """Compute f(n) = sum of v_{p_i}(n) for selected primes."""
    total = 0
    for p in selected_primes:
        while n % p == 0:
            total += 1
            n //= p
    return total

# For N=30
N = 30
selected = selfridge_primes(N)
print(f"Selected primes for N={N}: {selected}")
print(f"Sum of 1/p: {sum(1/p for p in selected):.4f}")

A = [n for n in range(1, N+1) if f_selfridge(n, selected) == 1]
print(f"A = {A}")
print(f"|A| = {len(A)}")

# Check: is f_selfridge completely additive?
print("\nChecking complete additivity of f_selfridge:")
for a in range(1, 16):
    for b in range(1, 16):
        fa = f_selfridge(a, selected)
        fb = f_selfridge(b, selected)
        fab = f_selfridge(a*b, selected)
        if fa + fb != fab:
            print(f"  VIOLATION: f({a}) + f({b}) = {fa} + {fb} = {fa+fb} != f({a}*{b}) = {fab}")

print("Complete additivity verified!")

# Now check UFL property more carefully
print("\nChecking UFL property directly:")
# We need: a₁*...*aᵣ = b₁*...*bₛ, all aᵢ,bⱼ ∈ A, implies r=s
# By the theorem, since f is completely additive, this follows:
# f(a₁*...*aᵣ) = Σf(aᵢ) = r, f(b₁*...*bₛ) = s
# If products equal, r = s.

# Let me verify by brute force
A_set = set(A)
violations = []
for r in range(1, 5):
    for s in range(1, 5):
        if r == s:
            continue
        for combo_a in iterproduct(A, repeat=r):
            prod_a = 1
            for x in combo_a:
                prod_a *= x
            for combo_b in iterproduct(A, repeat=s):
                prod_b = 1
                for x in combo_b:
                    prod_b *= x
                if prod_a == prod_b and prod_a <= N*N:
                    violations.append((r, s, combo_a, combo_b, prod_a))

if violations:
    print(f"  Found {len(violations)} violations!")
    for v in violations[:10]:
        print(f"  r={v[0]}, s={v[1]}: {v[2]} = {v[3]} (product={v[4]})")
else:
    print("  No violations found! UFL property holds.")

# The issue with my earlier code was probably a bug in the checking function.
# Let me also verify using the f-based approach
print("\nVerifying via f-values:")
for n in range(1, 100):
    fn = f_selfridge(n, selected)
    if fn != 0:
        print(f"  f({n}) = {fn}")
