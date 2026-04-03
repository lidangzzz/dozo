#!/usr/bin/env python3
"""
Computational exploration of Erdős Problem 786.
We want sets A ⊂ {1,...,N} where a₁⋯aᵣ = b₁⋯bₛ with aᵢ,bⱼ ∈ A
implies r = s (the "unique factorization length" property).
"""

from itertools import product as iterproduct, combinations
from collections import defaultdict
import math
import json

def check_unique_fact_length(A, max_factors=5, max_val=None):
    """Check if set A has the unique factorization length property.

    For all products of elements from A (with repetition), if two products
    are equal, they must have the same number of factors.
    """
    A = sorted(set(A))
    if len(A) <= 1:
        return True

    if max_val is None:
        max_val = max(A) ** 3

    # product -> set of lengths
    prod_lengths = defaultdict(set)

    # Length 1
    for a in A:
        if a <= max_val:
            prod_lengths[a].add(1)

    # Build iteratively
    prev_prods = list(A)  # all products achievable with length L-1

    for L in range(2, max_factors + 1):
        new_prods = []
        for p in prev_prods:
            for a in A:
                np = p * a
                if np <= max_val:
                    prod_lengths[np].add(L)
                    new_prods.append(np)
        prev_prods = new_prods

        # Check for violations
        for p, lengths in prod_lengths.items():
            if len(lengths) > 1:
                return False

    return True

def greedy_construction(N):
    """Greedy construction: add numbers from N down to 1,
    maintaining the unique factorization length property."""
    A = []
    for n in range(N, 0, -1):
        candidate = A + [n]
        if check_unique_fact_length(candidate, max_factors=4, max_val=N*N*N):
            A = candidate
    return sorted(A)

def tao_construction(N, alpha=None):
    """
    Tao's construction: integers in {1,...,N} with exactly one
    prime factor > N^alpha.
    The optimal alpha is 1/(1+sqrt(e)) ≈ 0.3775.
    """
    if alpha is None:
        alpha = 1.0 / (1.0 + math.sqrt(math.e))

    threshold = N ** alpha
    A = []

    # Sieve primes up to N
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(N**0.5) + 1):
        if is_prime[i]:
            for j in range(i*i, N+1, i):
                is_prime[j] = False

    large_primes = [p for p in range(2, N+1) if is_prime[p] and p > threshold]

    # For each n in {1,...,N}, count prime factors > threshold
    for n in range(1, N + 1):
        temp = n
        large_factor_count = 0
        # Remove small prime factors
        for p in range(2, int(math.sqrt(n)) + 1):
            if is_prime[p] and p <= threshold:
                while temp % p == 0:
                    temp //= p
        # temp now is either 1 or a product of large prime factors
        if temp > 1:
            # Count large prime factors of temp
            for p in large_primes:
                while temp % p == 0:
                    large_factor_count += 1
                    temp //= p
            if temp > 1:
                # temp is a large prime not in our sieve
                large_factor_count += 1

        if large_factor_count == 1:
            A.append(n)

    return sorted(A)

def count_large_prime_factors(n, threshold, is_prime, primes):
    """Count prime factors of n that are > threshold."""
    count = 0
    temp = n
    for p in primes:
        if p * p > temp:
            break
        if p > threshold:
            while temp % p == 0:
                count += 1
                temp //= p
        else:
            while temp % p == 0:
                temp //= p
    if temp > 1:
        if temp > threshold:
            count += 1
    return count

def tao_construction_v2(N, alpha=None):
    """Tao's construction, more careful implementation."""
    if alpha is None:
        alpha = 1.0 / (1.0 + math.sqrt(math.e))

    threshold = N ** alpha

    # Generate all primes up to N
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(N**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, N+1, i):
                sieve[j] = False
    primes = [p for p in range(2, N+1) if sieve[p]]

    A = []
    for n in range(1, N + 1):
        if count_large_prime_factors(n, threshold, sieve, primes) == 1:
            A.append(n)

    return sorted(A)

def selfridge_construction(N):
    """
    Selfridge's construction: integers divisible by exactly one of
    p₁,...,pₖ where these are consecutive primes with Σ1/pᵢ < 1 < Σ1/pᵢ₊₁.
    """
    # Find primes
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(N**0.5) + 1):
        if is_prime[i]:
            for j in range(i*i, N+1, i):
                is_prime[j] = False
    primes = [p for p in range(2, N+1) if is_prime[p]]

    # Find k such that sum 1/p_i < 1 <= sum 1/p_{i+1}
    s = 0
    selected = []
    for p in primes:
        if s + 1.0/p >= 1.0:
            break
        s += 1.0/p
        selected.append(p)

    A = []
    for n in range(1, N + 1):
        count = sum(1 for p in selected if n % p == 0)
        if count == 1:
            A.append(n)

    return sorted(A)

def mod4_construction(N):
    """Integers ≡ 2 (mod 4): {2, 6, 10, 14, ...}"""
    return [n for n in range(1, N+1) if n % 4 == 2]

def find_optimal_small(N):
    """Find the maximum subset of {1,...,N} with the unique factorization
    length property using brute force for small N."""
    best_A = []
    best_size = 0

    # Use greedy from large to small
    A = greedy_construction(N)

    return A

# =============================
# Main exploration
# =============================

results = {}

print("=" * 70)
print("Erdős Problem 786: Computational Exploration")
print("=" * 70)

# Test known constructions
print("\n1. Testing known constructions for various N:")
print("-" * 50)

for N in [50, 100, 200, 500, 1000]:
    # mod 4 construction
    A_mod4 = mod4_construction(N)

    # Tao's construction with optimal alpha
    A_tao = tao_construction_v2(N)

    # Selfridge construction
    A_self = selfridge_construction(N)

    print(f"\nN = {N}:")
    print(f"  mod 4 ≡ 2:     |A| = {len(A_mod4):4d}  density = {len(A_mod4)/N:.4f}")
    print(f"  Tao (α≈0.378): |A| = {len(A_tao):4d}  density = {len(A_tao)/N:.4f}")
    print(f"  Selfridge:     |A| = {len(A_self):4d}  density = {len(A_self)/N:.4f}")

    results[N] = {
        'mod4': len(A_mod4),
        'tao': len(A_tao),
        'selfridge': len(A_self),
    }

print("\n\n2. Verifying Tao's construction has the UFL property:")
for N in [30, 50, 80]:
    A_tao = tao_construction_v2(N)
    valid = check_unique_fact_length(A_tao, max_factors=4, max_val=N*N)
    print(f"  N={N}: |A|={len(A_tao)}, UFL property holds: {valid}")

print("\n3. Testing mod 4 construction:")
for N in [20, 30, 50]:
    A_mod4 = mod4_construction(N)
    valid = check_unique_fact_length(A_mod4, max_factors=4, max_val=N*N)
    print(f"  N={N}: A={A_mod4[:15]}..., UFL property holds: {valid}")

print("\n4. Greedy construction for small N:")
for N in range(5, 31):
    A_greedy = greedy_construction(N)
    density = len(A_greedy) / N
    print(f"  N={N:2d}: |A|={len(A_greedy):2d}, density={density:.4f}, A={A_greedy}")

print("\n5. Optimizing alpha for Tao's construction:")
N_test = 1000
best_alpha = 0
best_size = 0
for alpha_x100 in range(20, 50):
    alpha = alpha_x100 / 100.0
    A = tao_construction_v2(N_test, alpha)
    if len(A) > best_size:
        best_size = len(A)
        best_alpha = alpha

print(f"  Best alpha for N={N_test}: α={best_alpha:.2f}, |A|={best_size}, density={best_size/N_test:.4f}")

# Fine-tune
for alpha_x1000 in range(int(best_alpha*1000) - 20, int(best_alpha*1000) + 20):
    alpha = alpha_x1000 / 1000.0
    A = tao_construction_v2(N_test, alpha)
    if len(A) > best_size:
        best_size = len(A)
        best_alpha = alpha

print(f"  Refined: α={best_alpha:.3f}, |A|={best_size}, density={best_size/N_test:.4f}")
print(f"  Theoretical optimal: α={1/(1+math.sqrt(math.e)):.6f}")

print("\n6. Checking UFL property for Tao's construction more carefully:")
for N in [50, 100]:
    A_tao = tao_construction_v2(N)
    # Check more thoroughly
    valid = check_unique_fact_length(A_tao, max_factors=5, max_val=N**3)
    print(f"  N={N}: UFL with 5-factor check: {valid}")
