"""
Computational exploration of Erdos Problem 11:
Is every large odd integer n the sum of a squarefree number and a power of 2?

We verify the conjecture computationally and study the structure of representations.
"""

import numpy as np
# numba not available; using pure numpy
import json
import time
import math

# ============================================================
# PART 1: Sieve-based verification up to large bounds
# ============================================================

def sieve_squarefree(limit):
    """Generate a boolean array where sieve[i] = True iff i is squarefree."""
    sf = np.ones(limit + 1, dtype=np.bool_)
    sf[0] = False
    # Mark non-squarefree: for each prime p, mark all multiples of p^2
    for p in range(2, int(math.isqrt(limit)) + 1):
        p2 = p * p
        if p2 > limit:
            break
        # Only proceed if p is prime (sf[p] still True means no smaller prime divides it,
        # but we need a proper prime sieve)
        pass

    # Better approach: use a sieve of Eratosthenes for primes first,
    # then mark squarefree
    is_prime = np.ones(int(math.isqrt(limit)) + 2, dtype=np.bool_)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(math.isqrt(len(is_prime) - 1)) + 1):
        if is_prime[i]:
            for j in range(i*i, len(is_prime), i):
                is_prime[j] = False

    sf = np.ones(limit + 1, dtype=np.bool_)
    sf[0] = False
    for p in range(2, len(is_prime)):
        if is_prime[p]:
            p2 = p * p
            for multiple in range(p2, limit + 1, p2):
                sf[multiple] = False
    return sf


def verify_conjecture(limit):
    """
    Verify that every odd integer n from 1 to limit
    can be written as n = s + 2^k where s is squarefree and 2^k >= 1.

    Returns (counterexamples, stats)
    """
    print(f"Sieving squarefree numbers up to {limit}...")
    t0 = time.time()
    sf = sieve_squarefree(limit)
    t1 = time.time()
    print(f"  Sieve done in {t1-t0:.2f}s")

    counterexamples = []
    # For each odd n, check if n - 2^k is squarefree for some k >= 0
    max_k = int(math.log2(limit)) + 1
    powers_of_2 = [1 << k for k in range(max_k + 1)]

    # Stats
    min_rep_count = {}  # n -> number of representations
    hardest_n = None
    hardest_count = float('inf')

    print(f"Checking odd numbers up to {limit}...")
    total_odd = 0
    for n in range(1, limit + 1, 2):
        total_odd += 1
        found = False
        rep_count = 0
        for k in range(max_k + 1):
            p2 = powers_of_2[k]
            if p2 >= n:
                break
            s = n - p2
            if s >= 0 and sf[s]:
                found = True
                rep_count += 1
        if not found:
            # Also check n - 1 = 2^0 (k=0, s = n-1)
            # This is already covered above since p2=1 when k=0
            # Actually let's double check: k=0 gives p2=1, s=n-1
            # For odd n >= 3, n-1 is even and >= 2
            # We need s >= 0 and sf[s]
            # For n=1: s=0, sf[0]=False -> no rep with k=0
            # n=1: no power of 2 < 1, so n=1 has no representation
            counterexamples.append(n)
            print(f"  COUNTEREXAMPLE: n={n}")
        else:
            if rep_count < hardest_count:
                hardest_count = rep_count
                hardest_n = n

        if total_odd % 5000000 == 0:
            print(f"  Progress: checked {total_odd} odd numbers up to n={n}")

    t2 = time.time()
    print(f"Verification done in {t2-t1:.2f}s")
    print(f"Total odd numbers checked: {total_odd}")
    print(f"Counterexamples found: {len(counterexamples)}")
    if counterexamples:
        print(f"  Counterexamples: {counterexamples[:50]}")

    return counterexamples


def detailed_analysis(limit):
    """
    For each odd n, count the number of representations n = s + 2^k
    with s squarefree and 2^k < n. Study distribution.
    """
    print(f"\n=== Detailed analysis up to {limit} ===")
    sf = sieve_squarefree(limit)
    max_k = int(math.log2(limit)) + 1

    # For residue class analysis
    rep_counts = []  # (n, count_of_reps)
    residue_difficulty = {}  # n mod small_mod -> average reps

    for mod in [3, 4, 6, 8, 12, 16, 24, 32]:
        residue_difficulty[mod] = {}

    for n in range(1, limit + 1, 2):
        count = 0
        for k in range(max_k + 1):
            p2 = 1 << k
            if p2 >= n:
                break
            s = n - p2
            if s >= 0 and sf[s]:
                count += 1
        rep_counts.append((n, count))

        for mod in residue_difficulty:
            r = n % mod
            if r not in residue_difficulty[mod]:
                residue_difficulty[mod][r] = []
            residue_difficulty[mod][r].append(count)

    # Summary statistics
    counts_only = [c for _, c in rep_counts]
    print(f"Min representations: {min(counts_only)}")
    print(f"Max representations: {max(counts_only)}")
    print(f"Mean representations: {np.mean(counts_only):.2f}")
    print(f"Median representations: {np.median(counts_only):.2f}")

    # Distribution
    for threshold in [1, 2, 3, 5, 10]:
        frac = sum(1 for c in counts_only if c <= threshold) / len(counts_only)
        print(f"  Fraction with <= {threshold} reps: {frac:.6f}")

    # Hardest numbers (fewest representations)
    hardest = sorted(rep_counts, key=lambda x: x[1])[:20]
    print(f"\n20 hardest odd numbers (fewest representations):")
    for n, c in hardest:
        print(f"  n={n}, representations={c}")

    # Residue class analysis
    print(f"\nResidue class analysis (average representations):")
    for mod in [3, 4, 8, 16, 32]:
        print(f"  mod {mod}:")
        for r in sorted(residue_difficulty[mod].keys()):
            avg = np.mean(residue_difficulty[mod][r])
            print(f"    n ≡ {r} (mod {mod}): avg reps = {avg:.3f}, count = {len(residue_difficulty[mod][r])}")

    return rep_counts, hardest


def check_specific_patterns(limit):
    """Check specific families of numbers that might be hard."""
    print(f"\n=== Checking specific hard patterns ===")
    sf = sieve_squarefree(limit * 2)  # Need extra room

    # Check Wieferich-related: numbers of the form n where n-2^k is often divisible by p^2
    # Wieferich primes: 1093, 3511
    wieferich_primes = [1093, 3511]
    print(f"Known Wieferich primes: {wieferich_primes}")

    # For each Wieferich prime p, check n ≡ 2^k (mod p^2)
    for p in wieferich_primes:
        p2 = p * p
        # Numbers n where n-2^k ≡ 0 (mod p^2) for many k
        hard_count = 0
        for n in range(1, limit + 1, 2):
            blocked_by_p = 0
            total_reps = 0
            for k in range(50):
                p2k = 1 << k
                if p2k >= n:
                    break
                s = n - p2k
                if s >= 0:
                    total_reps += 1
                    if s % p2 == 0:
                        blocked_by_p += 1
            if total_reps > 0 and blocked_by_p == total_reps:
                hard_count += 1
                if hard_count <= 5:
                    print(f"  All reps blocked by p={p}: n={n}")
        print(f"  Total odd n ≤ {limit} with all reps blocked by p={p}: {hard_count}")


def estimate_density(limit):
    """
    Estimate what fraction of odd numbers are representable
    and how the number of representations grows.
    """
    print(f"\n=== Density analysis ===")
    sf = sieve_squarefree(limit)

    # For each odd n, count valid 2^k values where n - 2^k > 0 and squarefree
    results = {}
    sample_points = [100, 1000, 10000, 100000, 1000000]
    if limit >= 10000000:
        sample_points.append(10000000)

    for bound in sample_points:
        if bound > limit:
            continue
        total = 0
        representable = 0
        rep_sum = 0
        for n in range(1, bound + 1, 2):
            total += 1
            count = 0
            for k in range(50):
                p2 = 1 << k
                if p2 >= n:
                    break
                s = n - p2
                if s >= 0 and sf[s]:
                    count += 1
            if count > 0:
                representable += 1
            rep_sum += count
        frac = representable / total
        avg_reps = rep_sum / total
        results[bound] = {"fraction": frac, "avg_reps": avg_reps, "total": total}
        print(f"  Up to {bound}: {representable}/{total} = {frac:.10f} representable, avg reps = {avg_reps:.3f}")

    return results


if __name__ == "__main__":
    # Phase 1: Verify up to 10^7 (matching Odlyzko's original check)
    print("=" * 60)
    print("PHASE 1: Verification up to 10^7")
    print("=" * 60)
    ce1 = verify_conjecture(10**7)

    # Phase 2: Extend to 10^8
    print("\n" + "=" * 60)
    print("PHASE 2: Verification up to 10^8")
    print("=" * 60)
    ce2 = verify_conjecture(10**8)

    # Phase 3: Detailed analysis on smaller range
    print("\n" + "=" * 60)
    print("PHASE 3: Detailed analysis up to 10^6")
    print("=" * 60)
    rep_counts, hardest = detailed_analysis(10**6)

    # Phase 4: Density estimation
    density = estimate_density(10**7)

    # Phase 5: Check specific patterns
    check_specific_patterns(10**6)

    # Summary
    print("\n" + "=" * 60)
    print("SUMMARY")
    print("=" * 60)
    all_ce = ce1 + ce2
    if not all_ce:
        print("NO counterexamples found.")
        print("The conjecture holds for all odd integers up to 10^8.")
    else:
        print(f"Counterexamples: {all_ce}")

    print(f"\nHardest odd numbers (fewest representations, up to 10^6):")
    for n, c in hardest[:10]:
        print(f"  n = {n}, reps = {c}")
