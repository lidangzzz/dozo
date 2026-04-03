#!/usr/bin/env python3
"""
Computational exploration of Erdős Problem 634:
Which n allow a triangle to be cut into n congruent triangles?

Known constructive families:
1. n = k^2 (any triangle, divide each side into k parts)
2. n = 2k^2 (Soifer)
3. n = 3k^2 (Soifer)
4. n = 6k^2 (Soifer)
5. n = k^2 + m^2 (Soifer)
6. Zhang (2025): n^2 * a * b where n >= 3*ceil((a^2+b^2+ab-a-b)/(ab))
7. Beeson: 7 and 11 do NOT work
"""

from math import isqrt, ceil
from itertools import product


def is_sum_of_two_squares(n):
    """Check if n can be written as a^2 + b^2 for positive integers a, b"""
    if n < 2:
        return False
    a = 1
    while a * a < n:
        b_sq = n - a * a
        b = isqrt(b_sq)
        if b > 0 and b * b == b_sq:
            return True
        a += 1
    return False


def soifer_constructions(N):
    """Generate all n <= N achievable by Soifer's constructions"""
    achievable = set()

    # k^2 for all k >= 1
    k = 1
    while k * k <= N:
        achievable.add(k * k)
        k += 1

    # 2k^2 for all k >= 1
    k = 1
    while 2 * k * k <= N:
        achievable.add(2 * k * k)
        k += 1

    # 3k^2 for all k >= 1
    k = 1
    while 3 * k * k <= N:
        achievable.add(3 * k * k)
        k += 1

    # 6k^2 for all k >= 1
    k = 1
    while 6 * k * k <= N:
        achievable.add(6 * k * k)
        k += 1

    # k^2 + m^2 for k, m >= 1
    for k in range(1, isqrt(N) + 1):
        for m in range(1, isqrt(N - k * k) + 1):
            if k * k + m * m <= N:
                achievable.add(k * k + m * m)

    return achievable


def zhang_constructions(N):
    """Generate all n <= N achievable by Zhang's construction"""
    achievable = set()

    for a in range(1, N + 1):
        for b in range(1, a + 1):
            if a * b > N:
                break

            threshold = 3 * ceil((a * a + b * b + a * b - a - b) / (a * b))

            n_max = isqrt(N // (a * b))
            for n in range(max(threshold, 1), n_max + 1):
                val = n * n * a * b
                if val <= N:
                    achievable.add(val)

    return achievable


def main():
    N = 200
    soifer = soifer_constructions(N)
    zhang = zhang_constructions(N)
    all_known = soifer | zhang

    known_impossible = {2, 7, 11}

    print("=" * 60)
    print("Erdos Problem 634: Triangle Cut into n Congruent Triangles")
    print("=" * 60)

    print(f"\nKnown achievable n <= {N} (count): {len(all_known)}")
    print(f"\nFirst 80 achievable: {sorted(all_known)[:80]}")

    print(f"\nKnown impossible: {sorted(known_impossible)}")

    print(f"\nNot achievable by known constructions (n <= 100):")
    not_achievable = [n for n in range(1, 101) if n not in all_known]
    print(not_achievable)

    # Check which of these are primes of form 4k+3
    print("\nAmong not-achievable, primes of form 4k+3:")
    primes_4k3 = []
    for n in not_achievable:
        if n > 1:
            is_prime = all(n % p != 0 for p in range(2, isqrt(n) + 1))
            if is_prime and n % 4 == 3:
                primes_4k3.append(n)
    print(primes_4k3)

    # Check specific cases
    print("\n" + "=" * 60)
    print("Detailed analysis for small n:")
    print("=" * 60)
    for n in range(1, 31):
        status = "ACHIEVABLE"
        reason = []

        if isqrt(n) ** 2 == n:
            reason.append(f"{n} = {isqrt(n)}^2 (square)")

        k = 1
        while k * k <= n:
            if n == 2 * k * k:
                reason.append(f"2*{k}^2")
            if n == 3 * k * k:
                reason.append(f"3*{k}^2")
            if n == 6 * k * k:
                reason.append(f"6*{k}^2")
            k += 1

        if is_sum_of_two_squares(n):
            reps = []
            a = 1
            while a * a < n:
                b_sq = n - a * a
                b = isqrt(b_sq)
                if b > 0 and b * b == b_sq:
                    reps.append((max(a, b), min(a, b)))
                a += 1
            reason.append(f"a^2+b^2: {reps}")

        if n in zhang:
            reason.append("Zhang construction")

        if not reason:
            status = "NOT KNOWN achievable"

        if n in known_impossible:
            status = "IMPOSSIBLE (proved)"

        reasons_str = ", ".join(reason) if reason else "no known construction"
        print(f"  n={n:3d}: {status:25s} ({reasons_str})")

    # Check n=19 specifically
    print("\n" + "=" * 60)
    print("Special analysis of n=19:")
    print("=" * 60)
    n = 19
    print(f"  Is square? {isqrt(n)**2 == n}")
    print(f"  Is 2k^2? {any(n == 2*k*k for k in range(1, n))}")
    print(f"  Is 3k^2? {any(n == 3*k*k for k in range(1, n))}")
    print(f"  Is 6k^2? {any(n == 6*k*k for k in range(1, n))}")
    print(f"  Is sum of two squares? {is_sum_of_two_squares(n)}")
    print(f"  In Zhang constructions? {n in zhang}")
    print(f"  Is prime? {all(n % p != 0 for p in range(2, isqrt(n) + 1))}")
    print(f"  Form 4k+3? {n % 4 == 3}")

    # Check if n=19 can be expressed as n^2 * a * b for any a, b
    print("\n  Checking if 19 = n^2*a*b is possible:")
    found = False
    for n_sq_factor in [1]:  # n=1 case
        for a in range(1, 20):
            for b in range(1, a + 1):
                if n_sq_factor * a * b == 19:
                    print(f"    19 = {n_sq_factor}*{a}*{b}")
                    found = True
    if not found:
        print("    No representation as n^2*a*b with n=1")

    # For n=1 in Zhang: need 1 >= 3*ceil((a^2+b^2+ab-a-b)/(ab))
    # That means ceil((a^2+b^2+ab-a-b)/(ab)) = 0
    # But a,b >= 1, so a^2+b^2+ab-a-b >= 1+1+1-1-1 = 1, ceil >= 1
    # So n >= 3, meaning n^2*a*b >= 9*a*b >= 9
    # For 19 = n^2*a*b: 19 is prime, so only 1*1*19, but need a>=b and n>=3
    # 19 = 3^2 * ? no, 19/9 is not integer
    print("    19 is prime, so only factorization is 1*1*19")
    print("    For Zhang: need n >= 3, so n^2*a*b >= 9*a*b")
    print("    19 = 9*2.11... not integer")
    print("    So Zhang construction CANNOT produce 19")

    # Now let's think about what other constructions could give 19
    print("\n  Could any construction give 19?")
    print("  19 is prime, form 4k+3 (19 = 4*4+3)")
    print("  Known impossible: 2, 7, 11 are primes of form 4k+3")
    print("  Next primes of form 4k+3: 3, 7, 11, 19, 23, 31, 43, 47, ...")
    print("  Note: 3 = 3*1^2 WORKS!")
    print("  So not all 4k+3 primes are impossible")

    # The key question: does 19 work?
    # Beeson proved 7, 11 don't work using angle arguments
    # Let's think about what's special about these

    # For a tiling by congruent triangles, all small triangles have the same angles (alpha, beta, gamma)
    # The angles at each vertex of the big triangle must sum from the small triangle angles
    # This gives constraints like p*alpha + q*beta + r*gamma = pi for various p,q,r

    print("\n" + "=" * 60)
    print("Angle analysis for tiling:")
    print("=" * 60)

    # If a triangle with angles (A, B, C) is tiled by n congruent triangles with angles (a, b, c),
    # then at each vertex of the big triangle, the angles of small triangles meeting there
    # must sum to the vertex angle.
    #
    # Also, a + b + c = pi.
    #
    # The key constraint (from Beeson's work):
    # Each vertex of the big triangle is a meeting point of some small triangle vertices.
    # The small triangles can only contribute angles a, b, or c at any point.
    #
    # If the small triangles are similar to the big triangle (a=A, b=B, c=C):
    # Then A = p*a = p*A for some integer p, which means p=1 and each vertex has exactly
    # one small triangle meeting. This forces n = k^2.
    #
    # More generally, the small triangles need not be similar.

    # Let's enumerate which n are achievable purely from known constructions
    print("\nComplete list of achievable n <= 100:")
    achievable_100 = sorted([n for n in range(1, 101) if n in all_known])
    print(achievable_100)

    print("\nNot achievable by known constructions, n <= 100:")
    not_ach_100 = sorted([n for n in range(1, 101) if n not in all_known])
    print(not_ach_100)

    # Among these, which are known impossible vs unknown?
    print("\nStatus of not-achievable n <= 100:")
    for n in not_ach_100:
        is_prime = all(n % p != 0 for p in range(2, isqrt(n) + 1)) if n > 1 else False
        prime_status = " (prime)" if is_prime else ""
        form_4k3 = " (4k+3)" if n % 4 == 3 else ""
        imposs_status = " -- PROVED IMPOSSIBLE" if n in known_impossible else " -- UNKNOWN"
        print(f"  n={n:3d}{prime_status}{form_4k3}{imposs_status}")


if __name__ == "__main__":
    main()
