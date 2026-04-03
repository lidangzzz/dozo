#!/usr/bin/env python3
"""
Deeper analysis of Erdős Problem 634.

Key insight from the problem statement:
- n=2: The Soifer construction gives 2k^2, so 2*1^2 = 2. But the problem says
  "any triangle" can be cut into k^2 congruent triangles. For 2, this uses a specific
  triangle (right isosceles). Wait - actually, the problem asks: for which n does
  there exist AT LEAST ONE triangle that can be cut into n congruent triangles?

So n=2 is NOT in the known-impossible list according to Beeson. Let me re-check.
Actually, Beeson showed 7 and 11 are impossible. The problem doesn't say 2 is impossible.

Wait - a triangle CANNOT be cut into 2 congruent triangles by straight cuts.
If you cut a triangle with one straight line, you get one triangle and one quadrilateral,
or two triangles. For two congruent triangles, you'd need to cut along a median or something.
But cutting along a median gives two triangles of equal AREA, not congruent.

Actually, for 2*1^2 = 2: Soifer's construction. Can we really tile a triangle with 2 congruent ones?
If T1 and T2 are congruent and form a triangle, then T1 and T2 are the two halves.
The combined shape is a triangle, so we're looking at a parallelogram? No...

Actually, a right isosceles triangle can be cut along the altitude from the right angle
to get... no, that gives two smaller right triangles but not congruent (one would be
isosceles, the other wouldn't... actually no).

Hmm, let me think more carefully. For n=2:
If we have a triangle ABC and cut it into 2 congruent triangles, the cut must be a
segment connecting two points on the boundary. The only way to get two triangles is
to cut from one vertex to a point on the opposite side. Say we cut from A to D on BC.
Then we get triangles ABD and ADC. For these to be congruent: BD = DC, AB = AC,
angle ABD = angle ACD. This means D is the midpoint of BC and AB = AC, so ABC is
isosceles. Then ABD ≅ ACD by SSS. YES, this works!

So n=2 IS achievable: take any isosceles triangle, cut from the apex to the midpoint
of the base.

Wait, but Beeson showed 7 and 11 are impossible, not 2. So 2 is indeed achievable.

But I listed 2 in known_impossible. Let me fix this.

Actually, let me reconsider: the problem statement from erdosproblems.com says
"Beeson has shown that 7 and 11 do not have this property." It does NOT say 2 is impossible.
And indeed, 2 = 2*1^2 is from Soifer's construction.

So known impossible = {7, 11} and possibly others.
"""

from math import isqrt, ceil, gcd, pi, sqrt, cos, sin, tan, atan2
from collections import defaultdict
import itertools


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def factorize(n):
    """Return prime factorization as dict"""
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def is_sum_of_two_squares(n):
    """Check if n can be written as a^2 + b^2 for positive integers a, b"""
    if n < 2:
        return False
    for a in range(1, isqrt(n - 1) + 1):
        b_sq = n - a * a
        if b_sq > 0:
            b = isqrt(b_sq)
            if b * b == b_sq:
                return True
    return False


def all_constructions(N):
    """Generate all n <= N achievable by known constructions"""
    achievable = set()

    # 1. k^2 for all k >= 1 (any triangle)
    k = 1
    while k * k <= N:
        achievable.add(k * k)
        k += 1

    # 2. 2k^2 for all k >= 1 (Soifer)
    k = 1
    while 2 * k * k <= N:
        achievable.add(2 * k * k)
        k += 1

    # 3. 3k^2 for all k >= 1 (Soifer)
    k = 1
    while 3 * k * k <= N:
        achievable.add(3 * k * k)
        k += 1

    # 4. 6k^2 for all k >= 1 (Soifer)
    k = 1
    while 6 * k * k <= N:
        achievable.add(6 * k * k)
        k += 1

    # 5. k^2 + m^2 for k, m >= 1 (Soifer)
    for k in range(1, isqrt(N) + 1):
        for m in range(1, isqrt(max(1, N - k * k)) + 1):
            val = k * k + m * m
            if val <= N:
                achievable.add(val)

    # 6. Zhang (2025): n^2 * a * b where n >= 3*ceil((a^2+b^2+ab-a-b)/(ab))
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
    achievable = all_constructions(N)

    # Known impossible (proved by Beeson)
    proved_impossible = {7, 11}

    print("=" * 70)
    print("Erdős Problem 634: Which n allow tiling a triangle into n congruent ones?")
    print("=" * 70)

    print(f"\nAchievable by known constructions, n <= {N}: {sorted(achievable)}")

    print(f"\nNot achievable by known constructions, n <= 50:")
    unknown = []
    for n in range(1, 51):
        if n not in achievable and n not in proved_impossible:
            unknown.append(n)
    print(f"  Unknown status: {unknown}")
    print(f"  Proved impossible: {sorted(proved_impossible)}")

    # Let's think about what characterizes the achievable n
    # From Soifer: n = k^2, 2k^2, 3k^2, 6k^2, k^2+m^2
    # Key observation: k^2+m^2 includes many numbers.
    # A number n can be written as sum of two squares iff every prime factor of
    # the form 4k+3 appears with even multiplicity.

    print("\n" + "=" * 70)
    print("Analysis: sum of two squares characterization")
    print("=" * 70)

    # A positive integer n can be written as a^2 + b^2 (a,b >= 0) iff
    # every prime factor of n of the form 4k+3 appears with even multiplicity.
    # For a^2 + b^2 with a,b >= 1, we additionally need n >= 2 and n not a perfect square.

    def can_be_sum_of_two_nonneg_squares(n):
        """Can n = a^2 + b^2 for a,b >= 0?"""
        if n == 0:
            return True
        factors = factorize(n)
        for p, e in factors.items():
            if p % 4 == 3 and e % 2 == 1:
                return False
        return True

    # But the constructions give MORE than just k^2 + m^2.
    # They also give k^2 (trivially), 2k^2, 3k^2, 6k^2, and Zhang's n^2*a*b.

    # Let's look at the achievable n from a different angle.
    # What are the "primitive" achievable n (not coming from k^2 * m for achievable m)?

    print("\nPrimitive achievable n (not divisible by a square > 1 that gives smaller achievable):")
    primitive = []
    for n in sorted(achievable):
        if n == 1:
            primitive.append(n)
            continue
        # Check if n = k^2 * m where m < n is achievable
        is_composite = False
        for k in range(2, isqrt(n) + 1):
            if n % (k * k) == 0:
                m = n // (k * k)
                if m in achievable and m < n:
                    is_composite = True
                    break
        if not is_composite:
            primitive.append(n)

    print(f"  Primitive: {primitive}")

    # The key achievable values by Soifer are: k^2, 2k^2, 3k^2, 6k^2, k^2+m^2
    # Note: 2k^2 is itself a special case (k^2 + k^2)
    # 6k^2 = 6k^2 which may or may not be sum of two squares
    # 3k^2: 3 is not sum of two squares

    # So the "basic" achievable n (with k=1) are: 1, 2, 3, 5, 6, 8, 9, 10, 13, ...
    # 1 = 1^2
    # 2 = 2*1^2 = 1^2 + 1^2
    # 3 = 3*1^2
    # 5 = 1^2 + 2^2
    # 6 = 6*1^2
    # 8 = 2*2^2 = 2^2 + 2^2
    # 9 = 3^2
    # 10 = 1^2 + 3^2
    # 13 = 2^2 + 3^2
    # etc.

    # So the basic patterns (before multiplying by k^2) are:
    # {1, 2, 3, 5, 6} plus any sum of two squares

    print("\nBasic achievable (n=1 in k^2*m form):")
    basic = set()
    for n in sorted(achievable):
        # Check if n comes from some k^2 * m where m is also achievable
        is_basic = True
        for k in range(2, isqrt(n) + 1):
            if n % (k * k) == 0:
                m = n // (k * k)
                if m in achievable:
                    is_basic = False
                    break
        if is_basic:
            basic.add(n)
    print(f"  {sorted(b - 1 for b in basic if b > 1)}")  # not useful, let me think differently

    # Let me instead just list which n <= 30 are achievable
    print("\nAchievable n <= 30:")
    for n in range(1, 31):
        if n in achievable:
            # Find which construction gives it
            reasons = []
            k = isqrt(n)
            if k * k == n:
                reasons.append(f"{k}^2")
            for kk in range(1, n + 1):
                if 2 * kk * kk == n:
                    reasons.append(f"2*{kk}^2")
                if 3 * kk * kk == n:
                    reasons.append(f"3*{kk}^2")
                if 6 * kk * kk == n:
                    reasons.append(f"6*{kk}^2")
            if is_sum_of_two_squares(n):
                for a in range(1, n):
                    b_sq = n - a * a
                    if b_sq > 0:
                        b = isqrt(b_sq)
                        if b * b == b_sq and a >= b:
                            reasons.append(f"{a}^2+{b}^2")
                            break
            print(f"  n={n:2d}: {', '.join(reasons)}")
        else:
            status = "IMPOSSIBLE (proved)" if n in proved_impossible else "unknown"
            print(f"  n={n:2d}: NOT achievable ({status})")

    # Now let's think about Beeson's impossibility proof for 7 and 11
    # The argument is based on angle constraints.

    # If a triangle T is tiled by n congruent triangles t_1, ..., t_n,
    # each t_i has the same angles (alpha, beta, gamma) with alpha + beta + gamma = pi.

    # At each vertex of T, the angles of small triangles meeting there sum to the
    # vertex angle of T. Each small triangle contributes either alpha, beta, gamma,
    # pi-alpha, pi-beta, or pi-gamma at each point (the pi-x contribution comes from
    # a "folded" vertex where the interior angle is the supplement).

    # Actually more precisely: at each vertex v of the tiling (including boundary
    # and interior vertices), the angles of small triangles around v sum to:
    # - pi if v is an interior vertex
    # - the angle of T at v if v is a vertex of T
    # - pi if v is on the boundary but not a vertex of T

    # At each vertex, each small triangle contributes one of its three angles.
    # (The angles of the small triangle at vertices that land on interior/boundary
    # points of the tiling.)

    # The key constraint is: the total number of small triangles is n, and each
    # has 3 vertices, so we have 3n angle contributions total.
    # Some of these are at the 3 vertices of T (contributing to the angles of T),
    # some are at boundary non-vertex points (contributing to pi),
    # and some are at interior points (contributing to 2*pi).

    # Wait, I need to be more careful. Let me use Euler's formula.

    print("\n" + "=" * 70)
    print("Euler formula / angle counting analysis")
    print("=" * 70)

    # In a tiling of triangle T into n triangles:
    # - V = number of vertices in the tiling (including vertices of T)
    # - E = number of edges
    # - F = n + 1 (n small triangles + 1 exterior face... no, we're in the plane)
    # Actually, for a triangulation of a triangle:
    # - V - E + F = 1 (Euler formula for a disk)
    # - F = n (interior triangles) ... hmm

    # More carefully: the tiling partitions T into n triangles.
    # V = vertices of the triangulation
    # E = edges of the triangulation
    # F = n (the n triangular faces)
    # Euler: V - E + F = 1 (for a simply connected region with the outer face counted)

    # Each face is a triangle: 3n = 2*E_interior + E_boundary
    # where E_interior edges are shared by 2 faces and E_boundary edges are on boundary.

    # For a triangle T: E_boundary = 3 (if no vertices on the boundary other than corners)
    # But more generally, if there are b vertices on the boundary (including the 3 corners):
    # E_boundary = b, E_interior = E - b
    # 3n = 2*(E - b) + b = 2E - b
    # So E = (3n + b) / 2
    # And V = E - n + 1 = (3n + b)/2 - n + 1 = (n + b)/2 + 1

    # Let V_int = V - b = interior vertices
    # V_int = (n + b)/2 + 1 - b = (n - b)/2 + 1

    # Now angle counting:
    # 3n angle contributions (each triangle has 3 angles)
    # At the 3 corners of T: the angles sum to the angles of T, say A + B + C = pi
    # At the other b-3 boundary points: each contributes pi (angles sum to pi)
    # At the V_int interior points: each contributes 2*pi (angles sum to 2*pi)

    # If the small triangles have angles alpha, beta, gamma:
    # Let p_i * alpha + q_i * beta + r_i * gamma = angle at vertex i
    # where p_i + q_i + r_i = number of triangles meeting at vertex i

    # Total angle sum from all vertices:
    # sum over all vertices = A + B + C + (b-3)*pi + V_int * 2*pi
    #                       = pi + (b-3)*pi + ((n-b)/2 + 1) * 2*pi
    #                       = pi + (b-3)*pi + (n-b)*pi + 2*pi
    #                       = (1 + b - 3 + n - b + 2) * pi
    #                       = n * pi

    # Also, each of the n triangles contributes alpha + beta + gamma = pi
    # Total from all triangles = 3 * (alpha + beta + gamma) ... no wait
    # Each triangle contributes its 3 angles to 3 different vertices.
    # Total angle sum at all vertices = n * (alpha + beta + gamma) = n * pi. ✓

    # So this is consistent but doesn't give us new constraints directly.

    # The real constraint comes from the SPECIFIC angle assignments.
    # At each vertex, only angles alpha, beta, gamma can be used.
    # The angles A, B, C of T must be expressible as integer combinations of alpha, beta, gamma.

    # If all small triangles are congruent to T (similar), then alpha=A, beta=B, gamma=C.
    # In this case, at each vertex of T, we need k*A = A, k*B = B, k*C = C for some k.
    # This forces k=1, meaning each vertex of T is a vertex of exactly one small triangle.
    # This constrains the tiling heavily. The SWW result says n must be k^2, k^2+m^2, or 3k^2.

    # For general congruent (not necessarily similar) triangles:
    # The angles (alpha, beta, gamma) need not equal (A, B, C).
    # This allows more freedom.

    # Beeson's impossibility proof for n=7:
    # He shows that no triple of angles (alpha, beta, gamma) can satisfy the
    # necessary conditions for a 7-tiling.

    print("Angle counting constraints for tiling with n congruent triangles:")
    print()
    for n in range(1, 31):
        print(f"  n={n:2d}: ", end="")
        if n in proved_impossible:
            print("IMPOSSIBLE (proved by Beeson)")
        elif n in achievable:
            print("ACHIEVABLE")
        else:
            print("UNKNOWN")

    # Let me try to understand Beeson's argument better
    # For n=7, the idea is:
    # We need 7 congruent triangles with angles (alpha, beta, gamma).
    # Each angle is pi * (rational) in the "rational" case.
    # The angles of the big triangle are sums of some of alpha, beta, gamma.

    # If alpha, beta, gamma are rational multiples of pi:
    # alpha = a*pi/N, beta = b*pi/N, gamma = c*pi/N where a+b+c = N
    # Then at each vertex of the big triangle, the angle is a sum of some of a,b,c times pi/N.

    # But alpha, beta, gamma need not be rational multiples of pi in general.
    # However, for a tiling to exist, the angles of the big triangle must be expressible
    # as integer combinations of alpha, beta, gamma.

    # Let me think about what Beeson actually proved.
    # From the problem statement: "Beeson has shown that 7 and 11 do not have this property"
    # His proof likely uses the angle constraints at boundary and interior vertices.

    # Key insight: the number of small triangle angles meeting at each point determines
    # constraints on alpha, beta, gamma. If we denote by n_A, n_B, n_C the number of
    # small triangle vertices at each corner of T, then:
    # At corner with angle A: p*alpha + q*beta + r*gamma = A
    # At boundary non-corner: s*alpha + t*beta + u*gamma = pi
    # At interior: v*alpha + w*beta + x*gamma = 2*pi

    # For each equation, we need non-negative integers p,q,r (etc.)

    print("\n" + "=" * 70)
    print("Detailed tiling constraint analysis")
    print("=" * 70)

    # Let me enumerate all possible "angle types" for n <= 30
    # A tiling of T with n congruent triangles gives rise to:
    # - 3 "corner equations" (one per vertex of T)
    # - (b-3) "boundary equations" (one per non-corner boundary vertex)
    # - V_int "interior equations" (one per interior vertex)
    # Total equations = b - 3 + V_int + 3 = V = (n + b)/2 + 1

    # Each equation is of the form p*alpha + q*beta + r*gamma = target
    # where target is in {A, B, C, pi, 2*pi}
    # and p + q + r >= 1 (at least one triangle meets at each vertex)

    # Total: sum of all (p + q + r) over all vertices = 3n (each triangle contributes 3 vertices)

    # This is getting complex. Let me instead focus on what we can prove
    # about the complete characterization.

    # CONJECTURE (from the problem): all primes of form 4k+3 don't work, EXCEPT 3.
    # Primes of form 4k+3: 3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, ...
    # 3 = 3*1^2 works.
    # 7, 11: proved impossible.
    # 19: unknown (the key question!)

    # Let me think about this differently.
    # For n to work, we need a triangle that can be tiled by n congruent triangles.
    # The Soifer constructions show n = k^2, 2k^2, 3k^2, 6k^2, k^2+m^2 work.
    # Note: k^2+m^2 for all k,m means any n that is a sum of two squares works.
    # And then multiplied by any square.

    # So the question is: does any n NOT of these forms work?
    # And does any n of these forms NOT work?

    # From known results, ALL n of the form k^2, 2k^2, 3k^2, 6k^2, k^2+m^2 work.
    # The question is whether there are MORE n that work.

    # Beeson showed 7, 11 don't work. These are primes not expressible as k^2+m^2
    # (since 7 ≡ 3 mod 4 and 11 ≡ 3 mod 4, they can't be sums of two squares).
    # They're also not of the form k^2, 2k^2, 3k^2, 6k^2 for k >= 1.

    # So the conjecture might be: n works iff n is of one of the known forms.
    # i.e., n works iff n = a^2 * m where m ∈ {1, 2, 3, 5, 6, 8, 9, 10, 13, 17, ...}
    # where m is in the set S = {1, 2, 3, 5, 6} ∪ {sums of two squares}
    # Note: 1 = 1^2, 2 = 1+1, 3 = 3*1, 5 = 1+4, 6 = 6*1, 8 = 4+4, 9 = 9*1,
    # 10 = 1+9, 13 = 4+9, 17 = 1+16, 18 = 2*9, 20 = 4+16, 25 = 25*1, ...

    # Wait, the "multiplied by a^2" part is automatic since we can always refine.
    # So the question is: what is the set S of "primitive" achievable values?
    # S includes 1, 2, 3, 5, 6 and all sums of two squares.
    # But 2 = 1+1 IS a sum of two squares.
    # 3 is NOT a sum of two squares. But 3 = 3*1^2 works.
    # 6 is NOT a sum of two squares. But 6 = 6*1^2 works.
    # 5 = 1+4 IS a sum of two squares.

    # So the primitive achievable values are:
    # - All sums of two squares (including 2 = 1+1)
    # - 3 (from 3k^2 with k=1)
    # - 6 (from 6k^2 with k=1)
    # - 1 (from k^2 with k=1)

    # And then any n = k^2 * m where m is in this set also works.

    # Note: every perfect square works (m=1), every 2*k^2 works (m=2, which is 1+1),
    # every 3*k^2 works (m=3), every 6*k^2 works (m=6).
    # And every k^2+m^2 works (either directly or because it's a sum of two squares
    # times some square).

    # So the achievable n are exactly: n such that n = k^2 * m where m is achievable with k=1.
    # The "base" achievable set (dividing out the largest square factor) is:
    # {1, 2, 3, 5, 6, 8, 9, 10, 13, 17, ...}
    # = {1, 3, 6} ∪ {n : n = a^2 + b^2 for some a,b >= 1} ∪ {1^2}
    # Actually, 2 = 1^2 + 1^2, 5 = 1^2 + 2^2, 8 = 2^2 + 2^2, 9 = 0^2 + 3^2,
    # 10 = 1^2 + 3^2, 13 = 2^2 + 3^2, ...
    # But we also need a,b >= 1 for Soifer's construction of k^2+m^2.
    # With a,b >= 1: 2, 5, 8, 10, 13, 17, 18, 20, 25, ...
    # Note 9 = 3^2 which is from the k^2 construction.
    # And 1 = 1^2 also from k^2.

    # So "square-free" achievable values:
    # 1, 2, 3, 5, 6, 10, 13, 17, ...
    # Square-free sums of two squares with both parts nonzero: 2, 5, 10, 13, 17, ...
    # Plus 1 (from k^2), 3 (from 3k^2), 6 (from 6k^2)

    # The non-square-free achievable values are just squares times these.

    # The question is whether there are other achievable values beyond these families.
    # Zhang's construction gives n^2*a*b for certain a,b. Let's see what new values this gives.

    print("\nZhang construction - new values not from Soifer:")
    soifer = set()
    for k in range(1, isqrt(N) + 1):
        soifer.add(k * k)
    for k in range(1, isqrt(N // 2) + 1):
        soifer.add(2 * k * k)
    for k in range(1, isqrt(N // 3) + 1):
        soifer.add(3 * k * k)
    for k in range(1, isqrt(N // 6) + 1):
        soifer.add(6 * k * k)
    for k in range(1, isqrt(N) + 1):
        for m in range(1, isqrt(N - k * k) + 1):
            if k * k + m * m <= N:
                soifer.add(k * k + m * m)

    zhang_only = achievable - soifer
    print(f"  Values from Zhang only (not from Soifer), n <= {N}:")
    print(f"  {sorted(zhang_only)}")

    # Check what base values the Zhang construction gives
    print("\n  Zhang base values (square-free part):")
    zhang_base = set()
    for n in sorted(zhang_only):
        # Find the square-free part
        sqfree = n
        for p in range(2, isqrt(n) + 1):
            while sqfree % (p * p) == 0:
                sqfree //= (p * p)
        zhang_base.add(sqfree)
    print(f"  {sorted(zhang_base)}")

    # Now let's look at the achievable values more systematically
    print("\n" + "=" * 70)
    print("Complete achievable set analysis")
    print("=" * 70)

    # All achievable n <= 200
    all_ach = sorted(achievable)
    print(f"\nTotal achievable n <= 200: {len(all_ach)}")

    # Square-free parts of all achievable n
    sqfree_ach = set()
    for n in all_ach:
        sqfree = n
        for p in range(2, isqrt(n) + 1):
            while sqfree % (p * p) == 0:
                sqfree //= (p * p)
        sqfree_ach.add(sqfree)

    print(f"Square-free achievable values: {sorted(sqfree_ach)}")

    # Which square-free values <= 100 are NOT achievable?
    print("\nSquare-free values <= 100 NOT achievable by known constructions:")
    not_sqfree = []
    for n in range(1, 101):
        sqfree = n
        for p in range(2, isqrt(n) + 1):
            while sqfree % (p * p) == 0:
                sqfree //= (p * p)
        if sqfree == n and n not in achievable:  # n is square-free and not achievable
            not_sqfree.append(n)
    print(f"  {not_sqfree}")

    # Among these, which are sums of two squares?
    print("  Which are sums of two squares?")
    for n in not_sqfree:
        print(f"    {n}: sum of 2 sq? {is_sum_of_two_squares(n)}, " +
              f"can be sum of 2 sq (with 0)? {can_be_sum_of_two_nonneg_squares(n)}, " +
              f"prime? {is_prime(n)}, 4k+3? {n % 4 == 3}")


if __name__ == "__main__":
    main()
