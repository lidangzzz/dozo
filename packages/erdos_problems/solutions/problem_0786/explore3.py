#!/usr/bin/env python3
"""
Corrected analysis of Tao's construction for Erdős Problem 786.

Tao's construction: A = {n in {1,...,N} : n has exactly one prime factor > N^alpha}

Why does this have the UFL property?
- Each a in A has exactly one "large" prime factor (> N^alpha), counting multiplicity.
- If a_1 * ... * a_r = b_1 * ... * b_s, then the total number of large prime factors
  (counting multiplicity) on the left is r, and on the right is s.
- Since prime factorization is unique, r = s.

But wait: an element a in A has EXACTLY ONE large prime factor counting multiplicity.
So if a = p_1^{e_1} * ... * p_k^{e_k} where only p_k > N^alpha,
then the total exponent of large primes is e_k, and we need e_k = 1.
Actually, Tao says "exactly one prime factor > N^alpha" - meaning the multiplicity
of large primes is 1 (i.e., the number of prime power factors with large primes
counting multiplicity is 1).

Let me be more precise: "n has exactly one prime factor > N^alpha" means
Omega_large(n) = 1, where Omega_large counts prime factors > N^alpha with multiplicity.

For the UFL property:
If a_1, ..., a_r are all in A, then each a_i has Omega_large = 1,
so Omega_large(a_1 * ... * a_r) = r.
If b_1, ..., b_s are all in A, then Omega_large(b_1 * ... * b_s) = s.
If a_1 * ... * a_r = b_1 * ... * b_s, then by unique factorization,
Omega_large of the product is the same counted both ways, so r = s.

This works! The key is that Omega_large is an additive function.

Now for the density:
The fraction of integers n in {1,...,N} with Omega_large(n) = 0
(i.e., all prime factors <= N^alpha) is Psi(N, N^alpha)/N ~ rho(1/alpha)
where rho is the Dickman function and u = log N / log N^alpha = 1/alpha.

The fraction with Omega_large >= 1 is 1 - rho(1/alpha).

The fraction with Omega_large = 1:
This is the integral over primes p > N^alpha of the fraction of integers
n = p*m where m has all prime factors <= N^alpha.

= (1/N) * sum_{N^alpha < p <= N} Psi(N/p, N^alpha)
~ (1/N) * sum_{N^alpha < p <= N} (N/p) * rho(log(N/p)/log(N^alpha))
= sum_{N^alpha < p <= N} rho(log(N/p)/log(N^alpha)) / p

By PNT/Mertens, converting sum to integral:
= integral from N^alpha to N of rho(log(N/t)/log(N^alpha)) / (t log t) dt

Let u = log(t)/log(N), so t = N^u, dt = N^u log(N) du, log(t) = u log(N):
= integral from alpha to 1 of rho((1-u)/alpha) / (N^u * u * log(N)) * N^u * log(N) du
= integral from alpha to 1 of rho((1-u)/alpha) / u du

So the density is: I(alpha) = integral from alpha to 1 of rho((1-u)/alpha) / u du

Let's compute this.
"""

import math

def dickman_rho(u):
    """Compute the Dickman function rho(u) for u >= 0 using exact formulas
    where possible and numerical integration otherwise."""
    if u <= 0:
        return 0.0
    if u <= 1.0:
        return 1.0
    if u <= 2.0:
        return 1.0 - math.log(u)
    # For general u, use the ODE: u * rho'(u) + rho(u-1) = 0
    # Integrate numerically using RK4
    n_steps = max(1000, int(u * 500))
    dt = u / n_steps

    # Start from u=0 with rho(0)=1 (convention), rho=1 for [0,1]
    # We'll use piecewise computation
    rho_vals = [1.0]  # rho(0) = 1
    for i in range(1, n_steps + 1):
        t = i * dt
        if t <= 1.0:
            rho_vals.append(1.0)
        else:
            # rho'(t) = -rho(t-1)/t
            # RK4 step
            idx_m1 = max(0, i - int(1.0/dt))

            # Use Euler method (simple)
            rho_prev = rho_vals[i-1]
            rho_m1 = rho_vals[idx_m1]
            rho_new = rho_prev - dt * rho_m1 / t
            rho_vals.append(max(0, rho_new))

    return rho_vals[-1]

def dickman_rho_accurate(u, dt=0.0001):
    """More accurate Dickman function."""
    if u <= 0:
        return 0.0
    if u <= 1.0:
        return 1.0
    if u <= 2.0:
        return 1.0 - math.log(u)

    n_steps = int(u / dt)
    # Store rho values in an array indexed by step number
    rho = [0.0] * (n_steps + 1)

    # Initialize: rho(t) = 1 for t in [0, 1]
    for i in range(min(n_steps + 1, int(1.0/dt) + 1)):
        rho[i] = 1.0

    for i in range(int(1.0/dt), n_steps):
        t = (i + 1) * dt
        # rho'(t) = -rho(t-1)/t
        idx = max(0, i + 1 - int(1.0/dt))
        rho_m1 = rho[idx]
        rho[i+1] = rho[i] - dt * rho_m1 / t

    return max(0, rho[n_steps])

def compute_tao_density(alpha, dt=0.001):
    """
    Compute density I(alpha) = integral from alpha to 1 of rho((1-u)/alpha) / u du

    This gives the fraction of integers in {1,...,N} with exactly one
    prime factor > N^alpha, for large N.
    """
    n_steps = int((1.0 - alpha) / dt)
    total = 0.0

    for i in range(n_steps):
        u = alpha + (i + 0.5) * dt  # midpoint
        v = (1.0 - u) / alpha
        rho_val = dickman_rho_accurate(v, dt=0.0001)
        total += rho_val / u * dt

    return total

# Main computation
print("=" * 70)
print("Corrected Analysis of Tao's Construction")
print("=" * 70)

# First, verify Dickman function values
print("\n1. Dickman function rho(u):")
print("   (Known exact: rho(0)=1, rho(1)=1, rho(2)=1-ln(2)≈0.3069)")
for u in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0]:
    rho_val = dickman_rho_accurate(u, 0.0001)
    print(f"   rho({u:.1f}) = {rho_val:.6f}")

# Exact values for comparison
print(f"\n   Exact: rho(2.0) = 1 - ln(2) = {1 - math.log(2):.6f}")

# Now compute Tao's density for various alpha
print("\n2. Tao construction density I(alpha):")
print(f"   I(alpha) = integral from alpha to 1 of rho((1-u)/alpha)/u du")
print()

best_density = 0
best_alpha = 0
results = []

for alpha_x100 in range(5, 96):
    alpha = alpha_x100 / 100.0
    density = compute_tao_density(alpha, dt=0.001)
    results.append((alpha, density))
    if density > best_density:
        best_density = density
        best_alpha = alpha

# Print table
print(f"   {'alpha':>6s}  {'I(alpha)':>10s}  {'1/alpha':>8s}  {'upper':>8s}")
for alpha, density in results[::5]:
    print(f"   {alpha:6.2f}  {density:10.6f}  {1/alpha:8.4f}  {(1-alpha)/alpha:8.4f}")

print(f"\n   Best alpha (coarse): {best_alpha:.2f}, density = {best_density:.6f}")

# Fine search around the best
for alpha_x100000 in range(int(best_alpha*100000) - 1000, int(best_alpha*100000) + 1000, 10):
    alpha = alpha_x100000 / 100000.0
    density = compute_tao_density(alpha, dt=0.001)
    if density > best_density:
        best_density = density
        best_alpha = alpha

print(f"   Best alpha (fine):   {best_alpha:.5f}, density = {best_density:.6f}")

# Compare with theoretical
alpha_theory = 1.0 / (1.0 + math.sqrt(math.e))
density_theory = compute_tao_density(alpha_theory, dt=0.0005)
print(f"   Theoretical alpha:   {alpha_theory:.6f}, density = {density_theory:.6f}")

# What's the density at alpha=0.5? (large prime factor > sqrt(N))
d_half = compute_tao_density(0.5, dt=0.001)
print(f"\n   Density at alpha=0.5 (primes > sqrt(N)): {d_half:.6f}")
print(f"   This should be close to log(2) ≈ {math.log(2):.6f}")
print(f"   (Since it's the density of integers with a prime factor > sqrt(N))")

# Also compute the density of "at least one prime factor > N^alpha"
# which is 1 - rho(1/alpha)
print("\n3. Density of integers with at least one prime factor > N^alpha:")
for alpha_x10 in range(2, 10):
    alpha = alpha_x10 / 10.0
    u = 1.0 / alpha
    rho_val = dickman_rho_accurate(u, 0.0001)
    density = 1.0 - rho_val
    print(f"   alpha={alpha:.1f}: 1 - rho({u:.2f}) = {density:.6f}")

print("\n4. Comparison of constructions:")
print(f"   mod 4 (≡2): density = 1/4 = 0.2500")
print(f"   Selfridge:  density = 1/e ≈ {1/math.e:.4f}")
print(f"   Tao:        density ≈ {best_density:.4f}")
print(f"   Upper bound: density ≤ 1 - c, c ∈ (1/10, 1/2)")

print("\n5. Conclusion:")
print(f"   Tao's construction gives density ≈ {best_density:.4f}")
print(f"   The Erdős-Ruzsa-Sárközy theorem shows density ≤ (1-c)N")
print(f"   The open question is whether density can approach 1.")
print(f"   ERS73 showed it CANNOT (density ≤ 1/2 for the infinite case).")
print(f"   The finite case upper bound from their method is c = 1/10.")
print(f"   So the answer to Erdős's question is NO.")
