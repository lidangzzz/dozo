"""
Computational exploration for Erdos Problem 1045.

Problem: Let z_1,...,z_n in C with |z_i - z_j| <= 2 for all i,j,
and Delta(z_1,...,z_n) = prod_{i<j} |z_i - z_j|.
What is the maximum possible value of Delta?
Is it maximised by taking the z_i to be vertices of a regular polygon?

Note: The product in the problem statement is over all i != j, which means
each pair is counted twice. We work with the square root product (over i < j)
for the Vandermonde determinant interpretation, then square at the end.
Actually, Delta = prod_{i != j} |z_i - z_j| = (prod_{i < j} |z_i - z_j|)^2
since each |z_i - z_j| appears exactly twice.
"""

import numpy as np
from scipy.optimize import minimize, differential_evolution
from itertools import combinations
import json
import math

def compute_delta(z):
    """
    Compute Delta(z_1,...,z_n) = prod_{i < j} |z_i - z_j|^2
    which equals prod_{i != j} |z_i - z_j|.

    Returns the log of Delta (to avoid overflow) and Delta itself.
    """
    n = len(z)
    log_delta = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            d = abs(z[i] - z[j])
            if d < 1e-15:
                return -np.inf, 0.0
            log_delta += 2.0 * np.log(d)
    return log_delta, np.exp(log_delta)


def compute_vandermonde_product(z):
    """Compute V(z) = prod_{i < j} |z_i - z_j| (the square root of Delta)."""
    n = len(z)
    log_v = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            d = abs(z[i] - z[j])
            if d < 1e-15:
                return -np.inf, 0.0
            log_v += np.log(d)
    return log_v, np.exp(log_v)


def regular_polygon(n, radius=1.0):
    """Generate n equally spaced points on a circle of given radius."""
    return np.array([radius * np.exp(2j * np.pi * k / n) for k in range(n)])


def check_diameter_constraint(z, max_d=2.0):
    """Check if all pairwise distances are <= max_d."""
    n = len(z)
    for i in range(n):
        for j in range(i + 1, n):
            if abs(z[i] - z[j]) > max_d + 1e-10:
                return False
    return True


def max_diameter(z):
    """Return the maximum pairwise distance."""
    n = len(z)
    max_d = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            d = abs(z[i] - z[j])
            if d > max_d:
                max_d = d
    return max_d


def regular_polygon_delta(n):
    """
    Compute Delta for regular n-gon inscribed in circle of radius 1.
    Diameter = 2 (for n >= 2), so constraint is tight.
    """
    z = regular_polygon(n, 1.0)
    log_delta, delta = compute_delta(z)
    return log_delta, delta, z


def optimize_configuration(n, n_restarts=50, verbose=True):
    """
    Use optimization to find configuration maximizing Delta
    subject to |z_i - z_j| <= 2.

    We use the negative log of the Vandermonde product as objective.
    """
    best_log_delta = -np.inf
    best_z = None
    best_diam = 0.0

    def neg_log_vandermonde(x):
        """x = [re_1, im_1, re_2, im_2, ...]"""
        z = x[0::2] + 1j * x[1::2]
        n = len(z)
        log_v = 0.0
        penalty = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                d = abs(z[i] - z[j])
                if d < 1e-15:
                    return 1e10
                log_v += np.log(d)
                # Penalty for violating diameter constraint
                if d > 2.0:
                    penalty += 1e6 * (d - 2.0) ** 2
        return -log_v + penalty

    # Try multiple random starts
    for trial in range(n_restarts):
        # Random initial configuration
        if trial == 0:
            # Start with regular polygon
            z0 = regular_polygon(n, 1.0)
            x0 = np.zeros(2 * n)
            x0[0::2] = z0.real
            x0[1::2] = z0.imag
        else:
            # Random points in disk of radius 1
            x0 = np.random.randn(2 * n) * 0.8

        result = minimize(neg_log_vandermonde, x0, method='L-BFGS-B',
                         options={'maxiter': 5000, 'ftol': 1e-15})

        z_opt = result.x[0::2] + 1j * result.x[1::2]
        d = max_diameter(z_opt)

        # Only accept if diameter constraint is approximately satisfied
        if d <= 2.0 + 1e-6:
            log_d, delta = compute_delta(z_opt)
            if log_d > best_log_delta:
                best_log_delta = log_d
                best_z = z_opt
                best_diam = d

    return best_log_delta, best_z, best_diam


def try_special_configurations(n):
    """Try various special configurations and compute their Delta values."""

    configs = {}

    # 1. Regular polygon on unit circle (diameter = 2)
    z = regular_polygon(n, 1.0)
    log_d, delta = compute_delta(z)
    configs['regular_polygon_unit'] = {
        'log_delta': log_d, 'delta': delta,
        'diameter': max_diameter(z), 'z': z
    }

    # 2. Regular polygon, scaled to diameter exactly 2
    z = regular_polygon(n, 1.0)
    d_max = max_diameter(z)
    if d_max > 0:
        z_scaled = z * (2.0 / d_max)
        log_d, delta = compute_delta(z_scaled)
        configs['regular_polygon_scaled'] = {
            'log_delta': log_d, 'delta': delta,
            'diameter': max_diameter(z_scaled), 'z': z_scaled
        }

    # 3. Collinear points (on real axis, equally spaced)
    z = np.array([complex(-1 + 2 * k / (n - 1), 0) for k in range(n)])
    log_d, delta = compute_delta(z)
    configs['collinear_equally_spaced'] = {
        'log_delta': log_d, 'delta': delta,
        'diameter': max_diameter(z), 'z': z
    }

    # 4. Two clusters at -1 and +1
    if n >= 4:
        half = n // 2
        eps = 0.01
        z = np.array(
            [complex(-1 + eps * k, eps * k * 0.1) for k in range(half)] +
            [complex(1 - eps * k, -eps * k * 0.1) for k in range(n - half)]
        )
        log_d, delta = compute_delta(z)
        configs['two_clusters'] = {
            'log_delta': log_d, 'delta': delta,
            'diameter': max_diameter(z), 'z': z
        }

    # 5. Regular polygon with one extra point in center
    if n >= 3:
        z = list(regular_polygon(n - 1, 1.0)) + [complex(0, 0)]
        z = np.array(z)
        log_d, delta = compute_delta(z)
        configs['polygon_plus_center'] = {
            'log_delta': log_d, 'delta': delta,
            'diameter': max_diameter(z), 'z': z
        }

    # 6. Points on real axis at vertices of regular polygon
    z = regular_polygon(n, 1.0).real
    z = z.astype(complex)
    log_d, delta = compute_delta(z)
    configs['projected_to_real'] = {
        'log_delta': log_d, 'delta': delta,
        'diameter': max_diameter(z), 'z': z
    }

    return configs


def exact_regular_polygon_delta_formula(n):
    """
    For a regular n-gon on the unit circle,
    V = prod_{0 <= i < j < n} |z_i - z_j|
      = prod_{0 <= i < j < n} |e^{2pi i j/n} - e^{2pi i j/n}|
      = n^{n/2} / n  ... wait let me compute this properly.

    The product of all distances from vertex 0:
    prod_{k=1}^{n-1} |1 - e^{2pi i k/n}| = prod_{k=1}^{n-1} 2|sin(pi k/n)| = n

    (This is because prod_{k=1}^{n-1} (x - e^{2pi i k/n}) = (x^n - 1)/(x-1)
    evaluated at x=1 gives n.)

    Then Delta = prod_{i != j} |z_i - z_j| = prod_{i<j} |z_i - z_j|^2

    We know V = prod_{i<j} |z_i - z_j| = n^{n/2}.

    So Delta = V^2 = n^n.
    """
    return n ** n


def exact_collinear_delta(n):
    """
    For n equally spaced collinear points with diameter 2,
    points are at -1, -1+2/(n-1), ..., 1.
    The product prod_{i<j} |z_i - z_j| = prod_{i<j} 2(j-i)/(n-1).

    Let k = j - i. The number of pairs (i,j) with j-i = k is (n-k).
    So V = prod_{k=1}^{n-1} (2k/(n-1))^{n-k}

    Delta = V^2 = prod_{k=1}^{n-1} (2k/(n-1))^{2(n-k)}
    """
    log_delta = 0.0
    for k in range(1, n):
        log_delta += 2 * (n - k) * np.log(2.0 * k / (n - 1))
    return log_delta, np.exp(log_delta)


def main():
    print("=" * 80)
    print("ERDOS PROBLEM 1045: Maximum Vandermonde-like product")
    print("=" * 80)
    print()
    print("Delta(z_1,...,z_n) = prod_{i != j} |z_i - z_j|")
    print("Constraint: |z_i - z_j| <= 2 for all i,j")
    print("Question: Is the maximum achieved by the regular polygon?")
    print()

    # Theoretical result for regular polygon
    print("=" * 60)
    print("THEORETICAL: Regular n-gon on unit circle (diameter=2)")
    print("=" * 60)
    print()
    print("For regular n-gon: Delta = n^n")
    print("This is because the Vandermonde product V = n^{n/2}")
    print("and Delta = V^2 = n^n.")
    print()

    results = {}

    for n in range(2, 13):
        print(f"\n{'='*60}")
        print(f"n = {n}")
        print(f"{'='*60}")

        # Theoretical value
        theory_delta = n ** n
        theory_log_delta = n * np.log(n)

        # Numerical computation
        log_d_num, delta_num, z_reg = regular_polygon_delta(n)
        diam = max_diameter(z_reg)

        print(f"  Regular polygon: Delta = {delta_num:.10e}, "
              f"log(Delta) = {log_d_num:.10f}")
        print(f"  Theoretical n^n = {theory_delta}, log(n^n) = {theory_log_delta:.10f}")
        print(f"  Diameter = {diam:.10f}")

        # Special configurations
        configs = try_special_configurations(n)
        print(f"\n  Special configurations:")
        for name, cfg in configs.items():
            print(f"    {name}: log(Delta) = {cfg['log_delta']:.10f}, "
                  f"Diameter = {cfg['diameter']:.6f}")

        # Optimization
        np.random.seed(42)
        best_log_d, best_z, best_diam = optimize_configuration(n, n_restarts=30, verbose=False)
        if best_z is not None:
            print(f"\n  Optimized: log(Delta) = {best_log_d:.10f}, Diameter = {best_diam:.10f}")
            ratio = np.exp(best_log_d - theory_log_delta) if theory_log_delta > 0 else 0
            print(f"  Ratio to regular polygon: {ratio:.10f}")
        else:
            print(f"\n  Optimization failed to find feasible point")

        # Collinear exact
        if n >= 2:
            log_d_col, delta_col = exact_collinear_delta(n)
            ratio_col = np.exp(log_d_col - theory_log_delta) if theory_log_delta > 0 else 0
            print(f"\n  Collinear exact: log(Delta) = {log_d_col:.10f}")
            print(f"  Ratio collinear/polygon = {ratio_col:.10f}")

        results[n] = {
            'n': n,
            'regular_polygon_delta': theory_delta,
            'regular_polygon_log_delta': theory_log_delta,
            'optimized_log_delta': best_log_d if best_z is not None else None,
            'collinear_log_delta': log_d_col if n >= 2 else None,
        }

    # Summary for small n
    print("\n" + "=" * 80)
    print("SUMMARY: Comparison for small n")
    print("=" * 80)
    print(f"{'n':>3} | {'Delta (reg poly)':>20} | {'log Delta (opt)':>16} | {'log Delta (col)':>16} | {'opt/poly ratio':>14}")
    print("-" * 80)
    for n in range(2, 13):
        r = results[n]
        opt_str = f"{r['optimized_log_delta']:.10f}" if r['optimized_log_delta'] else "N/A"
        col_str = f"{r['collinear_log_delta']:.10f}" if r['collinear_log_delta'] else "N/A"
        ratio_str = ""
        if r['optimized_log_delta'] and r['regular_polygon_log_delta'] > 0:
            ratio = np.exp(r['optimized_log_delta'] - r['regular_polygon_log_delta'])
            ratio_str = f"{ratio:.10f}"
        print(f"{n:>3} | {r['regular_polygon_delta']:>20} | {opt_str:>16} | {col_str:>16} | {ratio_str:>14}")

    # Save results
    with open('/Users/xinranwang/Documents/GitHub/dozo2/packages/erdos_problems/solutions/problem_1045/computational_results.json', 'w') as f:
        # Convert numpy types
        def convert(obj):
            if isinstance(obj, (np.integer,)):
                return int(obj)
            elif isinstance(obj, (np.floating,)):
                return float(obj)
            elif isinstance(obj, np.ndarray):
                return obj.tolist()
            return obj

        serializable = {}
        for n, r in results.items():
            serializable[str(n)] = {k: convert(v) for k, v in r.items()}

        json.dump(serializable, f, indent=2)

    print("\nResults saved to computational_results.json")

    # Now test: is there a configuration that BEATS the regular polygon?
    print("\n" + "=" * 80)
    print("KEY TEST: Can we find configurations beating the regular polygon?")
    print("=" * 80)

    for n in [6, 8, 10, 12]:
        print(f"\nn = {n}, regular polygon Delta = {n**n}")

        # Try the "two triangles" or other special constructions
        # For n divisible by 6, Cambie et al. achieve C ~ 1.304457
        # where Delta >= C * n^n

        # Let's try: split into two regular polygons
        half = n // 2
        z1 = regular_polygon(half, 1.0) * np.exp(1j * 0.5)
        z2 = regular_polygon(n - half, 1.0) * np.exp(1j * np.pi + 0.5j)
        z_combined = np.concatenate([z1, z2])

        # Scale so diameter is exactly 2
        d = max_diameter(z_combined)
        if d > 0:
            z_combined = z_combined * (2.0 / d)

        log_d, delta = compute_delta(z_combined)
        ratio = delta / (n ** n)
        print(f"  Two half-polygons: Delta = {delta:.6e}, ratio = {ratio:.10f}")

    # Exhaustive optimization for n=2,3,4,5
    print("\n" + "=" * 80)
    print("EXHAUSTIVE OPTIMIZATION for small n")
    print("=" * 80)

    for n in range(2, 8):
        np.random.seed(123)
        best_log_d, best_z, best_diam = optimize_configuration(n, n_restarts=200)
        theory = n * np.log(n)
        print(f"\nn={n}: Best optimized log(Delta) = {best_log_d:.12f}")
        print(f"       Regular polygon log(Delta) = {theory:.12f}")
        print(f"       Difference = {best_log_d - theory:.2e}")
        if abs(best_log_d - theory) < 0.01:
            print(f"       ==> Regular polygon appears OPTIMAL")
        else:
            print(f"       ==> Better configuration found!")

        if best_z is not None:
            # Print the configuration
            print(f"       Best config:")
            for i, zi in enumerate(best_z):
                print(f"         z_{i} = {zi.real:.6f} + {zi.imag:.6f}i")


if __name__ == '__main__':
    main()
