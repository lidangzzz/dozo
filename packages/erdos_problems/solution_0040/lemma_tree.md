# Lemma Tree for Erdős Problem #40

## Problem

For what functions $g(N) \to \infty$ is it true that
$$|A \cap \{1, \ldots, N\}| \gg \frac{N^{1/2}}{g(N)} \implies \limsup \mathbf{1}_A * \mathbf{1}_A(n) = \infty\ ?$$

---

## Proof Strategy: Contrapositive

Assume $\limsup r_A(n) \leq C < \infty$ (bounded representations). Derive a contradiction with the density condition for the right class of $g$.

---

## Lemma Tree

```
Root: Main Theorem
│
├── L0 [Contrapositive Setup]
│   Assume ∃C ∀ large n: r_A(n) ≤ C. Show |A ∩ [1,N]| ≪ √N / h(N)
│   for some explicit h(N) that grows too fast.
│
├── Branch 1: Counting Foundation ─────────────────────────────
│   │
│   ├── L1.1 [Total Representation Count]
│   │   Let A_N = A ∩ [1,N]. Then Σ_{n ≤ 2N} r_{A_N}(n) = |A_N|²
│   │   Proof: each ordered pair (a,b) ∈ A_N² contributes 1 to r(a+b).
│   │   Status: ✓ Trivial
│   │
│   ├── L1.2 [First Moment Bound → Basic O(√N)]
│   │   If r_A(n) ≤ C for n ∈ [1,2N], then |A_N|² ≤ C · |A_N + A_N| ≤ 2CN.
│   │   Hence |A_N| ≤ √(2CN). This is only O(√N) — INSUFFICIENT.
│   │   Status: ✓ Trivial, but too weak
│   │
│   └── L1.3 [Second Moment / Additive Energy Bound]
│       E(A) := #{(a,b,c,d)∈A⁴ : a+b=c+d} = Σ_n r_A(n)²
│       If r_A(n) ≤ C: E(A_N) ≤ C · Σ_n r_{A_N}(n) = C|A_N|²
│       By Cauchy-Schwarz: E(A_N) ≥ |A_N|⁴/|A_N + A_N|
│       Combining: |A_N|² ≤ C · |A_N + A_N| ≤ 2CN
│       Same bound as L1.2. Moment methods alone are INSUFFICIENT.
│       Status: ✓ Verified, confirms need for deeper tools
│
├── Branch 2: Additive Energy & BSG ───────────────────────────
│   │
│   ├── L2.1 [Density → Large Additive Energy]
│   │   If |A_N| ≥ δN (density δ), then E(A_N) ≥ δ⁴N³.
│   │   More generally, if |A_N| = f(N): E(A_N) ≥ f(N)⁴/(2N).
│   │   Status: ✓ Cauchy-Schwarz
│   │
│   ├── L2.2 [Balog-Szemerédi-Gowers Theorem]
│   │   If E(A) ≥ |A|³/K, then ∃ A' ⊂ A with |A'| ≥ c|A|/K
│   │   and |A' - A'| ≤ C·K^C · |A'|.
│   │   (Large additive energy → dense subset with small doubling.)
│   │   Status: ✓ Theorem of Balog-Szemerédi-Gowers (1994)
│   │
│   ├── L2.3 [Application to Bounded-Representation Setting]
│   │   From L1.3: E(A_N) ≤ C|A_N|². Combined with L2.1:
│   │   f(N)⁴/(2N) ≤ C·f(N)², so f(N) ≤ √(2CN). Again O(√N).
│   │   BSG gives structure but the energy bound is the bottleneck.
│   │   Status: ✓ Confirms O(√N) from energy alone
│   │
│   └── L2.4 [Refined Energy Inequality via Third Moment]
│       Σ_n r_A(n)³ = # popular differences in A.
│       If r_A(n) ≤ C: Σ r_A(n)³ ≤ C² · Σ r_A(n) = C²|A|².
│       Connection to popular difference sets and arithmetic structure.
│       Status: OPEN — Key technical challenge
│
├── Branch 3: Inverse Theorem — Structure of Bounded-Repr Sets ─
│   │
│   ├── L3.1 [Key Structural Claim]
│   │   If r_A(n) ≤ C for all n, then A must be "Sidon-like"
│   │   (approximately a Sidon set / B₂ set).
│   │   More precisely: A has additive energy E(A) ≈ |A|² (minimal).
│   │   Status: PARTIAL — known for C=1 (Sidon sets), open for C≥2
│   │
│   ├── L3.2 [Freiman's Theorem Application]
│   │   If A has small doubling (|A+A| ≤ K|A|), then A is contained
│   │   in a generalized arithmetic progression (GAP) of dimension
│   │   d = d(K) and size ≤ C(K)|A|.
│   │   Status: ✓ Freiman-Ruzsa theorem
│   │
│   ├── L3.3 [GAP Density Constraints]
│   │   A GAP P of dimension d and size S in [1,N] has S ≤ N^d/d!.
│   │   A subset A ⊂ P with |A| ≥ |P|/K has density 1/K in P.
│   │   For A in [1,N]: if A ⊂ P (dim d, size ≤ c|A|), then
│   │   |A| ≤ (c·|A|)^{1/d} · N^{(d-1)/d} → constraints on |A|.
│   │   Status: ✓ Standard
│   │
│   └── L3.4 [Sidon Set Upper Bound]
│       A Sidon set (B₂ set) in [1,N] has size ≤ √N + O(N^{1/4}).
│       More generally, a B₂[C] set (each n has ≤ C representations)
│       has |A ∩ [1,N]| ≤ (CN)^{1/2} + O((CN)^{1/4}).
│       This is EXACTLY the √(CN) bound — tight for Sidon sets!
│       Status: ✓ Classical (Erdős-Turán, Chowla)
│
├── Branch 4: Fourier-Analytic Approach ────────────────────────
│   │
│   ├── L4.1 [Fourier Representation of Convolution]
│   │   Working in Z/MZ for M > 2N:
│   │   r̂_A(ξ) = |Â(ξ)|² where Â(ξ) = Σ_{a∈A} e(aξ/M)
│   │   Status: ✓ Parseval/convolution theorem
│   │
│   ├── L4.2 [Bounded Convolution → Fourier Uniformity]
│   │   If r_A(n) ≤ C in Z/MZ, then for most ξ ≠ 0:
│   │   |Â(ξ)|² is small. Precisely, by the 4th moment:
│   │   Σ_ξ |Â(ξ)|⁴ = M · E(A) ≤ MC|A|²
│   │   So the number of ξ with |Â(ξ)| ≥ η|A| is ≤ MC/(η⁴|A|²).
│   │   Status: ✓ Direct calculation
│   │
│   ├── L4.3 [Large Fourier Coefficient → Structure]
│   │   If |Â(ξ₀)| ≥ η|A| for some ξ₀ ≠ 0, then A has increased
│   │   density on a long arithmetic progression with step related to ξ₀.
│   │   This is the "density increment" strategy (cf. Roth's theorem).
│   │   Status: ✓ Bohr set / arithmetic progression structure
│   │
│   └── L4.4 [Iterative Density Increment]
│       Start: A has density α in [1,N].
│       If r_A bounded: A is Fourier-uniform → no large coeff.
│       But Fourier-uniform sets of density α have r_A(n) ≈ α²N
│       on average, contradicting boundedness if α²N >> C.
│       Key: |A| ≈ √N/g(N) gives α ≈ 1/(g(N)√N),
│       so α²N = N/(g(N)²·N) = 1/g(N)² → 0. NOT a contradiction!
│       Status: OBSTACLE — density too low for direct Fourier argument
│
├── Branch 5: Probabilistic / Structural Hybrid ────────────────
│   │
│   ├── L5.1 [Popular Sums Lemma]
│   │   For A ⊂ [1,N], define Popular(A,C) = {n : r_A(n) > C}.
│   │   |Popular(A,C)| ≥ |A|²/(C · |A+A|) ≥ |A|²/(2CN).
│   │   If |A| = √N/g(N): |Popular| ≥ N/(g(N)² · 2CN) = 1/(2C·g(N)²).
│   │   Need this to be ≥ 1 for large N, requiring g(N)² ≤ 1/(2C). FAILS.
│   │   Status: ✓ Basic, but insufficient alone
│   │
│   ├── L5.2 [Plünnecke-Ruzsa Sumset Inequalities]
│   │   If |A+A| ≤ K|A|, then |kA - lA| ≤ K^{k+l}|A| for all k,l.
│   │   Combined with L3.2 (Freiman): gives polynomial growth of
│   │   iterated sumsets, constraining density.
│   │   Status: ✓ Plünnecke-Ruzsa inequalities
│   │
│   └── L5.3 [Schnirelmann Density / Mann's Theorem]
│       If σ(A) > 0 (Schnirelmann density), then A+A has positive
│       Schnirelmann density. For A ⊂ ℕ with |A∩[1,N]|/N → 0,
│       Schnirelmann density is 0. Not directly applicable.
│       Status: ✓ Classical, but limited applicability here
│
├── Branch 6: Special Cases & Partial Results ──────────────────
│   │
│   ├── L6.1 [B₂ Sets Are Maximal Sidon-like]
│   │   B₂[C] sets in [1,N] satisfy |A| ≤ (1+o(1))√(CN).
│   │   This is SHARP: constructions achieving ≈ √(CN) exist.
│   │   So for g(N) = O(1) (constant), the answer is NO —
│   │   density √N/c can have bounded representations.
│   │   Status: ✓ Erdős-Turán
│   │
│   ├── L6.2 [Greedy Algorithm / Random Construction]
│   │   Random set A with |A| ≈ √(N log N) in [1,N] is a.s. a basis
│   │   with r_A(n) concentrated around log N.
│   │   For |A| ≈ √N · (log N)^c: representations ≈ (log N)^{2c-1}.
│   │   Status: ✓ Probabilistic method
│   │
│   ├── L6.3 [Erdős-Fuchs Theorem (1954)]
│   │   For any constant c > 0:
│   │   Σ_{n≤N} r_A(n) ≠ cN + o(N^{1/4}/(log N)^{1/2})
│   │   The partial sums of r_A cannot approximate a linear function
│   │   too well. Related but does not directly resolve #40.
│   │   Status: ✓ Erdős-Fuchs
│   │
│   └── L6.4 [Szemerédi's Theorem / Green-Tao]
│       Sets of positive upper density contain arbitrarily long APs.
│       But density α ≈ √N/g(N)/N = 1/(g(N)√N) → 0, so not applicable.
│       Status: ✓ Famous theorems, but density too low here
│
└── Branch 7: Core Obstacle & Proposed Path ───────────────────
    │
    ├── L7.1 [The Fundamental Tension]
    │   The density √N/g(N) sits at the EXACT threshold:
    │   • B₂[C] sets achieve density ∼ √(CN), so density √N/O(1) is not enough
    │   • But density √N·g(N) for g→∞ should force unbounded representations
    │   The transition happens in the window g(N) ∈ [O(1), →∞).
    │   Status: Conceptual — this IS the problem
    │
    ├── L7.2 [Proposed Key Lemma: Doubling Increment]
    │   If |A∩[1,N]| ≥ √N/g(N) with g(N) → ∞ slowly enough,
    │   then A cannot be close to any GAP (arithmetic structure).
    │   Hence by L3.2 (Freiman), A has LARGE doubling constant.
    │   Large doubling → many representations (by L1.1 + L5.2).
    │   Status: OPEN — Central technical challenge
    │
    ├── L7.3 [Proposed Key Lemma: Energy Amplification]
    │   If A has density √N/g(N) with g(N)→∞, then for some k:
    │   the k-fold convolution 1_A^{*k} has representations growing
    │   with k. By additive combinatorics, this should bootstrap
    │   back to k=2 (the original convolution).
    │   Status: OPEN — Speculative
    │
    └── L7.4 [Proposed Key Lemma: Dichotomy]
        For any A ⊂ [1,N] with |A| = √N·h(N), either:
        (a) A is "structured" (close to GAP) → but GAP density
            constraints (L3.3) force h(N) = O(1), contradicting g→∞, OR
        (b) A is "pseudorandom" → then r_A concentrates around
            |A|²/(2N) = h(N)²/2 → ∞ as g(N)→∞ (since h = 1/g).
        Wait: |A|²/(2N) = N/(g(N)²·2N) = 1/(2g(N)²) → 0. FAILS again.
        Status: OPEN — The dichotomy is correct but case (b) doesn't
            give unbounded reps at this density.
```

---

## Summary of Dependencies

```
                    Main Theorem
                         │
               ┌─────────┼─────────┐
               │         │         │
            L0         L7.4     L7.2
          (Contrapositive)  (Dichotomy) (Doubling Increment)
               │         │         │
        ┌──────┼───┐    L7.3    ┌──┴──┐
        │      │   │  (Amplify) │     │
       L1.3  L2.2 L4.2         L3.2 L5.2
       (Energy)(BSG)(Fourier) (Freiman)(Plünnecke)
        │      │   │            │     │
       L1.1  L2.1 L4.1        L3.1  L3.3
       (Count)(Density)(Parseval)(Structure)(GAP)
                           │
                          L6.1 L6.2 L6.3
                          (Partial results)
```

## Critical Assessment

**The fundamental obstacle**: At density $|A| \sim \sqrt{N}/g(N)$:
- The average representation count is $|A|^2/(2N) \sim 1/(2g(N)^2) \to 0$
- So most sums $a+b$ have ZERO representations
- We need to show that a FEW have MANY representations (unbounded with $N$)

This means the proof cannot rely on "average" arguments — it needs a **structural** argument showing that sets of this density cannot evenly distribute their sums.

**Known threshold**: 
- $g(N) = O(1)$: FALSE — Sidon sets have density $\sim\sqrt{N}$ with bounded representations
- $g(N) = (\log N)^c$: OPEN
- $g(N) = N^\epsilon$: Would follow from strong enough additive combinatorics results

**Most promising approach**: Branch 7 (L7.2 + L7.4) — showing that density $\sqrt{N}/g(N)$ with $g \to \infty$ places A outside the structural regime of B₂[C] sets, forcing some representations to be large.
