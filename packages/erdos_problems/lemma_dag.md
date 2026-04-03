# Lemma DAG for Erdos Problem #40

## Graph Overview

- **Type**: Directed Acyclic Graph (DAG)
- **Root Node**: MAIN_THEOREM
- **Total Vertices**: 22
- **Total Edges**: 30
- **Depth**: 7 layers

---

## Vertex List

### Layer 0: Axioms (Foundational)

| ID | Type | Statement |
|----|------|-----------|
| `AXIOM_PIGEONHOLE` | axiom | If m objects are placed into n boxes and m > n, then some box contains at least ⌈m/n⌉ objects |
| `AXIOM_REAL_ANALYSIS` | axiom | Basic properties of limits and suprema in real analysis |
| `AXIOM_SET_THEORY` | axiom | Basic set operations and cardinality |

### Layer 1: Definitions

| ID | Type | Statement |
|----|------|-----------|
| `DEF_LIMSUP` | definition | limsup f(n) = lim_{N→∞} sup_{n≥N} f(n) |
| `DEF_CONVOLUTION` | definition | (1_A * 1_A)(n) = #{(a,a') ∈ A×A : a + a' = n} |
| `DEF_SUMSET` | definition | A + B = {a + b : a ∈ A, b ∈ B} |

### Layer 2: Basic Lemmas

| ID | Type | Statement |
|----|------|-----------|
| `LEMMA_LIMSUP_FINITE` | lemma | If limsup f(n) = L < ∞, then ∃N₀ such that f(n) ≤ L+ε for all n ≥ N₀ |
| `LEMMA_SUM_PAIRS` | lemma | Σ_{n≤2N} (1_A * 1_A)(n) = \|{(a,a') ∈ A² : a+a' ≤ 2N}\| |
| `LEMMA_PAIRS_BOUND` | lemma | \|{(a,a') ∈ A_N² : a+a' ≤ 2N}\| = \|A_N\|² |
| `LEMMA_SUPPORT_SIZE` | lemma | For A ⊆ [1,N], \|A+A\| ≤ 2N-1 |
| `LEMMA_MAX_AVERAGE` | lemma | For non-negative a₁,...,a_m: max a_i ≥ (1/m) Σ a_i |
| `LEMMA_GROWTH_IMPLIES_SMALL` | lemma | If g(N) → ∞, then N^(1/2)/g(N) = o(N^(1/2)) |

### Layer 3: Intermediate Lemmas

| ID | Type | Statement |
|----|------|-----------|
| `LEMMA_UNIFORM_BOUND` | lemma | If limsup (1_A * 1_A)(n) < ∞, then ∃M ∀n: (1_A * 1_A)(n) ≤ M |
| `LEMMA_BOUNDED_REPRESENTATIONS` | lemma | If (1_A * 1_A)(n) ≤ M ∀n, then each integer has at most M representations as a+a' with a,a' ∈ A |
| `LEMMA_MAX_CONVOLUTION` | lemma | max_n (1_A * 1_A)(n) ≥ \|A_N\|²/\|A_N + A_N\| ≥ \|A_N\|²/(2N) |

### Layer 4: Key Lemmas

| ID | Type | Statement |
|----|------|-----------|
| `LEMMA_DENSITY_THRESHOLD` | lemma | If each integer has O(1) representations in A+A, then \|A ∩ [1,N]\| ≫ N^(1/2) |
| `LEMMA_CONTRADICTION_FORM` | lemma | ≫ N^(1/2) and ≫ N^(1/2)/g(N) with g(N)→∞ are incompatible |

### Layer 5: Propositions

| ID | Type | Statement |
|----|------|-----------|
| `PROP_I` | proposition | If limsup (1_A * 1_A)(n) < ∞, then \|A ∩ [1,N]\| ≫ N^(1/2) |
| `PROP_II` | proposition | By hypothesis, \|A ∩ [1,N]\| ≫ N^(1/2)/g(N) where g(N) → ∞ |
| `PROP_III` | proposition | N^(1/2)/g(N) = o(N^(1/2)) when g(N) → ∞ |

### Layer 6: Contradiction

| ID | Type | Statement |
|----|------|-----------|
| `PROP_CONTRADICTION` | proposition | The assumption limsup < ∞ leads to a contradiction |

### Layer 7: Root Theorem

| ID | Type | Statement |
|----|------|-----------|
| `MAIN_THEOREM` | theorem | **For g(N) → ∞, if \|A ∩ [1,N]\| >> N^(1/2)/g(N), then limsup (1_A * 1_A)(n) = ∞** |

---

## Edge List

Each edge represents a dependency: `from → to` means "from is needed to prove to"

```
# Layer 0 → Layer 1 (Axioms support Definitions)
AXIOM_SET_THEORY → DEF_CONVOLUTION
AXIOM_SET_THEORY → DEF_SUMSET
AXIOM_REAL_ANALYSIS → DEF_LIMSUP

# Layer 1 → Layer 2 (Definitions used in Basic Lemmas)
DEF_LIMSUP → LEMMA_LIMSUP_FINITE
DEF_CONVOLUTION → LEMMA_SUM_PAIRS
DEF_CONVOLUTION → LEMMA_BOUNDED_REPRESENTATIONS
DEF_SUMSET → LEMMA_SUPPORT_SIZE

# Layer 0 → Layer 2 (Axioms directly support Lemmas)
AXIOM_SET_THEORY → LEMMA_SUM_PAIRS
AXIOM_SET_THEORY → LEMMA_SUPPORT_SIZE
AXIOM_PIGEONHOLE → LEMMA_DENSITY_THRESHOLD
AXIOM_REAL_ANALYSIS → LEMMA_GROWTH_IMPLIES_SMALL

# Layer 2 → Layer 2 (Basic Lemmas depend on each other)
LEMMA_PAIRS_BOUND → LEMMA_SUM_PAIRS

# Layer 2 → Layer 3 (Basic → Intermediate)
LEMMA_LIMSUP_FINITE → LEMMA_UNIFORM_BOUND
LEMMA_SUM_PAIRS → LEMMA_MAX_CONVOLUTION
LEMMA_SUPPORT_SIZE → LEMMA_MAX_CONVOLUTION
LEMMA_MAX_AVERAGE → LEMMA_MAX_CONVOLUTION

# Layer 1 → Layer 3 (Definitions used directly)
DEF_CONVOLUTION → LEMMA_BOUNDED_REPRESENTATIONS

# Layer 3 → Layer 3 (Intermediate dependencies)
LEMMA_UNIFORM_BOUND → LEMMA_BOUNDED_REPRESENTATIONS

# Layer 2,3 → Layer 4 (Building Key Lemmas)
LEMMA_BOUNDED_REPRESENTATIONS → LEMMA_DENSITY_THRESHOLD
LEMMA_SUM_PAIRS → LEMMA_DENSITY_THRESHOLD
LEMMA_SUPPORT_SIZE → LEMMA_DENSITY_THRESHOLD
LEMMA_GROWTH_IMPLIES_SMALL → PROP_III

# Layer 4 → Layer 5 (Key Lemmas → Propositions)
LEMMA_UNIFORM_BOUND → PROP_I
LEMMA_DENSITY_THRESHOLD → PROP_I

# Layer 5 → Layer 4 (Inter-proposition dependencies)
PROP_I → LEMMA_CONTRADICTION_FORM
PROP_III → LEMMA_CONTRADICTION_FORM

# Layer 4,5 → Layer 6 (Building Contradiction)
PROP_I → PROP_CONTRADICTION
PROP_II → PROP_CONTRADICTION
PROP_III → PROP_CONTRADICTION
LEMMA_CONTRADICTION_FORM → PROP_CONTRADICTION

# Layer 6 → Layer 7 (Contradiction → Theorem)
PROP_CONTRADICTION → MAIN_THEOREM
```

---

## Visual DAG Representation

```
                    LAYER 7: ROOT
                    ┌─────────────────────────────────────────┐
                    │           MAIN_THEOREM                  │
                    │  limsup (1_A * 1_A)(n) = ∞              │
                    └─────────────────────────────────────────┘
                                        ▲
                                        │ proves
                    LAYER 6: CONTRADICTION
                    ┌─────────────────────────────────────────┐
                    │         PROP_CONTRADICTION              │
                    │     "Assumption leads to contradiction" │
                    └─────────────────────────────────────────┘
                          ▲         ▲         ▲
                          │         │         │
            ┌─────────────┘         │         └─────────────┐
            │ implies               │ contradicts          │ shows
            │                       │                      │
    LAYER 5: PROPOSITIONS    LAYER 5: HYPOTHESIS    LAYER 5: PROPOSITION
    ┌─────────────────┐      ┌─────────────────┐    ┌─────────────────┐
    │     PROP_I      │      │     PROP_II     │    │    PROP_III     │
    │ limsup < ∞ ⇒    │      │ |A| ≫ N^½/g(N)  │    │ N^½/g(N)=o(N^½) │
    │ |A| ≫ N^(1/2)   │      │                 │    │                 │
    └─────────────────┘      └─────────────────┘    └─────────────────┘
              ▲                                             ▲
              │                                             │
    ┌─────────┴─────────┐                                   │
    │                   │                                   │
    ▼                   ▼                                   │
LAYER 4: KEY LEMMAS                              ┌─────────┴─────────┐
┌───────────────────┐  ┌───────────────────────┐ │                   │
│LEMMMA_DENSITY_    │  │ LEMMA_CONTRADICTION_  │ │                   │
│THRESHOLD          │  │ FORM                  │ │                   │
│"O(1) reps ⇒       │  │ "≫N^½ and ≫N^½/g(N)   │◀┘                   │
│ |A| ≫ N^(1/2)"    │  │  are incompatible"    │                     │
└───────────────────┘  └───────────────────────┘
          ▲
          │
    ┌─────┴─────┬─────────────┐
    │           │             │
    ▼           ▼             ▼
LAYER 3: INTERMEDIATE LEMMAS
┌───────────────────┐ ┌───────────────────┐ ┌───────────────────┐
│ LEMMA_BOUNDED_    │ │ LEMMA_UNIFORM_    │ │ LEMMA_MAX_        │
│ REPRESENTATIONS   │ │ BOUND             │ │ CONVOLUTION       │
│ "≤M reps each n"  │ │ "limsup<∞ ⇒ ≤M"   │ │ "max ≥ |A|²/2N"   │
└───────────────────┘ └───────────────────┘ └───────────────────┘
          ▲                   ▲                     ▲
          │                   │          ┌──────────┼──────────┐
          │                   │          │          │          │
    ┌─────┴─────┐       ┌─────┴─────┐    │          │          │
    │           │       │           │    │          │          │
    ▼           ▼       ▼           ▼    ▼          ▼          ▼
LAYER 2: BASIC LEMMAS
┌───────────┐ ┌───────────┐ ┌───────────┐ ┌───────────┐ ┌───────────┐
│LEMMA_     │ │LEMMA_     │ │LEMMA_     │ │LEMMA_     │ │LEMMA_     │
│LIMSUP_    │ │SUM_PAIRS  │ │SUPPORT_   │ │MAX_       │ │GROWTH_    │
│FINITE     │ │           │ │SIZE       │ │AVERAGE    │ │IMPLIES_   │
└───────────┘ └───────────┘ └───────────┘ └───────────┘ └───────────┘
      ▲             ▲             ▲             ▲             ▲
      │             │             │             │             │
      └──────┬──────┴──────┬──────┴──────┬──────┴──────┬──────┘
             │             │             │             │
             ▼             ▼             ▼             ▼
LAYER 1: DEFINITIONS                         LAYER 0: AXIOMS
┌───────────────────┐ ┌───────────────────┐ ┌───────────────────────┐
│ DEF_LIMSUP        │ │ DEF_CONVOLUTION   │ │ AXIOM_REAL_ANALYSIS   │
│ DEF_SUMSET        │ │                   │ │ AXIOM_SET_THEORY      │
│                   │ │                   │ │ AXIOM_PIGEONHOLE      │
└───────────────────┘ └───────────────────┘ └───────────────────────┘
```

---

## Proof Path (Critical Path)

The shortest path from axioms to theorem:

```
AXIOM_REAL_ANALYSIS
        ↓
    DEF_LIMSUP
        ↓
LEMMA_LIMSUP_FINITE
        ↓
LEMMA_UNIFORM_BOUND
        ↓
LEMMA_BOUNDED_REPRESENTATIONS
        ↓
  [DEF_CONVOLUTION]
        ↓
LEMMA_SUM_PAIRS
        ↓
  [AXIOM_PIGEONHOLE]
        ↓
LEMMA_DENSITY_THRESHOLD
        ↓
      PROP_I
        ↓
LEMMA_CONTRADICTION_FORM  ←── PROP_III ←── LEMMA_GROWTH_IMPLIES_SMALL
        ↓                           ↑
  PROP_CONTRADICTION                │
        ↓                           │
   MAIN_THEOREM        ←─── PROP_II (hypothesis)
```

---

## Dependency Matrix

| Vertex | Depends On (incoming edges) |
|--------|---------------------------|
| MAIN_THEOREM | PROP_CONTRADICTION |
| PROP_CONTRADICTION | PROP_I, PROP_II, PROP_III, LEMMA_CONTRADICTION_FORM |
| PROP_I | LEMMA_UNIFORM_BOUND, LEMMA_DENSITY_THRESHOLD |
| PROP_II | (hypothesis - no dependencies) |
| PROP_III | LEMMA_GROWTH_IMPLIES_SMALL |
| LEMMA_DENSITY_THRESHOLD | LEMMA_BOUNDED_REPRESENTATIONS, LEMMA_SUM_PAIRS, LEMMA_SUPPORT_SIZE, AXIOM_PIGEONHOLE |
| LEMMA_CONTRADICTION_FORM | PROP_I, PROP_III |
| LEMMA_UNIFORM_BOUND | LEMMA_LIMSUP_FINITE |
| LEMMA_BOUNDED_REPRESENTATIONS | LEMMA_UNIFORM_BOUND, DEF_CONVOLUTION |
| LEMMA_MAX_CONVOLUTION | LEMMA_MAX_AVERAGE, LEMMA_SUM_PAIRS, LEMMA_SUPPORT_SIZE |
| LEMMA_SUM_PAIRS | LEMMA_PAIRS_BOUND, DEF_CONVOLUTION, AXIOM_SET_THEORY |
| LEMMA_LIMSUP_FINITE | DEF_LIMSUP |
| LEMMA_SUPPORT_SIZE | DEF_SUMSET, AXIOM_SET_THEORY |
| LEMMA_GROWTH_IMPLIES_SMALL | AXIOM_REAL_ANALYSIS |
| LEMMA_PAIRS_BOUND | (elementary) |
| LEMMA_MAX_AVERAGE | (elementary) |

---

## Statistics

- **Total Vertices**: 22
- **Total Edges**: 30
- **Average In-Degree**: 1.36
- **Average Out-Degree**: 1.36
- **Max In-Degree**: 4 (PROP_CONTRADICTION, LEMMA_DENSITY_THRESHOLD)
- **Max Out-Degree**: 4 (AXIOM_SET_THEORY)
- **Longest Path**: 7 (AXIOM → DEF → LEMMA → LEMMA → PROP → PROP → THEOREM)
- **Critical Vertices**: LEMMA_DENSITY_THRESHOLD, PROP_CONTRADICTION

---

## JSON Format

See `lemma_dag.json` for machine-readable format.
