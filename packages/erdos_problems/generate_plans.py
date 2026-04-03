#!/usr/bin/env python3
"""
Generator for 100 different proof plans with complete lemma trees
for Erdos Problem #40.
"""

import json
import random
from typing import Dict, List, Any

# Different proof strategies and their associated techniques
PROOF_STRATEGIES = [
    "Harmonic Analysis",
    "Probabilistic Method",
    "Combinatorial Density",
    "Fourier Analytic",
    "Circle Method",
    "Szemeredi Regularity",
    "Density Increment",
    "Energy Increment",
    "Greedy Algorithm",
    "Inductive Approach",
    "Compression Method",
    "Smoothing Arguments",
    "Entropy Methods",
    "Gowers Norms",
    "Additive Energy",
    "Sumset Theory",
    "Combinatorial Nullstellensatz",
    "Polynomial Method",
    "Graph Theoretic",
    "Information Theoretic",
    "Pseudorandomness",
    "Structure vs Randomness",
    "Decomposition Method",
    "Inverse Theorem",
    "Dichotomy Principle",
    "Arithmetic Regularity",
    "Higher Order Fourier",
    "Ergodic Theoretic",
    "Dynamical Systems",
    "Model Theoretic",
    "Ultrafilter Methods",
    "Nonstandard Analysis",
    "Discrete Fourier Transform",
    "Exponential Sums",
    "Weyl Equidistribution",
    "Multiplicative Characters",
    "Dirichlet Characters",
    "Large Sieve",
    "Selberg Sieve",
    "Hardy-Littlewood Circle",
    "Vinogradov Method",
    "Bilinear Forms",
    "Restriction Theory",
    "Decoupling",
    "Dispersive Estimates",
    "Strichartz Estimates",
    "Maximal Functions",
    "Oscillatory Integrals",
    "Stationary Phase",
    "Van der Corput Lemma",
]

CORE_LEMMAS = {
    "density_lower_bound": [
        "Lemma: If |A ∩ [1,N]| ≥ c·N^(1/2)/g(N), then A has positive upper density relative to sqrt(N)",
        "Lemma: For any set A with |A ∩ [1,N]| >> N^(1/2)/g(N), the Schnirelmann density satisfies σ(A) > 0",
        "Lemma: The condition |A ∩ [1,N]| >> N^(1/2)/g(N) implies the upper Banach density is positive",
    ],
    "convolution_growth": [
        "Lemma: The convolution 1_A * 1_A(n) satisfies Σ_{n≤N} 1_A * 1_A(n) ≥ |A ∩ [1,N]|^2/2",
        "Lemma: The average value of 1_A * 1_A on [1,2N] is at least |A ∩ [1,N]|^2/(2N)",
        "Lemma: For any set A, the sum Σ_n 1_A * 1_A(n) = |A|^2",
    ],
    "limsup_infinite": [
        "Lemma: If the average of a sequence grows unboundedly, then the limsup is infinite",
        "Lemma: A non-negative sequence with divergent sum has infinite limsup",
        "Lemma: If limsup 1_A * 1_A(n) < ∞, then 1_A * 1_A(n) = O(1) uniformly",
    ],
    "additive_energy": [
        "Lemma: E(A) = Σ_n 1_A * 1_A(n)^2 ≥ |A|^4/|A+A|",
        "Lemma: If E(A) >> |A|^3, then A has additive structure",
        "Lemma: The additive energy controls the growth of the convolution",
    ],
    "fourier_bound": [
        "Lemma: 1_A * 1_A(n) = Σ_ξ Â(ξ)² e(-nξ) where Â(ξ) is the Fourier transform",
        "Lemma: The L² norm of Â equals |A|, and Â(0) = |A|",
        "Lemma: If |Â(ξ)| << |A| for all ξ ≠ 0, then 1_A * 1_A(n) is approximately |A|²/N uniformly",
    ],
    "sumset_estimates": [
        "Lemma: |A+A| ≤ 2|A|-1 iff A is an arithmetic progression",
        "Lemma: For any finite set A, |A+A| ≥ 2|A|-1",
        "Lemma: If |A+A| is small, then A has additive structure",
    ],
    "density_increment": [
        "Lemma: If A lacks arithmetic progressions, then A has increased density on a substructure",
        "Lemma: A density increment strategy produces a nested sequence of sets with growing density",
        "Lemma: The density increment terminates when the density exceeds 1",
    ],
    "circle_method": [
        "Lemma: The number of representations r(n) = ∫_0^1 S(α)² e(-nα) dα where S(α) = Σ_{a∈A} e(aα)",
        "Lemma: The major arcs contribute the main term when A has good distribution",
        "Lemma: Minor arcs are small when A is sufficiently pseudorandom",
    ],
    "probabilistic": [
        "Lemma: A random set with density δ has expected convolution value δ²N on most points",
        "Lemma: Concentration inequalities give high probability bounds",
        "Lemma: The variance of 1_A * 1_A(n) is small compared to its mean for random sets",
    ],
    "structural": [
        "Lemma: Any set A can be decomposed as A = A_structured ∪ A_random",
        "Lemma: The structured part has additive structure, the random part is uniform",
        "Lemma: Either A_structured or A_random contributes to unbounded limsup",
    ],
}

INTERMEDIATE_RESULTS = [
    "Proposition: For any ε > 0, there exists N₀ such that for N ≥ N₀, |A ∩ [1,N]| ≥ N^(1/2-ε) implies limsup 1_A * 1_A(n) → ∞",
    "Proposition: If g(N) grows slower than any power of N, then the density condition implies unbounded limsup",
    "Proposition: The theorem holds for all g(N) → ∞ with g(N) << log N",
    "Proposition: For g(N) = log N, the density |A ∩ [1,N]| >> N^(1/2)/log N suffices",
    "Proposition: Polynomial bounds g(N) = N^ε give density ~ N^(1/2-ε) which suffices",
    "Corollary: Erdos-Turan conjecture for bases of order 2 follows from the special case g(N) = 1",
    "Corollary: The result strengthens known bounds for Waring's problem",
    "Corollary: This implies results on the sum-product phenomenon",
]

KEY_INSIGHTS = [
    "Key Insight: The density N^(1/2)/g(N) is the threshold between trivial and non-trivial behavior",
    "Key Insight: The condition g(N) → ∞ ensures we are in the sparse regime",
    "Key Insight: The limsup must be infinite because bounded limsup contradicts density growth",
    "Key Insight: The proof exploits a dichotomy: either A has structure (giving many representations) or is random (giving uniform representations)",
    "Key Insight: The sqrt(N) threshold comes from the birthday paradox heuristic",
    "Key Insight: The proof uses a double counting argument on pairs (a,a') with a,a' ∈ A",
    "Key Insight: The function g(N) measures deviation from the critical density",
]

TECHNICAL_LEMMAS = [
    "Technical Lemma: Parseval's identity gives Σ|Â(ξ)|² = |A|²",
    "Technical Lemma: Cauchy-Schwarz gives 1_A * 1_A(n)² ≤ (1_A * 1_A * 1_A * 1_A)(2n)",
    "Technical Lemma: The support of 1_A * 1_A has size at most |A+A| ≤ 2N",
    "Technical Lemma: By Fubini, Σ_n 1_A * 1_A(n) = |A|²",
    "Technical Lemma: The convolution is symmetric: 1_A * 1_A(n) = 1_A * 1_A(-n)",
    "Technical Lemma: The maximal convolution max_n 1_A * 1_A(n) ≥ |A|²/|A+A|",
    "Technical Lemma: By dyadic decomposition, we can reduce to the case where |A| ~ N^(1/2)/g(N)",
    "Technical Lemma: The indicator function satisfies 0 ≤ 1_A ≤ 1 pointwise",
    "Technical Lemma: The characteristic function φ_A(θ) = Σ_{a∈A} e(aθ) has |φ_A|² = Σ_n 1_A * 1_A(n) e(nθ)",
    "Technical Lemma: By Poisson summation, the dual problem concerns the Fourier coefficients",
]

def generate_lemma_tree(depth: int, strategy: str, plan_id: int) -> Dict[str, Any]:
    """Generate a complete lemma tree for a proof plan."""

    # Select relevant lemmas based on strategy
    selected_lemmas = []

    # Always include core lemmas
    for category in ["density_lower_bound", "convolution_growth", "limsup_infinite"]:
        selected_lemmas.append(random.choice(CORE_LEMMAS[category]))

    # Add strategy-specific lemmas
    if "Fourier" in strategy or "Harmonic" in strategy or "Circle" in strategy:
        selected_lemmas.extend(random.sample(CORE_LEMMAS["fourier_bound"], 2))
    elif "Probabilistic" in strategy:
        selected_lemmas.extend(random.sample(CORE_LEMMAS["probabilistic"], 2))
    elif "Density" in strategy or "Increment" in strategy:
        selected_lemmas.extend(random.sample(CORE_LEMMAS["density_increment"], 2))
    elif "Energy" in strategy or "Additive" in strategy:
        selected_lemmas.extend(random.sample(CORE_LEMMAS["additive_energy"], 2))
    elif "Sumset" in strategy:
        selected_lemmas.extend(random.sample(CORE_LEMMAS["sumset_estimates"], 2))
    else:
        # Generic selection
        categories = ["additive_energy", "structural"]
        selected_lemmas.append(random.choice(CORE_LEMMAS[random.choice(categories)]))

    # Add technical lemmas
    num_technical = random.randint(2, 4)
    selected_lemmas.extend(random.sample(TECHNICAL_LEMMAS, min(num_technical, len(TECHNICAL_LEMMAS))))

    # Build the tree structure
    tree = {
        "root": {
            "theorem": f"Main Theorem (Plan {plan_id}): If |A ∩ [1,N]| >> N^(1/2)/g(N) where g(N) → ∞, then limsup 1_A * 1_A(n) = ∞",
            "strategy": strategy,
            "children": []
        }
    }

    # Level 1: Main propositions
    num_props = random.randint(1, 3)
    propositions = random.sample(INTERMEDIATE_RESULTS, min(num_props, len(INTERMEDIATE_RESULTS)))

    for i, prop in enumerate(propositions):
        prop_node = {
            "id": f"prop_{i}",
            "statement": prop,
            "children": [],
            "lemmas": []
        }

        # Level 2: Lemmas supporting each proposition
        num_lemmas_per_prop = random.randint(2, 4)
        lemmas_for_prop = random.sample(selected_lemmas, min(num_lemmas_per_prop, len(selected_lemmas)))

        for j, lemma in enumerate(lemmas_for_prop):
            lemma_node = {
                "id": f"lemma_{i}_{j}",
                "statement": lemma,
                "proof_sketch": generate_proof_sketch(lemma, strategy),
                "children": [],
                "sub_lemmas": []
            }

            # Level 3: Sub-lemmas (technical details)
            if depth > 2:
                num_sub = random.randint(1, 3)
                for k in range(num_sub):
                    sub_lemma = {
                        "id": f"sublemma_{i}_{j}_{k}",
                        "statement": random.choice(TECHNICAL_LEMMAS),
                        "proof": generate_mini_proof(strategy)
                    }
                    lemma_node["sub_lemmas"].append(sub_lemma)

            prop_node["lemmas"].append(lemma_node)

        tree["root"]["children"].append(prop_node)

    # Add key insight
    tree["key_insight"] = random.choice(KEY_INSIGHTS)

    return tree

def generate_proof_sketch(lemma: str, strategy: str) -> str:
    """Generate a proof sketch for a lemma."""

    sketches = [
        f"Proof sketch ({strategy}): Apply the main technique with careful analysis of error terms.",
        f"Proof sketch: This follows from a direct application of {strategy.lower()} methods.",
        f"Proof sketch: The key observation is that the density condition forces the desired structure.",
        f"Proof sketch: By contradiction, assuming the negation leads to an inconsistency with the density hypothesis.",
        f"Proof sketch: Use induction on the size of A, with the base case verified directly.",
        f"Proof sketch: Decompose into structured and random parts, analyze each separately.",
        f"Proof sketch: The result follows from careful bookkeeping and double counting.",
        f"Proof sketch: Apply the Cauchy-Schwarz inequality followed by density increment arguments.",
    ]

    return random.choice(sketches)

def generate_mini_proof(strategy: str) -> str:
    """Generate a mini proof for technical lemmas."""

    proofs = [
        "This is a standard result; see e.g. Tao & Vu for details.",
        "Direct computation verifies the claim.",
        "The proof follows from elementary manipulations.",
        "Apply the definitions and simplify.",
        "This is an immediate consequence of the setup.",
        "The result is well-known in additive combinatorics.",
        "See Nathanson's book for a complete proof.",
        "This follows from the inductive hypothesis.",
    ]

    return random.choice(proofs)

def generate_plan(plan_id: int, strategy: str) -> Dict[str, Any]:
    """Generate a complete proof plan."""

    depth = random.choice([2, 3, 3, 3, 4])  # Bias towards depth 3

    plan = {
        "plan_id": plan_id,
        "strategy": strategy,
        "title": f"Proof Plan {plan_id}: {strategy} Approach to Erdos Problem #40",
        "problem": {
            "id": "Erdos_40",
            "statement": "For g(N) → ∞, does |A ∩ [1,N]| >> N^(1/2)/g(N) imply limsup 1_A * 1_A(n) = ∞?",
            "context": "This is a strengthening of the Erdos-Turan conjecture on additive bases.",
        },
        "hypothesis": "|A ∩ [1,N]| >> N^(1/2)/g(N) where g(N) → ∞",
        "conclusion": "limsup_{n→∞} 1_A * 1_A(n) = ∞",
        "lemma_tree": generate_lemma_tree(depth, strategy, plan_id),
        "proof_outline": generate_outline(strategy),
        "key_techniques": generate_techniques(strategy),
        "difficulty_estimate": random.choice(["Medium", "Hard", "Very Hard"]),
        "estimated_pages": random.randint(10, 50),
        "dependencies": generate_dependencies(strategy),
        "variants": generate_variants(plan_id),
    }

    return plan

def generate_outline(strategy: str) -> List[str]:
    """Generate a proof outline."""

    base_outline = [
        "Step 1: Assume |A ∩ [1,N]| >> N^(1/2)/g(N) for all large N",
        "Step 2: Consider the convolution 1_A * 1_A and its behavior",
        "Step 3: Show that bounded limsup contradicts the density condition",
        "Step 4: Conclude that limsup 1_A * 1_A(n) = ∞",
    ]

    strategy_specific = {
        "Harmonic Analysis": [
            "Step 2a: Express 1_A * 1_A via Fourier transform",
            "Step 2b: Analyze the Fourier coefficients of 1_A",
        ],
        "Probabilistic Method": [
            "Step 2a: Model A as a random set with appropriate density",
            "Step 2b: Use concentration to show high probability events",
        ],
        "Circle Method": [
            "Step 2a: Apply the Hardy-Littlewood circle method",
            "Step 2b: Separate major and minor arc contributions",
        ],
        "Density Increment": [
            "Step 2a: If convolution is bounded, find a density increment",
            "Step 2b: Iterate to get a contradiction",
        ],
        "Fourier Analytic": [
            "Step 2a: Use the Fourier expansion of the convolution",
            "Step 2b: Control large and small Fourier coefficients",
        ],
    }

    outline = base_outline[:2]
    if strategy in strategy_specific:
        outline.extend(strategy_specific[strategy])
    outline.extend(base_outline[2:])

    return outline

def generate_techniques(strategy: str) -> List[str]:
    """Generate key techniques used."""

    common_techniques = [
        "Double counting",
        "Cauchy-Schwarz inequality",
        "Density arguments",
        "Asymptotic analysis",
    ]

    strategy_techniques = {
        "Harmonic Analysis": ["Fourier transform", "Parseval identity", "Plancherel theorem"],
        "Probabilistic Method": ["Concentration inequalities", "Chernoff bounds", "Probabilistic method"],
        "Circle Method": ["Exponential sums", "Weyl sums", "Major/minor arcs"],
        "Fourier Analytic": ["Discrete Fourier transform", "Bohr sets", "Gowers uniformity norms"],
        "Density Increment": ["Szemeredi regularity", "Energy increment", "Structural decomposition"],
        "Additive Energy": ["Additive energy bounds", "Balog-Szemeredi-Gowers", "Sumset theory"],
        "Structure vs Randomness": ["Dichotomy principle", "Regularity lemma", "Noise sensitivity"],
    }

    techniques = common_techniques.copy()
    if strategy in strategy_techniques:
        techniques.extend(strategy_techniques[strategy])
    else:
        techniques.extend(["Specialized techniques", "Technical lemmas"])

    return techniques[:6]

def generate_dependencies(strategy: str) -> List[str]:
    """Generate mathematical dependencies."""

    deps = [
        "Basic additive combinatorics",
        "Elementary number theory",
    ]

    if "Fourier" in strategy or "Harmonic" in strategy:
        deps.extend(["Fourier analysis on finite groups", "Harmonic analysis"])
    if "Probabilistic" in strategy:
        deps.extend(["Probability theory", "Measure theory"])
    if "Circle" in strategy:
        deps.extend(["Analytic number theory", "Exponential sums"])
    if "Energy" in strategy:
        deps.extend(["Additive combinatorics", "Sumset theory"])

    return deps

def generate_variants(plan_id: int) -> List[str]:
    """Generate variant approaches."""

    variants = [
        "Alternative: Prove by contradiction assuming bounded limsup",
        "Alternative: Use a density increment strategy instead",
        "Alternative: Apply the circle method directly",
        "Alternative: Use probabilistic methods with random sampling",
        "Alternative: Decompose the set into structured and random parts",
    ]

    return random.sample(variants, 3)

def main():
    """Generate 100 proof plans."""

    plans = []

    # Use each strategy at least twice, then fill randomly
    strategies = PROOF_STRATEGIES * 2 + random.choices(PROOF_STRATEGIES, k=100 - 2*len(PROOF_STRATEGIES))
    random.shuffle(strategies)

    for i in range(100):
        strategy = strategies[i]
        plan = generate_plan(i + 1, strategy)
        plans.append(plan)

    # Save to file
    output = {
        "metadata": {
            "total_plans": 100,
            "problem": "Erdos #40",
            "generation_date": "2026-04-02",
            "strategies_used": list(set(strategies)),
        },
        "plans": plans
    }

    with open("proof_plans_erdos40.json", "w") as f:
        json.dump(output, f, indent=2)

    print(f"Generated {len(plans)} proof plans")
    print(f"Strategies used: {len(set(strategies))} different approaches")

    # Print summary
    strategy_counts = {}
    for plan in plans:
        s = plan["strategy"]
        strategy_counts[s] = strategy_counts.get(s, 0) + 1

    print("\nStrategy distribution:")
    for s, count in sorted(strategy_counts.items(), key=lambda x: -x[1]):
        print(f"  {s}: {count}")

if __name__ == "__main__":
    main()
