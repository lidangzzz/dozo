import itertools
import math
from collections import defaultdict

def is_regular_induced_subgraph(adj, vertices):
    """Check if the given vertices form a regular induced subgraph."""
    if len(vertices) <= 1:
        return True
    degrees = []
    for v in vertices:
        deg = sum(1 for u in vertices if u != v and adj[v][u])
        degrees.append(deg)
    return len(set(degrees)) == 1

def max_regular_induced_subgraph_size(adj, n):
    """Find the size of the largest regular induced subgraph."""
    best = 1
    for size in range(n, 0, -1):
        if size <= best:
            break
        found = False
        for subset in itertools.combinations(range(n), size):
            if is_regular_induced_subgraph(adj, subset):
                best = size
                found = True
                break
        if found:
            break
    return best

def compute_F(n):
    """Compute F(n) by checking all graphs on n vertices."""
    num_pairs = n * (n - 1) // 2
    min_max_reg = n
    worst_graph = None
    
    for mask in range(2 ** num_pairs):
        adj = [[False] * n for _ in range(n)]
        pair_idx = 0
        for i in range(n):
            for j in range(i + 1, n):
                if mask & (1 << pair_idx):
                    adj[i][j] = True
                    adj[j][i] = True
                pair_idx += 1
        
        max_reg = max_regular_induced_subgraph_size(adj, n)
        if max_reg < min_max_reg:
            min_max_reg = max_reg
            worst_graph = [row[:] for row in adj]
    
    return min_max_reg, worst_graph

print("Computing F(n) for small n values (brute force)...")
for n in range(1, 8):
    fn, wg = compute_F(n)
    ratio = fn / math.log(n) if n > 1 else float('inf')
    print(f"F({n}) = {fn}, F(n)/log(n) = {ratio:.4f}")
