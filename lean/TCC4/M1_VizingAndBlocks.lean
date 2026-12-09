module

public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks.Vizing
public import TCC4.M1_VizingAndBlocks.RegularCompletion
public import TCC4.M1_VizingAndBlocks.SiteGraph
public import TCC4.M1_VizingAndBlocks.Greedy

@[expose] public section

/-!
# M1: Vizing's Theorem, Regular Completion, Dense Blocks, Exterior Balancing, and Greedy Coloring

Top-level export of `TCC4.M1.m1_proof : TCC4.M1Stmt` combining:
1. `Vizing.lean`: Vizing's theorem on `SimpleGraph (Fin N)` via fan shifting and Kempe chains.
2. `RegularCompletion.lean`: Regular seed completion by doubling, preserving `neighborhoodEdgeCount`
   at every copy and Class 1 (`c < d`).
3. `ReedBlocks.lean`, `ExteriorBalancing.lean`, `BlockRows.lean`, `SiteGraph.lean`:
   Reed dense-neighborhood decomposition, balanced exterior edge coloring (`≤ |∂D_i|/d + 2`),
   complement-matching block row partition, site graph `H`/`H_o` with heavy cliques, degree bounds,
   and the ordinary pilot list-gain dichotomy.
4. `Greedy.lean`: Greedy zero-load proper vertex coloring for `q ≥ 2 * Δ + 1`.
-/

namespace TCC4.M1

/-- Complete proof of the `M1` contract (`TCC4.M1Stmt`). -/
theorem m1_proof : TCC4.M1Stmt :=
  ⟨vizing_edge_coloring,
   regular_seed_completion,
   SiteGraph.build_dense_decomposition,
   greedy_zero_load_coloring⟩

end TCC4.M1
