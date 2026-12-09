module

public import TCC4.M5_LateAndCleanup.ConflictCleanup
public import TCC4.M5_LateAndCleanup.GlueTotalColoring

@[expose] public section

/-!
# M5: Conflict Pseudoforest Cleanup, Late-Row Permutation LLL, Weak Peeling, Parity Trimming, and Glue

Exports `TCC4.M5.m5_proof : TCC4.M5Stmt` combining:
- `m5_part1`: Conflict pseudoforest cleanup (`ConflictCleanup.lean`),
- `m5_part2`: Late-row square boards (`PermutationLLL.lean`, `LateBoards.lean`),
  weak-vertex Hall peeling (`WeakPeeling.lean`), `p`-batch Hall parity trimming
  (`ParityTrimming.lean`), and global total-coloring glue (`GlueTotalColoring.lean`).
-/

namespace TCC4.M5

/-- Proof of the `M5` worker contract (`TCC4.M5Stmt`). -/
theorem m5_proof : TCC4.M5Stmt :=
  ⟨m5_part1, m5_part2⟩

end TCC4.M5
