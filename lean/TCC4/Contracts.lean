module

public import TCC4.SpecGate
public import TCC4.Params
public import TCC4.ProbTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Shared Combinatorial Contracts and End-to-End Assembly (`M1`..`M6`)

This module defines all shared data structures and the six strictly file-disjoint
worker contracts (`M1Stmt`..`M6Stmt`), and proves end-to-end that
combining `M1Stmt`..`M6Stmt` yields all four main theorems of
*Total coloring with three colors above the chromatic index*:
- `theorem1_of_contracts` (`TotalColoringFinStmt`)
- `theorem2a_of_contracts` (`PrescribedSeedSparseFinStmt`)
- `theorem2b_of_contracts` (`PrescribedSeedSurplusFinStmt`)
- `corollary2_of_contracts` (`PrescribedSeedCorollaryFinStmt`)
-/

namespace TCC4

open scoped BigOperators
open TCC4.SpecGate TCC4.ProbTools

/-! ### 1. Basic Graph Helpers -/

/-- Number of nonadjacent unordered pairs inside the open neighborhood `N_G(v)`. -/
noncomputable def neighborhoodNonedgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Sym2 V =>
    ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v u).card

/-- Canonical deterministic partition of `Fin n` into `B` bins differing in size by at most `1`. -/
noncomputable def binOf (p : TCC4Params) (q : ℕ) (c : Fin (p.mainN q)) : Fin p.B :=
  ⟨c.1 % p.B, Nat.mod_lt c.1 p.B_pos⟩

/-- The `k`-th color bin `Q_k ⊆ Fin (p.mainN q)`. -/
noncomputable def colorBin (p : TCC4Params) (q : ℕ) (k : Fin p.B) : Finset (Fin (p.mainN q)) :=
  Finset.univ.filter fun c => binOf p q c = k

/-- Size `m_k = |Q_k|` of the `k`-th color bin. -/
noncomputable def binSize (p : TCC4Params) (q : ℕ) (k : Fin p.B) : ℕ :=
  (colorBin p q k).card

/-- Induced subgraph embedding of `(G, φ)` into a `d`-regular seeded graph `(G*, φ*)`. -/
structure RegularSeedEmbedding {N d q₀ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q₀) (q : ℕ) where
  hq_le : q₀ ≤ q
  Nstar : ℕ
  Gstar : SimpleGraph (Fin Nstar)
  decAdj : DecidableRel Gstar.Adj
  hreg : ∀ v : Fin Nstar, @SimpleGraph.degree _ Gstar v (by classical infer_instance) = d
  φstar : Gstar.edgeSet → Fin q
  hφstar : IsProperEdgeColoring Gstar q φstar
  ι : Fin N ↪ Fin Nstar
  hadj : ∀ u v : Fin N, Gstar.Adj (ι u) (ι v) ↔ G.Adj u v
  hseed : ∀ (u v : Fin N) (h : G.Adj u v),
    φstar ⟨s(ι u, ι v), Gstar.mem_edgeSet.2 ((hadj u v).2 h)⟩ =
      Fin.castLE hq_le (φ ⟨s(u, v), G.mem_edgeSet.2 h⟩)
  hnbhd_all : ∀ w : Fin Nstar, ∃ v : Fin N,
    @neighborhoodEdgeCount _ _ Gstar decAdj w = neighborhoodEdgeCount G v
  hclass1 : (∀ e : G.edgeSet, (φ e).1 < d) → (∀ e : Gstar.edgeSet, (φstar e).1 < d)

attribute [instance] RegularSeedEmbedding.decAdj

/-! ### 2. Unified Site Graph Setup (Covering Theorem 1 & Theorem 2) -/

/-- Unified site-graph and exterior-seed structure shared across `M1`, `M2`, `M3`, `M4`.
For Theorem 2, `numBlocks = 0` and `numEarly = 0` (`S = univ`, `H = H_o = G`).
For Theorem 1, `M1` constructs this from the Reed dense-neighborhood decomposition
and balanced exterior edge coloring. -/
structure SiteSetup (p : TCC4Params) where
  N : ℕ
  d : ℕ
  q : ℕ
  G : SimpleGraph (Fin N)
  decG : DecidableRel G.Adj
  hd_pos : 0 < d
  hq_lo : d + 1 ≤ q
  hq_hi : q ≤ 2 * d
  hreg : ∀ v : Fin N, @SimpleGraph.degree _ G v (by classical infer_instance) = d
  /-- Exterior proper edge coloring (`some c` on exterior edges, `none` on internal block edges). -/
  φ_ext : G.edgeSet → Option (Fin q)
  hφ_ext : ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ w : Fin N, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N))) →
    ∀ c : Fin q, φ_ext e₁ = some c → φ_ext e₂ ≠ some c
  /-- Ordinary vertex set `S ⊆ Fin N`. -/
  S : Finset (Fin N)
  /-- Dense blocks `D_i` (`numBlocks = 0` for Theorem 2). -/
  numBlocks : ℕ
  blockVerts : Fin numBlocks → Finset (Fin N)
  hblocks_disj : Pairwise fun i j => Disjoint (blockVerts i) (blockVerts j)
  hS_disj : ∀ i, Disjoint S (blockVerts i)
  hcover : ∀ v : Fin N, v ∈ S ∨ ∃ i, v ∈ blockVerts i
  /-- `φ_ext` colors precisely the exterior edges (edges not internal to any single block). -/
  hφ_ext_dom : ∀ e : G.edgeSet,
    (φ_ext e).isNone ↔ ∃ i : Fin numBlocks, ∀ u ∈ (e : Sym2 (Fin N)), u ∈ blockVerts i
  /-- Early rows `E` (`numEarly = 0` for Theorem 2). -/
  numEarly : ℕ
  earlyBlock : Fin numEarly → Fin numBlocks
  earlyMembers : Fin numEarly → Finset (Fin N)
  hearly_sub : ∀ e, earlyMembers e ⊆ blockVerts (earlyBlock e)
  hearly_card_lo : ∀ e, 1 ≤ (earlyMembers e).card
  hearly_card_hi : ∀ e, (earlyMembers e).card ≤ 2
  hearly_disj : Pairwise fun e₁ e₂ => Disjoint (earlyMembers e₁) (earlyMembers e₂)
  hearly_indep : ∀ e, ∀ u ∈ earlyMembers e, ∀ v ∈ earlyMembers e, ¬ G.Adj u v
  /-- Site graph `H` on `S ⊕ E`. -/
  H : SimpleGraph ({v : Fin N // v ∈ S} ⊕ Fin numEarly)
  decH : DecidableRel H.Adj
  hH_real : ∀ x y : {v : Fin N // v ∈ S} ⊕ Fin numEarly, x ≠ y →
    (∃ u ∈ (match x with | .inl v => ({v.1} : Finset (Fin N)) | .inr e => earlyMembers e),
     ∃ w ∈ (match y with | .inl v => ({v.1} : Finset (Fin N)) | .inr e => earlyMembers e),
       G.Adj u w) → H.Adj x y
  hH_early_clique : ∀ e₁ e₂ : Fin numEarly, e₁ ≠ e₂ →
    earlyBlock e₁ = earlyBlock e₂ → H.Adj (.inr e₁) (.inr e₂)
  hH_deg_ord : ∀ v : {v : Fin N // v ∈ S},
    @SimpleGraph.degree _ H (.inl v) (by classical infer_instance) ≤ d
  hH_deg_early : ∀ e : Fin numEarly,
    ((@SimpleGraph.degree _ H (.inr e) (by classical infer_instance) : ℕ) : ℝ) ≤ p.D_e * (q : ℝ)
  /-- Exterior seed-color incidence bound on early sites. -/
  hearly_ext_inc : ∀ e : Fin numEarly,
    ((Finset.univ.filter fun c : Fin q =>
      ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
        φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ) ≤
      2 * p.t_e * (q : ℝ)
  /-- Unified pilot list-gain dichotomy on `H_o = H[S]`. -/
  hpilot_gain : ∀ v : {v : Fin N // v ∈ S},
    let Ho : SimpleGraph {v : Fin N // v ∈ S} := H.comap Sum.inl
    ((@SimpleGraph.degree _ Ho v (by classical infer_instance) : ℕ) : ℝ) ≤
      (1 - (199 : ℝ) / 1000 * p.ε₀) * (d : ℝ) ∨
    (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2) ≤
      (@neighborhoodNonedgeCount _ _ _ Ho (by classical infer_instance) v : ℝ) ∨
    2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / (q : ℝ))
  /-- Normalized cut ratios `C_i = |∂D_i| / q²` and block weights `x_i(x)`. -/
  cutRatio : Fin numBlocks → ℝ
  hcut_nonneg : ∀ i, 0 ≤ cutRatio i
  hcut_le : ∀ i, cutRatio i ≤ p.K
  hcut_edges : ∀ i,
    ((G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)).card : ℝ) ≤
      cutRatio i * ((q : ℝ) ^ 2)
  blockWeight : Fin numBlocks → ({v : Fin N // v ∈ S} ⊕ Fin numEarly) → ℝ
  hweight_nonneg : ∀ i x, 0 ≤ blockWeight i x
  hweight_le_U : ∀ i x, blockWeight i x ≤ p.Ustar
  hweight_sum_blocks : ∀ x, ∑ i : Fin numBlocks, blockWeight i x ≤ 1
  hweight_sum_sites : ∀ i, ∑ x, blockWeight i x ≤ cutRatio i * (q : ℝ)
  hweight_zero_own : ∀ i (e : Fin numEarly), earlyBlock e = i → blockWeight i (.inr e) = 0
  hweight_support : ∀ i x, 0 < blockWeight i x →
    ∃ u ∈ (match x with | .inl v => ({v.1} : Finset (Fin N)) | .inr e => earlyMembers e),
      ∃ w ∈ blockVerts i, G.Adj u w
  hheavy_clique : ∀ i, cutRatio i < TCC4Params.κ →
    ∀ x y, x ≠ y → TCC4Params.b < blockWeight i x → TCC4Params.b < blockWeight i y → H.Adj x y
  hblock_card_hi : ∀ i, ((blockVerts i).card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * (q : ℝ)

attribute [instance] SiteSetup.decG SiteSetup.decH

namespace SiteSetup

variable {p : TCC4Params} (s : SiteSetup p)

/-- Type of sites `S ⊕ E`. -/
abbrev Site := {v : Fin s.N // v ∈ s.S} ⊕ Fin s.numEarly

/-- Induced graph `H_o = H[S]` on ordinary vertices. -/
def Ho : SimpleGraph {v : Fin s.N // v ∈ s.S} := s.H.comap Sum.inl

/-- Vertex members of a site (`{v}` for ordinary, `earlyMembers e` for early). -/
def siteMembers : s.Site → Finset (Fin s.N)
  | .inl v => {v.1}
  | .inr e => s.earlyMembers e

/-- Real head reached from vertex `u` via exterior seed color `c`, if any. -/
noncomputable def realHead (u : Fin s.N) (c : Fin s.q) : Option (Fin s.N) := by
  classical
  exact if h : ∃ w : Fin s.N, ∃ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c
    then some (Classical.choose h)
    else none

/-- Head universe: real vertices `Fin s.N` plus private virtual heads for absent `(u, c)`. -/
abbrev Head := Fin s.N ⊕ ({v : Fin s.N // v ∈ s.S} × Fin (p.mainN s.q))

/-- Total target-head map `T_c(u)` (real head if present, private virtual head otherwise). -/
noncomputable def targetHead (u : {v : Fin s.N // v ∈ s.S}) (c : Fin (p.mainN s.q)) : s.Head :=
  match s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
  | some w => .inl w
  | none => .inr (u, c)

/-- Real incoming load at `w` from a partial ordinary coloring `f : {v // v ∈ S} → Option (Fin n)`. -/
noncomputable def partialOrdRealLoad (f : {v : Fin s.N // v ∈ s.S} → Option (Fin (p.mainN s.q)))
    (w : Fin s.N) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
    ∃ c : Fin (p.mainN s.q), f u = some c ∧
      ∃ hadj : s.G.Adj u.1 w,
        s.φ_ext ⟨s(u.1, w), s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le s.q _) c)).card

/-- Real incoming load at `w` from a total site coloring `f : Site → Fin q`. -/
noncomputable def siteRealLoad (f : s.Site → Fin s.q) (w : Fin s.N) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : s.Site =>
    ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (f x)).card

/-- Total incoming sends into block `i` from a total site coloring `f : Site → Fin q`. -/
noncomputable def blockIncomingSends (f : s.Site → Fin s.q) (i : Fin s.numBlocks) : ℕ := by
  classical
  exact ∑ w ∈ s.blockVerts i,
    (Finset.univ.filter fun x : s.Site =>
      ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
        ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (f x)).card

/-- Number of bad columns at block `i` (colors whose colored contributors have weight `> F`). -/
noncomputable def badColumnCount (f : s.Site → Fin s.q) (i : Fin s.numBlocks) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin s.q =>
    TCC4Params.F < ∑ x ∈ Finset.univ.filter (fun x : s.Site => f x = c), s.blockWeight i x).card

end SiteSetup

/-! ### 3. Dense Decomposition Package (Output of `M1`, Input to `M5`) -/

open Classical in
/-- Full dense-block decomposition plus balanced exterior seed for Theorem 1 (`q = d + 1`). -/
structure DenseDecomposition (p : TCC4Params) {N : ℕ} (d : ℕ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (isClass1 : Prop) where
  setup : SiteSetup p
  hN : setup.N = N
  hd : setup.d = d
  hq : setup.q = d + 1
  hG : HEq setup.G G
  hClass1 : isClass1 → ∀ e c, setup.φ_ext e = some c → c.1 < d
  numEmptyRows : Fin setup.numBlocks → ℕ
  hempty_ge : ∀ i, setup.cutRatio i * (setup.q : ℝ) ≤ (numEmptyRows i : ℝ)
  /-- Late vertices of block `i`: block vertices not belonging to any early row of block `i`. -/
  lateVerts : Fin setup.numBlocks → Finset (Fin setup.N)
  hlate_def : ∀ i v, v ∈ lateVerts i ↔
    v ∈ setup.blockVerts i ∧ ∀ e : Fin setup.numEarly, setup.earlyBlock e = i → v ∉ setup.earlyMembers e
  /-- Exact `q`-row partition per block. -/
  hrow_count : ∀ i,
    (Finset.univ.filter fun e : Fin setup.numEarly => setup.earlyBlock e = i).card +
      (lateVerts i).card + numEmptyRows i = setup.q
  /-- Exact block weight formula from late-row adjacencies. -/
  hweight_exact : ∀ i (x : setup.Site),
    (∀ e : Fin setup.numEarly, x = .inr e → setup.earlyBlock e ≠ i) →
    setup.blockWeight i x =
      (((lateVerts i).filter fun w => ∃ u ∈ setup.siteMembers x, setup.G.Adj u w).card : ℝ) /
        (setup.q : ℝ)
  /-- Block size lower bound and internal minimum degree bound. -/
  hblock_card_lo : ∀ i, (setup.q : ℝ) - p.c₀ * (setup.d : ℝ) ≤ ((setup.blockVerts i).card : ℝ)
  hblock_min_deg : ∀ i, ∀ v ∈ setup.blockVerts i,
    (TCC4Params.a - p.c₀) * (setup.d : ℝ) ≤
      (((setup.blockVerts i).filter fun u => setup.G.Adj v u).card : ℝ)
  /-- Early member count bound per block (`≤ 0.051 ζ q`). -/
  hearly_members_le : ∀ i,
    (((setup.blockVerts i \ lateVerts i).card : ℕ) : ℝ) ≤
      (51 : ℝ) / 1000 * p.ζ * (setup.q : ℝ)
  /-- Late-vertex exterior degree bound (`≤ ζ q`). -/
  hlate_ext_deg : ∀ i, ∀ v ∈ lateVerts i,
    (((Finset.univ.filter fun u : Fin setup.N => u ∉ setup.blockVerts i ∧ setup.G.Adj v u).card : ℕ) : ℝ) ≤
      p.ζ * (setup.q : ℝ)
  /-- Interblock cut bound `e(D_i, D \ D_i) ≤ ε₀ q²`. -/
  hinterblock_le : ∀ i,
    ((setup.G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ setup.blockVerts i) ∧
      (∃ v ∈ e, v ∉ setup.blockVerts i ∧ v ∉ setup.S)).card : ℝ) ≤
      p.ε₀ * ((setup.q : ℝ) ^ 2)
  /-- Balanced exterior seed color count `≤ C_i q² / d + 2`. -/
  hbal_color_cut : ∀ i (c : Fin setup.q),
    ((setup.G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ setup.blockVerts i) ∧
      (∃ v ∈ e, v ∉ setup.blockVerts i) ∧
      ∃ h : e ∈ setup.G.edgeSet, setup.φ_ext ⟨e, h⟩ = some c).card : ℝ) ≤
      setup.cutRatio i * ((setup.q : ℝ) ^ 2) / (setup.d : ℝ) + 2

/-! ### 4. Deterministic Stage State (`M2` → `M3` → `M4`) and Site Coloring Output -/

/-- Head capacity value (`0 ↦ 1`, `1 ↦ 2`). -/
def headCapVal (b : Fin 2) : ℕ := b.1 + 1

open Classical in
/-- Deterministic global state at the end of ordinary stage `j` (`0 ≤ j ≤ p.B`).
- `M2` constructs `OrdinaryStageState setup 0` via the equalized pilot + Stage-0 LLL.
- `M3` advances `OrdinaryStageState setup j → OrdinaryStageState setup (j + 1)` via
  the clock enclosure, frozen-list nibble (Lemma 5.2), two-sided occupancy, and Stage-`j` LLL.
- `M4` consumes `OrdinaryStageState setup p.B` to run Early Phase LLL + Reserve counting induction. -/
structure OrdinaryStageState {p : TCC4Params} (s : SiteSetup p) (j : ℕ) where
  hj_le : j ≤ p.B
  /-- Static Stage-0 layout data (preserved across stages `0 .. B`). -/
  ordStage : {v : Fin s.N // v ∈ s.S} → Fin p.B
  earlyStage : Fin s.numEarly → Fin p.B
  cap : s.Head → Fin 2 -- `0 ↦ capacity 1`, `1 ↦ capacity 2`
  V_rem : Finset {v : Fin s.N // v ∈ s.S}
  L_rem : {v : Fin s.N // v ∈ s.S} → Finset (Fin (p.mainN s.q))
  f_pilot : {v : Fin s.N // v ∈ s.S} → Option (Fin (p.mainN s.q))
  pilotBlanks : Finset {v : Fin s.N // v ∈ s.S}
  hpilot_proper : ∀ u v, s.Ho.Adj u v → ∀ c, f_pilot u = some c → f_pilot v ≠ some c
  hpilot_dom : ∀ u c, f_pilot u = some c → u ∉ V_rem
  hpilot_blanks_sub : ∀ u ∈ pilotBlanks, u ∉ V_rem ∧ f_pilot u = none
  hpilot_blanks_cover : ∀ u, u ∉ V_rem → f_pilot u = none → u ∈ pilotBlanks
  hL_rem_def : ∀ v c, c ∈ L_rem v ↔ ∀ u, s.Ho.Adj v u → f_pilot u ≠ some c
  /-- Stage-0 layout guarantees (`eq:credit`, aligned incidences, reserve flags, block weights). -/
  hlist_credit : ∀ v (k : Fin p.B),
    (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ) ≤
      (((L_rem v ∩ colorBin p s.q k).card : ℕ) : ℝ)
  hdeg_credit : ∀ v (k : Fin p.B),
    (((Finset.univ.filter fun u : {w : Fin s.N // w ∈ s.S} =>
      s.Ho.Adj v u ∧ u ∈ V_rem ∧ ordStage u = k).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * p.Dstar * (binSize p s.q k : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  haligned_head : ∀ (w : Fin s.N) (k : Fin p.B),
    (((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      u ∈ V_rem ∧ ordStage u = k ∧
        ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * (binSize p s.q k : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hreserve_flags : ∀ u : Fin s.N,
    (((Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧
      ∃ w : Fin s.N, s.realHead u c = some w ∧ cap (.inl w) = 1).card : ℕ) : ℝ) ≤
      (45 : ℝ) / 100 * (p.rq s.q : ℝ)
  hearly_stage_deg : ∀ (e : Fin s.numEarly) (t : Fin p.B),
    (((Finset.univ.filter fun e' : Fin s.numEarly =>
      s.H.Adj (.inr e) (.inr e') ∧ earlyStage e' = t).card : ℕ) : ℝ) ≤
      p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hblock_stage_weight : ∀ (i : Fin s.numBlocks) (k : Fin p.B),
    (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => ordStage u = k),
        s.blockWeight i (.inl u)) ≤
      (101 : ℝ) / 100 * p.Dstar *
        (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
        (binSize p s.q k : ℝ)
  hpilot_bin_mass : ∀ (i : Fin s.numBlocks) (k : Fin p.B),
    (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} =>
        ∃ c ∈ colorBin p s.q k, f_pilot u = some c),
        s.blockWeight i (.inl u)) ≤
      (101 : ℝ) / 100 * p.Dstar *
        (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
        (binSize p s.q k : ℝ)
  hcut_layout_E : ∀ i : Fin s.numBlocks,
    (∑ k : Fin p.B,
      ((∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => ordStage u = k),
        ((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
        (binSize p s.q k : ℝ)) ≤
      p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  /-- Head-type count tests on `W_k(v)` and `U_{k,c}(v)`. -/
  hhead_types_W : ∀ v (k : Fin p.B) (b' : Fin 2),
    let W : Finset s.Head := (L_rem v ∩ colorBin p s.q k).image (fun c => s.targetHead v c)
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    |((W.filter fun h => cap h = b').card : ℝ) - π * (W.card : ℝ)| ≤
      (s.q : ℝ) / Real.log (s.q : ℝ)
  hhead_types_U : ∀ v (k : Fin p.B) (c : Fin (p.mainN s.q)) (b' : Fin 2),
    let U : Finset s.Head :=
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
        s.Ho.Adj v u ∧ u ∈ V_rem ∧ ordStage u = k).image (fun u => s.targetHead u c)
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    |((U.filter fun h => cap h = b').card : ℝ) - π * (U.card : ℝ)| ≤
      (s.q : ℝ) / Real.log (s.q : ℝ)
  /-- Pilot blank weights in all deterministic site tests (`≤ 0.001 η |W| + q / log q`). -/
  hpilot_blank_deg : ∀ x : s.Site,
    (((pilotBlanks.filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hpilot_blank_res_head : ∀ w : Fin s.N,
    (((pilotBlanks.filter fun u =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hpilot_blank_block : ∀ i : Fin s.numBlocks,
    (∑ u ∈ pilotBlanks, s.blockWeight i (.inl u)) ≤
      (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  /-- Dynamic assignment through ordinary stage `j`. -/
  f_ord : {v : Fin s.N // v ∈ s.S} → Option (Fin (p.mainN s.q))
  I_aux : s.Head → ℕ
  hf_proper : ∀ u v, s.Ho.Adj u v → ∀ c, f_ord u = some c → f_ord v ≠ some c
  hf_extends_pilot : ∀ u c, f_pilot u = some c → f_ord u = some c
  hf_dom : ∀ u c, f_ord u = some c →
    f_pilot u = some c ∨ (u ∈ V_rem ∧ (ordStage u).1 < j ∧ binOf p s.q c = ordStage u)
  hload_le_aux : ∀ w : Fin s.N, s.partialOrdRealLoad f_ord w ≤ I_aux (.inl w)
  haux_le_cap : ∀ h : s.Head, I_aux h ≤ headCapVal (cap h)
  /-- Two-sided occupancy tail `(eq:tails)` for all remaining bins `k ≥ j`. -/
  htails_W : ∀ v (k : Fin p.B), j ≤ k.1 → ∀ (b' : Fin 2) (l : ℕ), 1 ≤ l → l ≤ b'.1 + 1 →
    let W : Finset s.Head := (L_rem v ∩ colorBin p s.q k).image (fun c => s.targetHead v c)
    let nb : Finset s.Head := W.filter fun h => cap h = b'
    |((nb.filter fun h => l ≤ I_aux h).card : ℝ) - (nb.card : ℝ) * p.QBench j l| ≤
      (j : ℝ) * p.v₀ * (nb.card : ℝ) + ((j + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
  htails_U : ∀ v (k : Fin p.B), j ≤ k.1 → ∀ (c : Fin (p.mainN s.q)) (b' : Fin 2) (l : ℕ),
    1 ≤ l → l ≤ b'.1 + 1 →
    let U : Finset s.Head :=
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
        s.Ho.Adj v u ∧ u ∈ V_rem ∧ ordStage u = k).image (fun u => s.targetHead u c)
    let nb : Finset s.Head := U.filter fun h => cap h = b'
    |((nb.filter fun h => l ≤ I_aux h).card : ℝ) - (nb.card : ℝ) * p.QBench j l| ≤
      (j : ℝ) * p.v₀ * (nb.card : ℝ) + ((j + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
  /-- Per-stage unfinished ordinary masses (`≤ 0.007 η |W ∩ V_k| + q / log q`). -/
  hord_unfin_deg : ∀ x : s.Site, ∀ k : Fin p.B, k.1 < j →
    let Vk := Finset.univ.filter fun u : {w : Fin s.N // w ∈ s.S} =>
      s.H.Adj x (.inl u) ∧ u ∈ V_rem ∧ ordStage u = k
    (((Vk.filter fun u => f_ord u = none).card : ℕ) : ℝ) ≤
      (7 : ℝ) / 1000 * p.η * (Vk.card : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hord_unfin_res_head : ∀ (w : Fin s.N) (k : Fin p.B), k.1 < j →
    let Vk := Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      u ∈ V_rem ∧ ordStage u = k ∧
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
    (((Vk.filter fun u => f_ord u = none).card : ℕ) : ℝ) ≤
      (7 : ℝ) / 1000 * p.η * (Vk.card : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hord_unfin_block : ∀ (i : Fin s.numBlocks) (k : Fin p.B), k.1 < j →
    let Vk := Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      u ∈ V_rem ∧ ordStage u = k
    (∑ u ∈ Vk.filter (fun u => f_ord u = none), s.blockWeight i (.inl u)) ≤
      (7 : ℝ) / 1000 * p.η * (∑ u ∈ Vk, s.blockWeight i (.inl u)) +
        (s.q : ℝ) / Real.log (s.q : ℝ)
  /-- Small-cut light contributor caps (`≤ 0.006` for pilot and `≤ 0.006` for ordinary stages). -/
  hsmall_pilot_light : ∀ (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} =>
          f_pilot u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
        s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000
  hsmall_ord_light : ∀ (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} =>
          u ∈ V_rem ∧ f_ord u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
        s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000
  /-- Static Stage-0 large-cut pilot column mass bound (`≤ (log q)^10`). -/
  hpilot_large_col_mass : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => f_pilot u = some c),
        s.blockWeight i (.inl u)) ≤ (Real.log (s.q : ℝ)) ^ 10
  /-- Large-cut column weight bound (`≤ 2 log¹⁰ q`) and cumulative off-diagonal product `D_i^{prod}`
  through stage `j` (pilot-pilot plus ordinary stages `k < j`). -/
  hlarge_col_mass : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => f_ord u = some c),
        s.blockWeight i (.inl u)) ≤ 2 * (Real.log (s.q : ℝ)) ^ 10
  hlarge_prod : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    let X : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => ordStage u = k),
        s.blockWeight i (.inl u)
    let P : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} =>
          ∃ c ∈ colorBin p s.q k, f_pilot u = some c),
        s.blockWeight i (.inl u)
    (∑ u : {x : Fin s.N // x ∈ s.S},
      ∑ v ∈ Finset.univ.filter (fun v : {x : Fin s.N // x ∈ s.S} =>
          v ≠ u ∧ ∃ c, f_ord u = some c ∧ f_ord v = some c),
        s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) ≤
      ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < j),
        (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p s.q k : ℝ))) +
      ((j + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
  /-- Cumulative cut-traffic MGF bound on main ordinary sends into block `i` through stage `j`. -/
  hcut_traffic : ∀ i : Fin s.numBlocks,
    let E_cut : Fin p.B → ℕ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => ordStage u = k),
        ((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card
    ((∑ w ∈ s.blockVerts i,
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
        ∃ c, f_ord u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < j),
          (p.hstar : ℝ) * ((E_cut k : ℕ) : ℝ) / (binSize p s.q k : ℝ)) +
      ((j + 1 : ℕ) : ℝ) * (p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)))

/-- Final site coloring output (produced by `M4` from `OrdinaryStageState setup p.B`). -/
structure SiteColoringOutput {p : TCC4Params} (s : SiteSetup p) where
  f_site : s.Site → Fin s.q
  hproper : IsProperVertexColoring s.H s.q f_site
  hload : ∀ w : Fin s.N, s.siteRealLoad f_site w ≤ 2
  hbad_cols : ∀ i : Fin s.numBlocks,
    (s.badColumnCount f_site i : ℝ) ≤ s.cutRatio i * (s.q : ℝ)
  hincoming_sends : ∀ i : Fin s.numBlocks,
    (s.blockIncomingSends f_site i : ℝ) ≤ (2 * p.K + p.ζ) * (s.q : ℝ)

/-! ### 5. Ordinary Prescribed Edge Palettes Instance (`M5` → `M6`) -/

/-- An instance of the ordinary `ℓ = 3` Prescribed Edge Palettes theorem
(Chen–Folz–Shan Theorem 2.3 / Peng–Wu Theorem 1.2) with walk density `1 / 5`. -/
structure OrdinaryPaletteInstance (η_p : ℝ) where
  m : ℕ
  Q₀ : ℕ
  C : SimpleGraph (Fin m)
  decC : DecidableRel C.Adj
  hQ₀_pos : 0 < Q₀
  P : Fin m → Finset (Fin Q₀)
  /-- Every ordered pair `(u, v)` (including `u = v`) has at least `(1/5) m²` walks of length `3`. -/
  hwalks : ∀ u v : Fin m,
    (1 : ℝ) / 5 * ((m : ℝ) ^ 2) ≤
      (((Finset.univ.filter fun xy : Fin m × Fin m =>
          C.Adj u xy.1 ∧ C.Adj xy.1 xy.2 ∧ C.Adj xy.2 v).card : ℕ) : ℝ)
  /-- Exact vertex degree match `|P_v| = d_C(v)`. -/
  hdeg : ∀ v : Fin m, (P v).card = @SimpleGraph.degree _ C v (by classical infer_instance)
  /-- Row omission bound `|Q \ P_v| ≤ η_p * m`. -/
  hrow_omit : ∀ v : Fin m, ((Q₀ - (P v).card : ℕ) : ℝ) ≤ η_p * (m : ℝ)
  /-- Even color support `2 ∣ |{v : c ∈ P_v}|`. -/
  heven_supp : ∀ c : Fin Q₀, Even (Finset.univ.filter fun v : Fin m => c ∈ P v).card
  /-- Column omission bound `|{v : c ∉ P_v}| ≤ η_p * m`. -/
  hcol_omit : ∀ c : Fin Q₀,
    (((Finset.univ.filter fun v : Fin m => c ∉ P v).card : ℕ) : ℝ) ≤ η_p * (m : ℝ)

attribute [instance] OrdinaryPaletteInstance.decC

/-- Realizability of prescribed edge palettes on `inst.C`. -/
def OrdinaryPaletteInstance.HasPrescribedEdgeColoring {η_p : ℝ}
    (inst : OrdinaryPaletteInstance η_p) : Prop :=
  ∃ φ : inst.C.edgeSet → Fin inst.Q₀,
    IsProperEdgeColoring inst.C inst.Q₀ φ ∧
    ∀ v : Fin inst.m, ∀ c : Fin inst.Q₀,
      c ∈ inst.P v ↔
        ∃ u : Fin inst.m, ∃ h : inst.C.Adj v u,
          φ ⟨s(v, u), inst.C.mem_edgeSet.2 h⟩ = c

/-! ### 6. Reusable Analytic Primitives (Proved by `M2`, Consumed by `M3` & `M4`) -/

/-- **Lemma 3.1** (Efron–Stein dyadic `p`-norm inequality on finite product spaces):
For any finite product distribution `prodDist ν`, function `Y`, and coordinate-deleted
functions `Y_i` independent of coordinate `i`, for every `m : ℕ` (`p = 2^(m+1)`) there is a
constant `C_p > 0` depending only on `m` such that
`E[|Y - E[Y]|^p] ≤ C_p * E[(∑_i (Y - Y_i)²)^(p/2)]`. -/
def LocalConcentrationStmt : Prop :=
  ∀ m : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {α : ι → Type} [∀ i, Fintype (α i)]
      (ν : ∀ i, FinDist (α i))
      (Y : (∀ i, α i) → ℝ)
      (Ydel : ι → (∀ i, α i) → ℝ),
      (∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
      let μ := prodDist ν
      let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
      let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
      μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1))) ≤
        Cp * μ.expect (fun ω => (V ω) ^ (2 ^ m))

open Classical in
/-- **Section 3 & Section 6 Exponential Joint-Bound MGF Lemmas**:
1. Prefix tail for events with joint probability `≤ β^|S|` and weights `0 ≤ w_v ≤ x`:
   `Pr(∑ w_v 1_{E_v} > t') ≤ (e * μ / t')^(t' / x)` (and anchored variant with extra factor `β`).
2. Cut-traffic MGF (`j ∈ {0, 1, 2}` incidences per site choice with joint prob `≤ β^|S|`):
   `E[exp(Y / 4)] ≤ exp(λ / 3)`. -/
def ExpJointTailStmt : Prop :=
  (∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (μ : FinDist Ω) (S : Finset ι) (A : Set Ω)
      (E : ι → Set Ω) (w : ι → ℝ) (β x t' : ℝ),
      0 < β → 0 < x → 0 < t' →
      (∀ v ∈ S, 0 ≤ w v ∧ w v ≤ x) →
      (∀ T : Finset ι, T ⊆ S → μ.probOf (A ∩ ⋂ v ∈ T, E v) ≤ β ^ T.card * (if A = Set.univ then 1 else β)) →
      let mean := β * ∑ v ∈ S, w v
      mean < t' →
      0 < mean →
      μ.probOf (A ∩ {ω : Ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0}) ≤
        (if A = Set.univ then 1 else β) * (Real.exp 1 * mean / t') ^ (t' / x)) ∧
  (∀ {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (μ : FinDist Ω) (S : Finset ι) (C : Finset κ)
      (choose : ι → κ → Set Ω) (k : ι → κ → ℕ) (β : ℝ),
      0 ≤ β →
      (∀ v ∈ S, ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (choose v c₁) (choose v c₂)) →
      (∀ v ∈ S, ∀ c ∈ C, k v c ≤ 2) →
      (∀ (T : Finset ι) (col : ι → κ), T ⊆ S → (∀ v ∈ T, col v ∈ C) →
        μ.probOf (⋂ v ∈ T, choose v (col v)) ≤ β ^ T.card) →
      let Y : Ω → ℝ := fun ω =>
        ∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0
      let lam : ℝ := β * ∑ v ∈ S, ∑ c ∈ C, (k v c : ℝ)
      μ.expect (fun ω => Real.exp (Y ω / 4)) ≤ Real.exp (lam / 3))

/-! ### 7. The Six File-Disjoint Worker Contracts (`M1Stmt` .. `M6Stmt`) -/

/-- **`M1`**: Vizing's theorem, regular completion, Reed dense-block decomposition +
balanced exterior seed, and large-`q` greedy coloring. -/
def M1Stmt : Prop :=
  -- (1) Vizing's Theorem on `Fin N`
  (∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    HasEdgeColoring G (G.maxDegree + 1)) ∧
  -- (2) Regular completion preserving triangles (`neighborhoodEdgeCount`) and Class 1
  (∀ (N d q₀ q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q₀),
    0 < d → G.maxDegree = d → q₀ ≤ q → d + 1 ≤ q →
    IsProperEdgeColoring G q₀ φ →
    Nonempty (RegularSeedEmbedding (d := d) G φ q)) ∧
  -- (3) Reed dense-neighborhood decomposition, rows, site graph, and balanced exterior seed
  (∀ p : TCC4Params, ∃ d₀ : ℕ,
    ∀ (N d : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin (d + 1)) (isClass1 : Prop),
    d₀ ≤ d →
    (∀ v : Fin N, G.degree v = d) →
    IsProperEdgeColoring G (d + 1) φ →
    (isClass1 → ∀ e : G.edgeSet, (φ e).1 < d) →
    Nonempty (DenseDecomposition p d G isClass1)) ∧
  -- (4) Greedy zero-load coloring for `q ≥ 2 d + 1`
  (∀ (N q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q),
    2 * G.maxDegree + 1 ≤ q →
    IsProperEdgeColoring G q φ →
    ∃ f : Fin N → Fin q,
      IsProperVertexColoring G q f ∧ ∀ w : Fin N, incomingLoad G φ f w = 0)

/-- **`M2`**: Local concentration (Lemma 3.1), exponential joint-bound MGF lemmas
(Section 3 & 6), and Equalized Pilot + Stage-0 LLL producing `OrdinaryStageState s 0`. -/
def M2Stmt : Prop :=
  LocalConcentrationStmt ∧
  ExpJointTailStmt ∧
  (∀ p : TCC4Params, ∃ d₀ : ℕ,
    ∀ (s : SiteSetup p), d₀ ≤ s.d → Nonempty (OrdinaryStageState s 0))

/-- **`M3`**: Clock enclosure (Lemma 5.1), Frozen-list nibble (Lemma 5.2),
and single-stage two-sided occupancy + LLL advancing `OrdinaryStageState s j → s (j + 1)`. -/
def M3Stmt : Prop :=
  LocalConcentrationStmt → ExpJointTailStmt →
    ∀ p : TCC4Params, ∃ d₀ : ℕ,
      ∀ (s : SiteSetup p), d₀ ≤ s.d →
        ∀ j : ℕ, j < p.B →
          OrdinaryStageState s j → Nonempty (OrdinaryStageState s (j + 1))

/-- **`M4`**: Early rows (unrevealed `h_*`-menus, static prefix, stagewise LLL) and
Reserve counting induction (`Z(X) ≥ (r_q / 25) Z(X - v)`), producing `SiteColoringOutput s`. -/
def M4Stmt : Prop :=
  LocalConcentrationStmt → ExpJointTailStmt →
    ∀ p : TCC4Params, ∃ d₀ : ℕ,
      ∀ (s : SiteSetup p), d₀ ≤ s.d →
        OrdinaryStageState s p.B → Nonempty (SiteColoringOutput s)

/-- **`M5`**: Conflict pseudoforest 3-color / Class-1 cleanup, Late-row Permutation LLL,
Weak-vertex Hall peeling, and `p`-batch parity trimming to core `OrdinaryPaletteInstance`s. -/
def M5Stmt : Prop :=
  -- (1) Conflict pseudoforest cleanup (proves Corollary to Theorem 2 directly)
  (∀ (N q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q) (f : Fin N → Fin q) (isClass1 : Bool),
    let K : ℕ := if isClass1 then q + 2 else q + 3
    IsProperEdgeColoring G q φ →
    IsProperVertexColoring G q f →
    (∀ w : Fin N, incomingLoad G φ f w ≤ 2) →
    (isClass1 = true → 0 < q ∧ ∀ e : G.edgeSet, (φ e).1 < q - 1) →
    ∃ fe : G.edgeSet → Fin K,
      let fv : Fin N → Fin K := fun v => Fin.castLE (by cases isClass1 <;> simp [K]) (f v)
      let φ' : G.edgeSet → Fin K := fun e => Fin.castLE (by cases isClass1 <;> simp [K]) (φ e)
      IsTotalColoring G K fv fe ∧
      (∀ e : G.edgeSet, (∀ w ∈ (e : Sym2 (Fin N)), fv w ≠ φ' e) → fe e = φ' e) ∧
      MaxDegreeLeThree (conflictGraph G φ' fv) ∧
      EachComponentTreeOrUnicyclic (conflictGraph G φ' fv)) ∧
  -- (2) Late-row permutations + exterior cleanup + weak peeling + parity trimming for Theorem 1
  (∀ (p : TCC4Params) (η_p : ℝ) (m₀ : ℕ),
    0 < η_p → p.ζ ≤ η_p / 100 →
    ∃ d₀ : ℕ,
      ∀ {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (isClass1 : Prop) [Decidable isClass1]
        (decomp : DenseDecomposition p d G isClass1)
        (col : SiteColoringOutput decomp.setup),
      d₀ ≤ d →
      ∃ cores : Fin decomp.setup.numBlocks → OrdinaryPaletteInstance η_p,
        (∀ i, m₀ ≤ (cores i).m) ∧
        ((∀ i, (cores i).HasPrescribedEdgeColoring) →
          HasTotalColoring G (if isClass1 then d + 3 else d + 4)))

/-- **`M6`**: Self-contained pure-kernel proof of the ordinary `ℓ = 3` Prescribed Edge Palettes
theorem (universal cube-routing absorber + triangle-walk weights + Rödl nibble + reservoir). -/
def M6Stmt : Prop :=
  ∃ η_p : ℝ, 0 < η_p ∧
    ∃ m₀ : ℕ,
      ∀ inst : OrdinaryPaletteInstance η_p,
        m₀ ≤ inst.m → inst.HasPrescribedEdgeColoring

/-! ### 8. Trivial Pure-Ordinary `SiteSetup` & End-to-End Assembly Proofs -/

/-- Iterating `M3` across `j = 0 .. p.B` yields `OrdinaryStageState s p.B`. -/
lemma iterate_ordinary_stages {p : TCC4Params} {s : SiteSetup p}
    (h0 : Nonempty (OrdinaryStageState s 0))
    (hstep : ∀ j : ℕ, j < p.B → OrdinaryStageState s j → Nonempty (OrdinaryStageState s (j + 1))) :
    Nonempty (OrdinaryStageState s p.B) := by
  have hrec : ∀ j : ℕ, j ≤ p.B → Nonempty (OrdinaryStageState s j) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      obtain ⟨st⟩ := ih (Nat.le_of_succ_le hk)
      exact hstep k (Nat.lt_of_succ_le hk) st
  exact hrec p.B le_rfl

/-- Pull back a total coloring along an induced subgraph embedding. -/
lemma hasTotalColoring_of_embedding {N d q₀ q K : ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {φ : G.edgeSet → Fin q₀}
    (emb : RegularSeedEmbedding (d := d) G φ q)
    (htot : HasTotalColoring emb.Gstar K) :
    HasTotalColoring G K := by
  rcases htot with ⟨fv, fe, hfv, hfe, hinc⟩
  let mapEdge : G.edgeSet → emb.Gstar.edgeSet := fun e =>
    ⟨Sym2.map emb.ι (e : Sym2 (Fin N)), by
      rcases e with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ u v =>
        exact emb.Gstar.mem_edgeSet.2 ((emb.hadj u v).2 (G.mem_edgeSet.1 hz))⟩
  have hmap_inj : Function.Injective mapEdge := by
    intro e₁ e₂ heq
    have hval := congrArg Subtype.val heq
    exact Subtype.ext (Sym2.map.injective emb.ι.injective hval)
  refine ⟨fun u => fv (emb.ι u), fun e => fe (mapEdge e), ?_, ?_, ?_⟩
  · intro u v huv
    exact hfv (emb.ι u) (emb.ι v) ((emb.hadj u v).2 huv)
  · intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
    exact hfe (mapEdge e₁) (mapEdge e₂) (fun h => hne (hmap_inj h))
      ⟨emb.ι w, Sym2.mem_map.2 ⟨w, hw₁, rfl⟩, Sym2.mem_map.2 ⟨w, hw₂, rfl⟩⟩
  · intro w e hw
    exact hinc (emb.ι w) (mapEdge e) (Sym2.mem_map.2 ⟨w, hw, rfl⟩)

/-- Pull back a vertex coloring and incoming-load bound `≤ 2` along an induced subgraph embedding
when `q₀ = q`. -/
lemma pull_back_seed_coloring {N d q : ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {φ : G.edgeSet → Fin q}
    (emb : RegularSeedEmbedding (d := d) G φ q)
    {fstar : Fin emb.Nstar → Fin q}
    (hfstar : IsProperVertexColoring emb.Gstar q fstar)
    (hload : ∀ w : Fin emb.Nstar, incomingLoad emb.Gstar emb.φstar fstar w ≤ 2) :
    IsProperVertexColoring G q (fun u => fstar (emb.ι u)) ∧
      ∀ w : Fin N, incomingLoad G φ (fun u => fstar (emb.ι u)) w ≤ 2 := by
  refine ⟨fun u v huv => hfstar (emb.ι u) (emb.ι v) ((emb.hadj u v).2 huv), ?_⟩
  intro w
  classical
  have hcard_le : incomingLoad G φ (fun u => fstar (emb.ι u)) w ≤
      incomingLoad emb.Gstar emb.φstar fstar (emb.ι w) := by
    unfold incomingLoad
    refine Finset.card_le_card_of_injOn (fun x => emb.ι x) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hadj, heq⟩
      refine ⟨(emb.hadj x w).2 hadj, ?_⟩
      have hs := emb.hseed x w hadj
      simpa [hs] using heq
    · intro x₁ _ x₂ _ h
      exact emb.ι.injective h
  exact le_trans hcard_le (hload (emb.ι w))

/-- Helper: counting unordered pairs in `N_G(v)` of a `d`-regular graph gives
`neighborhoodEdgeCount G v + neighborhoodNonedgeCount G v = d.choose 2`. -/
lemma neighborhoodEdgeCount_add_nonedgeCount {N d : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d) (v : Fin N) :
    neighborhoodEdgeCount G v + neighborhoodNonedgeCount G v = d.choose 2 := by
  classical
  let A : Finset (Sym2 (Fin N)) :=
    Finset.univ.filter fun e => ¬ e.IsDiag ∧ ∀ u ∈ e, G.Adj v u
  have hdisj :
      Disjoint
        (G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj v u)
        (Finset.univ.filter fun e : Sym2 (Fin N) => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v u) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_univ, true_and] at he₁ he₂
    exact he₂.2.1 he₁.1
  have hunion :
      (G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj v u) ∪
      (Finset.univ.filter fun e : Sym2 (Fin N) => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v u) = A := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      Finset.mem_univ, true_and, A]
    constructor
    · rintro (⟨he, hall⟩ | ⟨hnd, _, hall⟩)
      · exact ⟨G.not_isDiag_of_mem_edgeSet he, hall⟩
      · exact ⟨hnd, hall⟩
    · rintro ⟨hnd, hall⟩
      by_cases he : e ∈ G.edgeSet
      · exact Or.inl ⟨he, hall⟩
      · exact Or.inr ⟨hnd, he, hall⟩
  have hsum : neighborhoodEdgeCount G v + neighborhoodNonedgeCount G v = A.card := by
    unfold neighborhoodEdgeCount neighborhoodNonedgeCount
    convert (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  rw [hsum]
  let P2 : Finset (Finset (Fin N)) := (G.neighborFinset v).powersetCard 2
  have hcardA : A.card = P2.card := by
    refine Finset.card_bij
      (fun e _ => Finset.univ.filter fun u : Fin N => u ∈ e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at he
      rcases he with ⟨hnd, hall⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hfilt : (Finset.univ.filter fun u : Fin N => u ∈ s(x, y)) = {x, y} := by
          ext u
          simp [Sym2.mem_iff]
        rw [hfilt]
        refine Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hxy⟩
        intro u hu
        rw [G.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hux | huy
        · rw [hux]; exact hall x (Sym2.mem_mk_left x y)
        · rw [huy]; exact hall y (Sym2.mem_mk_right x y)
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at he₁ he₂
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          have h1 : x₁ ∈ s(x₂, y₂) := by
            have : x₁ ∈ (Finset.univ.filter fun u : Fin N => u ∈ s(x₁, y₁)) := by
              simp [Sym2.mem_iff]
            rw [heq] at this
            simpa using this
          have h2 : y₁ ∈ s(x₂, y₂) := by
            have : y₁ ∈ (Finset.univ.filter fun u : Fin N => u ∈ s(x₁, y₁)) := by
              simp [Sym2.mem_iff]
            rw [heq] at this
            simpa using this
          have hne1 : x₁ ≠ y₁ := by simpa [Sym2.mk_isDiag_iff] using he₁.1
          simp only [Sym2.mem_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne1
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.1 hs.2 with ⟨x, y, hxy, rfl⟩
      refine ⟨s(x, y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Sym2.mk_isDiag_iff]
        refine ⟨hxy, ?_⟩
        intro u hu
        rw [Sym2.mem_iff] at hu
        rcases hu with hux | huy
        · rw [hux]; exact (G.mem_neighborFinset v x).1 (hs.1 (by simp))
        · rw [huy]; exact (G.mem_neighborFinset v y).1 (hs.1 (by simp))
      · ext u
        simp [Sym2.mem_iff]
  rw [hcardA, Finset.card_powersetCard, G.card_neighborFinset_eq_degree, hreg v]

lemma degree_subsingleton_eq {V : Type*} (G : SimpleGraph V) (v : V)
    (h₁ h₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v h₁ = @SimpleGraph.degree V G v h₂ := by
  congr 1; exact Subsingleton.elim h₁ h₂

lemma neighborhoodNonedgeCount_subsingleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h₁ h₂ : DecidableRel G.Adj) (v : V) :
    @neighborhoodNonedgeCount V _ _ G h₁ v = @neighborhoodNonedgeCount V _ _ G h₂ v := by
  congr 1

/-- Helper graph on `({v // v ∈ univ} ⊕ Fin 0)` isomorphic to `G`. -/
def trivialSiteGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    SimpleGraph ({v : Fin N // v ∈ (Finset.univ : Finset (Fin N))} ⊕ Fin 0) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u.1 v.1
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x with
    | inl _ => (cases y with | inl _ => exact h.symm | inr e => exact Fin.elim0 e)
    | inr e => exact Fin.elim0 e⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u.1 h
    | inr e => exact Fin.elim0 e⟩

/-- Construct the trivial empty-blocks `SiteSetup p` for Theorem 2 (`S = univ`, `H = H_o = G`). -/
def trivialSiteSetup (p : TCC4Params) {N d q : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hd_pos : 0 < d) (hq_lo : d + 1 ≤ q) (hq_hi : q ≤ 2 * d)
    (hreg : ∀ v : Fin N, G.degree v = d)
    (φ : G.edgeSet → Fin q) (hφ : IsProperEdgeColoring G q φ)
    (hgain : ∀ v : Fin N,
      (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2) ≤ (neighborhoodNonedgeCount G v : ℝ) ∨
      2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / (q : ℝ))) :
    SiteSetup p where
  N := N
  d := d
  q := q
  G := G
  decG := inferInstance
  hd_pos := hd_pos
  hq_lo := hq_lo
  hq_hi := hq_hi
  hreg := fun v => by convert hreg v
  φ_ext := fun e => some (φ e)
  hφ_ext := fun e₁ e₂ hne hsh c h1 h2 => by
    have h1' : φ e₁ = c := Option.some.inj h1
    have h2' : φ e₂ = c := Option.some.inj h2
    exact hφ e₁ e₂ hne hsh (h1'.trans h2'.symm)
  S := Finset.univ
  numBlocks := 0
  blockVerts := Fin.elim0
  hblocks_disj := fun i => Fin.elim0 i
  hS_disj := fun i => Fin.elim0 i
  hcover := fun v => Or.inl (Finset.mem_univ v)
  hφ_ext_dom := fun _ => by simp
  numEarly := 0
  earlyBlock := Fin.elim0
  earlyMembers := Fin.elim0
  hearly_sub := fun e => Fin.elim0 e
  hearly_card_lo := fun e => Fin.elim0 e
  hearly_card_hi := fun e => Fin.elim0 e
  hearly_disj := fun e => Fin.elim0 e
  hearly_indep := fun e => Fin.elim0 e
  H := trivialSiteGraph G
  decH := fun x y => match x, y with
    | .inl u, .inl v => show Decidable (G.Adj u.1 v.1) from inferInstance
    | .inl _, .inr e => Fin.elim0 e
    | .inr e, _ => Fin.elim0 e
  hH_real := fun x y _ h => by
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases h with ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact hab
      | inr e => exact Fin.elim0 e
    | inr e => exact Fin.elim0 e
  hH_early_clique := fun e => Fin.elim0 e
  hH_deg_ord := fun v => by
    classical
    let H0 := trivialSiteGraph G
    have hcard : (@SimpleGraph.degree _ H0 (.inl v) (by classical infer_instance)) = G.degree v.1 := by
      rw [← H0.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => match x with | .inl u => u.1 | .inr e => Fin.elim0 e) ?_ ?_ ?_
      · intro x hx
        cases x with
        | inl u =>
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          exact hx
        | inr e => exact Fin.elim0 e
      · intro x₁ _ x₂ _ heq
        cases x₁ with
        | inl u₁ =>
          cases x₂ with
          | inl u₂ => exact congrArg Sum.inl (Subtype.ext heq)
          | inr e => exact Fin.elim0 e
        | inr e => exact Fin.elim0 e
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨.inl ⟨w, Finset.mem_univ w⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 hw, rfl⟩
    have hdeg := hreg v.1
    rw [degree_subsingleton_eq (trivialSiteGraph G) (.inl v) _ (by classical infer_instance)]
    exact le_of_eq (hcard.trans hdeg)
  hH_deg_early := fun e => Fin.elim0 e
  hearly_ext_inc := fun e => Fin.elim0 e
  hpilot_gain := fun v => by
    classical
    rcases hgain v.1 with hne | hsur
    · right; left
      let U := {w : Fin N // w ∈ (Finset.univ : Finset (Fin N))}
      let mkU : Fin N → U := fun x => ⟨x, Finset.mem_univ x⟩
      let Ho0 : SimpleGraph U := (trivialSiteGraph G).comap Sum.inl
      have hcard : @neighborhoodNonedgeCount U _ _ Ho0 (by classical infer_instance) v =
          neighborhoodNonedgeCount G v.1 := by
        unfold neighborhoodNonedgeCount
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rcases he with ⟨hnd, hneG, hall⟩
          refine ⟨?_, ?_, ?_⟩
          · induction e using Sym2.ind with
            | _ a b =>
              change ¬ (s(a.1, b.1) : Sym2 (Fin N)).IsDiag
              rw [Sym2.mk_isDiag_iff]
              rw [Sym2.mk_isDiag_iff] at hnd
              exact fun h => hnd (Subtype.ext h)
          · induction e using Sym2.ind with
            | _ a b =>
              change s(a.1, b.1) ∉ G.edgeSet
              intro hmem
              apply hneG
              exact hmem
          · intro u hu
            rcases Sym2.mem_map.1 hu with ⟨x, hx, rfl⟩
            exact hall x hx
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases he with ⟨hnd, hneG, hall⟩
          refine ⟨Sym2.map mkU e, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · induction e using Sym2.ind with
              | _ a b =>
                change ¬ (s(mkU a, mkU b) : Sym2 U).IsDiag
                rw [Sym2.mk_isDiag_iff]
                rw [Sym2.mk_isDiag_iff] at hnd
                intro h
                exact hnd (congrArg Subtype.val h)
            · induction e using Sym2.ind with
              | _ a b =>
                change s(mkU a, mkU b) ∉ Ho0.edgeSet
                intro hmem
                exact hneG hmem
            · intro x hx
              rcases Sym2.mem_map.1 hx with ⟨u, hu, rfl⟩
              exact hall u hu
          · rw [Sym2.map_map]
            have hid : Subtype.val ∘ mkU = id := rfl
            rw [hid, Sym2.map_id]; rfl
      rw [neighborhoodNonedgeCount_subsingleton_eq Ho0 _ (by classical infer_instance) v, hcard]
      exact hne
    · right; right; exact hsur
  cutRatio := Fin.elim0
  hcut_nonneg := fun i => Fin.elim0 i
  hcut_le := fun i => Fin.elim0 i
  hcut_edges := fun i => Fin.elim0 i
  blockWeight := fun i => Fin.elim0 i
  hweight_nonneg := fun i => Fin.elim0 i
  hweight_le_U := fun i => Fin.elim0 i
  hweight_sum_blocks := fun _ => by simp
  hweight_sum_sites := fun i => Fin.elim0 i
  hweight_zero_own := fun i => Fin.elim0 i
  hweight_support := fun i => Fin.elim0 i
  hheavy_clique := fun i => Fin.elim0 i
  hblock_card_hi := fun i => Fin.elim0 i

/-- **Assembly Theorem 1**: `M1`..`M6` imply `TotalColoringFinStmt`
(`χ''(G) ≤ χ'(G) + 3 ≤ Δ + 4` and Class 1 `χ''(G) ≤ Δ + 3`). -/
theorem theorem1_of_contracts
    (hM1 : M1Stmt) (hM2 : M2Stmt) (hM3 : M3Stmt)
    (hM4 : M4Stmt) (hM5 : M5Stmt) (hM6 : M6Stmt) :
    TotalColoringFinStmt := by
  rcases hM1 with ⟨hVizing, hReg, hBlocks, _⟩
  rcases hM2 with ⟨hConc, hExp, hPilot⟩
  have hAdv := hM3 hConc hExp
  have hRes := hM4 hConc hExp
  rcases hM5 with ⟨_, hDense⟩
  rcases hM6 with ⟨η_p, hηp_pos, m₀, hPal⟩
  let ζ : ℝ := min ((1 : ℝ) / 10000) (η_p / 100)
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (div_pos hηp_pos (by norm_num))
  have hζ_le : ζ ≤ (1 : ℝ) / 10000 := min_le_left _ _
  have hζ_ηp : ζ ≤ η_p / 100 := min_le_right _ _
  let p : TCC4Params := ⟨ζ, hζ_pos, hζ_le⟩
  obtain ⟨d1, hd1⟩ := hBlocks p
  obtain ⟨d2, hd2⟩ := hPilot p
  obtain ⟨d3, hd3⟩ := hAdv p
  obtain ⟨d4, hd4⟩ := hRes p
  obtain ⟨d5, hd5⟩ := hDense p η_p m₀ hηp_pos hζ_ηp
  let d₀ : ℕ := max 1 (max d1 (max d2 (max d3 (max d4 d5))))
  refine ⟨d₀, fun N G _ hdeg => ?_⟩
  classical
  set d := G.maxDegree
  have hd_pos : 0 < d := by omega
  have hchi_lo : d ≤ chromaticIndex G := maxDegree_le_chromaticIndex G
  have hchi_hi : chromaticIndex G ≤ d + 1 := (chromaticIndex_le_iff G).2 (hVizing N G)
  have hsolve : ∀ (isClass1 : Prop) [Decidable isClass1],
      (isClass1 → HasEdgeColoring G d) →
      HasTotalColoring G (if isClass1 then d + 3 else d + 4) := by
    intro isClass1 _ hC1
    by_cases hc : isClass1
    · obtain ⟨φ, hφ⟩ := hC1 hc
      obtain ⟨emb⟩ := hReg N d d (d + 1) G φ hd_pos rfl (Nat.le_succ d) le_rfl hφ
      have hφ_lt : ∀ e : emb.Gstar.edgeSet, (emb.φstar e).1 < d :=
        emb.hclass1 (fun e => (φ e).2)
      obtain ⟨decomp⟩ := hd1 emb.Nstar d emb.Gstar emb.φstar isClass1 (by omega)
        (fun v => by convert emb.hreg v) emb.hφstar (fun _ => hφ_lt)
      have hs_d : decomp.setup.d = d := decomp.hd
      have hst0 : Nonempty (OrdinaryStageState decomp.setup 0) := hd2 decomp.setup (by omega)
      have hstB : Nonempty (OrdinaryStageState decomp.setup p.B) :=
        iterate_ordinary_stages hst0 (fun j hj st => hd3 decomp.setup (by omega) j hj st)
      obtain ⟨stB⟩ := hstB
      obtain ⟨col⟩ := hd4 decomp.setup (by omega) stB
      obtain ⟨cores, hm, hglue⟩ := hd5 emb.Gstar isClass1 decomp col (by omega)
      have htotStar : HasTotalColoring emb.Gstar (if isClass1 then d + 3 else d + 4) :=
        hglue (fun i => hPal (cores i) (hm i))
      exact hasTotalColoring_of_embedding emb htotStar
    · obtain ⟨φ, hφ⟩ := hVizing N G
      obtain ⟨emb⟩ := hReg N d (d + 1) (d + 1) G φ hd_pos rfl le_rfl le_rfl hφ
      obtain ⟨decomp⟩ := hd1 emb.Nstar d emb.Gstar emb.φstar isClass1 (by omega)
        (fun v => by convert emb.hreg v) emb.hφstar (fun h => absurd h hc)
      have hs_d : decomp.setup.d = d := decomp.hd
      have hst0 : Nonempty (OrdinaryStageState decomp.setup 0) := hd2 decomp.setup (by omega)
      have hstB : Nonempty (OrdinaryStageState decomp.setup p.B) :=
        iterate_ordinary_stages hst0 (fun j hj st => hd3 decomp.setup (by omega) j hj st)
      obtain ⟨stB⟩ := hstB
      obtain ⟨col⟩ := hd4 decomp.setup (by omega) stB
      obtain ⟨cores, hm, hglue⟩ := hd5 emb.Gstar isClass1 decomp col (by omega)
      have htotStar : HasTotalColoring emb.Gstar (if isClass1 then d + 3 else d + 4) :=
        hglue (fun i => hPal (cores i) (hm i))
      exact hasTotalColoring_of_embedding emb htotStar
  have hgen : totalChromaticNumber G ≤ d + 4 := by
    rw [totalChromaticNumber_le_iff]
    simpa using hsolve False (fun h => False.elim h)
  have hcl1 : chromaticIndex G = d → totalChromaticNumber G ≤ d + 3 := by
    intro hEq
    rw [totalChromaticNumber_le_iff]
    have hE : HasEdgeColoring G d := (chromaticIndex_le_iff G).1 (le_of_eq hEq)
    simpa using hsolve True (fun _ => hE)
  refine ⟨?_, hgen, hcl1⟩
  by_cases hEq : chromaticIndex G = d
  · rw [hEq]
    exact hcl1 hEq
  · have hEq2 : chromaticIndex G = d + 1 := by omega
    rw [hEq2]
    exact hgen

/-- **Assembly Theorem 2(a)**: `M1`..`M4` imply `PrescribedSeedSparseFinStmt`. -/
theorem theorem2a_of_contracts
    (hM1 : M1Stmt) (hM2 : M2Stmt) (hM3 : M3Stmt) (hM4 : M4Stmt) :
    PrescribedSeedSparseFinStmt := by
  rcases hM1 with ⟨_, hReg, _, hGreedy⟩
  rcases hM2 with ⟨hConc, hExp, hPilot⟩
  have hAdv := hM3 hConc hExp
  have hRes := hM4 hConc hExp
  intro ε hε
  let ζ : ℝ := min ((1 : ℝ) / 10000) (Real.sqrt (min ε 1))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (Real.sqrt_pos.2 (lt_min hε zero_lt_one))
  have hζ_le : ζ ≤ (1 : ℝ) / 10000 := min_le_left _ _
  let p : TCC4Params := ⟨ζ, hζ_pos, hζ_le⟩
  obtain ⟨d2, hd2⟩ := hPilot p
  obtain ⟨d3, hd3⟩ := hAdv p
  obtain ⟨d4, hd4⟩ := hRes p
  let d₀ : ℕ := max 1000 (max d2 (max d3 d4))
  refine ⟨d₀, fun N G _ hdeg hsp q φ hq hφ => ?_⟩
  classical
  set d := G.maxDegree
  have hd_pos : 0 < d := by omega
  by_cases hbig : 2 * d + 1 ≤ q
  · obtain ⟨f, hfp, hfl⟩ := hGreedy N q G φ hbig hφ
    exact ⟨f, hfp, fun w => by rw [hfl w]; omega⟩
  · have hq_hi : q ≤ 2 * d := by omega
    obtain ⟨emb⟩ := hReg N d q q G φ hd_pos rfl le_rfl hq hφ
    have hε0_le_ε : p.ε₀ ≤ ε := by
      have hsq : ζ ^ 2 ≤ min ε 1 := by
        have h1 : ζ ≤ Real.sqrt (min ε 1) := min_le_right _ _
        have h2 : 0 ≤ min ε 1 := le_of_lt (lt_min hε zero_lt_one)
        calc
          ζ ^ 2 ≤ (Real.sqrt (min ε 1)) ^ 2 := by nlinarith [hζ_pos]
          _ = min ε 1 := Real.sq_sqrt h2
      have h3 : min ε 1 ≤ ε := min_le_left _ _
      show ζ ^ 2 / 100 ≤ ε
      linarith
    have hgain : ∀ v : Fin emb.Nstar,
        (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2) ≤ (neighborhoodNonedgeCount emb.Gstar v : ℝ) ∨
        2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / (q : ℝ)) := by
      intro v
      by_cases hq_small : (q : ℝ) ≤ (101 : ℝ) / 100 * (d : ℝ)
      · left
        obtain ⟨v0, hv0⟩ := emb.hnbhd_all v
        have hsp_v : (neighborhoodEdgeCount emb.Gstar v : ℝ) ≤ (1 - ε) * ((d.choose 2 : ℕ) : ℝ) := by
          rw [hv0]
          exact hsp v0
        have hsum_nat := neighborhoodEdgeCount_add_nonedgeCount emb.Gstar
          (fun w => by convert emb.hreg w) v
        have hsum_real : (neighborhoodEdgeCount emb.Gstar v : ℝ) +
            (neighborhoodNonedgeCount emb.Gstar v : ℝ) = ((d.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast hsum_nat
        have hne_ge : ε * ((d.choose 2 : ℕ) : ℝ) ≤ (neighborhoodNonedgeCount emb.Gstar v : ℝ) := by
          linarith
        have hchoose : ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have h2 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
          rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
          simp
        have hd_ge : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1000 ≤ d by omega)
        have hchoose_lo : (49 : ℝ) / 100 * ((d : ℝ) ^ 2) ≤ ((d.choose 2 : ℕ) : ℝ) := by
          rw [hchoose]
          nlinarith
        have hmainN_le : (p.mainN q : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast Nat.sub_le q (p.rq q)
        have hmainN_sq : ((p.mainN q : ℝ) ^ 2) ≤ ((101 : ℝ) / 100) ^ 2 * ((d : ℝ) ^ 2) := by
          have h0 : 0 ≤ (p.mainN q : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hε0_pos := p.ε₀_pos
        have hcoef : (298 : ℝ) / 1000 * (((101 : ℝ) / 100) ^ 2) ≤ (49 : ℝ) / 100 := by norm_num
        calc
          (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2)
            ≤ (298 : ℝ) / 1000 * p.ε₀ * (((101 : ℝ) / 100) ^ 2 * ((d : ℝ) ^ 2)) := by
                nlinarith [hε0_pos]
          _ = ((298 : ℝ) / 1000 * (((101 : ℝ) / 100) ^ 2)) * (p.ε₀ * ((d : ℝ) ^ 2)) := by ring
          _ ≤ (49 : ℝ) / 100 * (p.ε₀ * ((d : ℝ) ^ 2)) := by
                nlinarith [hε0_pos, sq_nonneg (d : ℝ)]
          _ ≤ p.ε₀ * ((d.choose 2 : ℕ) : ℝ) := by nlinarith [hε0_pos, hchoose_lo]
          _ ≤ ε * ((d.choose 2 : ℕ) : ℝ) := by
                nlinarith [hε0_le_ε, Nat.cast_nonneg (α := ℝ) (d.choose 2)]
          _ ≤ (neighborhoodNonedgeCount emb.Gstar v : ℝ) := hne_ge
      · right
        have hq_gt : (101 : ℝ) / 100 * (d : ℝ) < (q : ℝ) := lt_of_not_ge hq_small
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
        have hdq : (d : ℝ) / (q : ℝ) ≤ (100 : ℝ) / 101 := by
          rw [div_le_iff₀ hq_pos]
          linarith
        have hDstar_le : p.Dstar ≤ (1000001 : ℝ) / 1000000 := by
          unfold TCC4Params.Dstar TCC4Params.r
          have hεle := p.ε₀_le
          rw [inv_le_iff_one_le_mul₀ (by norm_num at hεle ⊢; linarith)]
          norm_num at hεle ⊢
          linarith
        have hg_lo : (9 : ℝ) / 1000 ≤ TCC4Params.g := by
          unfold TCC4Params.g TCC4Params.s TCC4Params.γ
          have hexp := Real.add_one_le_exp (-3 * ((1 : ℝ) / 100))
          nlinarith
        have hσ_hi : p.σ ≤ (1 : ℝ) / (10 : ℝ) ^ 12 := by
          unfold TCC4Params.σ
          have hεle := p.ε₀_le
          norm_num at hεle ⊢
          linarith
        have h1 : p.Dstar * (d : ℝ) / (q : ℝ) ≤ (1000001 : ℝ) / 1000000 * ((100 : ℝ) / 101) := by
          rw [mul_div_assoc]
          exact mul_le_mul hDstar_le hdq (by positivity) (by norm_num)
        nlinarith
    let s := trivialSiteSetup p emb.Gstar hd_pos hq hq_hi (fun v => by convert emb.hreg v)
      emb.φstar emb.hφstar hgain
    have hsd : s.d = d := rfl
    have hst0 : Nonempty (OrdinaryStageState s 0) := hd2 s (by omega)
    have hstB : Nonempty (OrdinaryStageState s p.B) :=
      iterate_ordinary_stages hst0 (fun j hj st => hd3 s (by omega) j hj st)
    obtain ⟨stB⟩ := hstB
    obtain ⟨col⟩ := hd4 s (by omega) stB
    let fstar : Fin emb.Nstar → Fin q := fun u => col.f_site (Sum.inl ⟨u, Finset.mem_univ u⟩)
    have hfstar_p : IsProperVertexColoring emb.Gstar q fstar := by
      intro u v huv
      exact col.hproper (Sum.inl ⟨u, Finset.mem_univ u⟩) (Sum.inl ⟨v, Finset.mem_univ v⟩) huv
    have hfstar_load : ∀ w : Fin emb.Nstar, incomingLoad emb.Gstar emb.φstar fstar w ≤ 2 := by
      intro w
      have hle := col.hload w
      have hcard_le : incomingLoad emb.Gstar emb.φstar fstar w ≤ s.siteRealLoad col.f_site w := by
        unfold incomingLoad SiteSetup.siteRealLoad
        refine Finset.card_le_card_of_injOn
          (fun x => (Sum.inl ⟨x, Finset.mem_univ x⟩ : s.Site)) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hadj, heq⟩
          refine ⟨x, Finset.mem_singleton_self x, hadj, ?_⟩
          exact congrArg some heq.symm
        · intro x₁ _ x₂ _ h
          have hsub : (⟨x₁, Finset.mem_univ x₁⟩ : {v : Fin emb.Nstar // v ∈ Finset.univ}) =
              ⟨x₂, Finset.mem_univ x₂⟩ := Sum.inl.inj h
          exact congrArg Subtype.val hsub
      exact le_trans hcard_le hle
    exact ⟨fun u => fstar (emb.ι u), pull_back_seed_coloring emb hfstar_p hfstar_load⟩

/-- **Assembly Theorem 2(b)**: `M1`..`M4` imply `PrescribedSeedSurplusFinStmt`. -/
theorem theorem2b_of_contracts
    (hM1 : M1Stmt) (hM2 : M2Stmt) (hM3 : M3Stmt) (hM4 : M4Stmt) :
    PrescribedSeedSurplusFinStmt := by
  rcases hM1 with ⟨_, hReg, _, hGreedy⟩
  rcases hM2 with ⟨hConc, hExp, hPilot⟩
  have hAdv := hM3 hConc hExp
  have hRes := hM4 hConc hExp
  intro lam hlam
  let ζ : ℝ := min ((1 : ℝ) / 10000) (Real.sqrt (min lam 1))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (Real.sqrt_pos.2 (lt_min hlam zero_lt_one))
  have hζ_le : ζ ≤ (1 : ℝ) / 10000 := min_le_left _ _
  let p : TCC4Params := ⟨ζ, hζ_pos, hζ_le⟩
  obtain ⟨d2, hd2⟩ := hPilot p
  obtain ⟨d3, hd3⟩ := hAdv p
  obtain ⟨d4, hd4⟩ := hRes p
  let d₀ : ℕ := max 1 (max d2 (max d3 d4))
  refine ⟨d₀, fun N G _ hdeg q φ hsur hq hφ => ?_⟩
  classical
  set d := G.maxDegree
  have hd_pos : 0 < d := by omega
  by_cases hbig : 2 * d + 1 ≤ q
  · obtain ⟨f, hfp, hfl⟩ := hGreedy N q G φ hbig hφ
    exact ⟨f, hfp, fun w => by rw [hfl w]; omega⟩
  · have hq_hi : q ≤ 2 * d := by omega
    obtain ⟨emb⟩ := hReg N d q q G φ hd_pos rfl le_rfl hq hφ
    let lam₁ : ℝ := min lam 1
    have hlam₁_pos : 0 < lam₁ := lt_min hlam zero_lt_one
    have hlam₁_le_one : lam₁ ≤ 1 := min_le_right _ _
    have hlam₁_le_lam : lam₁ ≤ lam := min_le_left _ _
    have hε0_le_lam₁ : p.ε₀ ≤ lam₁ / 100 := by
      have hsq : ζ ^ 2 ≤ lam₁ := by
        have h1 : ζ ≤ Real.sqrt lam₁ := min_le_right _ _
        calc
          ζ ^ 2 ≤ (Real.sqrt lam₁) ^ 2 := by nlinarith [hζ_pos]
          _ = lam₁ := Real.sq_sqrt hlam₁_pos.le
      show ζ ^ 2 / 100 ≤ lam₁ / 100
      linarith
    have hgain : ∀ v : Fin emb.Nstar,
        (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2) ≤ (neighborhoodNonedgeCount emb.Gstar v : ℝ) ∨
        2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / (q : ℝ)) := by
      intro _
      right
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
      have hsur₁ : (1 + lam₁) * (d : ℝ) ≤ (q : ℝ) := by
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
        nlinarith [hsur, hlam₁_le_lam]
      have hdq : (d : ℝ) / (q : ℝ) ≤ 1 / (1 + lam₁) := by
        rw [div_le_div_iff₀ hq_pos (by linarith)]
        linarith
      have hDstar_sub : p.Dstar - 1 ≤ 2 * p.r := by
        unfold TCC4Params.Dstar
        have hr0 := p.r_pos
        have hr1 := p.r_lt_half
        rw [sub_le_iff_le_add]
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      have h2r_le : 2 * p.r ≤ lam₁ / 1000 := by
        unfold TCC4Params.r
        linarith [hε0_le_lam₁]
      have hfrac : (1 : ℝ) - p.Dstar / (1 + lam₁) ≥ lam₁ / 4 := by
        have hden : 0 < 1 + lam₁ := by linarith
        have hstep : p.Dstar ≤ (1 - lam₁ / 4) * (1 + lam₁) := by
          nlinarith [hDstar_sub, h2r_le, hlam₁_le_one]
        have hdiv : p.Dstar / (1 + lam₁) ≤ 1 - lam₁ / 4 := (div_le_iff₀ hden).2 hstep
        linarith
      have hg_lo : (9 : ℝ) / 1000 ≤ TCC4Params.g := by
        unfold TCC4Params.g TCC4Params.s TCC4Params.γ
        have hexp := Real.add_one_le_exp (-3 * ((1 : ℝ) / 100))
        nlinarith
      have hD_mul : p.Dstar * (d : ℝ) / (q : ℝ) ≤ p.Dstar / (1 + lam₁) := by
        rw [mul_div_assoc]
        calc
          p.Dstar * ((d : ℝ) / (q : ℝ)) ≤ p.Dstar * (1 / (1 + lam₁)) :=
            mul_le_mul_of_nonneg_left hdq p.Dstar_pos.le
          _ = p.Dstar / (1 + lam₁) := by ring
      have hσ_le : 2 * p.σ ≤ lam₁ / 1000000 := by
        unfold TCC4Params.σ
        linarith [hε0_le_lam₁]
      nlinarith [hg_lo, hfrac, hD_mul, hσ_le, hlam₁_pos]
    let s := trivialSiteSetup p emb.Gstar hd_pos hq hq_hi (fun v => by convert emb.hreg v)
      emb.φstar emb.hφstar hgain
    have hsd : s.d = d := rfl
    have hst0 : Nonempty (OrdinaryStageState s 0) := hd2 s (by omega)
    have hstB : Nonempty (OrdinaryStageState s p.B) :=
      iterate_ordinary_stages hst0 (fun j hj st => hd3 s (by omega) j hj st)
    obtain ⟨stB⟩ := hstB
    obtain ⟨col⟩ := hd4 s (by omega) stB
    let fstar : Fin emb.Nstar → Fin q := fun u => col.f_site (Sum.inl ⟨u, Finset.mem_univ u⟩)
    have hfstar_p : IsProperVertexColoring emb.Gstar q fstar := by
      intro u v huv
      exact col.hproper (Sum.inl ⟨u, Finset.mem_univ u⟩) (Sum.inl ⟨v, Finset.mem_univ v⟩) huv
    have hfstar_load : ∀ w : Fin emb.Nstar, incomingLoad emb.Gstar emb.φstar fstar w ≤ 2 := by
      intro w
      have hle := col.hload w
      have hcard_le : incomingLoad emb.Gstar emb.φstar fstar w ≤ s.siteRealLoad col.f_site w := by
        unfold incomingLoad SiteSetup.siteRealLoad
        refine Finset.card_le_card_of_injOn
          (fun x => (Sum.inl ⟨x, Finset.mem_univ x⟩ : s.Site)) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hadj, heq⟩
          refine ⟨x, Finset.mem_singleton_self x, hadj, ?_⟩
          exact congrArg some heq.symm
        · intro x₁ _ x₂ _ h
          have hsub : (⟨x₁, Finset.mem_univ x₁⟩ : {v : Fin emb.Nstar // v ∈ Finset.univ}) =
              ⟨x₂, Finset.mem_univ x₂⟩ := Sum.inl.inj h
          exact congrArg Subtype.val hsub
      exact le_trans hcard_le hle
    exact ⟨fun u => fstar (emb.ι u), pull_back_seed_coloring emb hfstar_p hfstar_load⟩

/-- **Assembly Corollary to Theorem 2**: `M1`..`M5` imply `PrescribedSeedCorollaryFinStmt`. -/
theorem corollary2_of_contracts
    (hM1 : M1Stmt) (hM2 : M2Stmt) (hM3 : M3Stmt) (hM4 : M4Stmt) (hM5 : M5Stmt) :
    PrescribedSeedCorollaryFinStmt := by
  have h2a := theorem2a_of_contracts hM1 hM2 hM3 hM4
  rcases hM1 with ⟨hVizing, _, _, _⟩
  rcases hM5 with ⟨hClean, _⟩
  intro ε hε
  obtain ⟨d₀, hd₀⟩ := h2a ε hε
  refine ⟨max d₀ 1, fun N G _ hdeg hsp φ hφ => ?_⟩
  classical
  set d := G.maxDegree
  have hd_pos : 0 < d := by omega
  have hchi_lo : d ≤ chromaticIndex G := maxDegree_le_chromaticIndex G
  have hchi_hi : chromaticIndex G ≤ d + 1 := (chromaticIndex_le_iff G).2 (hVizing N G)
  by_cases hC1 : chromaticIndex G = d
  · -- Class 1: embed `φ : E → Fin d` into `Fin (d + 1)` omitting color `d`, then clean with `isClass1 = true`
    let φ₁ : G.edgeSet → Fin (d + 1) := fun e => Fin.castLE (by omega) (φ e)
    have hφ₁ : IsProperEdgeColoring G (d + 1) φ₁ := by
      intro e₁ e₂ hne hinc heq
      exact hφ e₁ e₂ hne hinc (Fin.castLE_injective _ heq)
    obtain ⟨f, hfp, hfload⟩ := hd₀ N G (by omega) hsp (d + 1) φ₁ le_rfl hφ₁
    have hlt : 0 < d + 1 ∧ ∀ e : G.edgeSet, (φ₁ e).1 < (d + 1) - 1 := by
      refine ⟨by omega, fun e => ?_⟩
      change (φ e).1 < d
      exact hC1 ▸ (φ e).2
    obtain ⟨fe, htot, hkeep, hdegH, hcompH⟩ :=
      hClean N (d + 1) G φ₁ f true hφ₁ hfp hfload (fun _ => hlt)
    have hEqK : d + 1 + 2 = chromaticIndex G + 3 := by omega
    let fvOut : Fin N → Fin (chromaticIndex G + 3) :=
      fun v => Fin.cast hEqK (Fin.castLE (by norm_num) (f v))
    let feOut : G.edgeSet → Fin (chromaticIndex G + 3) :=
      fun e => Fin.cast hEqK (fe e)
    have htotOut : IsTotalColoring G (chromaticIndex G + 3) fvOut feOut := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy heq
        exact htot.1 x y hxy (Fin.cast_injective hEqK heq)
      · intro e₁ e₂ hne hinc heq
        exact htot.2.1 e₁ e₂ hne hinc (Fin.cast_injective hEqK heq)
      · intro x e hx heq
        exact htot.2.2 x e hx (Fin.cast_injective hEqK heq)
    have hkeepOut : ∀ e : G.edgeSet,
        (∀ w ∈ (e : Sym2 (Fin N)), fvOut w ≠ Fin.castLE (Nat.le_add_right _ 3) (φ e)) →
          feOut e = Fin.castLE (Nat.le_add_right _ 3) (φ e) := by
      intro e hall
      have hall' : ∀ w ∈ (e : Sym2 (Fin N)),
          Fin.castLE (by norm_num : d + 1 ≤ d + 1 + 2) (f w) ≠
            Fin.castLE (by norm_num : d + 1 ≤ d + 1 + 2) (φ₁ e) := by
        intro w hw heq'
        apply hall w hw
        apply Fin.ext
        have hv := congrArg Fin.val heq'
        simpa [fvOut, φ₁] using hv
      have hk := hkeep e hall'
      apply Fin.ext
      have hv := congrArg Fin.val hk
      simpa [feOut, φ₁] using hv
    have hEqGraph :
        conflictGraph G (fun e => Fin.castLE (Nat.le_add_right _ 3) (φ e)) fvOut =
        conflictGraph G (fun e => Fin.castLE (by norm_num : d + 1 ≤ d + 1 + 2) (φ₁ e))
          (fun v => Fin.castLE (by norm_num : d + 1 ≤ d + 1 + 2) (f v)) := by
      ext u w
      simp only [conflictGraph]
      constructor
      · rintro ⟨hadj, h1 | h2⟩
        · refine ⟨hadj, Or.inl ?_⟩
          apply Fin.ext
          have hv := congrArg Fin.val h1
          simpa [fvOut, φ₁] using hv
        · refine ⟨hadj, Or.inr ?_⟩
          apply Fin.ext
          have hv := congrArg Fin.val h2
          simpa [fvOut, φ₁] using hv
      · rintro ⟨hadj, h1 | h2⟩
        · refine ⟨hadj, Or.inl ?_⟩
          apply Fin.ext
          have hv := congrArg Fin.val h1
          simpa [fvOut, φ₁] using hv
        · refine ⟨hadj, Or.inr ?_⟩
          apply Fin.ext
          have hv := congrArg Fin.val h2
          simpa [fvOut, φ₁] using hv
    refine ⟨fvOut, feOut, htotOut, hkeepOut, ?_, ?_⟩
    · rw [hEqGraph]; exact hdegH
    · rw [hEqGraph]; exact hcompH
  · -- Class 2: `chromaticIndex G = d + 1`, apply Theorem 2(a) directly and clean with `isClass1 = false`
    have hchi_eq : chromaticIndex G = d + 1 := by omega
    obtain ⟨f, hfp, hfload⟩ := hd₀ N G (by omega) hsp (chromaticIndex G) φ (by omega) hφ
    obtain ⟨fe, htot, hkeep, hdegH, hcompH⟩ :=
      hClean N (chromaticIndex G) G φ f false hφ hfp hfload (by simp)
    exact ⟨fun v => Fin.castLE (Nat.le_add_right _ 3) (f v), fe, htot, hkeep, hdegH, hcompH⟩

end TCC4

