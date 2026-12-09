module

public import TCC4.M6_DensePalette.Defs
public import TCC4.M6_DensePalette.BalancedLift
public import TCC4.M6_DensePalette.CircuitNetwork

@[expose] public section

/-!
# Section 6.2: Physical Trail Embedding and Circuit Extraction (`AbsorberEmbed`)

Provides:
1. One-step greedy pickers for neighbors, palette colors, rows, common colors, and length-3 paths
   in an `OrdinaryPaletteInstance η_p` avoiding forbidden vertices and sparse edge sets `F`.
2. Structured `StepData` / `StepValid` representing both old lifted arcs and embedded auxiliary
   trails, together with the exact local row-multiset balance identities.
3. Sequential greedy trail embedding (`embed_all_trails`) realizing all auxiliary arcs `E_aux` as
   pairwise edge-disjoint trails disjoint from `D`, keeping free-coordinate hit counts capped and
   ensuring every listed circuit `f : net.Circ` has pairwise distinct rows.
4. Circuit decomposition into a matching `M_f` and color-visit pairs `V_f` partitioning the exact
   same `Nodup` row set and reproducing `J_f` edge-for-edge.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4 TCC4.SpecGate

local infixl:50 " ~ " => List.Perm

/-! ### 1. Elementary Cardinality Helpers & One-Step Greedy Pickers -/

lemma real_neighbors_in_F_card_le {m q : ℕ} (F : Finset (AugEdge m q)) (u : Fin m) :
    (Finset.univ.filter fun w : Fin m => AugEdge.real s(u, w) ∈ F).card ≤ realDeg F u := by
  classical
  unfold realDeg
  refine Finset.card_le_card_of_injOn (fun w => AugEdge.real s(u, w)) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw, Sym2.mem_mk_left u w⟩
  · intro w₁ _ w₂ _ heq
    have hsym : s(u, w₁) = s(u, w₂) := by injection heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1

lemma req_colors_in_F_card_le {m q : ℕ} (F : Finset (AugEdge m q)) (u : Fin m) :
    (Finset.univ.filter fun c : Fin q => AugEdge.req u c ∈ F).card ≤ reqDeg F u := by
  classical
  unfold reqDeg
  refine Finset.card_le_card_of_injOn (fun c => AugEdge.req u c) ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc, rfl⟩
  · intro c₁ _ c₂ _ heq
    injection heq

lemma req_rows_in_F_card_le {m q : ℕ} (F : Finset (AugEdge m q)) (c : Fin q) :
    (Finset.univ.filter fun x : Fin m => AugEdge.req x c ∈ F).card ≤ colDeg F c := by
  classical
  unfold colDeg
  refine Finset.card_le_card_of_injOn (fun x => AugEdge.req x c) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, rfl⟩
  · intro x₁ _ x₂ _ heq
    injection heq

lemma exists_good_neighbor {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (u : Fin inst.m) (bad : Finset (Fin inst.m)) (F : Finset (AugEdge inst.m inst.Q₀))
    (hcap : ((bad.card + realDeg F u : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ)) :
    ∃ w : Fin inst.m, inst.C.Adj u w ∧ w ∉ bad ∧ AugEdge.real s(u, w) ∉ F := by
  classical
  let N := inst.C.neighborFinset u
  let B := bad ∪ Finset.univ.filter (fun w : Fin inst.m => AugEdge.real s(u, w) ∈ F)
  have hB : B.card ≤ bad.card + realDeg F u :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (real_neighbors_in_F_card_le F u) _)
  have hN : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (N.card : ℝ) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Instance.minDegree_ge inst hm u
  have hlt : B.card < N.card := by
    have h1 : (B.card : ℝ) ≤ ((bad.card + realDeg F u : ℕ) : ℝ) := by exact_mod_cast hB
    have h2 : (B.card : ℝ) < (N.card : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hcap hN)
    exact_mod_cast h2
  obtain ⟨w, hwN, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hwB
  exact ⟨w, (SimpleGraph.mem_neighborFinset inst.C u w).1 hwN, hwB.1, hwB.2⟩

lemma exists_good_color {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (u : Fin inst.m) (bad : Finset (Fin inst.Q₀)) (F : Finset (AugEdge inst.m inst.Q₀))
    (hcap : ((bad.card + reqDeg F u : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ)) :
    ∃ c : Fin inst.Q₀, c ∈ inst.P u ∧ c ∉ bad ∧ AugEdge.req u c ∉ F := by
  classical
  let B := bad ∪ Finset.univ.filter (fun c : Fin inst.Q₀ => AugEdge.req u c ∈ F)
  have hB : B.card ≤ bad.card + reqDeg F u :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (req_colors_in_F_card_le F u) _)
  have hP := Instance.palette_card_ge inst hm u
  have hlt : B.card < (inst.P u).card := by
    have h1 : (B.card : ℝ) ≤ ((bad.card + reqDeg F u : ℕ) : ℝ) := by exact_mod_cast hB
    have h2 : (B.card : ℝ) < ((inst.P u).card : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hcap hP)
    exact_mod_cast h2
  obtain ⟨c, hcP, hcB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hcB
  exact ⟨c, hcP, hcB.1, hcB.2⟩

lemma exists_good_row_admitting {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (c : Fin inst.Q₀) (bad : Finset (Fin inst.m)) (F : Finset (AugEdge inst.m inst.Q₀))
    (hcap : η_p * (inst.m : ℝ) + ((bad.card + colDeg F c : ℕ) : ℝ) < (inst.m : ℝ)) :
    ∃ x : Fin inst.m, c ∈ inst.P x ∧ x ∉ bad ∧ AugEdge.req x c ∉ F := by
  classical
  let B1 := Finset.univ.filter (fun x : Fin inst.m => c ∉ inst.P x)
  let B2 := Finset.univ.filter (fun x : Fin inst.m => AugEdge.req x c ∈ F)
  let B := B1 ∪ bad ∪ B2
  have hB : B.card ≤ B1.card + bad.card + colDeg F c := by
    have h1 : B.card ≤ (B1 ∪ bad).card + B2.card := Finset.card_union_le (B1 ∪ bad) B2
    have h2 : (B1 ∪ bad).card ≤ B1.card + bad.card := Finset.card_union_le B1 bad
    have h3 : B2.card ≤ colDeg F c := req_rows_in_F_card_le F c
    omega
  have hlt : B.card < (Finset.univ : Finset (Fin inst.m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (B.card : ℝ) ≤ (B1.card : ℝ) + ((bad.card + colDeg F c : ℕ) : ℝ) := by
      have : B.card ≤ B1.card + (bad.card + colDeg F c) := by omega
      exact_mod_cast this
    have h2 : (B1.card : ℝ) ≤ η_p * (inst.m : ℝ) := inst.hcol_omit c
    have h3 : (B.card : ℝ) < (inst.m : ℝ) := by linarith
    exact_mod_cast h3
  obtain ⟨x, _, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [B, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, Classical.not_not] at hxB
  exact ⟨x, hxB.1.1, hxB.1.2, hxB.2⟩

lemma exists_good_neighbor_admitting {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (x : Fin inst.m) (c : Fin inst.Q₀) (bad : Finset (Fin inst.m))
    (F : Finset (AugEdge inst.m inst.Q₀))
    (hcap : η_p * (inst.m : ℝ) + ((bad.card + realDeg F x + colDeg F c : ℕ) : ℝ) <
      (1 : ℝ) / 5 * (inst.m : ℝ)) :
    ∃ y : Fin inst.m, inst.C.Adj x y ∧ c ∈ inst.P y ∧ y ∉ bad ∧
      AugEdge.real s(x, y) ∉ F ∧ AugEdge.req y c ∉ F := by
  classical
  let N := inst.C.neighborFinset x
  let B1 := Finset.univ.filter (fun y : Fin inst.m => c ∉ inst.P y)
  let B2 := Finset.univ.filter (fun y : Fin inst.m => AugEdge.real s(x, y) ∈ F)
  let B3 := Finset.univ.filter (fun y : Fin inst.m => AugEdge.req y c ∈ F)
  let B := B1 ∪ bad ∪ B2 ∪ B3
  have hB : B.card ≤ B1.card + (bad.card + realDeg F x + colDeg F c) := by
    have h1 : B.card ≤ (B1 ∪ bad ∪ B2).card + B3.card := Finset.card_union_le (B1 ∪ bad ∪ B2) B3
    have h2 : (B1 ∪ bad ∪ B2).card ≤ (B1 ∪ bad).card + B2.card := Finset.card_union_le (B1 ∪ bad) B2
    have h3 : (B1 ∪ bad).card ≤ B1.card + bad.card := Finset.card_union_le B1 bad
    have h4 : B2.card ≤ realDeg F x := real_neighbors_in_F_card_le F x
    have h5 : B3.card ≤ colDeg F c := req_rows_in_F_card_le F c
    omega
  have hN : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (N.card : ℝ) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Instance.minDegree_ge inst hm x
  have hlt : B.card < N.card := by
    have h1 : (B.card : ℝ) ≤ (B1.card : ℝ) + ((bad.card + realDeg F x + colDeg F c : ℕ) : ℝ) := by
      exact_mod_cast hB
    have h2 : (B1.card : ℝ) ≤ η_p * (inst.m : ℝ) := inst.hcol_omit c
    have h3 : (B.card : ℝ) < (N.card : ℝ) := by linarith
    exact_mod_cast h3
  obtain ⟨y, hyN, hyB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [B, B1, B2, B3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, Classical.not_not] at hyB
  exact ⟨y, (SimpleGraph.mem_neighborFinset inst.C x y).1 hyN, hyB.1.1.1, hyB.1.1.2, hyB.1.2, hyB.2⟩

lemma exists_good_common_color {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (rows : Finset (Fin inst.m)) (badCols : Finset (Fin inst.Q₀))
    (F : Finset (AugEdge inst.m inst.Q₀)) (ΔF : ℕ)
    (hF : ∀ r ∈ rows, reqDeg F r ≤ ΔF)
    (hcap : (badCols.card : ℝ) + (rows.card : ℝ) * (η_p * (inst.m : ℝ) + (ΔF : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ)) :
    ∃ z : Fin inst.Q₀, z ∉ badCols ∧
      ∀ r ∈ rows, z ∈ inst.P r ∧ AugEdge.req r z ∉ F := by
  classical
  let badRow : Fin inst.m → Finset (Fin inst.Q₀) := fun r =>
    ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P r) ∪
      Finset.univ.filter (fun z : Fin inst.Q₀ => AugEdge.req r z ∈ F)
  let B := badCols ∪ rows.biUnion badRow
  have hbr : ∀ r ∈ rows, ((badRow r).card : ℝ) ≤ η_p * (inst.m : ℝ) + (ΔF : ℝ) := by
    intro r hr
    have hu : (badRow r).card ≤ ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P r).card +
        (Finset.univ.filter (fun z : Fin inst.Q₀ => AugEdge.req r z ∈ F)).card :=
      Finset.card_union_le _ _
    have hsd : ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P r).card = inst.Q₀ - (inst.P r).card := by
      simp [Finset.card_sdiff]
    have hreq : (Finset.univ.filter (fun z : Fin inst.Q₀ => AugEdge.req r z ∈ F)).card ≤ ΔF :=
      (req_colors_in_F_card_le F r).trans (hF r hr)
    have hnat : (badRow r).card ≤ (inst.Q₀ - (inst.P r).card) + ΔF := by omega
    have hcast : ((badRow r).card : ℝ) ≤ ((inst.Q₀ - (inst.P r).card : ℕ) : ℝ) + (ΔF : ℝ) := by
      exact_mod_cast hnat
    linarith [inst.hrow_omit r]
  have hB : (B.card : ℝ) ≤ (badCols.card : ℝ) + (rows.card : ℝ) * (η_p * (inst.m : ℝ) + (ΔF : ℝ)) := by
    have h1 : B.card ≤ badCols.card + (rows.biUnion badRow).card := Finset.card_union_le _ _
    have h2 : (rows.biUnion badRow).card ≤ ∑ r ∈ rows, (badRow r).card := Finset.card_biUnion_le
    have h3 : (B.card : ℝ) ≤ (badCols.card : ℝ) + ∑ r ∈ rows, ((badRow r).card : ℝ) := by
      have : B.card ≤ badCols.card + ∑ r ∈ rows, (badRow r).card := h1.trans (Nat.add_le_add_left h2 _)
      exact_mod_cast this
    have h4 : ∑ r ∈ rows, ((badRow r).card : ℝ) ≤
        ∑ _r ∈ rows, (η_p * (inst.m : ℝ) + (ΔF : ℝ)) := Finset.sum_le_sum hbr
    simp only [Finset.sum_const, nsmul_eq_mul] at h4
    linarith
  have hQ : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (inst.Q₀ : ℝ) := Instance.Q₀_ge inst hm
  have hlt : B.card < (Finset.univ : Finset (Fin inst.Q₀)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hreal : (B.card : ℝ) < (inst.Q₀ : ℝ) := by linarith
    exact_mod_cast hreal
  obtain ⟨z, _, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [B, badRow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_filter, not_or, not_exists, not_and, Classical.not_not] at hzB
  exact ⟨z, hzB.1, fun r hr => hzB.2 r hr⟩

lemma exists_good_switch_path {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (x y : Fin inst.m) (c z : Fin inst.Q₀)
    (badRows : Finset (Fin inst.m)) (F : Finset (AugEdge inst.m inst.Q₀)) (ΔF : ℕ)
    (hF_row : ∀ w : Fin inst.m, realDeg F w ≤ ΔF)
    (hF_col : colDeg F c ≤ ΔF ∧ colDeg F z ≤ ΔF)
    (hcap : (2 * ((badRows.card : ℝ) + 2 * η_p * (inst.m : ℝ) + 2 * (ΔF : ℝ)) + 3 * (ΔF : ℝ)) *
      (inst.m : ℝ) < (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2)) :
    ∃ a b : Fin inst.m,
      inst.C.Adj x a ∧ inst.C.Adj a b ∧ inst.C.Adj b y ∧ a ≠ b ∧
      a ∉ badRows ∧ b ∉ badRows ∧
      c ∈ inst.P a ∧ z ∈ inst.P a ∧ c ∈ inst.P b ∧ z ∈ inst.P b ∧
      AugEdge.real s(x, a) ∉ F ∧ AugEdge.real s(a, b) ∉ F ∧ AugEdge.real s(b, y) ∉ F ∧
      AugEdge.req a c ∉ F ∧ AugEdge.req a z ∉ F ∧
      AugEdge.req b c ∉ F ∧ AugEdge.req b z ∉ F := by
  classical
  let Bc := Finset.univ.filter (fun v : Fin inst.m => c ∉ inst.P v)
  let Bz := Finset.univ.filter (fun v : Fin inst.m => z ∉ inst.P v)
  let Fc := Finset.univ.filter (fun v : Fin inst.m => AugEdge.req v c ∈ F)
  let Fz := Finset.univ.filter (fun v : Fin inst.m => AugEdge.req v z ∈ F)
  let bad := badRows ∪ Bc ∪ Bz ∪ Fc ∪ Fz
  have hbad_le : (bad.card : ℝ) ≤ (badRows.card : ℝ) + 2 * η_p * (inst.m : ℝ) + 2 * (ΔF : ℝ) := by
    have h1 : bad.card ≤ (badRows ∪ Bc ∪ Bz ∪ Fc).card + Fz.card :=
      Finset.card_union_le (badRows ∪ Bc ∪ Bz ∪ Fc) Fz
    have h2 : (badRows ∪ Bc ∪ Bz ∪ Fc).card ≤ (badRows ∪ Bc ∪ Bz).card + Fc.card :=
      Finset.card_union_le (badRows ∪ Bc ∪ Bz) Fc
    have h3 : (badRows ∪ Bc ∪ Bz).card ≤ (badRows ∪ Bc).card + Bz.card :=
      Finset.card_union_le (badRows ∪ Bc) Bz
    have h4 : (badRows ∪ Bc).card ≤ badRows.card + Bc.card := Finset.card_union_le badRows Bc
    have h5 : Fc.card ≤ ΔF := (req_rows_in_F_card_le F c).trans hF_col.1
    have h6 : Fz.card ≤ ΔF := (req_rows_in_F_card_le F z).trans hF_col.2
    have hnat : bad.card ≤ badRows.card + Bc.card + Bz.card + ΔF + ΔF := by omega
    have hcast : (bad.card : ℝ) ≤ (badRows.card : ℝ) + (Bc.card : ℝ) + (Bz.card : ℝ) +
        (ΔF : ℝ) + (ΔF : ℝ) := by exact_mod_cast hnat
    linarith [inst.hcol_omit c, inst.hcol_omit z]
  have hw := Instance.walks_surviving_exclusions inst x y bad bad F ΔF hF_row
  set G := Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
    inst.C.Adj x xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 y ∧
    xy.1 ∉ bad ∧ xy.2 ∉ bad ∧
    AugEdge.real s(x, xy.1) ∉ F ∧
    AugEdge.real s(xy.1, xy.2) ∉ F ∧
    AugEdge.real s(xy.2, y) ∉ F
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    have hcoeff : (((bad.card + bad.card + 3 * ΔF : ℕ) : ℝ)) ≤
        2 * ((badRows.card : ℝ) + 2 * η_p * (inst.m : ℝ) + 2 * (ΔF : ℝ)) + 3 * (ΔF : ℝ) := by
      push_cast
      linarith
    have hmul : (((bad.card + bad.card + 3 * ΔF : ℕ) : ℝ)) * (inst.m : ℝ) ≤
        (2 * ((badRows.card : ℝ) + 2 * η_p * (inst.m : ℝ) + 2 * (ΔF : ℝ)) + 3 * (ΔF : ℝ)) *
          (inst.m : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    linarith
  have hG_ne : G.Nonempty := Finset.card_pos.1 (by exact_mod_cast hG_pos)
  obtain ⟨⟨a, b⟩, hab⟩ := hG_ne
  simp only [G, bad, Bc, Bz, Fc, Fz, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, not_or, Classical.not_not] at hab
  rcases hab with ⟨hxa, hab_adj, hby, ⟨⟨⟨⟨ha_br, ha_c⟩, ha_z⟩, ha_fc⟩, ha_fz⟩,
    ⟨⟨⟨⟨hb_br, hb_c⟩, hb_z⟩, hb_fc⟩, hb_fz⟩, he1, he2, he3⟩
  exact ⟨a, b, hxa, hab_adj, hby, inst.C.ne_of_adj hab_adj, ha_br, hb_br,
    ha_c, ha_z, hb_c, hb_z, he1, he2, he3, ha_fc, ha_fz, hb_fc, hb_fz⟩

/-! ### 2. Physical Roles, Uniform `StepData`, and Local Row-Balance Identities -/

/-- Physical role of a vertex in `FormalOldVert m q ⊕ V_new`. -/
inductive PhysRole (m q : ℕ) where
  | rowA (v : Fin m)
  | rowB (v : Fin m)
  | col (c : Fin q)
  deriving DecidableEq

/-- Map `FormalOldVert m q ⊕ V_new` to its physical role using an injection `ι_new : V_new ↪ Fin q`. -/
def vertRole {m q : ℕ} {V_new : Type} (ι_new : V_new ↪ Fin q) :
    FormalOldVert m q ⊕ V_new → PhysRole m q
  | .inl (.rowA v) => .rowA v
  | .inl (.rowB v) => .rowB v
  | .inl (.col c) => .col c
  | .inr x => .col (ι_new x)

/-- Singleton list `[v]` when role is `rowA v`, else `[]`. -/
def roleRowA {m q : ℕ} : PhysRole m q → List (Fin m)
  | .rowA v => [v]
  | _ => []

/-- Singleton list `[v]` when role is `rowB v`, else `[]`. -/
def roleRowB {m q : ℕ} : PhysRole m q → List (Fin m)
  | .rowB v => [v]
  | _ => []

/-- Singleton list `[v]` when role is `rowA v` or `rowB v`, else `[]`. -/
def roleRow {m q : ℕ} : PhysRole m q → List (Fin m)
  | .rowA v => [v]
  | .rowB v => [v]
  | .col _ => []

lemma roleRowA_append_roleRowB {m q : ℕ} (r : PhysRole m q) :
    roleRowA r ++ roleRowB r = roleRow r := by
  cases r <;> rfl

/-- Uniform structured representation of a single directed step (either an old lifted arc or an
embedded auxiliary trail) between roles `r_t` and `r_h`. -/
structure StepData (m q : ℕ) where
  realPairs : List (Fin m × Fin m)
  intVisits : List (Fin m × Fin q × Fin m)
  leftRow : Option (Fin m)
  rightRow : Option (Fin m)
  freeRows : List (Fin m)
  freeCols : List (Fin q)

/-- Augmented edge list produced by a `StepData` between `r_t` and `r_h`. -/
def stepEdgeList {m q : ℕ} (r_t r_h : PhysRole m q) (s : StepData m q) : List (AugEdge m q) :=
  (s.realPairs.map fun p => AugEdge.real s(p.1, p.2)) ++
  (s.intVisits.flatMap fun t => [AugEdge.req t.1 t.2.1, AugEdge.req t.2.2 t.2.1]) ++
  (match r_t, s.leftRow with | .col c, some x => [AugEdge.req x c] | _, _ => []) ++
  (match r_h, s.rightRow with | .col c, some y => [AugEdge.req y c] | _, _ => [])

/-- Augmented edge `Finset` produced by a `StepData`. -/
def stepEdgeFinset {m q : ℕ} (r_t r_h : PhysRole m q) (s : StepData m q) : Finset (AugEdge m q) :=
  (stepEdgeList r_t r_h s).toFinset

/-- Validity invariants of `StepData` between `r_t` and `r_h` in `inst`. -/
structure StepValid {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (r_t r_h : PhysRole inst.m inst.Q₀) (s : StepData inst.m inst.Q₀) : Prop where
  hleft_some : ∀ c, r_t = .col c → ∃ x, s.leftRow = some x ∧ c ∈ inst.P x
  hleft_none : (∀ c, r_t ≠ .col c) → s.leftRow = none
  hright_some : ∀ c, r_h = .col c → ∃ y, s.rightRow = some y ∧ c ∈ inst.P y
  hright_none : (∀ c, r_h ≠ .col c) → s.rightRow = none
  hreal_adj : ∀ p ∈ s.realPairs, inst.C.Adj p.1 p.2
  hint_pal : ∀ t ∈ s.intVisits, t.2.1 ∈ inst.P t.1 ∧ t.2.1 ∈ inst.P t.2.2
  hint_col_free : ∀ t ∈ s.intVisits, t.2.1 ∈ s.freeCols
  hperm_real : (s.realPairs.flatMap fun p => [p.1, p.2]).Perm
    (roleRowA r_t ++ s.freeRows ++ roleRowB r_h)
  hperm_visit : (s.intVisits.flatMap (fun t => [t.1, t.2.2]) ++
    s.leftRow.toList ++ s.rightRow.toList).Perm
    (roleRowB r_t ++ s.freeRows ++ roleRowA r_h)
  hfree_nodup : s.freeRows.Nodup
  hfree_disj_t : ∀ r ∈ s.freeRows, r ∉ roleRow r_t
  hfree_disj_h : ∀ r ∈ s.freeRows, r ∉ roleRow r_h
  hfreeRows_len : s.freeRows.length ≤ 3
  hfreeCols_len : s.freeCols.length ≤ 1
  hrealPairs_len : s.realPairs.length ≤ 2
  hintVisits_len : s.intVisits.length ≤ 1

lemma stepEdgeFinset_subset_augEdges {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {r_t r_h : PhysRole inst.m inst.Q₀} {s : StepData inst.m inst.Q₀}
    (hv : StepValid inst r_t r_h s) :
    stepEdgeFinset r_t r_h s ⊆ Instance.augEdges inst := by
  intro ae hae
  simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.mem_append,
    List.mem_map, List.mem_flatMap] at hae
  rcases hae with ((⟨p, hp, rfl⟩ | ⟨t, ht, hmem⟩) | hl) | hr
  · exact (Instance.mem_augEdges_real inst _).2 (inst.C.mem_edgeSet.2 (hv.hreal_adj p hp))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact (Instance.mem_augEdges_req inst _ _).2 (hv.hint_pal t ht).1
    · exact (Instance.mem_augEdges_req inst _ _).2 (hv.hint_pal t ht).2
  · cases hrt : r_t with
    | rowA _ => simp [hrt] at hl
    | rowB _ => simp [hrt] at hl
    | col c =>
      cases hlr : s.leftRow with
      | none => simp [hrt, hlr] at hl
      | some x =>
        simp only [hrt, hlr, List.mem_singleton] at hl
        subst hl
        obtain ⟨x', hx', hP⟩ := hv.hleft_some c hrt
        rw [hlr] at hx'; injection hx' with hxx; subst hxx
        exact (Instance.mem_augEdges_req inst _ _).2 hP
  · cases hrh : r_h with
    | rowA _ => simp [hrh] at hr
    | rowB _ => simp [hrh] at hr
    | col c =>
      cases hrr : s.rightRow with
      | none => simp [hrh, hrr] at hr
      | some y =>
        simp only [hrh, hrr, List.mem_singleton] at hr
        subst hr
        obtain ⟨y', hy', hP⟩ := hv.hright_some c hrh
        rw [hrr] at hy'; injection hy' with hyy; subst hyy
        exact (Instance.mem_augEdges_req inst _ _).2 hP

lemma stepEdgeFinset_row_deg_le {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {r_t r_h : PhysRole inst.m inst.Q₀} {s : StepData inst.m inst.Q₀}
    (hv : StepValid inst r_t r_h s) (v : Fin inst.m) :
    augDeg (stepEdgeFinset r_t r_h s) (.inl v) ≤
      (if v ∈ roleRow r_t then 2 else 0) +
      (if v ∈ roleRow r_h then 2 else 0) +
      (if v ∈ s.freeRows then 2 else 0) := by
  classical
  -- Count real edges and requests incident to v directly via the two row-balance permutations!
  have hreal_mem : ∀ p ∈ s.realPairs, v ∈ s(p.1, p.2) →
      v ∈ roleRowA r_t ++ s.freeRows ++ roleRowB r_h := by
    intro p hp hvmem
    rw [← hv.hperm_real.mem_iff]
    rw [List.mem_flatMap]
    refine ⟨p, hp, ?_⟩
    rw [Sym2.mem_iff] at hvmem
    simp [hvmem]
  have hvisit_mem : ∀ t ∈ s.intVisits, (v = t.1 ∨ v = t.2.2) →
      v ∈ roleRowB r_t ++ s.freeRows ++ roleRowA r_h := by
    intro t ht hvmem
    rw [← hv.hperm_visit.mem_iff]
    simp only [List.mem_append, List.mem_flatMap]
    left; left
    refine ⟨t, ht, ?_⟩
    simp [hvmem]
  have hleft_mem : ∀ x, s.leftRow = some x → v = x →
      v ∈ roleRowB r_t ++ s.freeRows ++ roleRowA r_h := by
    intro x hx hvx
    rw [← hv.hperm_visit.mem_iff]
    simp [hx, hvx]
  have hright_mem : ∀ y, s.rightRow = some y → v = y →
      v ∈ roleRowB r_t ++ s.freeRows ++ roleRowA r_h := by
    intro y hy hvy
    rw [← hv.hperm_visit.mem_iff]
    simp [hy, hvy]
  -- Upper bound `realDeg` by `count v (roleRowA r_t ++ s.freeRows ++ roleRowB r_h)`
  -- and `reqDeg` by `count v (roleRowB r_t ++ s.freeRows ++ roleRowA r_h)`.
  have hcount_le_real : realDeg (stepEdgeFinset r_t r_h s) v ≤
      (roleRowA r_t ++ s.freeRows ++ roleRowB r_h).count v := by
    rw [← hv.hperm_real.count_eq]
    have hsub : (stepEdgeFinset r_t r_h s).filter (isRealInc v) ⊆
        (s.realPairs.filter (fun p => p.1 = v ∨ p.2 = v)).toFinset.image
          (fun p => AugEdge.real s(p.1, p.2)) := by
      intro ae hae
      simp only [Finset.mem_filter, stepEdgeFinset, List.mem_toFinset, stepEdgeList,
        List.mem_append, List.mem_map, List.mem_flatMap] at hae
      rcases hae with ⟨((⟨p, hp, rfl⟩ | ⟨t, _, hmem⟩) | hl) | hr, hinc⟩
      · simp only [isRealInc, Sym2.mem_iff] at hinc
        refine Finset.mem_image.2 ⟨p, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hp, by rcases hinc with rfl | rfl <;> simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [isRealInc] at hinc
      · cases hr_t : r_t with
        | rowA _ => simp [hr_t] at hl
        | rowB _ => simp [hr_t] at hl
        | col c =>
          cases hlr : s.leftRow with
          | none => simp [hr_t, hlr] at hl
          | some x => simp [hr_t, hlr] at hl; rw [hl] at hinc; simp [isRealInc] at hinc
      · cases hr_h : r_h with
        | rowA _ => simp [hr_h] at hr
        | rowB _ => simp [hr_h] at hr
        | col c =>
          cases hrr : s.rightRow with
          | none => simp [hr_h, hrr] at hr
          | some x => simp [hr_h, hrr] at hr; rw [hr] at hinc; simp [isRealInc] at hinc
    calc realDeg (stepEdgeFinset r_t r_h s) v
        ≤ ((s.realPairs.filter (fun p => p.1 = v ∨ p.2 = v)).toFinset.image
            (fun p => AugEdge.real s(p.1, p.2))).card := Finset.card_le_card hsub
      _ ≤ (s.realPairs.filter (fun p => p.1 = v ∨ p.2 = v)).toFinset.card := Finset.card_image_le
      _ ≤ (s.realPairs.filter (fun p => p.1 = v ∨ p.2 = v)).length := List.toFinset_card_le _
      _ ≤ (s.realPairs.flatMap fun p => [p.1, p.2]).count v := by
        clear hsub hreal_mem hvisit_mem hleft_mem hright_mem
        induction s.realPairs with
        | nil => simp
        | cons p ps ih =>
          rw [List.filter_cons, List.flatMap_cons, List.count_append]
          by_cases hp : p.1 = v ∨ p.2 = v
          · have hstep : 1 ≤ [p.1, p.2].count v := by rcases hp with rfl | rfl <;> simp
            simp only [decide_eq_true hp, ↓reduceIte, List.length_cons]
            omega
          · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
            omega
  have hcount_le_req : reqDeg (stepEdgeFinset r_t r_h s) v ≤
      (roleRowB r_t ++ s.freeRows ++ roleRowA r_h).count v := by
    rw [← hv.hperm_visit.count_eq]
    -- Each occurrence in `stepEdgeFinset` with `isReqRow v` comes from `intVisits`, `leftRow`, or `rightRow`.
    let L1 := (s.intVisits.flatMap fun t => [AugEdge.req t.1 t.2.1, AugEdge.req t.2.2 t.2.1]).filter
      (fun ae => decide (isReqRow v ae))
    let L2 := (match r_t, s.leftRow with | .col c, some x => [AugEdge.req x c] | _, _ => []).filter
      (fun ae => decide (isReqRow v ae))
    let L3 := (match r_h, s.rightRow with | .col c, some y => [AugEdge.req y c] | _, _ => []).filter
      (fun ae => decide (isReqRow v ae))
    have hsub : (stepEdgeFinset r_t r_h s).filter (isReqRow v) ⊆ (L1 ++ L2 ++ L3).toFinset := by
      intro ae hae
      simp only [Finset.mem_filter, stepEdgeFinset, List.mem_toFinset, stepEdgeList,
        List.mem_append, List.mem_map] at hae
      rw [List.mem_toFinset, List.mem_append, List.mem_append]
      rcases hae with ⟨((⟨p, _, rfl⟩ | h1) | h2) | h3, hinc⟩
      · simp [isReqRow] at hinc
      · left; left; exact List.mem_filter.2 ⟨h1, decide_eq_true hinc⟩
      · left; right
        dsimp only [L2]
        cases hrt : r_t <;> cases hlr : s.leftRow <;> simp only [hrt, hlr] at h2 ⊢ <;>
          exact List.mem_filter.2 ⟨h2, decide_eq_true hinc⟩
      · right
        dsimp only [L3]
        cases hrh : r_h <;> cases hrr : s.rightRow <;> simp only [hrh, hrr] at h3 ⊢ <;>
          exact List.mem_filter.2 ⟨h3, decide_eq_true hinc⟩
    have hL1 : L1.length ≤ (s.intVisits.flatMap fun t => [t.1, t.2.2]).count v := by
      dsimp only [L1]
      induction s.intVisits with
      | nil => simp
      | cons t ts ih =>
        have hstep : ([AugEdge.req t.1 t.2.1, AugEdge.req t.2.2 t.2.1].filter
            (fun ae => decide (isReqRow v ae))).length ≤ [t.1, t.2.2].count v := by
          by_cases h1 : t.1 = v <;> by_cases h2 : t.2.2 = v <;> simp [isReqRow, h1, h2]
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.flatMap_cons,
          List.count_append]
        exact Nat.add_le_add hstep ih
    have hL2 : L2.length ≤ s.leftRow.toList.count v := by
      dsimp only [L2]
      cases r_t <;> cases s.leftRow <;> simp [isReqRow]
      rename_i c x
      by_cases h : x = v <;> simp [h]
    have hL3 : L3.length ≤ s.rightRow.toList.count v := by
      dsimp only [L3]
      cases r_h <;> cases s.rightRow <;> simp [isReqRow]
      rename_i c y
      by_cases h : y = v <;> simp [h]
    calc reqDeg (stepEdgeFinset r_t r_h s) v
        ≤ (L1 ++ L2 ++ L3).toFinset.card := Finset.card_le_card hsub
      _ ≤ (L1 ++ L2 ++ L3).length := List.toFinset_card_le _
      _ = L1.length + L2.length + L3.length := by rw [List.length_append, List.length_append]
      _ ≤ (s.intVisits.flatMap (fun t => [t.1, t.2.2]) ++
            s.leftRow.toList ++ s.rightRow.toList).count v := by
        simp only [List.count_append]; omega
  rw [augDeg_row_eq]
  have hfree_c : s.freeRows.count v ≤ if v ∈ s.freeRows then 1 else 0 := by
    by_cases hv' : v ∈ s.freeRows
    · simp only [hv', ↓reduceIte]
      exact List.nodup_iff_count_le_one.1 hv.hfree_nodup v
    · simp [hv', List.count_eq_zero.2 hv']
  have hrA_t : (roleRowA r_t).count v + (roleRowB r_t).count v ≤ if v ∈ roleRow r_t then 1 else 0 := by
    cases r_t <;> simp [roleRowA, roleRowB, roleRow]
    · rename_i u; by_cases h : u = v <;> simp [h]
    · rename_i u; by_cases h : u = v <;> simp [h]
  have hrA_h : (roleRowA r_h).count v + (roleRowB r_h).count v ≤ if v ∈ roleRow r_h then 1 else 0 := by
    cases r_h <;> simp [roleRowA, roleRowB, roleRow]
    · rename_i u; by_cases h : u = v <;> simp [h]
    · rename_i u; by_cases h : u = v <;> simp [h]
  simp only [List.count_append] at hcount_le_real hcount_le_req
  have htot : realDeg (stepEdgeFinset r_t r_h s) v + reqDeg (stepEdgeFinset r_t r_h s) v ≤
      ((roleRowA r_t).count v + (roleRowB r_t).count v) +
      ((roleRowA r_h).count v + (roleRowB r_h).count v) +
      2 * s.freeRows.count v := by omega
  have hfinal : ((roleRowA r_t).count v + (roleRowB r_t).count v) +
      ((roleRowA r_h).count v + (roleRowB r_h).count v) + 2 * s.freeRows.count v ≤
      (if v ∈ roleRow r_t then 2 else 0) + (if v ∈ roleRow r_h then 2 else 0) +
      (if v ∈ s.freeRows then 2 else 0) := by
    split_ifs at hrA_t hrA_h hfree_c ⊢ <;> omega
  exact htot.trans hfinal

lemma stepEdgeFinset_col_deg_le {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {r_t r_h : PhysRole inst.m inst.Q₀} {s : StepData inst.m inst.Q₀}
    (hv : StepValid inst r_t r_h s) (c : Fin inst.Q₀) :
    augDeg (stepEdgeFinset r_t r_h s) (.inr c) ≤
      (if r_t = .col c then 1 else 0) +
      (if r_h = .col c then 1 else 0) +
      (if c ∈ s.freeCols then 2 else 0) := by
  classical
  rw [augDeg_col_eq]
  let L1 := (s.intVisits.flatMap fun t => [AugEdge.req t.1 t.2.1, AugEdge.req t.2.2 t.2.1]).filter
    (fun ae => decide (isReqCol c ae))
  let L2 := (match r_t, s.leftRow with | .col c', some x => [AugEdge.req x c'] | _, _ => []).filter
    (fun ae => decide (isReqCol c ae))
  let L3 := (match r_h, s.rightRow with | .col c', some y => [AugEdge.req y c'] | _, _ => []).filter
    (fun ae => decide (isReqCol c ae))
  have hsub : (stepEdgeFinset r_t r_h s).filter (isReqCol c) ⊆ (L1 ++ L2 ++ L3).toFinset := by
    intro ae hae
    simp only [Finset.mem_filter, stepEdgeFinset, List.mem_toFinset, stepEdgeList,
      List.mem_append, List.mem_map] at hae
    rw [List.mem_toFinset, List.mem_append, List.mem_append]
    rcases hae with ⟨((⟨p, _, rfl⟩ | h1) | h2) | h3, hinc⟩
    · simp [isReqCol] at hinc
    · left; left; exact List.mem_filter.2 ⟨h1, decide_eq_true hinc⟩
    · left; right
      dsimp only [L2]
      cases hrt : r_t <;> cases hlr : s.leftRow <;> simp only [hrt, hlr] at h2 ⊢ <;>
        exact List.mem_filter.2 ⟨h2, decide_eq_true hinc⟩
    · right
      dsimp only [L3]
      cases hrh : r_h <;> cases hrr : s.rightRow <;> simp only [hrh, hrr] at h3 ⊢ <;>
        exact List.mem_filter.2 ⟨h3, decide_eq_true hinc⟩
  have hL1 : L1.length ≤ if c ∈ s.freeCols then 2 else 0 := by
    dsimp only [L1]
    have hlen := hv.hintVisits_len
    have hfree := hv.hint_col_free
    cases hvs : s.intVisits with
    | nil => simp
    | cons t ts =>
      rw [hvs] at hlen hfree
      have hts : ts = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hts
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
        List.filter_nil, isReqCol]
      by_cases hc : t.2.1 = c
      · have hmem : c ∈ s.freeCols := hc ▸ hfree t (List.mem_cons_self ..)
        simp [hc, hmem]
      · simp [hc]
  have hL2 : L2.length ≤ if r_t = .col c then 1 else 0 := by
    dsimp only [L2]
    cases r_t <;> cases s.leftRow <;> simp [isReqCol]
    rename_i c' x
    by_cases h : c' = c <;> simp [h]
  have hL3 : L3.length ≤ if r_h = .col c then 1 else 0 := by
    dsimp only [L3]
    cases r_h <;> cases s.rightRow <;> simp [isReqCol]
    rename_i c' y
    by_cases h : c' = c <;> simp [h]
  calc colDeg (stepEdgeFinset r_t r_h s) c
      ≤ (L1 ++ L2 ++ L3).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L1 ++ L2 ++ L3).length := List.toFinset_card_le _
    _ = L1.length + L2.length + L3.length := by rw [List.length_append, List.length_append]
    _ ≤ (if r_t = .col c then 1 else 0) + (if r_h = .col c then 1 else 0) +
        (if c ∈ s.freeCols then 2 else 0) := by omega

/-! ### 3. Old Lifted Arc `StepData` and Five-Case Auxiliary Trail Builder -/

/-- `StepData` for a lifted old arc `(ae, b)` of `D ⊆ augEdges inst`. -/
def oldStepData {m q : ℕ} : AugEdge m q × Bool → StepData m q
  | (.real e, false) =>
      ⟨[((sym2OrderedPair e).1, (sym2OrderedPair e).2)], [], none, none, [], []⟩
  | (.real e, true) =>
      ⟨[((sym2OrderedPair e).2, (sym2OrderedPair e).1)], [], none, none, [], []⟩
  | (.req v _, false) => ⟨[], [], none, some v, [], []⟩
  | (.req v _, true) => ⟨[], [], some v, none, [], []⟩

lemma oldStepData_valid {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {V_new : Type} (ι_new : V_new ↪ Fin inst.Q₀)
    (a : AugEdge inst.m inst.Q₀ × Bool) (ha : a.1 ∈ Instance.augEdges inst) :
    StepValid inst
      (vertRole ι_new (.inl (liftTail a)))
      (vertRole ι_new (.inl (liftHead a)))
      (oldStepData a) := by
  rcases a with ⟨ae, b⟩
  cases ae with
  | real e =>
    have hedge : e ∈ inst.C.edgeSet := (Instance.mem_augEdges_real inst e).1 ha
    have hadj : inst.C.Adj (sym2OrderedPair e).1 (sym2OrderedPair e).2 := by
      rw [← inst.C.mem_edgeSet, sym2OrderedPair_eq_self]
      exact hedge
    cases b
    · refine ⟨by simp [liftTail, vertRole], by simp [oldStepData], by simp [liftHead, vertRole],
        by simp [oldStepData], by simp [oldStepData, hadj], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData], by simp [oldStepData]⟩
    · refine ⟨by simp [liftTail, vertRole], by simp [oldStepData], by simp [liftHead, vertRole],
        by simp [oldStepData], by simp [oldStepData, hadj.symm], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData], by simp [oldStepData]⟩
  | req v c =>
    have hP : c ∈ inst.P v := (Instance.mem_augEdges_req inst v c).1 ha
    cases b
    · refine ⟨by simp [liftTail, vertRole], by simp [oldStepData],
        fun c' hc' => by simp only [liftHead, vertRole, PhysRole.col.injEq] at hc'; subst hc'; exact ⟨v, rfl, hP⟩,
        fun h => absurd rfl (h c),
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData], by simp [oldStepData]⟩
    · refine ⟨fun c' hc' => by simp only [liftTail, vertRole, PhysRole.col.injEq] at hc'; subst hc'; exact ⟨v, rfl, hP⟩,
        fun h => absurd rfl (h c),
        by simp [liftHead, vertRole], by simp [oldStepData],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData, liftTail, liftHead, vertRole, roleRowA, roleRowB],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData],
        by simp [oldStepData], by simp [oldStepData], by simp [oldStepData], by simp [oldStepData]⟩

lemma oldStepData_edgeFinset {m q : ℕ} {V_new : Type} (ι_new : V_new ↪ Fin q)
    (a : AugEdge m q × Bool) :
    stepEdgeFinset (vertRole ι_new (.inl (liftTail a))) (vertRole ι_new (.inl (liftHead a)))
      (oldStepData a) = {a.1} := by
  rcases a with ⟨ae, b⟩
  cases ae with
  | real e =>
    cases b
    · ext x; simp [stepEdgeFinset, stepEdgeList, oldStepData, liftTail, liftHead, vertRole,
        sym2OrderedPair_eq_self]
    · ext x; simp [stepEdgeFinset, stepEdgeList, oldStepData, liftTail, liftHead, vertRole,
        Sym2.eq_swap, sym2OrderedPair_eq_self]
  | req v c =>
    cases b <;> (ext x; simp [stepEdgeFinset, stepEdgeList, oldStepData, liftTail, liftHead, vertRole])

/-- Build a single valid auxiliary trail `StepData` realizing `(r_t, r_h)` (where at least one
endpoint is a color), disjoint from `F`, with free rows avoiding `badRows` and free colors
avoiding `badCols`. -/
theorem exists_aux_trail {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (r_t r_h : PhysRole inst.m inst.Q₀)
    (hcol : (∃ c, r_t = .col c) ∨ (∃ c, r_h = .col c))
    (badRows : Finset (Fin inst.m)) (badCols : Finset (Fin inst.Q₀))
    (F : Finset (AugEdge inst.m inst.Q₀)) (ΔF : ℕ)
    (hF : ∀ x : AugVert inst.m inst.Q₀, augDeg F x ≤ ΔF)
    (hRowCap : η_p * (inst.m : ℝ) + ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) <
      (1 : ℝ) / 5 * (inst.m : ℝ))
    (hColCap : ((badCols.card + ΔF : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ)) :
    ∃ s : StepData inst.m inst.Q₀,
      StepValid inst r_t r_h s ∧
      Disjoint (stepEdgeFinset r_t r_h s) F ∧
      (∀ r ∈ s.freeRows, r ∉ badRows) ∧
      (∀ c ∈ s.freeCols, c ∉ badCols) := by
  classical
  have hreal_le : ∀ w, realDeg F w ≤ ΔF := fun w => by
    have := hF (.inl w); rw [augDeg_row_eq] at this; omega
  have hreq_le : ∀ w, reqDeg F w ≤ ΔF := fun w => by
    have := hF (.inl w); rw [augDeg_row_eq] at this; omega
  have hcol_le : ∀ c, colDeg F c ≤ ΔF := fun c => by
    have := hF (.inr c); rwa [augDeg_col_eq] at this
  have hη_nonneg : 0 ≤ η_p * (inst.m : ℝ) := by
    have h0 := inst.hrow_omit ⟨0, hm⟩
    have hnn : (0 : ℝ) ≤ ((inst.Q₀ - (inst.P ⟨0, hm⟩).card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  -- Helper: given two colors c₁, c₂ and an extended bad-row set `bad'` with `bad'.card ≤ badRows.card + 2`,
  -- find `(x, y)` joining `c₁` to `c₂` outside `bad'` and `F`.
  have pick_xy : ∀ (c₁ c₂ : Fin inst.Q₀) (bad' : Finset (Fin inst.m)),
      bad'.card ≤ badRows.card + 2 →
      ∃ x y : Fin inst.m,
        c₁ ∈ inst.P x ∧ inst.C.Adj x y ∧ c₂ ∈ inst.P y ∧
        x ∉ bad' ∧ y ∉ bad' ∧ x ≠ y ∧
        AugEdge.req x c₁ ∉ F ∧ AugEdge.real s(x, y) ∉ F ∧ AugEdge.req y c₂ ∉ F := by
    intro c₁ c₂ bad' hbad'
    have hcap_x : η_p * (inst.m : ℝ) + ((bad'.card + colDeg F c₁ : ℕ) : ℝ) < (inst.m : ℝ) := by
      have h1 : bad'.card + colDeg F c₁ ≤ badRows.card + 4 + 2 * ΔF := by
        have := hcol_le c₁; omega
      have h2 : ((bad'.card + colDeg F c₁ : ℕ) : ℝ) ≤ ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hm_pos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
      linarith
    obtain ⟨x, hxP, hx_nb, hxF⟩ := exists_good_row_admitting inst c₁ bad' F hcap_x
    have hcap_y : η_p * (inst.m : ℝ) +
        (((insert x bad').card + realDeg F x + colDeg F c₂ : ℕ) : ℝ) <
        (1 : ℝ) / 5 * (inst.m : ℝ) := by
      have h1 : (insert x bad').card ≤ bad'.card + 1 := Finset.card_insert_le _ _
      have h2 : (insert x bad').card + realDeg F x + colDeg F c₂ ≤ badRows.card + 4 + 2 * ΔF := by
        have := hreal_le x; have := hcol_le c₂; omega
      have h3 : (((insert x bad').card + realDeg F x + colDeg F c₂ : ℕ) : ℝ) ≤
          ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    obtain ⟨y, hxy, hyP, hy_nb, heF, hyF⟩ :=
      exists_good_neighbor_admitting inst hm x c₂ (insert x bad') F hcap_y
    simp only [Finset.mem_insert, not_or] at hy_nb
    exact ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb.2, Ne.symm hy_nb.1, hxF, heF, hyF⟩
  -- Case split on `(r_t, r_h)` (5 possible cases because at least one is `.col`)
  cases r_t with
  | col c₁ =>
    cases r_h with
    | col c₂ =>
      -- Case 1: col c₁ → col c₂
      obtain ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb, hne_xy, hxF, heF, hyF⟩ :=
        pick_xy c₁ c₂ badRows (by omega)
      refine ⟨⟨[(x, y)], [], some x, some y, [x, y], []⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; injection hc with hc; subst hc; exact ⟨x, rfl, hxP⟩
        · intro h; exact absurd rfl (h c₁)
        · intro c hc; injection hc with hc; subst hc; exact ⟨y, rfl, hyP⟩
        · intro h; exact absurd rfl (h c₂)
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hxy
        · simp
        · simp
        · simp [roleRowA, roleRowB]
        · simp [roleRowA, roleRowB]
        · simp [hne_xy]
        · simp [roleRow]
        · simp [roleRow]
        · simp
        · simp
        · simp
        · simp
      · rw [Finset.disjoint_left]
        intro ae hae
        simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.map_cons, List.map_nil,
          List.flatMap_nil, List.append_nil, List.mem_append, List.mem_singleton] at hae
        rcases hae with (rfl | rfl) | rfl <;> assumption
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption
      · simp
    | rowA v =>
      -- Case 4: col c₁ → rowA v
      have hcap_j : ((badCols.card + reqDeg F v : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : badCols.card + reqDeg F v ≤ badCols.card + ΔF := by have := hreq_le v; omega
        have h2 : ((badCols.card + reqDeg F v : ℕ) : ℝ) ≤ ((badCols.card + ΔF : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith
      obtain ⟨j, hjP, hj_nb, hvjF⟩ := exists_good_color inst hm v badCols F hcap_j
      obtain ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb, hne_xy, hxF, heF, hyF⟩ :=
        pick_xy c₁ j (insert v badRows) (by have := Finset.card_insert_le v badRows; omega)
      simp only [Finset.mem_insert, not_or] at hx_nb hy_nb
      refine ⟨⟨[(x, y)], [(y, j, v)], some x, none, [x, y], [j]⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; injection hc with hc; subst hc; exact ⟨x, rfl, hxP⟩
        · intro h; exact absurd rfl (h c₁)
        · intro c hc; cases hc
        · intro _; rfl
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hxy
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨hyP, hjP⟩
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
        · simp [roleRowA, roleRowB]
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.toList_some,
            Option.toList_none, roleRowB, roleRowA, List.nil_append, List.cons_append]
          calc [y, v, x] ~ [v, y, x] := List.Perm.swap v y [x]
            _ ~ [v, x, y] := List.Perm.cons v (List.Perm.swap x y [])
            _ ~ [x, v, y] := List.Perm.swap x v [y]
            _ ~ [x, y, v] := List.Perm.cons x (List.Perm.swap y v [])
        · simp [hne_xy]
        · simp [roleRow]
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          simp only [roleRow, List.mem_singleton]
          rcases hr with rfl | rfl <;> [exact hx_nb.1; exact hy_nb.1]
        · simp
        · simp
        · simp
        · simp
      · rw [Finset.disjoint_left]
        intro ae hae
        simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hae
        rcases hae with (rfl | (rfl | rfl)) | rfl <;> assumption
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> [exact hx_nb.2; exact hy_nb.2]
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hj_nb
    | rowB v =>
      -- Case 5: col c₁ → rowB v
      have hcap_w : (((insert v badRows).card + realDeg F v : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : (insert v badRows).card ≤ badRows.card + 1 := Finset.card_insert_le _ _
        have h2 : (insert v badRows).card + realDeg F v ≤ badRows.card + 4 + 2 * ΔF := by
          have := hreal_le v; omega
        have h3 : (((insert v badRows).card + realDeg F v : ℕ) : ℝ) ≤
            ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      obtain ⟨w, hvw, hw_nb, hvwF⟩ := exists_good_neighbor inst hm v (insert v badRows) F hcap_w
      simp only [Finset.mem_insert, not_or] at hw_nb
      have hcap_j : ((badCols.card + reqDeg F w : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : badCols.card + reqDeg F w ≤ badCols.card + ΔF := by have := hreq_le w; omega
        have h2 : ((badCols.card + reqDeg F w : ℕ) : ℝ) ≤ ((badCols.card + ΔF : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith
      obtain ⟨j, hjP, hj_nb, hwjF⟩ := exists_good_color inst hm w badCols F hcap_j
      have hbad2 : (insert w (insert v badRows)).card ≤ badRows.card + 2 := by
        have h1 := Finset.card_insert_le w (insert v badRows)
        have h2 := Finset.card_insert_le v badRows
        omega
      obtain ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb, hne_xy, hxF, heF, hyF⟩ :=
        pick_xy c₁ j (insert w (insert v badRows)) hbad2
      simp only [Finset.mem_insert, not_or] at hx_nb hy_nb
      refine ⟨⟨[(x, y), (w, v)], [(y, j, w)], some x, none, [x, y, w], [j]⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; injection hc with hc; subst hc; exact ⟨x, rfl, hxP⟩
        · intro h; exact absurd rfl (h c₁)
        · intro c hc; cases hc
        · intro _; rfl
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> [exact hxy; exact hvw.symm]
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨hyP, hjP⟩
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
        · simp [roleRowA, roleRowB]
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.toList_some,
            Option.toList_none, roleRowB, roleRowA, List.nil_append, List.cons_append]
          calc [y, w, x] ~ [y, x, w] := List.Perm.cons y (List.Perm.swap x w [])
            _ ~ [x, y, w] := List.Perm.swap x y [w]
        · simp [hne_xy, hx_nb.1, hy_nb.1]
        · simp [roleRow]
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          simp only [roleRow, List.mem_singleton]
          rcases hr with rfl | rfl | rfl <;> [exact hx_nb.2.1; exact hy_nb.2.1; exact hw_nb.1]
        · simp
        · simp
        · simp
        · simp
      · rw [Finset.disjoint_left]
        intro ae hae
        simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hae
        rcases hae with ((rfl | rfl) | (rfl | rfl)) | rfl
        · exact heF
        · rwa [Sym2.eq_swap]
        · exact hyF
        · exact hwjF
        · exact hxF
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> [exact hx_nb.2.2; exact hy_nb.2.2; exact hw_nb.2]
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hj_nb
  | rowB u =>
    cases r_h with
    | rowA _ => rcases hcol with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | rowB _ => rcases hcol with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | col c₂ =>
      -- Case 2: rowB u → col c₂
      have hcap_i : ((badCols.card + reqDeg F u : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : badCols.card + reqDeg F u ≤ badCols.card + ΔF := by have := hreq_le u; omega
        have h2 : ((badCols.card + reqDeg F u : ℕ) : ℝ) ≤ ((badCols.card + ΔF : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith
      obtain ⟨i, hiP, hi_nb, huiF⟩ := exists_good_color inst hm u badCols F hcap_i
      obtain ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb, hne_xy, hxF, heF, hyF⟩ :=
        pick_xy i c₂ (insert u badRows) (by have := Finset.card_insert_le u badRows; omega)
      simp only [Finset.mem_insert, not_or] at hx_nb hy_nb
      refine ⟨⟨[(x, y)], [(u, i, x)], none, some y, [x, y], [i]⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; cases hc
        · intro _; rfl
        · intro c hc; injection hc with hc; subst hc; exact ⟨y, rfl, hyP⟩
        · intro h; exact absurd rfl (h c₂)
        · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hxy
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨hiP, hxP⟩
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
        · simp [roleRowA, roleRowB]
        · simp [roleRowA, roleRowB]
        · simp [hne_xy]
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          simp only [roleRow, List.mem_singleton]
          rcases hr with rfl | rfl <;> [exact hx_nb.1; exact hy_nb.1]
        · simp [roleRow]
        · simp
        · simp
        · simp
        · simp
      · rw [Finset.disjoint_left]
        intro ae hae
        simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hae
        rcases hae with (rfl | (rfl | rfl)) | rfl <;> assumption
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> [exact hx_nb.2; exact hy_nb.2]
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hi_nb
  | rowA u =>
    cases r_h with
    | rowA _ => rcases hcol with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | rowB _ => rcases hcol with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | col c₂ =>
      -- Case 3: rowA u → col c₂
      have hcap_w : (((insert u badRows).card + realDeg F u : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : (insert u badRows).card ≤ badRows.card + 1 := Finset.card_insert_le _ _
        have h2 : (insert u badRows).card + realDeg F u ≤ badRows.card + 4 + 2 * ΔF := by
          have := hreal_le u; omega
        have h3 : (((insert u badRows).card + realDeg F u : ℕ) : ℝ) ≤
            ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      obtain ⟨w, huw, hw_nb, huwF⟩ := exists_good_neighbor inst hm u (insert u badRows) F hcap_w
      simp only [Finset.mem_insert, not_or] at hw_nb
      have hcap_i : ((badCols.card + reqDeg F w : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have h1 : badCols.card + reqDeg F w ≤ badCols.card + ΔF := by have := hreq_le w; omega
        have h2 : ((badCols.card + reqDeg F w : ℕ) : ℝ) ≤ ((badCols.card + ΔF : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith
      obtain ⟨i, hiP, hi_nb, hwiF⟩ := exists_good_color inst hm w badCols F hcap_i
      have hbad2 : (insert w (insert u badRows)).card ≤ badRows.card + 2 := by
        have h1 := Finset.card_insert_le w (insert u badRows)
        have h2 := Finset.card_insert_le u badRows
        omega
      obtain ⟨x, y, hxP, hxy, hyP, hx_nb, hy_nb, hne_xy, hxF, heF, hyF⟩ :=
        pick_xy i c₂ (insert w (insert u badRows)) hbad2
      simp only [Finset.mem_insert, not_or] at hx_nb hy_nb
      refine ⟨⟨[(u, w), (x, y)], [(w, i, x)], none, some y, [w, x, y], [i]⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc; cases hc
        · intro _; rfl
        · intro c hc; injection hc with hc; subst hc; exact ⟨y, rfl, hyP⟩
        · intro h; exact absurd rfl (h c₂)
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> [exact huw; exact hxy]
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨hiP, hxP⟩
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
        · simp [roleRowA, roleRowB]
        · simp [roleRowA, roleRowB]
        · simp [hne_xy, Ne.symm hx_nb.1, Ne.symm hy_nb.1]
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          simp only [roleRow, List.mem_singleton]
          rcases hr with rfl | rfl | rfl <;> [exact hw_nb.1; exact hx_nb.2.1; exact hy_nb.2.1]
        · simp [roleRow]
        · simp
        · simp
        · simp
        · simp
      · rw [Finset.disjoint_left]
        intro ae hae
        simp only [stepEdgeFinset, List.mem_toFinset, stepEdgeList, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hae
        rcases hae with ((rfl | rfl) | (rfl | rfl)) | rfl <;> assumption
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> [exact hw_nb.2; exact hx_nb.2.2; exact hy_nb.2.2]
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hi_nb

/-! ### 4. Sequential Greedy Trail Embedding Across All `E_aux` -/

/-- Auxiliary helper: endpoint vertex tail of an arc `e : E_old ⊕ net.E_aux`. -/
def circArcTail {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old] {tailOld headOld : E_old → V_old}
    (net : CircuitNetworkData tailOld headOld) : E_old ⊕ net.E_aux → V_old ⊕ net.V_new
  | .inl e => .inl (tailOld e)
  | .inr a => net.tailAux a

/-- Auxiliary helper: endpoint vertex head of an arc `e : E_old ⊕ net.E_aux`. -/
def circArcHead {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old] {tailOld headOld : E_old → V_old}
    (net : CircuitNetworkData tailOld headOld) : E_old ⊕ net.E_aux → V_old ⊕ net.V_new
  | .inl e => .inl (headOld e)
  | .inr a => net.headAux a

/-- Prescribed rows appearing at the endpoints of any circuit `f : net.Circ`. -/
def circPrescRows {m q : ℕ} {E_old : Type} [Fintype E_old] [DecidableEq E_old]
    {tailOld headOld : E_old → FormalOldVert m q}
    (net : CircuitNetworkData tailOld headOld) (ι_new : net.V_new ↪ Fin q)
    (f : net.Circ) : List (Fin m) :=
  (List.finRange (net.circArcs f).length).flatMap fun i =>
    roleRow (vertRole ι_new (circArcTail net ((net.circArcs f)[i])))

lemma circPrescRows_nodup_and_len {m q : ℕ} {D : Finset (AugEdge m q)}
    (hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag)
    (net : CircuitNetworkData
      (fun p : {p : AugEdge m q × Bool // p.1 ∈ D} => liftTail p.1)
      (fun p : {p : AugEdge m q × Bool // p.1 ∈ D} => liftHead p.1))
    (ι_new : net.V_new ↪ Fin q) (f : net.Circ) :
    (circPrescRows net ι_new f).Nodup ∧ (circPrescRows net ι_new f).length ≤ 2 := by
  have hL : 2 ≤ (net.circArcs f).length := net.hcirc_len_lo f
  let L := (net.circArcs f).length
  let g : Fin L → List (Fin m) := fun i =>
    roleRow (vertRole ι_new (circArcTail net ((net.circArcs f)[i])))
  have hlen_r : ∀ r : PhysRole m q, (roleRow r).length ≤ 1 := fun r => by cases r <;> simp [roleRow]
  have hnodup_r : ∀ r : PhysRole m q, (roleRow r).Nodup := fun r => by cases r <;> simp [roleRow]
  have hvis := net.hcirc_old_visits f
  rcases hvis with ⟨e, _, _, hidx⟩ | ⟨_, ⟨u₀, hidx⟩ | hnone⟩
  · have h0 : ∀ i : Fin L, i.1 ≠ 0 → i.1 ≠ 1 → g i = [] := by
      intro i hi0 hi1
      dsimp only [g]
      cases h : circArcTail net ((net.circArcs f)[i]) with
      | inr x => rfl
      | inl u =>
        rcases hidx i u (by cases hx : (net.circArcs f)[i] <;> simp only [hx, circArcTail] at h ⊢ <;> exact h) with ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h' hi0
        · exact absurd h' hi1
    let z0 : Fin L := ⟨0, by omega⟩
    let z1 : Fin L := ⟨1, by omega⟩
    have hflat : (List.finRange L).flatMap g = g z0 ++ g z1 := by
      have htail_nil : ∀ (l : List (Fin L)), (∀ i ∈ l, i.1 ≠ 0 ∧ i.1 ≠ 1) → l.flatMap g = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, h0 x (hl x (List.mem_cons_self ..)).1 (hl x (List.mem_cons_self ..)).2,
            List.nil_append, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      cases hfr : List.finRange L with
      | nil => have hlen := congrArg List.length hfr; rw [List.length_finRange, List.length_nil] at hlen; omega
      | cons i0 rest1 =>
        cases rest1 with
        | nil => have hlen := congrArg List.length hfr; rw [List.length_finRange, List.length_cons, List.length_nil] at hlen; omega
        | cons i1 rest2 =>
          have hi0 : i0 = z0 := by
            have hget : (List.finRange L)[0]'(by rw [List.length_finRange]; omega) =
                (i0 :: i1 :: rest2)[0]'(by simp) := by simp [hfr]
            simpa [z0] using hget.symm
          have hi1 : i1 = z1 := by
            have hget : (List.finRange L)[1]'(by rw [List.length_finRange]; omega) =
                (i0 :: i1 :: rest2)[1]'(by simp) := by simp [hfr]
            simpa [z1] using hget.symm
          have hrest : ∀ i ∈ rest2, i.1 ≠ 0 ∧ i.1 ≠ 1 := by
            intro i hi
            have hnodup : (i0 :: i1 :: rest2).Nodup := hfr ▸ List.nodup_finRange L
            simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
            refine ⟨fun h => hnodup.1.2 ((show i = i0 from hi0.symm ▸ Fin.ext h) ▸ hi),
              fun h => hnodup.2.1 ((show i = i1 from hi1.symm ▸ Fin.ext h) ▸ hi)⟩
          rw [List.flatMap_cons, List.flatMap_cons, hi0, hi1, htail_nil rest2 hrest, List.append_nil]
    change ((List.finRange L).flatMap g).Nodup ∧ ((List.finRange L).flatMap g).length ≤ 2
    rw [hflat]
    have hg0 : g z0 = [] ∨ g z0 = roleRow (vertRole ι_new (.inl (liftTail e.1))) := by
      dsimp only [g]
      cases h : circArcTail net ((net.circArcs f)[z0]) with
      | inr x => left; rfl
      | inl u =>
        rcases hidx z0 u (by cases hx : (net.circArcs f)[z0] <;> simp only [hx, circArcTail] at h ⊢ <;> exact h) with ⟨_, rfl⟩ | ⟨h', _⟩
        · right; rfl
        · dsimp [z0] at h'; omega
    have hg1 : g z1 = [] ∨ g z1 = roleRow (vertRole ι_new (.inl (liftHead e.1))) := by
      dsimp only [g]
      cases h : circArcTail net ((net.circArcs f)[z1]) with
      | inr x => left; rfl
      | inl u =>
        rcases hidx z1 u (by cases hx : (net.circArcs f)[z1] <;> simp only [hx, circArcTail] at h ⊢ <;> exact h) with ⟨h', _⟩ | ⟨_, rfl⟩
        · dsimp [z1] at h'; omega
        · right; rfl
    have hne_proj : projectOld (liftTail e.1) ≠ projectOld (liftHead e.1) :=
      projectOld_lift_ne (fun e' he' => hnd e' (he' ▸ e.2))
    rcases hg0 with h0' | h0' <;> rcases hg1 with h1' | h1'
    · rw [h0', h1']; simp
    · rw [h0', h1', List.nil_append]; exact ⟨hnodup_r _, (hlen_r _).trans (by omega)⟩
    · rw [h0', h1', List.append_nil]; exact ⟨hnodup_r _, (hlen_r _).trans (by omega)⟩
    · rw [h0', h1']
      refine ⟨?_, by
        have ha := hlen_r (vertRole ι_new (.inl (liftTail e.1)))
        have hb := hlen_r (vertRole ι_new (.inl (liftHead e.1)))
        rw [List.length_append]; omega⟩
      rw [List.nodup_append]
      refine ⟨hnodup_r _, hnodup_r _, ?_⟩
      intro a ha b hb hab
      subst hab
      cases ht : liftTail e.1 <;> cases hh : liftHead e.1 <;>
        simp [ht, hh, vertRole, roleRow] at ha hb hne_proj <;>
        subst ha hb <;> exact hne_proj rfl
  · have h0 : ∀ i : Fin L, i.1 ≠ 0 → g i = [] := by
      intro i hi0
      dsimp only [g]
      cases h : circArcTail net ((net.circArcs f)[i]) with
      | inr x => rfl
      | inl u =>
        exact absurd (hidx i u (by cases hx : (net.circArcs f)[i] <;> simp only [hx, circArcTail] at h ⊢ <;> exact h)).1 hi0
    let z0 : Fin L := ⟨0, by omega⟩
    have hflat : (List.finRange L).flatMap g = g z0 := by
      have htail_nil : ∀ (l : List (Fin L)), (∀ i ∈ l, i.1 ≠ 0) → l.flatMap g = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, h0 x (hl x (List.mem_cons_self ..)), List.nil_append,
            ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      cases hfr : List.finRange L with
      | nil => have hlen := congrArg List.length hfr; rw [List.length_finRange, List.length_nil] at hlen; omega
      | cons i0 rest1 =>
        have hi0 : i0 = z0 := by
          have hget : (List.finRange L)[0]'(by rw [List.length_finRange]; omega) =
              (i0 :: rest1)[0]'(by simp) := by simp [hfr]
          simpa [z0] using hget.symm
        have hrest : ∀ i ∈ rest1, i.1 ≠ 0 := by
          intro i hi h
          have hnodup : (i0 :: rest1).Nodup := hfr ▸ List.nodup_finRange L
          rw [List.nodup_cons] at hnodup
          have : i = i0 := by rw [hi0]; exact Fin.ext h
          exact hnodup.1 (this ▸ hi)
        rw [List.flatMap_cons, hi0, htail_nil rest1 hrest, List.append_nil]
    change ((List.finRange L).flatMap g).Nodup ∧ ((List.finRange L).flatMap g).length ≤ 2
    rw [hflat]
    exact ⟨hnodup_r _, (hlen_r _).trans (by omega)⟩
  · have hnil : circPrescRows net ι_new f = [] := by
      unfold circPrescRows
      rw [List.flatMap_eq_nil_iff]
      intro i _
      cases h : circArcTail net ((net.circArcs f)[i]) with
      | inr x => rfl
      | inl u =>
        exact absurd (by cases hx : (net.circArcs f)[i] <;> simp only [hx, circArcTail] at h ⊢ <;> exact h) (hnone i u)
    rw [hnil]; simp

/-- Auxiliary double-counting lemma: if every vertex's hit count is tracked in `hits` and
`∑ x, hits x ≤ T`, then the number of vertices with `M ≤ hits x` is at most `T / M`. -/
lemma card_capped_le {α : Type*} [Fintype α] [DecidableEq α]
    (hits : α → ℕ) (M T : ℕ) (hM : 0 < M) (hsum : ∑ x : α, hits x ≤ T) :
    (Finset.univ.filter fun x : α => M ≤ hits x).card ≤ T / M := by
  have h1 : (Finset.univ.filter fun x : α => M ≤ hits x).card * M ≤
      ∑ x ∈ Finset.univ.filter (fun x : α => M ≤ hits x), hits x := by
    calc (Finset.univ.filter fun x : α => M ≤ hits x).card * M
        = ∑ _x ∈ Finset.univ.filter (fun x : α => M ≤ hits x), M := by simp
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : α => M ≤ hits x), hits x :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : α => M ≤ hits x), hits x ≤ ∑ x : α, hits x :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact (Nat.le_div_iff_mul_le hM).2 (h1.trans (h2.trans hsum))

/-- Output of Stage 6.2 (`embed_all_trails`): a valid trail `StepData` for every auxiliary arc
`a : net.E_aux`, pairwise edge-disjoint and disjoint from `D`, with capped free-vertex hits and
pairwise-disjoint free/prescribed rows across every circuit `f : net.Circ`. -/
structure EmbeddedTrails {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (D : Finset (AugEdge inst.m inst.Q₀))
    (net : CircuitNetworkData
      (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftTail p.1)
      (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftHead p.1))
    (ι_new : net.V_new ↪ Fin inst.Q₀) (M_free : ℕ) where
  step : net.E_aux → StepData inst.m inst.Q₀
  hvalid : ∀ a : net.E_aux,
    StepValid inst (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) (step a)
  hdisj_D : ∀ a : net.E_aux,
    Disjoint (stepEdgeFinset (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) (step a)) D
  hdisj_pair : ∀ a₁ a₂ : net.E_aux, a₁ ≠ a₂ →
    Disjoint
      (stepEdgeFinset (vertRole ι_new (net.tailAux a₁)) (vertRole ι_new (net.headAux a₁)) (step a₁))
      (stepEdgeFinset (vertRole ι_new (net.tailAux a₂)) (vertRole ι_new (net.headAux a₂)) (step a₂))
  hfree_disj_presc : ∀ (f : net.Circ) (a : net.E_aux), .inr a ∈ net.circArcs f →
    ∀ r ∈ (step a).freeRows, r ∉ circPrescRows net ι_new f
  hfree_disj_pair : ∀ (f : net.Circ) (a₁ a₂ : net.E_aux),
    .inr a₁ ∈ net.circArcs f → .inr a₂ ∈ net.circArcs f → a₁ ≠ a₂ →
    ∀ r ∈ (step a₁).freeRows, r ∉ (step a₂).freeRows
  hrow_hits : ∀ v : Fin inst.m,
    (Finset.univ.filter fun a : net.E_aux => v ∈ (step a).freeRows).card ≤ M_free
  hcol_hits : ∀ c : Fin inst.Q₀,
    (Finset.univ.filter fun a : net.E_aux => c ∈ (step a).freeCols).card ≤ M_free

/-- **Stage 6.2 (`embed_all_trails`)**: Sequentially embed all auxiliary arcs `E_aux` greedily. -/
theorem embed_all_trails {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    (D : Finset (AugEdge inst.m inst.Q₀)) (hD : D ⊆ Instance.augEdges inst)
    (net : CircuitNetworkData
      (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftTail p.1)
      (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftHead p.1))
    (ι_new : net.V_new ↪ Fin inst.Q₀)
    (Δ_presc M_free : ℕ) (hM : 0 < M_free)
    (hpresc_row : ∀ v : Fin inst.m,
      (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc)
    (hpresc_col : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc)
    (hRowBudget : η_p * (inst.m : ℝ) +
      (((89 + (3 * Fintype.card net.E_aux) / M_free +
         2 * (maxAugDeg D + 2 * Δ_presc + 2 * M_free) : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ))
    (hColBudget : (((Fintype.card net.E_aux / M_free +
        (maxAugDeg D + 2 * Δ_presc + 2 * M_free) : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ)) :
    Nonempty (EmbeddedTrails inst D net ι_new M_free) := by
  classical
  have hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag := fun e he =>
    Instance.not_isDiag_of_mem_augEdges inst (hD he)
  let eOf : net.E_aux → StepData inst.m inst.Q₀ → Finset (AugEdge inst.m inst.Q₀) :=
    fun a s => stepEdgeFinset (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) s
  -- Inductive embedding over a `Nodup` list `L` of auxiliary arcs
  have hrec : ∀ L : List net.E_aux, L.Nodup →
      ∃ emb : net.E_aux → StepData inst.m inst.Q₀,
        (∀ a ∈ L, StepValid inst (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) (emb a)) ∧
        (∀ a ∈ L, Disjoint (eOf a (emb a)) D) ∧
        (∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → Disjoint (eOf a₁ (emb a₁)) (eOf a₂ (emb a₂))) ∧
        (∀ f : net.Circ, ∀ a ∈ L, .inr a ∈ net.circArcs f →
          ∀ r ∈ (emb a).freeRows, r ∉ circPrescRows net ι_new f) ∧
        (∀ f : net.Circ, ∀ a₁ ∈ L, ∀ a₂ ∈ L,
          .inr a₁ ∈ net.circArcs f → .inr a₂ ∈ net.circArcs f → a₁ ≠ a₂ →
          ∀ r ∈ (emb a₁).freeRows, r ∉ (emb a₂).freeRows) ∧
        (∀ v : Fin inst.m, (L.toFinset.filter fun a => v ∈ (emb a).freeRows).card ≤ M_free) ∧
        (∀ c : Fin inst.Q₀, (L.toFinset.filter fun a => c ∈ (emb a).freeCols).card ≤ M_free) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨fun _ => ⟨[], [], none, none, [], []⟩, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp⟩
    | cons a₀ L ih =>
      intro hndL
      rw [List.nodup_cons] at hndL
      rcases hndL with ⟨ha₀L, hndL'⟩
      obtain ⟨emb, hval, hdisjD, hdisjP, hpresc, hpair, hrhit, hchit⟩ := ih hndL'
      let done : Finset net.E_aux := L.toFinset
      let F : Finset (AugEdge inst.m inst.Q₀) := D ∪ done.biUnion (fun a => eOf a (emb a))
      -- Bound `augDeg F x ≤ ΔF := maxAugDeg D + 2 * Δ_presc + 2 * M_free`
      let ΔF : ℕ := maxAugDeg D + 2 * Δ_presc + 2 * M_free
      have hF_deg : ∀ x : AugVert inst.m inst.Q₀, augDeg F x ≤ ΔF := by
        intro x
        have hbi : augDeg (done.biUnion fun a => eOf a (emb a)) x ≤
            ∑ a ∈ done, augDeg (eOf a (emb a)) x := by
          unfold augDeg
          rw [Finset.filter_biUnion]
          exact Finset.card_biUnion_le
        have hle0 : augDeg F x ≤ augDeg D x + ∑ a ∈ done, augDeg (eOf a (emb a)) x :=
          (augDeg_union_le D _ x).trans (Nat.add_le_add_left hbi _)
        have hD_x : augDeg D x ≤ maxAugDeg D := augDeg_le_maxAugDeg D x
        cases x with
        | inl v =>
          have hsum_v : ∑ a ∈ done, augDeg (eOf a (emb a)) (.inl v) ≤ 2 * Δ_presc + 2 * M_free := by
            have hterm : ∀ a ∈ done, augDeg (eOf a (emb a)) (.inl v) ≤
                (if vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
                    vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v
                  then 2 else 0) +
                (if v ∈ (emb a).freeRows then 2 else 0) := by
              intro a ha
              have hv := hval a (List.mem_toFinset.1 ha)
              have hdeg := stepEdgeFinset_row_deg_le inst hv v
              -- Because `haux_new a`, at most one of tailAux/headAux is a row!
              have hnot_both : ¬ (v ∈ roleRow (vertRole ι_new (net.tailAux a)) ∧
                  v ∈ roleRow (vertRole ι_new (net.headAux a))) := by
                rcases net.haux_new a with ⟨x', hx'⟩ | ⟨x', hx'⟩
                · simp [hx', vertRole, roleRow]
                · simp [hx', vertRole, roleRow]
              have hmem_t : v ∈ roleRow (vertRole ι_new (net.tailAux a)) ↔
                  vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v := by
                cases vertRole ι_new (net.tailAux a) <;> simp [roleRow, eq_comm]
              have hmem_h : v ∈ roleRow (vertRole ι_new (net.headAux a)) ↔
                  vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
                cases vertRole ι_new (net.headAux a) <;> simp [roleRow, eq_comm]
              by_cases ht : v ∈ roleRow (vertRole ι_new (net.tailAux a))
              · have hh : v ∉ roleRow (vertRole ι_new (net.headAux a)) := fun h => hnot_both ⟨ht, h⟩
                have hor : vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
                    vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
                  rcases hmem_t.1 ht with h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                rw [ite_eq_left ht, ite_eq_right hh] at hdeg
                rw [ite_eq_left hor]
                exact hdeg.trans (Nat.le_of_eq (by omega))
              · by_cases hh : v ∈ roleRow (vertRole ι_new (net.headAux a))
                · have hor : vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
                      vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
                    rcases hmem_h.1 hh with h | h
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr h))
                  rw [ite_eq_right ht, ite_eq_left hh] at hdeg
                  rw [ite_eq_left hor]
                  exact hdeg.trans (Nat.le_of_eq (by omega))
                · rw [ite_eq_right ht, ite_eq_right hh] at hdeg
                  simp only [zero_add] at hdeg
                  exact hdeg.trans (Nat.le_add_left _ _)
            calc ∑ a ∈ done, augDeg (eOf a (emb a)) (.inl v)
                ≤ ∑ a ∈ done, ((if vertRole ι_new (net.tailAux a) = .rowA v ∨
                      vertRole ι_new (net.tailAux a) = .rowB v ∨
                      vertRole ι_new (net.headAux a) = .rowA v ∨
                      vertRole ι_new (net.headAux a) = .rowB v then 2 else 0) +
                    (if v ∈ (emb a).freeRows then 2 else 0)) := Finset.sum_le_sum hterm
              _ = 2 * (done.filter fun a =>
                    vertRole ι_new (net.tailAux a) = .rowA v ∨
                    vertRole ι_new (net.tailAux a) = .rowB v ∨
                    vertRole ι_new (net.headAux a) = .rowA v ∨
                    vertRole ι_new (net.headAux a) = .rowB v).card +
                  2 * (done.filter fun a => v ∈ (emb a).freeRows).card := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                  Finset.sum_const, smul_eq_mul]
                ring
              _ ≤ 2 * Δ_presc + 2 * M_free := by
                have h1 : (done.filter fun a =>
                      vertRole ι_new (net.tailAux a) = .rowA v ∨
                      vertRole ι_new (net.tailAux a) = .rowB v ∨
                      vertRole ι_new (net.headAux a) = .rowA v ∨
                      vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc :=
                  (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
                    (hpresc_row v)
                have h2 : (done.filter fun a => v ∈ (emb a).freeRows).card ≤ M_free := hrhit v
                omega
          dsimp only [ΔF]; omega
        | inr c =>
          have hsum_c : ∑ a ∈ done, augDeg (eOf a (emb a)) (.inr c) ≤ 2 * Δ_presc + 2 * M_free := by
            have hterm : ∀ a ∈ done, augDeg (eOf a (emb a)) (.inr c) ≤
                (if vertRole ι_new (net.tailAux a) = .col c then 1 else 0) +
                (if vertRole ι_new (net.headAux a) = .col c then 1 else 0) +
                (if c ∈ (emb a).freeCols then 2 else 0) :=
              fun a ha => stepEdgeFinset_col_deg_le inst (hval a (List.mem_toFinset.1 ha)) c
            calc ∑ a ∈ done, augDeg (eOf a (emb a)) (.inr c)
                ≤ ∑ a ∈ done, ((if vertRole ι_new (net.tailAux a) = .col c then 1 else 0) +
                    (if vertRole ι_new (net.headAux a) = .col c then 1 else 0) +
                    (if c ∈ (emb a).freeCols then 2 else 0)) := Finset.sum_le_sum hterm
              _ = (done.filter fun a => vertRole ι_new (net.tailAux a) = .col c).card +
                  (done.filter fun a => vertRole ι_new (net.headAux a) = .col c).card +
                  2 * (done.filter fun a => c ∈ (emb a).freeCols).card := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                  Finset.sum_const, smul_eq_mul, mul_one]
                ring
              _ ≤ 2 * Δ_presc + 2 * M_free := by
                have h1 : (done.filter fun a => vertRole ι_new (net.tailAux a) = .col c).card +
                    (done.filter fun a => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc := by
                  have ha := Finset.card_le_card
                    (Finset.filter_subset_filter (fun a => vertRole ι_new (net.tailAux a) = .col c)
                      (Finset.subset_univ done))
                  have hb := Finset.card_le_card
                    (Finset.filter_subset_filter (fun a => vertRole ι_new (net.headAux a) = .col c)
                      (Finset.subset_univ done))
                  have := hpresc_col c
                  omega
                have h2 : (done.filter fun a => c ∈ (emb a).freeCols).card ≤ M_free := hchit c
                omega
          dsimp only [ΔF]; omega
      -- Build badRows and badCols for `a₀`:
      let circs₀ : Finset net.Circ := Finset.univ.filter fun f => .inr a₀ ∈ net.circArcs f
      have hcircs₀_card : circs₀.card ≤ 5 := by convert net.haux_cong a₀
      let prescRows₀ : Finset (Fin inst.m) := circs₀.biUnion fun f => (circPrescRows net ι_new f).toFinset
      let prevRows₀ : Finset (Fin inst.m) := circs₀.biUnion fun f =>
        (done.filter fun a => .inr a ∈ net.circArcs f).biUnion fun a => (emb a).freeRows.toFinset
      let capRows : Finset (Fin inst.m) := Finset.univ.filter fun v =>
        M_free ≤ (done.filter fun a => v ∈ (emb a).freeRows).card
      let capCols : Finset (Fin inst.Q₀) := Finset.univ.filter fun c =>
        M_free ≤ (done.filter fun a => c ∈ (emb a).freeCols).card
      have hprescRows₀_card : prescRows₀.card ≤ 10 := by
        calc prescRows₀.card
            ≤ ∑ f ∈ circs₀, (circPrescRows net ι_new f).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ circs₀, 2 := Finset.sum_le_sum fun f _ =>
              (List.toFinset_card_le _).trans (circPrescRows_nodup_and_len hnd net ι_new f).2
          _ = circs₀.card * 2 := by simp
          _ ≤ 10 := by omega
      have hprevRows₀_card : prevRows₀.card ≤ 75 := by
        calc prevRows₀.card
            ≤ ∑ f ∈ circs₀,
                ((done.filter fun a => .inr a ∈ net.circArcs f).biUnion
                  fun a => (emb a).freeRows.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ f ∈ circs₀, 15 := Finset.sum_le_sum fun f _ => by
              have hlen_f : (done.filter fun a => .inr a ∈ net.circArcs f).card ≤ 5 := by
                have hsub : (done.filter fun a => .inr a ∈ net.circArcs f).image
                    (Sum.inr : net.E_aux → {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} ⊕ net.E_aux) ⊆
                    (net.circArcs f).toFinset := by
                  intro x hx
                  rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
                  exact List.mem_toFinset.2 (Finset.mem_filter.1 ha).2
                have hinj : (done.filter fun a => .inr a ∈ net.circArcs f).card =
                    ((done.filter fun a => .inr a ∈ net.circArcs f).image
                      (Sum.inr : net.E_aux → {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} ⊕ net.E_aux)).card :=
                  (Finset.card_image_of_injective _ Sum.inr_injective).symm
                rw [hinj]
                exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (net.hcirc_len_hi f))
              calc ((done.filter fun a => .inr a ∈ net.circArcs f).biUnion
                      fun a => (emb a).freeRows.toFinset).card
                  ≤ ∑ a ∈ done.filter (fun a => .inr a ∈ net.circArcs f),
                      (emb a).freeRows.toFinset.card := Finset.card_biUnion_le
                _ ≤ ∑ _a ∈ done.filter (fun a => .inr a ∈ net.circArcs f), 3 :=
                    Finset.sum_le_sum fun a ha =>
                      (List.toFinset_card_le _).trans
                        (hval a (List.mem_toFinset.1 (Finset.mem_filter.1 ha).1)).hfreeRows_len
                _ = (done.filter fun a => .inr a ∈ net.circArcs f).card * 3 := by simp
                _ ≤ 15 := by omega
          _ = circs₀.card * 15 := by simp
          _ ≤ 75 := by omega
      have hcapRows_card : capRows.card ≤ (3 * Fintype.card net.E_aux) / M_free := by
        refine card_capped_le (fun v => (done.filter fun a => v ∈ (emb a).freeRows).card)
          M_free (3 * Fintype.card net.E_aux) hM ?_
        calc ∑ v : Fin inst.m, (done.filter fun a => v ∈ (emb a).freeRows).card
            = ∑ a ∈ done, (Finset.univ.filter fun v : Fin inst.m => v ∈ (emb a).freeRows).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ a ∈ done, 3 := Finset.sum_le_sum fun a ha => by
              have hEq : (Finset.univ.filter fun v : Fin inst.m => v ∈ (emb a).freeRows) =
                  (emb a).freeRows.toFinset := by ext v; simp
              rw [hEq]
              exact (List.toFinset_card_le _).trans (hval a (List.mem_toFinset.1 ha)).hfreeRows_len
          _ = done.card * 3 := by simp
          _ ≤ Fintype.card net.E_aux * 3 := Nat.mul_le_mul_right 3 (Finset.card_le_univ done)
          _ = 3 * Fintype.card net.E_aux := Nat.mul_comm _ _
      have hcapCols_card : capCols.card ≤ Fintype.card net.E_aux / M_free := by
        refine card_capped_le (fun c => (done.filter fun a => c ∈ (emb a).freeCols).card)
          M_free (Fintype.card net.E_aux) hM ?_
        calc ∑ c : Fin inst.Q₀, (done.filter fun a => c ∈ (emb a).freeCols).card
            = ∑ a ∈ done, (Finset.univ.filter fun c : Fin inst.Q₀ => c ∈ (emb a).freeCols).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ a ∈ done, 1 := Finset.sum_le_sum fun a ha => by
              have hEq : (Finset.univ.filter fun c : Fin inst.Q₀ => c ∈ (emb a).freeCols) =
                  (emb a).freeCols.toFinset := by ext c; simp
              rw [hEq]
              exact (List.toFinset_card_le _).trans (hval a (List.mem_toFinset.1 ha)).hfreeCols_len
          _ = done.card := by simp
          _ ≤ Fintype.card net.E_aux := Finset.card_le_univ done
      let badRows := prescRows₀ ∪ prevRows₀ ∪ capRows
      have hbadRows_card : badRows.card ≤ 85 + (3 * Fintype.card net.E_aux) / M_free := by
        have h1 := Finset.card_union_le (prescRows₀ ∪ prevRows₀) capRows
        have h2 := Finset.card_union_le prescRows₀ prevRows₀
        dsimp only [badRows]; omega
      have hcol_a₀ : (∃ c, vertRole ι_new (net.tailAux a₀) = .col c) ∨
          (∃ c, vertRole ι_new (net.headAux a₀) = .col c) := by
        rcases net.haux_new a₀ with ⟨x, hx⟩ | ⟨x, hx⟩
        · left; exact ⟨ι_new x, by simp [hx, vertRole]⟩
        · right; exact ⟨ι_new x, by simp [hx, vertRole]⟩
      have hRowCap' : η_p * (inst.m : ℝ) + ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) <
          (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have hle : badRows.card + 4 + 2 * ΔF ≤
            89 + (3 * Fintype.card net.E_aux) / M_free + 2 * ΔF := by omega
        have hcast : ((badRows.card + 4 + 2 * ΔF : ℕ) : ℝ) ≤
            ((89 + (3 * Fintype.card net.E_aux) / M_free + 2 * ΔF : ℕ) : ℝ) := by
          exact_mod_cast hle
        linarith
      have hColCap' : ((capCols.card + ΔF : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have hle : capCols.card + ΔF ≤ Fintype.card net.E_aux / M_free + ΔF := by omega
        have hcast : ((capCols.card + ΔF : ℕ) : ℝ) ≤
            ((Fintype.card net.E_aux / M_free + ΔF : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      obtain ⟨s₀, hs₀_val, hs₀_disj, hs₀_rows, hs₀_cols⟩ :=
        exists_aux_trail inst hm (vertRole ι_new (net.tailAux a₀)) (vertRole ι_new (net.headAux a₀))
          hcol_a₀ badRows capCols F ΔF hF_deg hRowCap' hColCap'
      let emb' : net.E_aux → StepData inst.m inst.Q₀ := fun a => if a = a₀ then s₀ else emb a
      have hemb'_a₀ : emb' a₀ = s₀ := by simp [emb']
      have hemb'_L : ∀ a ∈ L, emb' a = emb a := fun a ha => by
        have hne : a ≠ a₀ := fun h => ha₀L (h ▸ ha)
        simp [emb', hne]
      refine ⟨emb', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | haL
        · rw [hemb'_a₀]; exact hs₀_val
        · rw [hemb'_L a haL]; exact hval a haL
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | haL
        · rw [hemb'_a₀]
          exact Finset.disjoint_of_subset_right Finset.subset_union_left hs₀_disj
        · rw [hemb'_L a haL]; exact hdisjD a haL
      · intro a₁ ha₁ a₂ ha₂ hne
        rcases List.mem_cons.1 ha₁ with rfl | ha₁L <;> rcases List.mem_cons.1 ha₂ with rfl | ha₂L
        · exact absurd rfl hne
        · rw [hemb'_a₀, hemb'_L a₂ ha₂L]
          have hsub : eOf a₂ (emb a₂) ⊆ F :=
            (Finset.subset_biUnion_of_mem (fun a => eOf a (emb a)) (List.mem_toFinset.2 ha₂L)).trans
              Finset.subset_union_right
          exact Finset.disjoint_of_subset_right hsub hs₀_disj
        · rw [hemb'_L a₁ ha₁L, hemb'_a₀]
          have hsub : eOf a₁ (emb a₁) ⊆ F :=
            (Finset.subset_biUnion_of_mem (fun a => eOf a (emb a)) (List.mem_toFinset.2 ha₁L)).trans
              Finset.subset_union_right
          exact (Finset.disjoint_of_subset_right hsub hs₀_disj).symm
        · rw [hemb'_L a₁ ha₁L, hemb'_L a₂ ha₂L]; exact hdisjP a₁ ha₁L a₂ ha₂L hne
      · intro f a ha hf r hr
        rcases List.mem_cons.1 ha with rfl | haL
        · rw [hemb'_a₀] at hr
          intro hrp
          have hmem : r ∈ badRows := by
            refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            exact Finset.mem_biUnion.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩,
              List.mem_toFinset.2 hrp⟩
          exact hs₀_rows r hr hmem
        · rw [hemb'_L a haL] at hr; exact hpresc f a haL hf r hr
      · intro f a₁ ha₁ a₂ ha₂ hf₁ hf₂ hne r hr₁ hr₂
        rcases List.mem_cons.1 ha₁ with rfl | ha₁L <;> rcases List.mem_cons.1 ha₂ with rfl | ha₂L
        · exact absurd rfl hne
        · rw [hemb'_a₀] at hr₁; rw [hemb'_L a₂ ha₂L] at hr₂
          have hmem : r ∈ badRows := by
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₁⟩, ?_⟩
            exact Finset.mem_biUnion.2 ⟨a₂, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha₂L, hf₂⟩,
              List.mem_toFinset.2 hr₂⟩
          exact hs₀_rows r hr₁ hmem
        · rw [hemb'_L a₁ ha₁L] at hr₁; rw [hemb'_a₀] at hr₂
          have hmem : r ∈ badRows := by
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₂⟩, ?_⟩
            exact Finset.mem_biUnion.2 ⟨a₁, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha₁L, hf₁⟩,
              List.mem_toFinset.2 hr₁⟩
          exact hs₀_rows r hr₂ hmem
        · rw [hemb'_L a₁ ha₁L] at hr₁; rw [hemb'_L a₂ ha₂L] at hr₂
          exact hpair f a₁ ha₁L a₂ ha₂L hf₁ hf₂ hne r hr₁ hr₂
      · intro v
        have hflt : ((a₀ :: L).toFinset.filter fun a => v ∈ (emb' a).freeRows) =
            (if v ∈ s₀.freeRows then {a₀} else ∅) ∪ (done.filter fun a => v ∈ (emb a).freeRows) := by
          ext a
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          by_cases ha : a = a₀
          · subst ha
            have hnot : a ∉ done := by simp [done, ha₀L]
            by_cases hv : v ∈ s₀.freeRows <;> simp [hemb'_a₀, hv, hnot]
          · have hmem : a ∈ done ↔ a ∈ L := List.mem_toFinset
            by_cases hL : a ∈ L
            · have := hemb'_L a hL
              by_cases hv : v ∈ s₀.freeRows <;> simp [ha, hL, done, this, hv]
            · by_cases hv : v ∈ s₀.freeRows <;> simp [ha, hL, done, hv]
        rw [hflt]
        by_cases hv : v ∈ s₀.freeRows
        · simp only [hv, ↓reduceIte]
          have hnot_cap : v ∉ capRows := fun hc => hs₀_rows v hv (Finset.mem_union_right _ hc)
          simp only [capRows, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_cap
          have hu := Finset.card_union_le ({a₀} : Finset net.E_aux)
            (done.filter fun a => v ∈ (emb a).freeRows)
          simp only [Finset.card_singleton] at hu
          omega
        · simp only [hv, ↓reduceIte, Finset.empty_union]
          exact hrhit v
      · intro c
        have hflt : ((a₀ :: L).toFinset.filter fun a => c ∈ (emb' a).freeCols) =
            (if c ∈ s₀.freeCols then {a₀} else ∅) ∪ (done.filter fun a => c ∈ (emb a).freeCols) := by
          ext a
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          by_cases ha : a = a₀
          · subst ha
            have hnot : a ∉ done := by simp [done, ha₀L]
            by_cases hc : c ∈ s₀.freeCols <;> simp [hemb'_a₀, hc, hnot]
          · by_cases hL : a ∈ L
            · have := hemb'_L a hL
              by_cases hc : c ∈ s₀.freeCols <;> simp [ha, hL, done, this, hc]
            · by_cases hc : c ∈ s₀.freeCols <;> simp [ha, hL, done, hc]
        rw [hflt]
        by_cases hc : c ∈ s₀.freeCols
        · simp only [hc, ↓reduceIte]
          have hnot_cap : c ∉ capCols := hs₀_cols c hc
          simp only [capCols, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_cap
          have hu := Finset.card_union_le ({a₀} : Finset net.E_aux)
            (done.filter fun a => c ∈ (emb a).freeCols)
          simp only [Finset.card_singleton] at hu
          omega
        · simp only [hc, ↓reduceIte, Finset.empty_union]
          exact hchit c
  obtain ⟨emb, hval, hdisjD, hdisjP, hpresc, hpair, hrhit, hchit⟩ :=
    hrec (Finset.univ : Finset net.E_aux).toList (Finset.nodup_toList _)
  have hmem_all : ∀ a : net.E_aux, a ∈ (Finset.univ : Finset net.E_aux).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  have htoFin : (Finset.univ : Finset net.E_aux).toList.toFinset = Finset.univ := by
    ext a; simp
  rw [htoFin] at hrhit hchit
  exact ⟨{
    step := emb
    hvalid := fun a => hval a (hmem_all a)
    hdisj_D := fun a => hdisjD a (hmem_all a)
    hdisj_pair := fun a₁ a₂ hne => hdisjP a₁ (hmem_all a₁) a₂ (hmem_all a₂) hne
    hfree_disj_presc := fun f a hf => hpresc f a (hmem_all a) hf
    hfree_disj_pair := fun f a₁ a₂ hf₁ hf₂ hne => hpair f a₁ (hmem_all a₁) a₂ (hmem_all a₂) hf₁ hf₂ hne
    hrow_hits := hrhit
    hcol_hits := hchit
  }⟩

/-! ### 5. Circuit Extraction (`M_f`, `V_f`) and Row-Partition / Edge-Identity Theorems -/

section CircuitExtraction

variable {η_p : ℝ} {inst : OrdinaryPaletteInstance η_p}
  {D : Finset (AugEdge inst.m inst.Q₀)}
  {net : CircuitNetworkData
    (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftTail p.1)
    (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftHead p.1)}
  {ι_new : net.V_new ↪ Fin inst.Q₀} {M_free : ℕ}

/-- Step data associated to either an old lifted arc or an auxiliary arc. -/
def arcStepData (E : EmbeddedTrails inst D net ι_new M_free) :
    {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} ⊕ net.E_aux → StepData inst.m inst.Q₀
  | .inl e => oldStepData e.1
  | .inr a => E.step a

lemma arcStepData_valid (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free)
    (ea : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} ⊕ net.E_aux) :
    StepValid inst (vertRole ι_new (circArcTail net ea)) (vertRole ι_new (circArcHead net ea))
      (arcStepData E ea) := by
  cases ea with
  | inl e => exact oldStepData_valid inst ι_new e.1 (hD e.2)
  | inr a => exact E.hvalid a

/-- Physical edge set `J_f` of a listed circuit `f : net.Circ`. -/
def circPhysEdges (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    Finset (AugEdge inst.m inst.Q₀) :=
  (net.circArcs f).toFinset.biUnion fun ea =>
    stepEdgeFinset (vertRole ι_new (circArcTail net ea)) (vertRole ι_new (circArcHead net ea))
      (arcStepData E ea)

/-- Real matching pairs `M_f` of a listed circuit `f`. -/
def circMatching (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    List (Fin inst.m × Fin inst.m) :=
  (List.finRange (net.circArcs f).length).flatMap fun i =>
    (arcStepData E ((net.circArcs f)[i])).realPairs

/-- Color-visit triples `(y, c, x)` of a listed circuit `f`: interior visits plus boundary visits
at each color junction `k`. -/
def circVisits (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    List (Fin inst.m × Fin inst.Q₀ × Fin inst.m) :=
  ((List.finRange (net.circArcs f).length).flatMap fun i =>
    (arcStepData E ((net.circArcs f)[i])).intVisits) ++
  ((List.finRange (net.circArcs f).length).flatMap fun i =>
    let L := (net.circArcs f).length
    let hL : 0 < L := by have := net.hcirc_len_lo f; omega
    let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩
    match vertRole ι_new (circArcTail net ((net.circArcs f)[i])),
          (arcStepData E ((net.circArcs f)[prev])).rightRow,
          (arcStepData E ((net.circArcs f)[i])).leftRow with
    | .col c, some y, some x => [(y, c, x)]
    | _, _, _ => [])

/-- Auxiliary lemma: cyclic shift of `(List.finRange L).flatMap g` is a permutation of itself. -/
private lemma flatMap_finRange_shift_perm {α : Type*} (L : ℕ) (hL : 0 < L)
    (g : Fin L → List α) :
    ((List.finRange L).flatMap fun i => g ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩).Perm
      ((List.finRange L).flatMap g) := by
  let σ : Equiv.Perm (Fin L) :=
    { toFun := fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩
      invFun := fun i => ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        have hi := i.isLt
        by_cases h : i.1 + 1 < L
        · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + L - 1 = i.1 + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.1 + 1 = L := by omega
          rw [heq, Nat.mod_self, show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun i => by
        apply Fin.ext; dsimp
        have hi := i.isLt
        by_cases h : i.1 = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL Nat.one_pos),
            Nat.sub_add_cancel hL, Nat.mod_self]
        · have hpos_i : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 h
          rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), Nat.sub_add_cancel hpos_i,
            Nat.mod_eq_of_lt hi] }
  have hperm_fin : ((List.finRange L).map σ).Perm (List.finRange L) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).map σ.injective)
      (List.nodup_finRange L)).2 fun x => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  rw [← List.flatMap_map]
  exact hperm_fin.flatMap fun _ _ => List.Perm.refl _

private lemma flatMap_finRange_prev_perm {α : Type*} (L : ℕ) (hL : 0 < L)
    (g : Fin L → List α) :
    ((List.finRange L).flatMap fun i => g ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩).Perm
      ((List.finRange L).flatMap g) := by
  have h := flatMap_finRange_shift_perm L hL
    (fun i => g ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩)
  have heq : (fun i : Fin L =>
      g ⟨((i.1 + 1) % L + L - 1) % L, Nat.mod_lt _ hL⟩) = g := by
    funext i
    congr 1; apply Fin.ext; dsimp
    have hi := i.isLt
    by_cases h : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + L - 1 = i.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.1 + 1 = L := by omega
      rw [heq, Nat.mod_self, show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [heq] at h
  exact h.symm

private lemma flatMap_append_perm {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    calc (f x ++ g x) ++ xs.flatMap (fun y => f y ++ g y)
        ~ (f x ++ g x) ++ (xs.flatMap f ++ xs.flatMap g) := ih.append_left _
      _ ~ f x ++ (g x ++ (xs.flatMap f ++ xs.flatMap g)) := by simp [List.append_assoc]
      _ ~ f x ++ ((xs.flatMap f ++ g x) ++ xs.flatMap g) := by
          refine List.Perm.append_left _ ?_
          rw [← List.append_assoc]
          exact (List.perm_append_comm).append_right _
      _ ~ (f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g) := by simp [List.append_assoc]

set_option maxHeartbeats 400000 in
/-- Master structural properties of `(circMatching E f, circVisits E f)` for every `f : net.Circ`. -/
theorem circ_matching_visits_spec (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    let M := circMatching E f
    let V := circVisits E f
    let rowsM := M.flatMap fun p => [p.1, p.2]
    let rowsV := V.flatMap fun t => [t.1, t.2.2]
    rowsM.Nodup ∧
    rowsV.Nodup ∧
    rowsM.Perm rowsV ∧
    M.length ≤ 10 ∧
    V.length ≤ 10 ∧
    (∀ p ∈ M, inst.C.Adj p.1 p.2) ∧
    (∀ t ∈ V, t.2.1 ∈ inst.P t.1 ∧ t.2.1 ∈ inst.P t.2.2) ∧
    (circPhysEdges E f =
      (M.map fun p => AugEdge.real s(p.1, p.2)).toFinset ∪
      (V.flatMap fun t => [AugEdge.req t.1 t.2.1, AugEdge.req t.2.2 t.2.1]).toFinset) := by
  classical
  have hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag := fun e he =>
    Instance.not_isDiag_of_mem_augEdges inst (hD he)
  let L := (net.circArcs f).length
  have hL_ge : 2 ≤ L := net.hcirc_len_lo f
  have hL_le : L ≤ 5 := net.hcirc_len_hi f
  have hL_pos : 0 < L := by omega
  let stepOf : Fin L → StepData inst.m inst.Q₀ := fun i => arcStepData E ((net.circArcs f)[i])
  let rT : Fin L → PhysRole inst.m inst.Q₀ := fun i => vertRole ι_new (circArcTail net ((net.circArcs f)[i]))
  let rH : Fin L → PhysRole inst.m inst.Q₀ := fun i => vertRole ι_new (circArcHead net ((net.circArcs f)[i]))
  have hval : ∀ i : Fin L, StepValid inst (rT i) (rH i) (stepOf i) :=
    fun i => arcStepData_valid hD E ((net.circArcs f)[i])
  have hclosed : ∀ i : Fin L, rH i = rT ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := fun i => by
    dsimp only [rH, rT, circArcHead, circArcTail]
    congr 1
    have hc := net.hcirc_closed f i
    cases h1 : (net.circArcs f)[i] <;>
      cases h2 : (net.circArcs f)[(i.1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL_pos) <;>
      simpa [h1, h2] using hc
  have hclosed_prev : ∀ i : Fin L, rH ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩ = rT i := by
    intro i
    rw [hclosed]
    congr 1; apply Fin.ext; dsimp
    have hi := i.isLt
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL_pos Nat.one_pos),
        Nat.sub_add_cancel hL_pos, Nat.mod_self]
    · have hpos_i : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 h0
      rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), Nat.sub_add_cancel hpos_i,
        Nat.mod_eq_of_lt hi]
  -- Canonical row list: `circPrescRows net ι_new f ++ (finRange L).flatMap (freeRows ∘ stepOf)`
  let allRows : List (Fin inst.m) :=
    circPrescRows net ι_new f ++ (List.finRange L).flatMap (fun i => (stepOf i).freeRows)
  have hallRows_nodup : allRows.Nodup := by
    rw [List.nodup_append]
    refine ⟨(circPrescRows_nodup_and_len hnd net ι_new f).1, ?_, ?_⟩
    · -- Free rows across distinct indices are pairwise disjoint and individually `Nodup`
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (hval i).hfree_nodup, ?_⟩
      refine (List.nodup_finRange L).pairwise_of_forall_ne fun i _ j _ hij => ?_
      intro r hri hrj
      have hne_arc : (net.circArcs f)[i] ≠ (net.circArcs f)[j] := by
        intro hEq
        have := (List.nodup_iff_injective_getElem.1 (net.hcirc_nodup f)) hEq
        exact hij this
      cases hi_arc : (net.circArcs f)[i] with
      | inl e =>
        simp only [stepOf, hi_arc, arcStepData] at hri
        rcases e with ⟨⟨ae, b⟩, _⟩; cases ae <;> cases b <;> simp [oldStepData] at hri
      | inr a₁ =>
        cases hj_arc : (net.circArcs f)[j] with
        | inl e =>
          simp only [stepOf, hj_arc, arcStepData] at hrj
          rcases e with ⟨⟨ae, b⟩, _⟩; cases ae <;> cases b <;> simp [oldStepData] at hrj
        | inr a₂ =>
          have hne_a : a₁ ≠ a₂ := fun h => hne_arc (by rw [hi_arc, hj_arc, h])
          have hm1 : .inr a₁ ∈ net.circArcs f := hi_arc ▸ List.getElem_mem i.isLt
          have hm2 : .inr a₂ ∈ net.circArcs f := hj_arc ▸ List.getElem_mem j.isLt
          simp only [stepOf, hi_arc, hj_arc, arcStepData] at hri hrj
          exact E.hfree_disj_pair f a₁ a₂ hm1 hm2 hne_a r hri hrj
    · intro r hrp r' hrf heq; subst heq
      rcases List.mem_flatMap.1 hrf with ⟨i, _, hri⟩
      cases hi_arc : (net.circArcs f)[i] with
      | inl e =>
        simp only [stepOf, hi_arc, arcStepData] at hri
        rcases e with ⟨⟨ae, b⟩, _⟩; cases ae <;> cases b <;> simp [oldStepData] at hri
      | inr a =>
        have hma : .inr a ∈ net.circArcs f := hi_arc ▸ List.getElem_mem i.isLt
        simp only [stepOf, hi_arc, arcStepData] at hri
        exact E.hfree_disj_presc f a hma r hri hrp
  -- 1. `rowsM.Perm allRows`
  have hperm_M : ((circMatching E f).flatMap fun p => [p.1, p.2]).Perm allRows := by
    have h1 : ((circMatching E f).flatMap fun p => [p.1, p.2]) =
        (List.finRange L).flatMap fun i => (stepOf i).realPairs.flatMap fun p => [p.1, p.2] := by
      unfold circMatching; rw [List.flatMap_assoc]
    rw [h1]
    have h2 : ((List.finRange L).flatMap fun i => (stepOf i).realPairs.flatMap fun p => [p.1, p.2]).Perm
        ((List.finRange L).flatMap fun i => roleRowA (rT i) ++ (stepOf i).freeRows ++ roleRowB (rH i)) := by
      exact (List.Perm.refl (List.finRange L)).flatMap fun i _ => (hval i).hperm_real
    have h3 : ((List.finRange L).flatMap fun i => roleRowA (rT i) ++ (stepOf i).freeRows ++ roleRowB (rH i)).Perm
        (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
         ((List.finRange L).flatMap fun i => (stepOf i).freeRows) ++
         ((List.finRange L).flatMap fun i => roleRowB (rH i))) := by
      calc _ ~ ((List.finRange L).flatMap fun i => roleRowA (rT i) ++ (stepOf i).freeRows) ++
              ((List.finRange L).flatMap fun i => roleRowB (rH i)) := flatMap_append_perm _ _ _
        _ ~ (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
             ((List.finRange L).flatMap fun i => (stepOf i).freeRows)) ++
            ((List.finRange L).flatMap fun i => roleRowB (rH i)) :=
            (flatMap_append_perm _ _ _).append_right _
    have hshift : ((List.finRange L).flatMap fun i => roleRowB (rH i)).Perm
        ((List.finRange L).flatMap fun i => roleRowB (rT i)) := by
      have heq : (fun i : Fin L => roleRowB (rH i)) =
          fun i : Fin L => roleRowB (rT ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
        funext i; rw [hclosed i]
      rw [heq]; exact flatMap_finRange_shift_perm L hL_pos (fun i => roleRowB (rT i))
    have hpresc_perm : (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
        ((List.finRange L).flatMap fun i => roleRowB (rT i))).Perm (circPrescRows net ι_new f) := by
      have hcomb := (flatMap_append_perm (List.finRange L) (fun i => roleRowA (rT i))
        (fun i => roleRowB (rT i))).symm
      have heq : ((List.finRange L).flatMap fun i => roleRowA (rT i) ++ roleRowB (rT i)) =
          circPrescRows net ι_new f := by
        unfold circPrescRows; congr 1; funext i; exact roleRowA_append_roleRowB (rT i)
      rwa [heq] at hcomb
    calc _ ~ _ := h2
      _ ~ _ := h3
      _ ~ (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
           ((List.finRange L).flatMap fun i => (stepOf i).freeRows)) ++
          ((List.finRange L).flatMap fun i => roleRowB (rT i)) := hshift.append_left _
      _ ~ (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
           ((List.finRange L).flatMap fun i => roleRowB (rT i))) ++
          ((List.finRange L).flatMap fun i => (stepOf i).freeRows) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
      _ ~ allRows := hpresc_perm.append_right _
  -- 2. `rowsV.Perm allRows`
  have hbd_rows : ∀ i : Fin L,
      ((match rT i, (stepOf ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow, (stepOf i).leftRow with
        | .col c, some y, some x => [(y, c, x)]
        | _, _, _ => []).flatMap fun t : Fin inst.m × Fin inst.Q₀ × Fin inst.m => [t.1, t.2.2]) =
      (stepOf ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow.toList ++ (stepOf i).leftRow.toList := by
    intro i
    let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
    have hrh : rH prev = rT i := hclosed_prev i
    change ((match rT i, (stepOf prev).rightRow, (stepOf i).leftRow with
        | .col c, some y, some x => [(y, c, x)]
        | _, _, _ => []).flatMap fun t : Fin inst.m × Fin inst.Q₀ × Fin inst.m => [t.1, t.2.2]) =
      (stepOf prev).rightRow.toList ++ (stepOf i).leftRow.toList
    cases hrt : rT i with
    | rowA u =>
      have hl := (hval i).hleft_none (fun c h => by rw [hrt] at h; cases h)
      have hr := (hval prev).hright_none (fun c h => by rw [hrh, hrt] at h; cases h)
      rw [hl, hr]; rfl
    | rowB u =>
      have hl := (hval i).hleft_none (fun c h => by rw [hrt] at h; cases h)
      have hr := (hval prev).hright_none (fun c h => by rw [hrh, hrt] at h; cases h)
      rw [hl, hr]; rfl
    | col c =>
      obtain ⟨x, hx, _⟩ := (hval i).hleft_some c hrt
      obtain ⟨y, hy, _⟩ := (hval prev).hright_some c (hrh.trans hrt)
      rw [hx, hy]; rfl
  have hperm_V : ((circVisits E f).flatMap fun t => [t.1, t.2.2]).Perm allRows := by
    have h1 : ((circVisits E f).flatMap fun t => [t.1, t.2.2]) =
        ((List.finRange L).flatMap fun i => (stepOf i).intVisits.flatMap fun t => [t.1, t.2.2]) ++
        ((List.finRange L).flatMap fun i =>
          (stepOf ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow.toList ++ (stepOf i).leftRow.toList) := by
      unfold circVisits
      rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
      congr 1
      refine List.flatMap_congr fun i _ => hbd_rows i
    rw [h1]
    have hsplit : ((List.finRange L).flatMap fun i =>
          (stepOf ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow.toList ++ (stepOf i).leftRow.toList).Perm
        (((List.finRange L).flatMap fun i => (stepOf i).leftRow.toList) ++
         ((List.finRange L).flatMap fun i => (stepOf i).rightRow.toList)) := by
      calc _ ~ ((List.finRange L).flatMap fun i =>
                (stepOf ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow.toList) ++
              ((List.finRange L).flatMap fun i => (stepOf i).leftRow.toList) :=
            flatMap_append_perm _ _ _
        _ ~ ((List.finRange L).flatMap fun i => (stepOf i).rightRow.toList) ++
            ((List.finRange L).flatMap fun i => (stepOf i).leftRow.toList) :=
            (flatMap_finRange_prev_perm L hL_pos (fun i => (stepOf i).rightRow.toList)).append_right _
        _ ~ _ := List.perm_append_comm
    have hrecomb :
        (((List.finRange L).flatMap fun i => (stepOf i).intVisits.flatMap fun t => [t.1, t.2.2]) ++
         (((List.finRange L).flatMap fun i => (stepOf i).leftRow.toList) ++
          ((List.finRange L).flatMap fun i => (stepOf i).rightRow.toList))).Perm
        ((List.finRange L).flatMap fun i =>
          (stepOf i).intVisits.flatMap (fun t => [t.1, t.2.2]) ++
          (stepOf i).leftRow.toList ++ (stepOf i).rightRow.toList) := by
      rw [← List.append_assoc]
      calc _ ~ ((List.finRange L).flatMap fun i =>
                (stepOf i).intVisits.flatMap (fun t => [t.1, t.2.2]) ++ (stepOf i).leftRow.toList) ++
              ((List.finRange L).flatMap fun i => (stepOf i).rightRow.toList) :=
            (flatMap_append_perm _ _ _).symm.append_right _
        _ ~ _ := (flatMap_append_perm _ _ _).symm
    have h2 : ((List.finRange L).flatMap fun i =>
          (stepOf i).intVisits.flatMap (fun t => [t.1, t.2.2]) ++
          (stepOf i).leftRow.toList ++ (stepOf i).rightRow.toList).Perm
        ((List.finRange L).flatMap fun i => roleRowB (rT i) ++ (stepOf i).freeRows ++ roleRowA (rH i)) :=
      (List.Perm.refl (List.finRange L)).flatMap fun i _ => (hval i).hperm_visit
    have h3 : ((List.finRange L).flatMap fun i => roleRowB (rT i) ++ (stepOf i).freeRows ++ roleRowA (rH i)).Perm
        (((List.finRange L).flatMap fun i => roleRowB (rT i)) ++
         ((List.finRange L).flatMap fun i => (stepOf i).freeRows) ++
         ((List.finRange L).flatMap fun i => roleRowA (rH i))) := by
      calc _ ~ ((List.finRange L).flatMap fun i => roleRowB (rT i) ++ (stepOf i).freeRows) ++
              ((List.finRange L).flatMap fun i => roleRowA (rH i)) := flatMap_append_perm _ _ _
        _ ~ (((List.finRange L).flatMap fun i => roleRowB (rT i)) ++
             ((List.finRange L).flatMap fun i => (stepOf i).freeRows)) ++
            ((List.finRange L).flatMap fun i => roleRowA (rH i)) :=
            (flatMap_append_perm _ _ _).append_right _
    have hshift : ((List.finRange L).flatMap fun i => roleRowA (rH i)).Perm
        ((List.finRange L).flatMap fun i => roleRowA (rT i)) := by
      have heq : (fun i : Fin L => roleRowA (rH i)) =
          fun i : Fin L => roleRowA (rT ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩) := by
        funext i; rw [hclosed i]
      rw [heq]; exact flatMap_finRange_shift_perm L hL_pos (fun i => roleRowA (rT i))
    have hpresc_perm : (((List.finRange L).flatMap fun i => roleRowB (rT i)) ++
        ((List.finRange L).flatMap fun i => roleRowA (rT i))).Perm (circPrescRows net ι_new f) := by
      calc _ ~ (((List.finRange L).flatMap fun i => roleRowA (rT i)) ++
                ((List.finRange L).flatMap fun i => roleRowB (rT i))) := List.perm_append_comm
        _ ~ ((List.finRange L).flatMap fun i => roleRowA (rT i) ++ roleRowB (rT i)) :=
            (flatMap_append_perm _ _ _).symm
        _ = circPrescRows net ι_new f := by
            unfold circPrescRows; congr 1; funext i; exact roleRowA_append_roleRowB (rT i)
    calc _ ~ _ := hsplit.append_left _
      _ ~ _ := hrecomb
      _ ~ _ := h2
      _ ~ _ := h3
      _ ~ (((List.finRange L).flatMap fun i => roleRowB (rT i)) ++
           ((List.finRange L).flatMap fun i => (stepOf i).freeRows)) ++
          ((List.finRange L).flatMap fun i => roleRowA (rT i)) := hshift.append_left _
      _ ~ (((List.finRange L).flatMap fun i => roleRowB (rT i)) ++
           ((List.finRange L).flatMap fun i => roleRowA (rT i))) ++
          ((List.finRange L).flatMap fun i => (stepOf i).freeRows) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
      _ ~ allRows := hpresc_perm.append_right _
  -- 3. Length bounds, adjacency, palette membership, and exact `circPhysEdges` identity
  have hsum_le : ∀ (φ : Fin L → ℕ) (c : ℕ), (∀ i, φ i ≤ c) →
      ((List.finRange L).map φ).sum ≤ L * c := by
    intro φ c hφ
    have hgen : ∀ l : List (Fin L), (l.map φ).sum ≤ l.length * c := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hφ x; omega
    simpa [List.length_finRange] using hgen (List.finRange L)
  refine ⟨hperm_M.nodup_iff.2 hallRows_nodup, hperm_V.nodup_iff.2 hallRows_nodup,
    hperm_M.trans hperm_V.symm, ?_, ?_, ?_, ?_, ?_⟩
  · unfold circMatching
    rw [List.length_flatMap]
    exact (hsum_le (fun i => (stepOf i).realPairs.length) 2 (fun i => (hval i).hrealPairs_len)).trans (by omega)
  · unfold circVisits
    rw [List.length_append, List.length_flatMap, List.length_flatMap]
    refine le_trans (Nat.add_le_add (b := L * 1) (d := L * 1) ?_ ?_) (by omega)
    · exact hsum_le (fun i => (stepOf i).intVisits.length) 1 (fun i => (hval i).hintVisits_len)
    · refine hsum_le _ 1 fun i => ?_
      dsimp only [Function.comp_def]
      split <;> simp
  · intro p hp
    unfold circMatching at hp
    rcases List.mem_flatMap.1 hp with ⟨i, _, hpi⟩
    exact (hval i).hreal_adj p hpi
  · intro t ht
    unfold circVisits at ht
    rcases List.mem_append.1 ht with h1 | h2
    · rcases List.mem_flatMap.1 h1 with ⟨i, _, hti⟩
      exact (hval i).hint_pal t hti
    · rcases List.mem_flatMap.1 h2 with ⟨i, _, hti⟩
      let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      have hrh : rH prev = rT i := hclosed_prev i
      change t ∈ (match rT i, (stepOf prev).rightRow, (stepOf i).leftRow with
        | .col c, some y, some x => [(y, c, x)] | _, _, _ => []) at hti
      cases hrt : rT i with
      | rowA _ => rw [hrt] at hti; simp at hti
      | rowB _ => rw [hrt] at hti; simp at hti
      | col c =>
        cases hrr : (stepOf prev).rightRow with
        | none => rw [hrt, hrr] at hti; simp at hti
        | some y =>
          cases hlr : (stepOf i).leftRow with
          | none => rw [hrt, hrr, hlr] at hti; simp at hti
          | some x =>
            rw [hrt, hrr, hlr] at hti
            simp only [List.mem_singleton] at hti
            subst hti
            obtain ⟨y', hy', hPy⟩ := (hval prev).hright_some c (hrh.trans hrt)
            obtain ⟨x', hx', hPx⟩ := (hval i).hleft_some c hrt
            rw [hrr] at hy'; injection hy' with hyy; subst hyy
            rw [hlr] at hx'; injection hx' with hxx; subst hxx
            exact ⟨hPy, hPx⟩
  · ext ae
    simp only [circPhysEdges, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_union,
      List.mem_map, List.mem_flatMap, stepEdgeFinset, stepEdgeList, List.mem_append]
    constructor
    · rintro ⟨ea, hea, hmem⟩
      rcases List.mem_iff_getElem.1 hea with ⟨idx, hidx, rfl⟩
      let i : Fin L := ⟨idx, hidx⟩
      rcases hmem with ((⟨p, hp, rfl⟩ | ⟨t, ht, hreq⟩) | hl) | hr
      · left; exact ⟨p, List.mem_flatMap.2 ⟨i, List.mem_finRange i, hp⟩, rfl⟩
      · right
        refine ⟨t, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ht⟩), hreq⟩
      · right
        let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
        have hrh : rH prev = rT i := hclosed_prev i
        have hrt_eq : vertRole ι_new (circArcTail net ((net.circArcs f)[idx])) = rT i := rfl
        have hlr_eq : (arcStepData E ((net.circArcs f)[idx])).leftRow = (stepOf i).leftRow := rfl
        rw [hrt_eq, hlr_eq] at hl
        cases hrt : rT i with
        | rowA _ => rw [hrt] at hl; simp at hl
        | rowB _ => rw [hrt] at hl; simp at hl
        | col c =>
          cases hlr : (stepOf i).leftRow with
          | none => rw [hrt, hlr] at hl; simp at hl
          | some x =>
            rw [hrt, hlr] at hl
            simp only [List.mem_singleton] at hl
            subst hl
            obtain ⟨y, hy, _⟩ := (hval prev).hright_some c (hrh.trans hrt)
            refine ⟨(y, c, x), List.mem_append_right _ ?_, by simp⟩
            refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
            dsimp only
            have h1 : vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c := hrt
            have h2 : (arcStepData E ((net.circArcs f)[(⟨(i.1 + (net.circArcs f).length - 1) %
                (net.circArcs f).length, Nat.mod_lt _ hL_pos⟩ : Fin (net.circArcs f).length)])).rightRow = some y := hy
            have h3 : (arcStepData E ((net.circArcs f)[i])).leftRow = some x := hlr
            rw [h1, h2, h3]; exact List.mem_singleton_self _
      · right
        let next : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hprev_next : (⟨(next.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = i := by
          apply Fin.ext; dsimp [next]
          have hi := i.isLt
          by_cases h : i.1 + 1 < L
          · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + L - 1 = i.1 + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have heq : i.1 + 1 = L := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL_pos Nat.one_pos)]
            omega
        have hrt_next : rT next = rH i := (hclosed i).symm
        have hrh_eq : vertRole ι_new (circArcHead net ((net.circArcs f)[idx])) = rH i := rfl
        have hrr_eq : (arcStepData E ((net.circArcs f)[idx])).rightRow = (stepOf i).rightRow := rfl
        rw [hrh_eq, hrr_eq] at hr
        cases hrh : rH i with
        | rowA _ => rw [hrh] at hr; simp at hr
        | rowB _ => rw [hrh] at hr; simp at hr
        | col c =>
          cases hrr : (stepOf i).rightRow with
          | none => rw [hrh, hrr] at hr; simp at hr
          | some y =>
            rw [hrh, hrr] at hr
            simp only [List.mem_singleton] at hr
            subst hr
            obtain ⟨x, hx, _⟩ := (hval next).hleft_some c (hrt_next.trans hrh)
            refine ⟨(y, c, x), List.mem_append_right _ ?_, by simp⟩
            refine List.mem_flatMap.2 ⟨next, List.mem_finRange next, ?_⟩
            dsimp only
            have h1 : vertRole ι_new (circArcTail net ((net.circArcs f)[next])) = .col c :=
              hrt_next.trans hrh
            have h2 : (arcStepData E ((net.circArcs f)[(⟨(next.1 + (net.circArcs f).length - 1) %
                (net.circArcs f).length, Nat.mod_lt _ hL_pos⟩ : Fin (net.circArcs f).length)])).rightRow = some y := by
              change (stepOf ⟨(next.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩).rightRow = some y
              rw [hprev_next]; exact hrr
            have h3 : (arcStepData E ((net.circArcs f)[next])).leftRow = some x := hx
            rw [h1, h2, h3]; exact List.mem_singleton_self _
    · rintro (⟨p, hp, rfl⟩ | ⟨t, ht, hreq⟩)
      · unfold circMatching at hp
        rcases List.mem_flatMap.1 hp with ⟨i, _, hpi⟩
        refine ⟨(net.circArcs f)[i], List.getElem_mem i.isLt, ?_⟩
        left; left; left; exact ⟨p, hpi, rfl⟩
      · unfold circVisits at ht
        rcases List.mem_append.1 ht with h1 | h2
        · rcases List.mem_flatMap.1 h1 with ⟨i, _, hti⟩
          refine ⟨(net.circArcs f)[i], List.getElem_mem i.isLt, ?_⟩
          left; left; right; exact ⟨t, hti, hreq⟩
        · rcases List.mem_flatMap.1 h2 with ⟨i, _, hti⟩
          let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
          have hrh : rH prev = rT i := hclosed_prev i
          dsimp only at hti
          have h1_eq : vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = rT i := rfl
          have h2_eq : (arcStepData E ((net.circArcs f)[(⟨(i.1 + (net.circArcs f).length - 1) %
              (net.circArcs f).length, Nat.mod_lt _ hL_pos⟩ : Fin (net.circArcs f).length)])).rightRow = (stepOf prev).rightRow := rfl
          have h3_eq : (arcStepData E ((net.circArcs f)[i])).leftRow = (stepOf i).leftRow := rfl
          rw [h1_eq, h2_eq, h3_eq] at hti
          cases hrt : rT i with
          | rowA _ => rw [hrt] at hti; simp at hti
          | rowB _ => rw [hrt] at hti; simp at hti
          | col c =>
            cases hrr : (stepOf prev).rightRow with
            | none => rw [hrt, hrr] at hti; simp at hti
            | some y =>
              cases hlr : (stepOf i).leftRow with
              | none => rw [hrt, hrr, hlr] at hti; simp at hti
              | some x =>
                rw [hrt, hrr, hlr] at hti
                simp only [List.mem_singleton] at hti
                subst hti
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hreq
                rcases hreq with rfl | rfl
                · refine ⟨(net.circArcs f)[prev], List.getElem_mem prev.isLt, ?_⟩
                  right
                  have ha : vertRole ι_new (circArcHead net ((net.circArcs f)[prev])) = .col c :=
                    hrh.trans hrt
                  have hb : (arcStepData E ((net.circArcs f)[prev])).rightRow = some y := hrr
                  rw [ha, hb]; exact List.mem_singleton_self _
                · refine ⟨(net.circArcs f)[i], List.getElem_mem i.isLt, ?_⟩
                  left; right
                  have ha : vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c := hrt
                  have hb : (arcStepData E ((net.circArcs f)[i])).leftRow = some x := hlr
                  rw [ha, hb]; exact List.mem_singleton_self _

end CircuitExtraction

end TCC4.M6
