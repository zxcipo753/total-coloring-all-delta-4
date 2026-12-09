module

public import TCC4.M6_DensePalette.Defs
public import TCC4.M6_DensePalette.Bernstein
public import TCC4.M6_DensePalette.FractionalWeights
public import TCC4.M6_DensePalette.RodlNibble
public import TCC4.M6_DensePalette.PhysicalAbsorber

@[expose] public section

/-!
# Section 8: Reservoir Sampling, Greedy Completions, Absorption, and Main Assembly

Combines:
1. Random reservoir `D' ⊆ augEdges inst` via Chernoff bounds (`exists_reservoir`),
2. Unified bounded-load greedy triangle completion inside an edge pool (`greedy_complete_in_pool`),
   applied first to complete `D' → D` inside `augEdges inst \ D'` and later to complete the
   nibble leftover `L` inside `D'`,
3. Universal absorber `R` for `D` (`exists_universal_absorber`),
4. Fractional triangle weights on `B₀ = augEdges inst \ (D ∪ R)` (`exists_fractional_triangle_weights`)
   and self-contained Rödl nibble (`rodl_nibble_from_weights`),
5. Exact absorption of `R ∪ (D \ U₂)` yielding a full triangle decomposition of `augEdges inst`
   and hence `inst.HasPrescribedEdgeColoring`, proving `TCC4.M6Stmt`.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

/-! ### 1. Basic Size and Degree Estimates on `augEdges inst` -/

private lemma card_le_sum_row_augDeg {m q : ℕ} (E : Finset (AugEdge m q)) :
    E.card ≤ ∑ v : Fin m, augDeg E (.inl v) := by
  have hsub : E ⊆ Finset.univ.biUnion fun v : Fin m => E.filter (incident (.inl v)) := by
    intro ae hae
    cases ae with
    | real e =>
      exact Finset.mem_biUnion.2 ⟨e.out.1, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨hae, Sym2.out_fst_mem e⟩⟩
    | req v c =>
      exact Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨hae, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma card_le_m_mul_maxAugDeg {m q : ℕ} (E : Finset (AugEdge m q)) :
    E.card ≤ m * maxAugDeg E := by
  calc E.card
      ≤ ∑ v : Fin m, augDeg E (.inl v) := card_le_sum_row_augDeg E
    _ ≤ ∑ _v : Fin m, maxAugDeg E := Finset.sum_le_sum fun v _ => augDeg_le_maxAugDeg E (.inl v)
    _ = m * maxAugDeg E := by simp

private lemma augDeg_augEdges_le {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (u : AugVert inst.m inst.Q₀) :
    augDeg (Instance.augEdges inst) u ≤ 2 * inst.m := by
  cases u with
  | inl v =>
    rw [augDeg_row_eq, Instance.realDeg_augEdges, Instance.reqDeg_augEdges]
    have hd : @SimpleGraph.degree _ inst.C v (by classical infer_instance) = (inst.P v).card := by
      convert (inst.hdeg v).symm
    rw [hd]
    have h := Instance.palette_card_lt_m inst v
    omega
  | inr c =>
    rw [augDeg_col_eq, Instance.colDeg_augEdges]
    have h : (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v).card ≤ inst.m :=
      (Finset.card_le_univ _).trans (by simp)
    omega

private lemma card_augEdges_le {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) :
    (Instance.augEdges inst).card ≤ 2 * inst.m ^ 2 := by
  calc (Instance.augEdges inst).card
      ≤ ∑ v : Fin inst.m, augDeg (Instance.augEdges inst) (.inl v) := card_le_sum_row_augDeg _
    _ ≤ ∑ _v : Fin inst.m, 2 * inst.m := Finset.sum_le_sum fun v _ => augDeg_augEdges_le inst (.inl v)
    _ = 2 * inst.m ^ 2 := by simp [pow_two]; ring

private lemma augDeg_biUnion_le {m q : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → Finset (AugEdge m q)) (x : AugVert m q) :
    augDeg (S.biUnion f) x ≤ ∑ i ∈ S, augDeg (f i) x := by
  unfold augDeg
  rw [Finset.filter_biUnion]
  exact Finset.card_biUnion_le

/-! ### 2. Unified Candidate Completion Triangles for an Augmented Edge -/

/-- The two augmented-vertex endpoints of an augmented edge. -/
private noncomputable def edgeEndpoints {m q : ℕ} :
    AugEdge m q → AugVert m q × AugVert m q
  | .real e => (.inl e.out.1, .inl e.out.2)
  | .req v c => (.inl v, .inr c)

private lemma sym2_mk_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma incident_iff_eq_endpoints {m q : ℕ} (ae : AugEdge m q) (x : AugVert m q) :
    incident x ae ↔ x = (edgeEndpoints ae).1 ∨ x = (edgeEndpoints ae).2 := by
  cases ae with
  | real e =>
    cases x with
    | inl v =>
      simp only [incident, edgeEndpoints, Sum.inl.injEq]
      conv_lhs => rw [← sym2_mk_out e]
      rw [Sym2.mem_iff]
    | inr c => simp [incident, edgeEndpoints]
  | req v c =>
    cases x with
    | inl v' => simp [incident, edgeEndpoints]
    | inr c' => simp [incident, edgeEndpoints]

/-- Candidate third vertices `w : AugVert m Q₀` completing `ae` to an allowed triangle of `inst`. -/
private noncomputable def candVerts {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (ae : AugEdge inst.m inst.Q₀) : Finset (AugVert inst.m inst.Q₀) := by
  classical
  exact match ae with
  | .real e => (inst.P e.out.1 ∩ inst.P e.out.2).image Sum.inr
  | .req v c => (Finset.univ.filter fun u : Fin inst.m => inst.C.Adj v u ∧ c ∈ inst.P u).image Sum.inl

/-- Allowed triangle formed by `ae` and a candidate third vertex `w`. -/
private def candTri {m q : ℕ} (h0m : 0 < m) (h0q : 0 < q) :
    AugEdge m q → AugVert m q → AugTriangle m q
  | .real e, .inr c => ⟨e, c⟩
  | .req v c, .inl u => ⟨s(v, u), c⟩
  | _, _ => ⟨s(⟨0, h0m⟩, ⟨0, h0m⟩), ⟨0, h0q⟩⟩

/-- The other two augmented edges of `candTri ae w` besides `ae`. -/
private noncomputable def candOther {m q : ℕ} :
    AugEdge m q → AugVert m q → AugEdge m q × AugEdge m q
  | .real e, .inr c => (AugEdge.req e.out.1 c, AugEdge.req e.out.2 c)
  | .req v c, .inl u => (AugEdge.real s(v, u), AugEdge.req u c)
  | ae, _ => (ae, ae)

private lemma candVerts_card_ge {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (hm : 0 < inst.m) (hη : η_p ≤ 1 / 60)
    {ae : AugEdge inst.m inst.Q₀} (hae : ae ∈ Instance.augEdges inst) :
    (1 : ℝ) / 6 * (inst.m : ℝ) ≤ ((candVerts inst ae).card : ℝ) := by
  classical
  have hQ_ge : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (inst.Q₀ : ℝ) := Instance.Q₀_ge inst hm
  have hm_rpos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
  cases ae with
  | real e =>
    have hcard : (candVerts inst (.real e)).card = (inst.P e.out.1 ∩ inst.P e.out.2).card := by
      unfold candVerts
      exact Finset.card_image_of_injective _ Sum.inr_injective
    rw [hcard]
    have hcomm := Instance.commonPalette_card_ge inst e.out.1 e.out.2
    nlinarith only [hQ_ge, hcomm, hη, hm_rpos]
  | req v c =>
    have hcard : (candVerts inst (.req v c)).card =
        (Finset.univ.filter fun u : Fin inst.m => inst.C.Adj v u ∧ c ∈ inst.P u).card := by
      unfold candVerts; dsimp only
      exact Finset.card_image_of_injective _ Sum.inl_injective
    rw [hcard]
    let Nv : Finset (Fin inst.m) := inst.C.neighborFinset v
    let Good : Finset (Fin inst.m) := Finset.univ.filter fun u : Fin inst.m => inst.C.Adj v u ∧ c ∈ inst.P u
    let Bad : Finset (Fin inst.m) := Finset.univ.filter fun u : Fin inst.m => c ∉ inst.P u
    have hsub : Nv ⊆ Good ∪ Bad := by
      intro u hu
      simp only [Nv, Good, Bad, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases hc : c ∈ inst.P u
      · left; exact ⟨hu, hc⟩
      · right; exact hc
    have hle : Nv.card ≤ Good.card + Bad.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le Good Bad)
    have hBad_r : (Bad.card : ℝ) ≤ η_p * (inst.m : ℝ) := by
      dsimp only [Bad]; convert inst.hcol_omit c
    have hNv_r : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (Nv.card : ℝ) := by
      have hdeg := Instance.minDegree_ge inst hm v
      have heq : Nv.card = @SimpleGraph.degree _ inst.C v (by classical infer_instance) := by
        dsimp only [Nv]; convert inst.C.card_neighborFinset_eq_degree v
      rw [heq]; exact hdeg
    have hle_r : (Nv.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hle
    have hGeq : (Good.card : ℝ) =
        ((Finset.univ.filter fun u : Fin inst.m => inst.C.Adj v u ∧ c ∈ inst.P u).card : ℝ) := rfl
    nlinarith only [hNv_r, hle_r, hBad_r, hGeq, hη, hm_rpos]

private lemma cand_spec {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    {ae : AugEdge inst.m inst.Q₀} (hae : ae ∈ Instance.augEdges inst)
    {w : AugVert inst.m inst.Q₀} (hw : w ∈ candVerts inst ae) :
    Instance.IsAllowedTri inst (candTri hm inst.hQ₀_pos ae w) ∧
    triEdges (candTri hm inst.hQ₀_pos ae w) = {ae, (candOther ae w).1, (candOther ae w).2} ∧
    (candOther ae w).1 ∈ Instance.augEdges inst ∧
    (candOther ae w).2 ∈ Instance.augEdges inst ∧
    (candOther ae w).1 ≠ (candOther ae w).2 ∧
    (candOther ae w).1 ≠ ae ∧
    (candOther ae w).2 ≠ ae ∧
    (∀ x : AugVert inst.m inst.Q₀,
      incident x (candOther ae w).1 ∨ incident x (candOther ae w).2 →
      incident x ae ∨ x = w) ∧
    incident (edgeEndpoints ae).1 (candOther ae w).1 ∧
    incident (edgeEndpoints ae).2 (candOther ae w).2 := by
  classical
  cases ae with
  | real e =>
    have he : e ∈ inst.C.edgeSet := (Instance.mem_augEdges_real inst e).1 hae
    have hnd : ¬ e.IsDiag := inst.C.not_isDiag_of_mem_edgeSet he
    have hne : e.out.1 ≠ e.out.2 := by
      intro h; apply hnd; rw [← sym2_mk_out e, Sym2.mk_isDiag_iff]; exact h
    simp only [candVerts, Finset.mem_image, Finset.mem_inter] at hw
    rcases hw with ⟨c, ⟨hc1, hc2⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨he, fun v hv => ?_⟩
      dsimp only [candTri] at hv ⊢
      rw [← sym2_mk_out e, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    · dsimp only [candTri, candOther]
      conv_lhs => rw [← sym2_mk_out e]
      rw [triEdges_mk, sym2_mk_out]
    · exact (Instance.mem_augEdges_req inst e.out.1 c).2 hc1
    · exact (Instance.mem_augEdges_req inst e.out.2 c).2 hc2
    · intro h; injection h with h1 _; exact hne h1
    · simp [candOther]
    · simp [candOther]
    · intro x hx
      cases x with
      | inl v =>
        left
        simp only [candOther, incident] at hx ⊢
        rw [← sym2_mk_out e, Sym2.mem_iff]
        exact hx
      | inr c' =>
        right
        simp only [candOther, incident] at hx
        rcases hx with rfl | rfl <;> rfl
    · simp [edgeEndpoints, candOther, incident]
    · simp [edgeEndpoints, candOther, incident]
  | req v c =>
    have hcv : c ∈ inst.P v := (Instance.mem_augEdges_req inst v c).1 hae
    simp only [candVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨u, ⟨hadj, hcu⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨inst.C.mem_edgeSet.2 hadj, fun x hx => ?_⟩
      dsimp only [candTri] at hx ⊢
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · dsimp only [candTri, candOther]
      rw [triEdges_mk]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact (Instance.mem_augEdges_real inst s(v, u)).2 (inst.C.mem_edgeSet.2 hadj)
    · exact (Instance.mem_augEdges_req inst u c).2 hcu
    · simp [candOther]
    · simp [candOther]
    · intro h; injection h with h1 _; exact inst.C.ne_of_adj hadj h1.symm
    · intro x hx
      cases x with
      | inl v' =>
        simp only [candOther, incident, Sym2.mem_iff] at hx ⊢
        rcases hx with (rfl | rfl) | rfl
        · left; rfl
        · right; rfl
        · right; rfl
      | inr c' =>
        left
        simp only [candOther, incident, false_or] at hx ⊢
        exact hx
    · simp [edgeEndpoints, candOther, incident]
    · simp [edgeEndpoints, candOther, incident]

private lemma candOther_disjoint {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {ae : AugEdge inst.m inst.Q₀} (hae : ae ∈ Instance.augEdges inst)
    {w₁ w₂ : AugVert inst.m inst.Q₀} (h1 : w₁ ∈ candVerts inst ae) (h2 : w₂ ∈ candVerts inst ae)
    (hne : w₁ ≠ w₂) :
    Disjoint ({(candOther ae w₁).1, (candOther ae w₁).2} : Finset (AugEdge inst.m inst.Q₀))
      {(candOther ae w₂).1, (candOther ae w₂).2} := by
  classical
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
  cases ae with
  | real e₀ =>
    simp only [candVerts, Finset.mem_image, Finset.mem_inter] at h1 h2
    rcases h1 with ⟨c₁, _, rfl⟩; rcases h2 with ⟨c₂, _, rfl⟩
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg Sum.inr h)
    dsimp only [candOther] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> (injection h with _ hc; exact hcne hc)
  | req v c =>
    simp only [candVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨u₁, ⟨hadj1, _⟩, rfl⟩; rcases h2 with ⟨u₂, ⟨hadj2, _⟩, rfl⟩
    have hune : u₁ ≠ u₂ := fun h => hne (congrArg Sum.inl h)
    dsimp only [candOther] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h
    · injection h with hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hu⟩ | ⟨hvu, _⟩
      · exact hune hu
      · exact inst.C.ne_of_adj hadj2 hvu
    · cases h
    · cases h
    · injection h with hu _; exact hune hu

private lemma card_cand_hitting_le {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p) (hm : 0 < inst.m)
    {ae : AugEdge inst.m inst.Q₀} (hae : ae ∈ Instance.augEdges inst)
    (F : Finset (AugEdge inst.m inst.Q₀)) :
    ((candVerts inst ae).filter fun w => (candOther ae w).1 ∈ F ∨ (candOther ae w).2 ∈ F).card ≤
      augDeg F (edgeEndpoints ae).1 + augDeg F (edgeEndpoints ae).2 := by
  classical
  let S := (candVerts inst ae).filter fun w => (candOther ae w).1 ∈ F ∨ (candOther ae w).2 ∈ F
  let S1 := S.filter fun w => (candOther ae w).1 ∈ F
  let S2 := S.filter fun w => (candOther ae w).2 ∈ F
  have hsub : S ⊆ S1 ∪ S2 := by
    intro w hw
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    have h := (Finset.mem_filter.1 hw).2
    rcases h with h1 | h2 <;> [exact Or.inl ⟨hw, h1⟩; exact Or.inr ⟨hw, h2⟩]
  have h1 : S1.card ≤ augDeg F (edgeEndpoints ae).1 := by
    unfold augDeg
    refine Finset.card_le_card_of_injOn (fun w => (candOther ae w).1) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, S1, S, Finset.mem_filter] at hw ⊢
      exact ⟨hw.2, (cand_spec inst hm hae hw.1.1).2.2.2.2.2.2.2.2.1⟩
    · intro w₁ hw1 w₂ hw2 heq
      by_contra hne
      simp only [Finset.mem_coe, S1, S, Finset.mem_filter] at hw1 hw2
      have hd := candOther_disjoint inst hae hw1.1.1 hw2.1.1 hne
      dsimp only at heq
      exact Finset.disjoint_left.1 hd (Finset.mem_insert_self (candOther ae w₁).1 _)
        (by rw [heq]; exact Finset.mem_insert_self _ _)
  have h2 : S2.card ≤ augDeg F (edgeEndpoints ae).2 := by
    unfold augDeg
    refine Finset.card_le_card_of_injOn (fun w => (candOther ae w).2) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, S2, S, Finset.mem_filter] at hw ⊢
      exact ⟨hw.2, (cand_spec inst hm hae hw.1.1).2.2.2.2.2.2.2.2.2⟩
    · intro w₁ hw1 w₂ hw2 heq
      by_contra hne
      simp only [Finset.mem_coe, S2, S, Finset.mem_filter] at hw1 hw2
      have hd := candOther_disjoint inst hae hw1.1.1 hw2.1.1 hne
      dsimp only at heq
      exact Finset.disjoint_left.1 hd
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (candOther ae w₁).2))
        (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)).trans (Nat.add_le_add h1 h2)

/-! ### 3. Step A: Random Reservoir `D' ⊆ augEdges inst` via Chernoff Bounds -/

/-- **Lemma 8.1 (Reservoir Existence)**: With `p = m^(-1/1000)`, there exists `D' ⊆ augEdges inst`
of maximum augmented degree `≤ 6 * p * m` such that every `ae ∈ augEdges inst` has at least
`(1/12) * p^2 * m` candidate completion triangles whose other two edges both lie in `D'`. -/
private theorem exists_reservoir :
    ∃ m_res : ℕ,
      ∀ {η_p : ℝ}, 0 < η_p → η_p ≤ 1 / 60 →
      ∀ (inst : OrdinaryPaletteInstance η_p),
        m_res ≤ inst.m →
        let p : ℝ := (inst.m : ℝ) ^ (-(1 : ℝ) / 1000)
        ∃ D' : Finset (AugEdge inst.m inst.Q₀),
          D' ⊆ Instance.augEdges inst ∧
          (maxAugDeg D' : ℝ) ≤ 6 * p * (inst.m : ℝ) ∧
          ∀ ae ∈ Instance.augEdges inst,
            (1 : ℝ) / 12 * p ^ 2 * (inst.m : ℝ) ≤
              (((candVerts inst ae).filter fun w =>
                (candOther ae w).1 ∈ D' ∧ (candOther ae w).2 ∈ D').card : ℝ) := by
  classical
  obtain ⟨m_d, hm_d⟩ := exists_nat_poly_mul_exp_neg_rpow_le (16 : ℝ) 1
    (c := (1 : ℝ)) (ε := (999 : ℝ) / 1000) (by norm_num) (by norm_num)
  obtain ⟨m_t, hm_t⟩ := exists_nat_poly_mul_exp_neg_rpow_le (16 : ℝ) 2
    (c := (1 : ℝ) / 48) (ε := (499 : ℝ) / 500) (by norm_num) (by norm_num)
  refine ⟨max 2 (max m_d m_t), fun hη_pos hη_le inst hm => ?_⟩
  have hm2 : 2 ≤ inst.m := le_trans (le_max_left 2 _) hm
  have hm_d' : m_d ≤ inst.m := le_trans (le_trans (le_max_left m_d m_t) (le_max_right 2 _)) hm
  have hm_t' : m_t ≤ inst.m := le_trans (le_trans (le_max_right m_d m_t) (le_max_right 2 _)) hm
  have hm_pos : 0 < inst.m := by omega
  have hm_rpos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (inst.m : ℝ) := by exact_mod_cast hm_pos
  let p : ℝ := (inst.m : ℝ) ^ (-(1 : ℝ) / 1000)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hm_rpos.le _
  have hp1 : p ≤ 1 := by
    simpa [p] using Real.rpow_le_rpow_of_exponent_le hm_ge1 (show -(1 : ℝ) / 1000 ≤ 0 by norm_num)
  let E_all := Instance.augEdges inst
  let ι := {ae : AugEdge inst.m inst.Q₀ // ae ∈ E_all}
  let μ : FinDist (ι → Bool) := constBernoulliProd p hp0 hp1
  let D_of : (ι → Bool) → Finset (AugEdge inst.m inst.Q₀) := fun z =>
    (Finset.univ.filter fun e : ι => z e = true).image Subtype.val
  have hD_sub : ∀ z, D_of z ⊆ E_all := fun z ae hae => by
    rcases Finset.mem_image.1 hae with ⟨e, _, rfl⟩; exact e.2
  have hmem_D : ∀ (z : ι → Bool) (ae : AugEdge inst.m inst.Q₀) (hae : ae ∈ E_all),
      ae ∈ D_of z ↔ z ⟨ae, hae⟩ = true := by
    intro z ae hae
    simp only [D_of, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, hz, heq⟩ => by subst heq; exact hz, fun hz => ⟨⟨ae, hae⟩, hz, rfl⟩⟩
  -- Degree bad events
  let BadDeg : AugVert inst.m inst.Q₀ → Set (ι → Bool) := fun u =>
    {z | 6 * p * (inst.m : ℝ) < (augDeg (D_of z) u : ℝ)}
  have hBadDeg_prob : ∀ u : AugVert inst.m inst.Q₀,
      μ.probOf (BadDeg u) ≤ Real.exp (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000))) := by
    intro u
    let S_u : Finset ι := Finset.univ.filter fun e : ι => incident u e.1
    let X : ι → (ι → Bool) → ℝ := fun e z => cond (z e) (1 : ℝ) 0
    have hind : MutuallyIndepVars μ S_u X := by
      dsimp only [μ, constBernoulliProd, X]
      exact MutuallyIndepVars.of_coords _ S_u (fun _ b => cond b (1 : ℝ) 0)
    have h0 : ∀ e ∈ S_u, ∀ z, 0 ≤ X e z := fun e _ z => by dsimp [X]; cases z e <;> norm_num
    have h1 : ∀ e ∈ S_u, ∀ z, X e z ≤ 1 := fun e _ z => by dsimp [X]; cases z e <;> norm_num
    have hcard_S : S_u.card = augDeg E_all u := by
      unfold augDeg
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨e.2, he⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro ae hae; simp only [Finset.mem_filter] at hae
        exact ⟨⟨ae, hae.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hae.2⟩, rfl⟩
    have hmean : ∑ e ∈ S_u, μ.expect (X e) ≤ 3 * p * (inst.m : ℝ) := by
      have hterm : ∀ e ∈ S_u, μ.expect (X e) = p := fun e _ => by
        change (prodDist (fun _ : ι => FinDist.bernoulli p hp0 hp1)).expect
          (fun z => cond (z e) (1 : ℝ) 0) = p
        rw [prodDist_expect_coord (fun _ : ι => FinDist.bernoulli p hp0 hp1) e (fun b => cond b (1 : ℝ) 0)]
        simp [FinDist.expect, FinDist.bernoulli]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_S]
      have hle : (augDeg E_all u : ℝ) ≤ 2 * (inst.m : ℝ) := by
        exact_mod_cast augDeg_augEdges_le inst u
      nlinarith only [hle, hp0, hm_rpos]
    have hsum_eq : ∀ z, ∑ e ∈ S_u, X e z = (augDeg (D_of z) u : ℝ) := by
      intro z
      have hcard_z : augDeg (D_of z) u = (S_u.filter fun e => z e = true).card := by
        unfold augDeg
        refine (Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_).symm
        · intro e he
          simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨(hmem_D z e.1 e.2).2 he.2, he.1⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro ae hae
          simp only [Finset.mem_filter] at hae
          have haeE : ae ∈ E_all := hD_sub z hae.1
          exact ⟨⟨ae, haeE⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hae.2⟩,
            (hmem_D z ae haeE).1 hae.1⟩, rfl⟩
      rw [hcard_z, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [X]; cases z e <;> simp
    have hsub : BadDeg u ⊆ {z | (1 + (1 : ℝ)) * (3 * p * (inst.m : ℝ)) ≤ ∑ e ∈ S_u, X e z} := by
      intro z hz
      simp only [BadDeg, Set.mem_ofPred_eq] at hz ⊢
      rw [hsum_eq z]; linarith
    have hch := chernoff_upper_le_one μ S_u hind h0 h1 hmean (by positivity)
      (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
    have hpm : p * (inst.m : ℝ) = (inst.m : ℝ) ^ ((999 : ℝ) / 1000) := by
      dsimp only [p]; conv_lhs => rhs; rw [← Real.rpow_one (inst.m : ℝ)]
      rw [← Real.rpow_add hm_rpos]; norm_num
    refine (μ.probOf_mono hsub).trans (hch.trans (Real.exp_le_exp.2 ?_))
    rw [show -((1 : ℝ) ^ 2) * (3 * p * (inst.m : ℝ)) / 3 = -(p * (inst.m : ℝ)) by ring, hpm]
  -- Triangle-count bad events
  let BadTri : ι → Set (ι → Bool) := fun e =>
    {z | (((candVerts inst e.1).filter fun w =>
        (candOther e.1 w).1 ∈ D_of z ∧ (candOther e.1 w).2 ∈ D_of z).card : ℝ) <
      (1 : ℝ) / 12 * p ^ 2 * (inst.m : ℝ)}
  have hBadTri_prob : ∀ e : ι,
      μ.probOf (BadTri e) ≤ Real.exp (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500)) := by
    intro e
    let W := candVerts inst e.1
    let e1 : ∀ w ∈ W, ι := fun w hw => ⟨(candOther e.1 w).1, (cand_spec inst hm_pos e.2 hw).2.2.1⟩
    let e2 : ∀ w ∈ W, ι := fun w hw => ⟨(candOther e.1 w).2, (cand_spec inst hm_pos e.2 hw).2.2.2.1⟩
    let Y : AugVert inst.m inst.Q₀ → (ι → Bool) → ℝ := fun w z =>
      if hw : w ∈ W then
        if z (e1 w hw) = true ∧ z (e2 w hw) = true then 1 else 0
      else 0
    let supp : AugVert inst.m inst.Q₀ → Finset ι := fun w =>
      if hw : w ∈ W then {e1 w hw, e2 w hw} else ∅
    have hY_dep : ∀ w ∈ W, ProbTools.DependsOn (Y w) (supp w) := by
      intro w hw z₁ z₂ hagree
      simp only [Y, dite_eq_left hw]
      have h1 : z₁ (e1 w hw) = z₂ (e1 w hw) := hagree _ (by simp [supp, hw])
      have h2 : z₁ (e2 w hw) = z₂ (e2 w hw) := hagree _ (by simp [supp, hw])
      rw [h1, h2]
    have hsupp_disj : (W : Set (AugVert inst.m inst.Q₀)).PairwiseDisjoint supp := by
      intro w₁ h1 w₂ h2 hne
      simp only [Function.onFun, supp, Finset.mem_coe] at h1 h2 ⊢
      rw [dite_eq_left h1, dite_eq_left h2, Finset.disjoint_left]
      intro a ha1 ha2
      have hd := candOther_disjoint inst e.2 h1 h2 hne
      have ha1' : a.1 ∈ ({(candOther e.1 w₁).1, (candOther e.1 w₁).2} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ⊢
        rcases ha1 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      have ha2' : a.1 ∈ ({(candOther e.1 w₂).1, (candOther e.1 w₂).2} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 ⊢
        rcases ha2 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      exact Finset.disjoint_left.1 hd ha1' ha2'
    have hind : MutuallyIndepVars μ W Y := by
      dsimp only [μ, constBernoulliProd]
      exact MutuallyIndepVars.of_disjoint_supports _ W Y supp hY_dep hsupp_disj
    have h0 : ∀ w ∈ W, ∀ z, 0 ≤ Y w z := fun w hw z => by
      simp only [Y, dite_eq_left hw]; split_ifs <;> norm_num
    have h1 : ∀ w ∈ W, ∀ z, Y w z ≤ 1 := fun w hw z => by
      simp only [Y, dite_eq_left hw]; split_ifs <;> norm_num
    have hY_exp : ∀ w ∈ W, μ.expect (Y w) = p ^ 2 := by
      intro w hw
      have hne12 : e1 w hw ≠ e2 w hw := fun h =>
        (cand_spec inst hm_pos e.2 hw).2.2.2.2.1 (congrArg Subtype.val h)
      have hfun : Y w = fun z => (cond (z (e1 w hw)) (1 : ℝ) 0) * (cond (z (e2 w hw)) (1 : ℝ) 0) := by
        ext z; simp only [Y, dite_eq_left hw]
        cases z (e1 w hw) <;> cases z (e2 w hw) <;> simp
      rw [hfun]
      have hdep1 : ProbTools.DependsOn (fun z : ι → Bool => cond (z (e1 w hw)) (1 : ℝ) 0) {e1 w hw} :=
        dependsOn_comp (fun b => cond b (1 : ℝ) 0) (dependsOn_coord (e1 w hw))
      have hdep2 : ProbTools.DependsOn (fun z : ι → Bool => cond (z (e2 w hw)) (1 : ℝ) 0) {e2 w hw} :=
        dependsOn_comp (fun b => cond b (1 : ℝ) 0) (dependsOn_coord (e2 w hw))
      dsimp only [μ, constBernoulliProd]
      rw [prodDist_expect_mul_of_disjoint _ hdep1 hdep2 (Finset.disjoint_singleton.2 hne12),
        prodDist_expect_coord (fun _ : ι => FinDist.bernoulli p hp0 hp1) (e1 w hw) (fun b => cond b (1 : ℝ) 0),
        prodDist_expect_coord (fun _ : ι => FinDist.bernoulli p hp0 hp1) (e2 w hw) (fun b => cond b (1 : ℝ) 0)]
      simp [FinDist.expect, FinDist.bernoulli, pow_two]
    have hmean : (1 : ℝ) / 6 * p ^ 2 * (inst.m : ℝ) ≤ ∑ w ∈ W, μ.expect (Y w) := by
      rw [Finset.sum_congr rfl hY_exp, Finset.sum_const, nsmul_eq_mul]
      have hW_ge := candVerts_card_ge inst hm_pos hη_le e.2
      have hmul := mul_le_mul_of_nonneg_right hW_ge (sq_nonneg p)
      linarith only [hmul]
    have hsum_eq : ∀ z, ∑ w ∈ W, Y w z =
        ((W.filter fun w => (candOther e.1 w).1 ∈ D_of z ∧ (candOther e.1 w).2 ∈ D_of z).card : ℝ) := by
      intro z
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [Y, dite_eq_left hw]
      have h1_iff : (candOther e.1 w).1 ∈ D_of z ↔ z (e1 w hw) = true :=
        hmem_D z (candOther e.1 w).1 (e1 w hw).2
      have h2_iff : (candOther e.1 w).2 ∈ D_of z ↔ z (e2 w hw) = true :=
        hmem_D z (candOther e.1 w).2 (e2 w hw).2
      have hiff : ((candOther e.1 w).1 ∈ D_of z ∧ (candOther e.1 w).2 ∈ D_of z) ↔
          (z (e1 w hw) = true ∧ z (e2 w hw) = true) := and_congr h1_iff h2_iff
      by_cases hcond : z (e1 w hw) = true ∧ z (e2 w hw) = true
      · rw [ite_eq_left hcond, ite_eq_left (hiff.2 hcond)]; simp
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.1 h))]; simp
    have hsub : BadTri e ⊆
        {z | ∑ w ∈ W, Y w z ≤ (1 - (1 : ℝ) / 2) * ((1 : ℝ) / 6 * p ^ 2 * (inst.m : ℝ))} := by
      intro z hz
      simp only [BadTri, Set.mem_ofPred_eq] at hz ⊢
      rw [hsum_eq z]; linarith
    have hch := chernoff_lower_le μ W hind h0 h1 hmean (by positivity)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    have hp2m : p ^ 2 * (inst.m : ℝ) = (inst.m : ℝ) ^ ((499 : ℝ) / 500) := by
      dsimp only [p]
      rw [← Real.rpow_natCast ((inst.m : ℝ) ^ (-(1 : ℝ) / 1000)) 2, ← Real.rpow_mul hm_rpos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (inst.m : ℝ)]
      rw [← Real.rpow_add hm_rpos]; norm_num
    refine (μ.probOf_mono hsub).trans (hch.trans (Real.exp_le_exp.2 ?_))
    have heq : -((1 : ℝ) / 2) ^ 2 * ((1 : ℝ) / 6 * p ^ 2 * (inst.m : ℝ)) / 2 =
        -((1 : ℝ) / 48) * (p ^ 2 * (inst.m : ℝ)) := by ring
    rw [heq, hp2m]
  -- Union bound `< 1`
  let BadAll : Set (ι → Bool) := (⋃ u : AugVert inst.m inst.Q₀, BadDeg u) ∪ (⋃ e : ι, BadTri e)
  have hQ_le : (inst.Q₀ : ℝ) ≤ 2 * (inst.m : ℝ) := by
    have := Instance.Q₀_le inst hm_pos; nlinarith only [this, hη_le, hm_rpos]
  have hDeg_union : μ.probOf (⋃ u : AugVert inst.m inst.Q₀, BadDeg u) ≤ 1 / 4 := by
    have h1 := μ.probOf_biUnion_le (Finset.univ : Finset (AugVert inst.m inst.Q₀)) BadDeg
    have hEq : (⋃ u ∈ (Finset.univ : Finset (AugVert inst.m inst.Q₀)), BadDeg u) =
        ⋃ u : AugVert inst.m inst.Q₀, BadDeg u := by ext z; simp
    rw [hEq] at h1
    have h2 : ∑ u : AugVert inst.m inst.Q₀, μ.probOf (BadDeg u) ≤
        ((Fintype.card (AugVert inst.m inst.Q₀) : ℕ) : ℝ) *
          Real.exp (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000))) := by
      calc _ ≤ ∑ _u : AugVert inst.m inst.Q₀, Real.exp (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000))) :=
            Finset.sum_le_sum fun u _ => hBadDeg_prob u
        _ = _ := by simp
    have hcard : (Fintype.card (AugVert inst.m inst.Q₀) : ℝ) ≤ 3 * (inst.m : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; push_cast; linarith
    have hd_bnd := hm_d inst.m hm_d'
    have h3 : (Fintype.card (AugVert inst.m inst.Q₀) : ℝ) *
          Real.exp (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000))) ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000)))).le
      have hexp : Real.exp (-((inst.m : ℝ) ^ ((999 : ℝ) / 1000))) =
          Real.exp (-(1 : ℝ) * (inst.m : ℝ) ^ ((999 : ℝ) / 1000)) := by ring_nf
      rw [hexp] at hmul ⊢
      have hpow1 : (inst.m : ℝ) ^ 1 = (inst.m : ℝ) := pow_one _
      rw [hpow1] at hd_bnd
      have hnn : 0 ≤ (inst.m : ℝ) * Real.exp (-(1 : ℝ) * (inst.m : ℝ) ^ ((999 : ℝ) / 1000)) := by positivity
      linarith only [hmul, hd_bnd, hnn]
    exact h1.trans (h2.trans h3)
  have hTri_union : μ.probOf (⋃ e : ι, BadTri e) ≤ 1 / 4 := by
    have h1 := μ.probOf_biUnion_le (Finset.univ : Finset ι) BadTri
    have hEq : (⋃ e ∈ (Finset.univ : Finset ι), BadTri e) = ⋃ e : ι, BadTri e := by ext z; simp
    rw [hEq] at h1
    have h2 : ∑ e : ι, μ.probOf (BadTri e) ≤
        ((Fintype.card ι : ℕ) : ℝ) * Real.exp (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500)) := by
      calc _ ≤ ∑ _e : ι, Real.exp (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500)) :=
            Finset.sum_le_sum fun e _ => hBadTri_prob e
        _ = _ := by simp
    have hcard : (Fintype.card ι : ℝ) ≤ 2 * (inst.m : ℝ) ^ 2 := by
      rw [Fintype.card_coe]; exact_mod_cast card_augEdges_le inst
    have ht_bnd := hm_t inst.m hm_t'
    have h3 : (Fintype.card ι : ℝ) * Real.exp (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500)) ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hcard
        (Real.exp_pos (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500))).le
      have hnn : 0 ≤ (inst.m : ℝ) ^ 2 * Real.exp (-((1 : ℝ) / 48) * (inst.m : ℝ) ^ ((499 : ℝ) / 500)) := by positivity
      linarith only [hmul, ht_bnd, hnn]
    exact h1.trans (h2.trans h3)
  have hBad_lt : μ.probOf BadAll < 1 := by
    have h1 := μ.probOf_union_le (⋃ u : AugVert inst.m inst.Q₀, BadDeg u) (⋃ e : ι, BadTri e)
    linarith only [h1, hDeg_union, hTri_union]
  have hex_good : ∃ z : ι → Bool, z ∉ BadAll := by
    by_contra hall; push Not at hall
    have huniv : BadAll = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, μ.probOf_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨z, hz⟩ := hex_good
  refine ⟨D_of z, hD_sub z, ?_, ?_⟩
  · have hmax_le : ∀ u : AugVert inst.m inst.Q₀, (augDeg (D_of z) u : ℝ) ≤ 6 * p * (inst.m : ℝ) := by
      intro u
      by_contra hlt; push Not at hlt
      exact hz (Or.inl (Set.mem_iUnion.2 ⟨u, hlt⟩))
    by_cases hne : (Finset.univ : Finset (AugVert inst.m inst.Q₀)).Nonempty
    · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (AugVert inst.m inst.Q₀)) hne (augDeg (D_of z))
      change ((Finset.univ.sup (augDeg (D_of z)) : ℕ) : ℝ) ≤ 6 * p * (inst.m : ℝ)
      rw [hu]; exact hmax_le u
    · exact absurd ⟨.inl ⟨0, hm_pos⟩, Finset.mem_univ _⟩ hne
  · intro ae hae
    by_contra hlt; push Not at hlt
    exact hz (Or.inr (Set.mem_iUnion.2 ⟨⟨ae, hae⟩, hlt⟩))

/-! ### 4. Unified Greedy Bounded-Load Triangle Completion Inside an Edge Pool -/

/-- **Unified Greedy Completion Lemma** (used for both `D' → D` and `L → L ∪ U₂`):
Given a target set `S ⊆ augEdges inst` and a disjoint edge pool `Pool ⊆ augEdges inst` such that
every `ae ∈ S` has at least `N_avail` candidate third vertices `w ∈ candVerts inst ae` whose other
two edges lie in `Pool`, if `S.card / M_cap + 4 * maxAugDeg S + 4 * M_cap < N_avail` (`M_cap > 0`),
then there exist pairwise edge-disjoint allowed triangles `𝒯` and a subset `U ⊆ Pool` such that
`𝒯` decomposes `S ∪ U` and every vertex `x` has `augDeg U x ≤ 2 * maxAugDeg S + 2 * M_cap`. -/
private theorem greedy_complete_in_pool {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (hm : 0 < inst.m)
    (S Pool : Finset (AugEdge inst.m inst.Q₀))
    (hS : S ⊆ Instance.augEdges inst) (_hPool : Pool ⊆ Instance.augEdges inst)
    (hdisj : Disjoint S Pool)
    (M_cap N_avail : ℕ) (hM : 0 < M_cap)
    (havail : ∀ ae ∈ S,
      N_avail ≤ ((candVerts inst ae).filter fun w =>
        (candOther ae w).1 ∈ Pool ∧ (candOther ae w).2 ∈ Pool).card)
    (hbudget : S.card / M_cap + 4 * maxAugDeg S + 4 * M_cap < N_avail) :
    ∃ (𝒯 : Finset (AugTriangle inst.m inst.Q₀)) (U : Finset (AugEdge inst.m inst.Q₀)),
      U ⊆ Pool ∧
      Instance.Decomposes inst 𝒯 (S ∪ U) ∧
      ∀ x : AugVert inst.m inst.Q₀, augDeg U x ≤ 2 * maxAugDeg S + 2 * M_cap := by
  classical
  -- Induct over a `Nodup` list `L` of elements of `S`
  have hrec : ∀ L : List (AugEdge inst.m inst.Q₀), L.Nodup → (∀ ae ∈ L, ae ∈ S) →
      ∃ w : AugEdge inst.m inst.Q₀ → AugVert inst.m inst.Q₀,
        (∀ ae ∈ L, w ae ∈ candVerts inst ae ∧
          (candOther ae (w ae)).1 ∈ Pool ∧ (candOther ae (w ae)).2 ∈ Pool) ∧
        (∀ ae₁ ∈ L, ∀ ae₂ ∈ L, ae₁ ≠ ae₂ →
          Disjoint ({(candOther ae₁ (w ae₁)).1, (candOther ae₁ (w ae₁)).2} : Finset _)
            {(candOther ae₂ (w ae₂)).1, (candOther ae₂ (w ae₂)).2}) ∧
        (∀ x : AugVert inst.m inst.Q₀, (L.toFinset.filter fun ae => w ae = x).card ≤ M_cap) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨fun _ => .inl ⟨0, hm⟩, fun _ h => absurd h (List.not_mem_nil),
        fun _ h => absurd h (List.not_mem_nil), fun _ => by simp⟩
    | cons ae₀ rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      obtain ⟨w, hval, hpair, hhit⟩ := ih hnd.2 (fun ae hae => hsub ae (List.mem_cons_of_mem _ hae))
      have hae₀_S : ae₀ ∈ S := hsub ae₀ (List.mem_cons_self ..)
      have hae₀_E : ae₀ ∈ Instance.augEdges inst := hS hae₀_S
      let done : Finset (AugEdge inst.m inst.Q₀) := rest.toFinset
      let U : Finset (AugEdge inst.m inst.Q₀) :=
        done.biUnion fun ae => {(candOther ae (w ae)).1, (candOther ae (w ae)).2}
      have hU_deg : ∀ x : AugVert inst.m inst.Q₀, augDeg U x ≤ 2 * maxAugDeg S + 2 * M_cap := by
        intro x
        have hb := augDeg_biUnion_le done (fun ae => {(candOther ae (w ae)).1, (candOther ae (w ae)).2}) x
        have hterm : ∀ ae ∈ done,
            augDeg ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _) x ≤
              (if incident x ae then 2 else 0) + (if w ae = x then 2 else 0) := by
          intro ae hae
          have haer : ae ∈ rest := List.mem_toFinset.1 hae
          have hspec := cand_spec inst hm (hS (hsub ae (List.mem_cons_of_mem _ haer))) (hval ae haer).1
          by_cases hi : incident x ae ∨ w ae = x
          · have h2 : augDeg ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _) x ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_insert_le _ _).trans (by simp))
            rcases hi with h1 | h2'
            · rw [ite_eq_left h1]; omega
            · rw [ite_eq_left h2']; omega
          · push Not at hi
            rw [ite_eq_right hi.1, ite_eq_right hi.2]
            have hemp : ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _).filter (incident x) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl) hinc
              · rcases hspec.2.2.2.2.2.2.2.1 x (Or.inl hinc) with h1 | h2
                · exact hi.1 h1
                · exact hi.2 h2.symm
              · rcases hspec.2.2.2.2.2.2.2.1 x (Or.inr hinc) with h1 | h2
                · exact hi.1 h1
                · exact hi.2 h2.symm
            unfold augDeg; rw [hemp, Finset.card_empty]
        have hdone_sub : done ⊆ S := fun ae hae => hsub ae (List.mem_cons_of_mem _ (List.mem_toFinset.1 hae))
        calc augDeg U x
            ≤ ∑ ae ∈ done, ((if incident x ae then 2 else 0) + (if w ae = x then 2 else 0)) :=
              hb.trans (Finset.sum_le_sum hterm)
          _ = 2 * (done.filter (incident x)).card + 2 * (done.filter fun ae => w ae = x).card := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 2 * maxAugDeg S + 2 * M_cap := by
              have h1 : (done.filter (incident x)).card ≤ maxAugDeg S :=
                (augDeg_mono hdone_sub x).trans (augDeg_le_maxAugDeg S x)
              have h2 : (done.filter fun ae => w ae = x).card ≤ M_cap := hhit x
              omega
      let cap : Finset (AugVert inst.m inst.Q₀) := Finset.univ.filter fun x =>
        M_cap ≤ (done.filter fun ae => w ae = x).card
      have hcap_le : cap.card ≤ S.card / M_cap := by
        refine card_capped_le (fun x => (done.filter fun ae => w ae = x).card) M_cap S.card hM ?_
        calc ∑ x : AugVert inst.m inst.Q₀, (done.filter fun ae => w ae = x).card
            = ∑ ae ∈ done, (Finset.univ.filter fun x : AugVert inst.m inst.Q₀ => w ae = x).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ _ae ∈ done, 1 := Finset.sum_congr rfl fun ae _ => by
              have hEq : (Finset.univ.filter fun x : AugVert inst.m inst.Q₀ => w ae = x) = {w ae} := by
                ext x; simp [eq_comm]
              rw [hEq, Finset.card_singleton]
          _ = done.card := by simp
          _ ≤ S.card := Finset.card_le_card (fun ae hae => hsub ae (List.mem_cons_of_mem _ (List.mem_toFinset.1 hae)))
      let Avail := (candVerts inst ae₀).filter fun x =>
        (candOther ae₀ x).1 ∈ Pool ∧ (candOther ae₀ x).2 ∈ Pool
      let HitU := (candVerts inst ae₀).filter fun x =>
        (candOther ae₀ x).1 ∈ U ∨ (candOther ae₀ x).2 ∈ U
      have hHitU_le : HitU.card ≤ 4 * maxAugDeg S + 4 * M_cap := by
        have h1 := card_cand_hitting_le inst hm hae₀_E U
        have h2 := hU_deg (edgeEndpoints ae₀).1
        have h3 := hU_deg (edgeEndpoints ae₀).2
        dsimp only [HitU]
        omega
      have hpos : 0 < (Avail \ (cap ∪ HitU)).card := by
        have hs1 := Finset.card_sdiff_add_card_inter Avail (cap ∪ HitU)
        have hs2 : (Avail ∩ (cap ∪ HitU)).card ≤ (cap ∪ HitU).card := Finset.card_le_card Finset.inter_subset_right
        have hs3 := Finset.card_union_le cap HitU
        have hav : N_avail ≤ Avail.card := havail ae₀ hae₀_S
        omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hpos
      simp only [Finset.mem_sdiff, Finset.mem_union, Avail, HitU, Finset.mem_filter, not_or] at hx₀
      rcases hx₀ with ⟨⟨hx₀_cand, hx₀_p1, hx₀_p2⟩, hx₀_ncap, hx₀_nhit⟩
      have hx₀_nU : (candOther ae₀ x₀).1 ∉ U ∧ (candOther ae₀ x₀).2 ∉ U := by
        by_contra h
        exact hx₀_nhit ⟨hx₀_cand, by tauto⟩
      let w' : AugEdge inst.m inst.Q₀ → AugVert inst.m inst.Q₀ :=
        fun ae => if ae = ae₀ then x₀ else w ae
      refine ⟨w', ?_, ?_, ?_⟩
      · intro ae hae
        by_cases h : ae = ae₀
        · subst h; simp only [w', ↓reduceIte]; exact ⟨hx₀_cand, hx₀_p1, hx₀_p2⟩
        · simp only [w', ite_eq_right h]; exact hval ae ((List.mem_cons.1 hae).resolve_left h)
      · intro ae₁ h1 ae₂ h2 hne
        by_cases ha1 : ae₁ = ae₀
        · subst ae₁
          have ha2 : ae₂ ≠ ae₀ := hne.symm
          have hr2 : ae₂ ∈ rest := (List.mem_cons.1 h2).resolve_left ha2
          simp only [w', ↓reduceIte, ite_eq_right ha2]
          rw [Finset.disjoint_left]; intro e he1 he2
          have heU : e ∈ U := Finset.mem_biUnion.2 ⟨ae₂, List.mem_toFinset.2 hr2, he2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at he1
          rcases he1 with rfl | rfl <;> [exact hx₀_nU.1 heU; exact hx₀_nU.2 heU]
        · by_cases ha2 : ae₂ = ae₀
          · subst ae₂
            have hr1 : ae₁ ∈ rest := (List.mem_cons.1 h1).resolve_left ha1
            simp only [w', ↓reduceIte, ite_eq_right ha1]
            rw [Finset.disjoint_left]; intro e he1 he2
            have heU : e ∈ U := Finset.mem_biUnion.2 ⟨ae₁, List.mem_toFinset.2 hr1, he1⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at he2
            rcases he2 with rfl | rfl <;> [exact hx₀_nU.1 heU; exact hx₀_nU.2 heU]
          · simp only [w', ite_eq_right ha1, ite_eq_right ha2]
            exact hpair ae₁ ((List.mem_cons.1 h1).resolve_left ha1)
              ae₂ ((List.mem_cons.1 h2).resolve_left ha2) hne
      · intro x
        have hEq : ((ae₀ :: rest).toFinset.filter fun ae => w' ae = x) =
            (if x₀ = x then {ae₀} else ∅) ∪ (done.filter fun ae => w ae = x) := by
          ext ae
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, done]
          by_cases hae : ae = ae₀
          · subst ae
            by_cases hx : x₀ = x <;> simp [w', hnd.1, hx]
          · simp only [w', ite_eq_right hae, hae, false_or]
            by_cases hx : x₀ = x <;> simp [hx, hae]
        rw [hEq]
        by_cases hx : x₀ = x
        · subst hx; rw [ite_eq_left rfl]
          simp only [cap, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx₀_ncap
          have hu := Finset.card_union_le ({ae₀} : Finset _) (done.filter fun ae => w ae = x₀)
          simp only [Finset.card_singleton] at hu
          omega
        · rw [ite_eq_right hx, Finset.empty_union]; exact hhit x
  obtain ⟨w, hval, hpair, hhit⟩ := hrec S.toList (Finset.nodup_toList S) (fun ae hae => Finset.mem_toList.1 hae)
  have hvalS : ∀ ae ∈ S, w ae ∈ candVerts inst ae ∧
      (candOther ae (w ae)).1 ∈ Pool ∧ (candOther ae (w ae)).2 ∈ Pool :=
    fun ae hae => hval ae (Finset.mem_toList.2 hae)
  have hpairS : ∀ ae₁ ∈ S, ∀ ae₂ ∈ S, ae₁ ≠ ae₂ →
      Disjoint ({(candOther ae₁ (w ae₁)).1, (candOther ae₁ (w ae₁)).2} : Finset _)
        {(candOther ae₂ (w ae₂)).1, (candOther ae₂ (w ae₂)).2} :=
    fun ae₁ h1 ae₂ h2 hne => hpair ae₁ (Finset.mem_toList.2 h1) ae₂ (Finset.mem_toList.2 h2) hne
  have hhitS : ∀ x : AugVert inst.m inst.Q₀, (S.filter fun ae => w ae = x).card ≤ M_cap := by
    intro x; have h := hhit x; simpa [Finset.toList_toFinset] using h
  let 𝒯 : Finset (AugTriangle inst.m inst.Q₀) := S.image fun ae => candTri hm inst.hQ₀_pos ae (w ae)
  let U : Finset (AugEdge inst.m inst.Q₀) :=
    S.biUnion fun ae => {(candOther ae (w ae)).1, (candOther ae (w ae)).2}
  have hU_sub : U ⊆ Pool := Finset.biUnion_subset.2 fun ae hae => by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> [exact (hvalS ae hae).2.1; exact (hvalS ae hae).2.2]
  have htri_disj : ∀ ae₁ ∈ S, ∀ ae₂ ∈ S, ae₁ ≠ ae₂ →
      Disjoint (triEdges (candTri hm inst.hQ₀_pos ae₁ (w ae₁)))
        (triEdges (candTri hm inst.hQ₀_pos ae₂ (w ae₂))) := by
    intro ae₁ h1 ae₂ h2 hne
    rw [(cand_spec inst hm (hS h1) (hvalS ae₁ h1).1).2.1,
        (cand_spec inst hm (hS h2) (hvalS ae₂ h2).1).2.1, Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
    have hd := hpairS ae₁ h1 ae₂ h2 hne
    rcases he1 with rfl | he1'
    · rcases he2 with rfl | he2'
      · exact hne rfl
      · have heP : e ∈ Pool := by
          rcases he2' with rfl | rfl <;> [exact (hvalS ae₂ h2).2.1; exact (hvalS ae₂ h2).2.2]
        exact Finset.disjoint_left.1 hdisj h1 heP
    · rcases he2 with rfl | he2'
      · have heP : e ∈ Pool := by
          rcases he1' with rfl | rfl <;> [exact (hvalS ae₁ h1).2.1; exact (hvalS ae₁ h1).2.2]
        exact Finset.disjoint_left.1 hdisj h2 heP
      · exact Finset.disjoint_left.1 hd
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact he1')
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact he2')
  refine ⟨𝒯, U, hU_sub, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro T hT
    rcases Finset.mem_image.1 hT with ⟨ae, hae, rfl⟩
    exact (cand_spec inst hm (hS hae) (hvalS ae hae).1).1
  · intro T₁ h1 T₂ h2 hne
    rcases Finset.mem_image.1 (Finset.mem_coe.1 h1) with ⟨ae₁, hae₁, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 h2) with ⟨ae₂, hae₂, rfl⟩
    have hae_ne : ae₁ ≠ ae₂ := fun h => hne (by rw [h])
    exact htri_disj ae₁ hae₁ ae₂ hae₂ hae_ne
  · ext e
    simp only [𝒯, U, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨T, ⟨ae, hae, rfl⟩, he⟩
      rw [(cand_spec inst hm (hS hae) (hvalS ae hae).1).2.1] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | he'
      · left; exact hae
      · right; exact ⟨ae, hae, by simp [he']⟩
    · rintro (heS | ⟨ae, hae, heU⟩)
      · refine ⟨candTri hm inst.hQ₀_pos e (w e), ⟨e, heS, rfl⟩, ?_⟩
        rw [(cand_spec inst hm (hS heS) (hvalS e heS).1).2.1]; exact Finset.mem_insert_self ..
      · refine ⟨candTri hm inst.hQ₀_pos ae (w ae), ⟨ae, hae, rfl⟩, ?_⟩
        rw [(cand_spec inst hm (hS hae) (hvalS ae hae).1).2.1]
        exact Finset.mem_insert_of_mem heU
  · intro x
    have hb := augDeg_biUnion_le S (fun ae => {(candOther ae (w ae)).1, (candOther ae (w ae)).2}) x
    have hterm : ∀ ae ∈ S,
        augDeg ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _) x ≤
          (if incident x ae then 2 else 0) + (if w ae = x then 2 else 0) := by
      intro ae hae
      have hspec := cand_spec inst hm (hS hae) (hvalS ae hae).1
      by_cases hi : incident x ae ∨ w ae = x
      · have h2 : augDeg ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _) x ≤ 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_insert_le _ _).trans (by simp))
        rcases hi with h1 | h2'
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_left h2']; omega
      · push Not at hi
        rw [ite_eq_right hi.1, ite_eq_right hi.2]
        have hemp : ({(candOther ae (w ae)).1, (candOther ae (w ae)).2} : Finset _).filter (incident x) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hinc
          · rcases hspec.2.2.2.2.2.2.2.1 x (Or.inl hinc) with h1 | h2
            · exact hi.1 h1
            · exact hi.2 h2.symm
          · rcases hspec.2.2.2.2.2.2.2.1 x (Or.inr hinc) with h1 | h2
            · exact hi.1 h1
            · exact hi.2 h2.symm
        unfold augDeg; rw [hemp, Finset.card_empty]
    calc augDeg U x
        ≤ ∑ ae ∈ S, ((if incident x ae then 2 else 0) + (if w ae = x then 2 else 0)) :=
          hb.trans (Finset.sum_le_sum hterm)
      _ = 2 * (S.filter (incident x)).card + 2 * (S.filter fun ae => w ae = x).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 2 * maxAugDeg S + 2 * M_cap := by
          have h1 : (S.filter (incident x)).card ≤ maxAugDeg S := augDeg_le_maxAugDeg S x
          have h2 := hhitS x
          omega

/-! ### 5. Main Theorem (`m6_main : TCC4.M6Stmt`) -/

/-- **Main Theorem (`TCC4.M6Stmt`)**: There exist `η_p > 0` and `m₀ : ℕ` such that every
ordinary `ℓ = 3` palette instance `inst : OrdinaryPaletteInstance η_p` with `m₀ ≤ inst.m`
admits a prescribed edge coloring `inst.HasPrescribedEdgeColoring`. -/
theorem m6_main : TCC4.M6Stmt := by
  classical
  -- Gather all component thresholds
  obtain ⟨m_res, hm_res⟩ := exists_reservoir
  obtain ⟨η₁, hη₁_pos, m_abs, hm_abs⟩ :=
    exists_universal_absorber (1 / 1000) (by norm_num) (by norm_num) 400 (by norm_num)
  obtain ⟨m_nib, hm_nib⟩ := rodl_nibble_from_weights 7 (by norm_num)
  let η_p : ℝ := min (1 / 10000) η₁
  have hη_pos : 0 < η_p := lt_min (by norm_num) hη₁_pos
  have hη_10000 : η_p ≤ 1 / 10000 := min_le_left _ _
  have hη_η₁ : η_p ≤ η₁ := min_le_right _ _
  have hη_60 : η_p ≤ 1 / 60 := hη_10000.trans (by norm_num)
  -- Explicit asymptotic thresholds for Steps B, D, E
  obtain ⟨m_B1, hm_B1⟩ := exists_nat_le_rpow (2 : ℝ) (ε := (999 : ℝ) / 1000) (by norm_num)
  obtain ⟨m_B2, hm_B2⟩ := exists_nat_le_rpow (20000 : ℝ) (ε := (1 : ℝ) / 1000) (by norm_num)
  obtain ⟨m_D1, hm_D1⟩ := exists_nat_le_rpow (500 / η_p) (ε := (1 : ℝ) / 8000) (by norm_num)
  obtain ⟨m_E1, hm_E1⟩ := exists_nat_le_rpow (4 : ℝ) (ε := (995 : ℝ) / 1000) (by norm_num)
  obtain ⟨m_E2, hm_E2⟩ := exists_nat_le_rpow (1000 : ℝ) (ε := (3 : ℝ) / 1000) (by norm_num)
  let m₀ : ℕ := max (max (max m_res m_abs) (max m_nib 10))
    (max (max m_B1 m_B2) (max m_D1 (max m_E1 m_E2)))
  refine ⟨η_p, hη_pos, m₀, fun inst hm => ?_⟩
  simp only [m₀, max_le_iff] at hm
  rcases hm with ⟨⟨⟨hm_res', hm_abs'⟩, hm_nib', hm10⟩, ⟨hm_B1', hm_B2'⟩, hm_D1', hm_E1', hm_E2'⟩
  have hm_pos : 0 < inst.m := by omega
  have hm_rpos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (inst.m : ℝ) := by exact_mod_cast hm_pos
  let p : ℝ := (inst.m : ℝ) ^ (-(1 : ℝ) / 1000)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hm_rpos _
  have hpm_eq : p * (inst.m : ℝ) = (inst.m : ℝ) ^ ((999 : ℝ) / 1000) := by
    dsimp only [p]; conv_lhs => rhs; rw [← Real.rpow_one (inst.m : ℝ)]
    rw [← Real.rpow_add hm_rpos]; norm_num
  have hp2m_eq : p ^ 2 * (inst.m : ℝ) = (inst.m : ℝ) ^ ((998 : ℝ) / 1000) := by
    dsimp only [p]
    rw [← Real.rpow_natCast ((inst.m : ℝ) ^ (-(1 : ℝ) / 1000)) 2, ← Real.rpow_mul hm_rpos.le]
    conv_lhs => rhs; rw [← Real.rpow_one (inst.m : ℝ)]
    rw [← Real.rpow_add hm_rpos]; norm_num
  have hp_le_tiny : p ≤ 1 / 20000 := by
    have h1 := hm_B2 inst.m hm_B2'
    dsimp only [p]
    rw [neg_div, Real.rpow_neg hm_rpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hm_rpos _) (by norm_num)]
    linarith only [h1]
  have hpm_le_tiny : p * (inst.m : ℝ) ≤ (1 : ℝ) / 20000 * (inst.m : ℝ) :=
    mul_le_mul_of_nonneg_right hp_le_tiny hm_rpos.le
  -- Step A: Random reservoir `D'`
  obtain ⟨D', hD'_sub, hD'_deg_raw, hD'_tri⟩ := hm_res hη_pos hη_60 inst hm_res'
  have hD'_deg : (maxAugDeg D' : ℝ) ≤ 6 * p * (inst.m : ℝ) := hD'_deg_raw
  have hD'_deg' : (maxAugDeg D' : ℝ) ≤ 6 * (p * (inst.m : ℝ)) := by
    have h6 : 6 * p * (inst.m : ℝ) = 6 * (p * (inst.m : ℝ)) := by ring
    linarith only [hD'_deg, h6]
  -- Step B: Complete `D'` inside `augEdges inst \ D'` to a balanced set `D ⊇ D'`
  let M₁ : ℕ := ⌊150 * p * (inst.m : ℝ)⌋₊
  have hM₁_le : (M₁ : ℝ) ≤ 150 * p * (inst.m : ℝ) := Nat.floor_le (by positivity)
  have hM₁_ge : 75 * p * (inst.m : ℝ) ≤ (M₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (150 * p * (inst.m : ℝ))
    have hge2 : (2 : ℝ) ≤ p * (inst.m : ℝ) := by rw [hpm_eq]; exact hm_B1 inst.m hm_B1'
    dsimp only [M₁]; linarith only [hlt, hge2]
  have hM₁_pos : 0 < M₁ := by
    have hge2 : (2 : ℝ) ≤ p * (inst.m : ℝ) := by rw [hpm_eq]; exact hm_B1 inst.m hm_B1'
    exact_mod_cast (by linarith only [hM₁_ge, hge2] : (0 : ℝ) < (M₁ : ℝ))
  let N₁ : ℕ := ⌈(1 : ℝ) / 7 * (inst.m : ℝ)⌉₊
  have hN₁_avail : ∀ ae ∈ D',
      N₁ ≤ ((candVerts inst ae).filter fun w =>
        (candOther ae w).1 ∈ Instance.augEdges inst \ D' ∧
        (candOther ae w).2 ∈ Instance.augEdges inst \ D').card := by
    intro ae hae
    have haeE : ae ∈ Instance.augEdges inst := hD'_sub hae
    let All := candVerts inst ae
    let Good := All.filter fun w =>
      (candOther ae w).1 ∈ Instance.augEdges inst \ D' ∧
      (candOther ae w).2 ∈ Instance.augEdges inst \ D'
    let Hit := All.filter fun w => (candOther ae w).1 ∈ D' ∨ (candOther ae w).2 ∈ D'
    have hsub : All ⊆ Good ∪ Hit := by
      intro w hw
      have hsp := cand_spec inst hm_pos haeE hw
      simp only [Good, Hit, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      by_cases h1 : (candOther ae w).1 ∈ D'
      · right; exact ⟨hw, Or.inl h1⟩
      · by_cases h2 : (candOther ae w).2 ∈ D'
        · right; exact ⟨hw, Or.inr h2⟩
        · left; exact ⟨hw, ⟨hsp.2.2.1, h1⟩, ⟨hsp.2.2.2.1, h2⟩⟩
    have hle : All.card ≤ Good.card + Hit.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le Good Hit)
    have hHit_le : Hit.card ≤ 2 * maxAugDeg D' := by
      have h1 := card_cand_hitting_le inst hm_pos haeE D'
      have h2 := augDeg_le_maxAugDeg D' (edgeEndpoints ae).1
      have h3 := augDeg_le_maxAugDeg D' (edgeEndpoints ae).2
      dsimp only [Hit, All]
      omega
    have hAll_ge : (1 : ℝ) / 6 * (inst.m : ℝ) ≤ (All.card : ℝ) :=
      candVerts_card_ge inst hm_pos hη_60 haeE
    have hle_r : (All.card : ℝ) ≤ (Good.card : ℝ) + (Hit.card : ℝ) := by exact_mod_cast hle
    have hHit_r : (Hit.card : ℝ) ≤ 2 * (maxAugDeg D' : ℝ) := by exact_mod_cast hHit_le
    have hGood_ge : (1 : ℝ) / 7 * (inst.m : ℝ) ≤ (Good.card : ℝ) := by
      linarith only [hAll_ge, hle_r, hHit_r, hD'_deg', hpm_le_tiny, hm_rpos]
    exact Nat.ceil_le.2 hGood_ge
  have hB_budget : D'.card / M₁ + 4 * maxAugDeg D' + 4 * M₁ < N₁ := by
    have hdiv_r : ((D'.card / M₁ : ℕ) : ℝ) ≤ (2 : ℝ) / 25 * (inst.m : ℝ) := by
      have h1 : ((D'.card / M₁ : ℕ) : ℝ) ≤ (D'.card : ℝ) / (M₁ : ℝ) := Nat.cast_div_le
      have hcard_le : (D'.card : ℝ) ≤ 6 * p * (inst.m : ℝ) ^ 2 := by
        have hc : (D'.card : ℝ) ≤ (inst.m : ℝ) * (maxAugDeg D' : ℝ) := by
          exact_mod_cast card_le_m_mul_maxAugDeg D'
        have hmul := mul_le_mul_of_nonneg_left hD'_deg hm_rpos.le
        have hre : (inst.m : ℝ) * (6 * p * (inst.m : ℝ)) = 6 * p * (inst.m : ℝ) ^ 2 := by ring
        linarith only [hc, hmul, hre]
      have hden_pos : (0 : ℝ) < 75 * p * (inst.m : ℝ) := by positivity
      have h2 : (D'.card : ℝ) / (M₁ : ℝ) ≤ (6 * p * (inst.m : ℝ) ^ 2) / (75 * p * (inst.m : ℝ)) :=
        div_le_div₀ (by positivity) hcard_le hden_pos hM₁_ge
      have h3 : (6 * p * (inst.m : ℝ) ^ 2) / (75 * p * (inst.m : ℝ)) = (2 : ℝ) / 25 * (inst.m : ℝ) := by
        field_simp [hp_pos.ne', hm_rpos.ne']; ring
      linarith only [h1, h2, h3]
    have hN₁_ge : (1 : ℝ) / 7 * (inst.m : ℝ) ≤ (N₁ : ℝ) := Nat.le_ceil _
    have hM₁_le' : (M₁ : ℝ) ≤ 150 * (p * (inst.m : ℝ)) := by
      have h150 : 150 * p * (inst.m : ℝ) = 150 * (p * (inst.m : ℝ)) := by ring
      linarith only [hM₁_le, h150]
    have hlt_r : ((D'.card / M₁ + 4 * maxAugDeg D' + 4 * M₁ : ℕ) : ℝ) < (N₁ : ℝ) := by
      push_cast
      linarith only [hdiv_r, hD'_deg', hM₁_le', hpm_le_tiny, hN₁_ge, hm_rpos]
    exact_mod_cast hlt_r
  obtain ⟨𝒯_D, U₁, hU₁_sub, h𝒯_D_dec, hU₁_deg⟩ :=
    greedy_complete_in_pool inst hm_pos D' (Instance.augEdges inst \ D') hD'_sub Finset.sdiff_subset
      Finset.disjoint_sdiff M₁ N₁ hM₁_pos hN₁_avail hB_budget
  let D : Finset (AugEdge inst.m inst.Q₀) := D' ∪ U₁
  have hD_sub : D ⊆ Instance.augEdges inst :=
    Finset.union_subset hD'_sub (hU₁_sub.trans Finset.sdiff_subset)
  have hD_bal : IsBalanced D := h𝒯_D_dec.isBalanced
  have hD_deg : (maxAugDeg D : ℝ) ≤ 400 * (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000) := by
    have hmax_le : maxAugDeg D ≤ 3 * maxAugDeg D' + 2 * M₁ := by
      refine Finset.sup_le fun x _ => ?_
      have h1 := augDeg_union_le D' U₁ x
      have h2 := augDeg_le_maxAugDeg D' x
      have h3 := hU₁_deg x
      dsimp only [D]
      omega
    have hcast : (maxAugDeg D : ℝ) ≤ 3 * (maxAugDeg D' : ℝ) + 2 * (M₁ : ℝ) := by exact_mod_cast hmax_le
    have hexp : (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000) = p * (inst.m : ℝ) := by
      rw [show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num, hpm_eq]
    have hM₁_le' : (M₁ : ℝ) ≤ 150 * (p * (inst.m : ℝ)) := by
      have h150 : 150 * p * (inst.m : ℝ) = 150 * (p * (inst.m : ℝ)) := by ring
      linarith only [hM₁_le, h150]
    have hpm_nn : 0 ≤ p * (inst.m : ℝ) := by positivity
    rw [hexp]; linarith only [hcast, hD'_deg', hM₁_le', hpm_nn]
  -- Step C: Universal absorber `R` for `D`
  obtain ⟨R, hR_sub, hRD_disj, hR_deg, hR_abs⟩ :=
    hm_abs hη_pos hη_η₁ inst hm_abs' D hD_sub hD_deg
  have hR_bal : IsBalanced R := by
    obtain ⟨𝒯_R, h𝒯_R⟩ := hR_abs ∅ (Finset.empty_subset D) IsBalanced.empty
    simpa using h𝒯_R.isBalanced
  -- Step D: Fractional weights + Rödl nibble on `B₀ := augEdges inst \ (D ∪ R)`
  let B₀ : Finset (AugEdge inst.m inst.Q₀) := Instance.augEdges inst \ (D ∪ R)
  have hB₀_sub : B₀ ⊆ Instance.augEdges inst := Finset.sdiff_subset
  have hDR_sub : D ∪ R ⊆ Instance.augEdges inst := Finset.union_subset hD_sub hR_sub
  have hDR_bal : IsBalanced (D ∪ R) := IsBalanced.union hRD_disj.symm hD_bal hR_bal
  have hB₀_bal : IsBalanced B₀ := IsBalanced.sdiff hDR_sub (Instance.isBalanced_augEdges inst) hDR_bal
  have hDR_deg : (maxAugDeg (D ∪ R) : ℝ) ≤ η_p * (inst.m : ℝ) := by
    have hle_u : maxAugDeg (D ∪ R) ≤ maxAugDeg D + maxAugDeg R := by
      refine Finset.sup_le fun x _ => ?_
      have h1 := augDeg_union_le D R x
      have h2 := augDeg_le_maxAugDeg D x
      have h3 := augDeg_le_maxAugDeg R x
      omega
    have hcast : (maxAugDeg (D ∪ R) : ℝ) ≤ (maxAugDeg D : ℝ) + (maxAugDeg R : ℝ) := by exact_mod_cast hle_u
    have hpow_le : (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000 / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hD1_bnd : 500 / η_p ≤ (inst.m : ℝ) ^ ((1 : ℝ) / 8000) := hm_D1 inst.m hm_D1'
    have h500 : 500 * (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000 / 8) ≤ η_p * (inst.m : ℝ) := by
      have hmul1 : 500 ≤ η_p * (inst.m : ℝ) ^ ((1 : ℝ) / 8000) := by
        have := (div_le_iff₀ hη_pos).1 hD1_bnd; linarith only [this]
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hm_rpos.le (1 - (1 : ℝ) / 1000 / 8))
      have hpow_eq : (inst.m : ℝ) ^ ((1 : ℝ) / 8000) * (inst.m : ℝ) ^ (1 - (1 : ℝ) / 1000 / 8) = (inst.m : ℝ) := by
        rw [← Real.rpow_add hm_rpos]; norm_num
      rw [mul_assoc, hpow_eq] at hmul2
      exact hmul2
    linarith only [hcast, hD_deg, hR_deg, hpow_le, h500]
  have hB₀_row_omit : ∀ v : Fin inst.m, ((inst.Q₀ - reqDeg B₀ v : ℕ) : ℝ) ≤ (2 * η_p) * (inst.m : ℝ) := by
    intro v
    have hdisj_B : Disjoint B₀ (D ∪ R) := Finset.sdiff_disjoint
    have hunion_B : B₀ ∪ (D ∪ R) = Instance.augEdges inst := Finset.sdiff_union_of_subset hDR_sub
    have hreq_eq := reqDeg_union_of_disjoint hdisj_B v
    rw [hunion_B, Instance.reqDeg_augEdges] at hreq_eq
    have hsub_le : inst.Q₀ - reqDeg B₀ v ≤ (inst.Q₀ - (inst.P v).card) + reqDeg (D ∪ R) v := by omega
    have hreq_le : reqDeg (D ∪ R) v ≤ maxAugDeg (D ∪ R) := by
      have h1 : reqDeg (D ∪ R) v ≤ augDeg (D ∪ R) (.inl v) := by rw [augDeg_row_eq]; omega
      exact h1.trans (augDeg_le_maxAugDeg _ _)
    have hcast : ((inst.Q₀ - reqDeg B₀ v : ℕ) : ℝ) ≤
        ((inst.Q₀ - (inst.P v).card : ℕ) : ℝ) + (maxAugDeg (D ∪ R) : ℝ) := by
      exact_mod_cast hsub_le.trans (Nat.add_le_add_left hreq_le _)
    linarith only [hcast, inst.hrow_omit v, hDR_deg]
  have hB₀_col_omit : ∀ c : Fin inst.Q₀, ((inst.m - colDeg B₀ c : ℕ) : ℝ) ≤ (2 * η_p) * (inst.m : ℝ) := by
    intro c
    have hdisj_B : Disjoint B₀ (D ∪ R) := Finset.sdiff_disjoint
    have hunion_B : B₀ ∪ (D ∪ R) = Instance.augEdges inst := Finset.sdiff_union_of_subset hDR_sub
    have hcol_eq := colDeg_union_of_disjoint hdisj_B c
    rw [hunion_B, Instance.colDeg_augEdges] at hcol_eq
    have hsub_le : inst.m - colDeg B₀ c ≤
        (inst.m - (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v).card) + colDeg (D ∪ R) c := by omega
    have hcol_le : colDeg (D ∪ R) c ≤ maxAugDeg (D ∪ R) := by
      rw [← augDeg_col_eq]; exact augDeg_le_maxAugDeg _ _
    have hsub_eq : inst.m - (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v).card =
        (Finset.univ.filter fun v : Fin inst.m => c ∉ inst.P v).card := by
      have hdisj : Disjoint (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v)
          (Finset.univ.filter fun v : Fin inst.m => c ∉ inst.P v) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
      have hunion : (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v) ∪
          (Finset.univ.filter fun v : Fin inst.m => c ∉ inst.P v) = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (c ∈ inst.P v)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hcast : ((inst.m - colDeg B₀ c : ℕ) : ℝ) ≤
        (((Finset.univ.filter fun v : Fin inst.m => c ∉ inst.P v).card : ℕ) : ℝ) +
        (maxAugDeg (D ∪ R) : ℝ) := by
      rw [← hsub_eq]
      exact_mod_cast hsub_le.trans (Nat.add_le_add_left hcol_le _)
    have hco : (((Finset.univ.filter fun v : Fin inst.m => c ∉ inst.P v).card : ℕ) : ℝ) ≤ η_p * (inst.m : ℝ) := by
      convert inst.hcol_omit c
    linarith only [hcast, hco, hDR_deg]
  have hB₀_walks : ∀ v : Fin inst.m,
      (1 : ℝ) / 10 * ((inst.m : ℝ) ^ 2) ≤
        (((Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
            AugEdge.real s(v, xy.1) ∈ B₀ ∧
            AugEdge.real s(xy.1, xy.2) ∈ B₀ ∧
            AugEdge.real s(xy.2, v) ∈ B₀).card : ℕ) : ℝ) := by
    intro v
    have hw := Instance.walks_surviving_exclusions inst v v ∅ ∅ (D ∪ R) (maxAugDeg (D ∪ R))
      (fun u => by
        have h1 : realDeg (D ∪ R) u ≤ augDeg (D ∪ R) (.inl u) := by rw [augDeg_row_eq]; omega
        exact h1.trans (augDeg_le_maxAugDeg _ _))
    have hEq : (Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
          inst.C.Adj v xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 v ∧
          xy.1 ∉ (∅ : Finset (Fin inst.m)) ∧ xy.2 ∉ (∅ : Finset (Fin inst.m)) ∧
          AugEdge.real s(v, xy.1) ∉ D ∪ R ∧
          AugEdge.real s(xy.1, xy.2) ∉ D ∪ R ∧
          AugEdge.real s(xy.2, v) ∉ D ∪ R) =
        (Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
          AugEdge.real s(v, xy.1) ∈ B₀ ∧
          AugEdge.real s(xy.1, xy.2) ∈ B₀ ∧
          AugEdge.real s(xy.2, v) ∈ B₀) := by
      ext xy
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        not_false_eq_true, Finset.mem_sdiff, Instance.mem_augEdges_real, SimpleGraph.mem_edgeSet]
      tauto
    rw [hEq] at hw
    simp only [Finset.card_empty, zero_add] at hw
    push_cast at hw
    have h3 : 3 * (maxAugDeg (D ∪ R) : ℝ) * (inst.m : ℝ) ≤ 3 * η_p * (inst.m : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hDR_deg hm_rpos.le
      linarith only [hmul]
    have hηm2 : 3 * η_p * (inst.m : ℝ) ^ 2 ≤ (1 : ℝ) / 10 * (inst.m : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (show 3 * η_p ≤ 1 / 10 by linarith only [hη_10000])
        (sq_nonneg (inst.m : ℝ))
      linarith only [hmul]
    linarith only [hw, h3, hηm2]
  obtain ⟨w, hw0, hw_le, hw_sum⟩ :=
    exists_fractional_triangle_weights inst hm_pos (hη_10000.trans (by norm_num))
      B₀ hB₀_sub hB₀_bal (2 * η_p) (by positivity) (by linarith only [hη_10000])
      hB₀_row_omit hB₀_col_omit hB₀_walks
  -- Apply self-contained Rödl nibble (`rodl_nibble_from_weights 7`)
  let V := {ae : AugEdge inst.m inst.Q₀ // ae ∈ B₀}
  let E_hyp := {T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀}
  let verts : E_hyp → Finset V := fun T => Finset.univ.filter fun ae : V => ae.1 ∈ triEdges T.1
  let star : AugVert inst.m inst.Q₀ → Finset V := fun u => Finset.univ.filter fun ae : V => incident u ae.1
  have hV_card : Fintype.card V ≤ 4 * inst.m ^ 2 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card hB₀_sub).trans ((card_augEdges_le inst).trans (by omega))
  have hstar_num : Fintype.card (AugVert inst.m inst.Q₀) ≤ 4 * inst.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hQ_le : (inst.Q₀ : ℝ) ≤ 2 * (inst.m : ℝ) := by
      have := Instance.Q₀_le inst hm_pos; nlinarith only [this, hη_10000, hm_rpos]
    have hQ_nat : inst.Q₀ ≤ 2 * inst.m := by exact_mod_cast hQ_le
    omega
  have hverts3 : ∀ T : E_hyp, (verts T).card = 3 := by
    intro T
    have hcard_eq : (verts T).card = (triEdges T.1).card := by
      refine Finset.card_bij (fun ae _ => ae.1) ?_ ?_ ?_
      · intro ae hae; exact (Finset.mem_filter.1 hae).2
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro ae hae; exact ⟨⟨ae, T.2 hae⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hae⟩, rfl⟩
    rw [hcard_eq]
    have hallT : Instance.IsAllowedTri inst T.1 :=
      (Instance.triEdges_subset_augEdges_iff inst T.1).1 (T.2.trans hB₀_sub)
    exact triEdges_card_eq_three hallT.not_isDiag
  have hlin : ∀ T₁ T₂ : E_hyp, T₁ ≠ T₂ → (verts T₁ ∩ verts T₂).card ≤ 1 := by
    intro T₁ T₂ hne
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    simp only [verts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 : Instance.IsAllowedTri inst T₁.1 :=
      (Instance.triEdges_subset_augEdges_iff inst T₁.1).1 (T₁.2.trans hB₀_sub)
    have h2 : Instance.IsAllowedTri inst T₂.1 :=
      (Instance.triEdges_subset_augEdges_iff inst T₂.1).1 (T₂.2.trans hB₀_sub)
    exact hne (Subtype.ext (eq_of_two_mem_triEdges h1.not_isDiag h2.not_isDiag
      (fun h => hab (Subtype.ext h)) ha.1 ha.2 hb.1 hb.2))
  have hw_sum' : ∀ v : V, ∑ T ∈ Finset.univ.filter (fun T : E_hyp => v ∈ verts T), w T = 1 := by
    intro v
    have hEq : (Finset.univ.filter fun T : E_hyp => v ∈ verts T) =
        Finset.univ.filter fun T : E_hyp => v.1 ∈ triEdges T.1 := by
      ext T; simp [verts]
    rw [hEq]; exact hw_sum v.1 v.2
  have hstar_card : ∀ u : AugVert inst.m inst.Q₀, (star u).card ≤ 4 * inst.m := by
    intro u
    have hEq : (star u).card = augDeg B₀ u := by
      unfold augDeg
      refine Finset.card_bij (fun ae _ => ae.1) ?_ ?_ ?_
      · intro ae hae; exact Finset.mem_filter.2 ⟨ae.2, (Finset.mem_filter.1 hae).2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro ae hae; rcases Finset.mem_filter.1 hae with ⟨h1, h2⟩
        exact ⟨⟨ae, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
    rw [hEq]
    exact (augDeg_mono hB₀_sub u).trans ((augDeg_augEdges_le inst u).trans (by omega))
  obtain ⟨M_hyp, hM_disj, hM_rem⟩ :=
    hm_nib inst.m hm_nib' verts w star hV_card hstar_num hverts3 hlin hw0 hw_le hw_sum' hstar_card
  let 𝒯_nib : Finset (AugTriangle inst.m inst.Q₀) := M_hyp.image Subtype.val
  let E_nib : Finset (AugEdge inst.m inst.Q₀) := 𝒯_nib.biUnion triEdges
  have hE_nib_sub : E_nib ⊆ B₀ := Finset.biUnion_subset.2 fun T hT => by
    rcases Finset.mem_image.1 hT with ⟨Th, _, rfl⟩; exact Th.2
  have h𝒯_nib_dec : Instance.Decomposes inst 𝒯_nib E_nib := by
    refine ⟨?_, ?_, rfl⟩
    · intro T hT
      rcases Finset.mem_image.1 hT with ⟨Th, _, rfl⟩
      exact (Instance.triEdges_subset_augEdges_iff inst Th.1).1 (Th.2.trans hB₀_sub)
    · intro T₁ h1 T₂ h2 hne
      rcases Finset.mem_image.1 (Finset.mem_coe.1 h1) with ⟨Th₁, hTh₁, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 h2) with ⟨Th₂, hTh₂, rfl⟩
      have hd := hM_disj (Finset.mem_coe.2 hTh₁) (Finset.mem_coe.2 hTh₂)
        (fun h => hne (congrArg Subtype.val h))
      rw [Function.onFun, Finset.disjoint_left]; intro ae ha1 ha2
      exact Finset.disjoint_left.1 hd
        (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨ae, Th₁.2 ha1⟩ : V), ha1⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨ae, Th₁.2 ha1⟩ : V), ha2⟩)
  let L : Finset (AugEdge inst.m inst.Q₀) := B₀ \ E_nib
  have hL_sub_B₀ : L ⊆ B₀ := Finset.sdiff_subset
  have hL_sub : L ⊆ Instance.augEdges inst := hL_sub_B₀.trans hB₀_sub
  have hL_bal : IsBalanced L := IsBalanced.sdiff hE_nib_sub hB₀_bal h𝒯_nib_dec.isBalanced
  have hL_deg : (maxAugDeg L : ℝ) ≤ 10 * (inst.m : ℝ) ^ ((99 : ℝ) / 100) := by
    have hdeg_u : ∀ u : AugVert inst.m inst.Q₀, (augDeg L u : ℝ) ≤ 10 * (inst.m : ℝ) ^ ((99 : ℝ) / 100) := by
      intro u
      have hcard_eq : augDeg L u = (star u \ M_hyp.biUnion verts).card := by
        unfold augDeg
        refine (Finset.card_bij (fun ae _ => ae.1) ?_ ?_ ?_).symm
        · intro ae hae
          simp only [Finset.mem_sdiff, star, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, verts, not_exists, not_and] at hae
          refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨ae.2, ?_⟩, hae.1⟩
          intro hmem
          rcases Finset.mem_biUnion.1 hmem with ⟨T, hT, haeT⟩
          rcases Finset.mem_image.1 hT with ⟨Th, hTh, rfl⟩
          exact hae.2 Th hTh haeT
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro ae hae
          simp only [L, Finset.mem_filter, Finset.mem_sdiff] at hae
          refine ⟨⟨ae, hae.1.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sdiff, star, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, verts, not_exists, not_and]
          refine ⟨hae.2, fun Th hTh haeT => hae.1.2 ?_⟩
          exact Finset.mem_biUnion.2 ⟨Th.1, Finset.mem_image_of_mem Subtype.val hTh, haeT⟩
      rw [hcard_eq]; exact hM_rem u
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (AugVert inst.m inst.Q₀))
      ⟨.inl ⟨0, hm_pos⟩, Finset.mem_univ _⟩ (augDeg L)
    change ((Finset.univ.sup (augDeg L) : ℕ) : ℝ) ≤ 10 * (inst.m : ℝ) ^ ((99 : ℝ) / 100)
    rw [hu]; exact hdeg_u u
  -- Step E: Second greedy completion of `L` inside `D'`
  have hLD'_disj : Disjoint L D' := by
    have h1 : Disjoint B₀ (D ∪ R) := Finset.sdiff_disjoint
    exact h1.mono hL_sub_B₀ (Finset.subset_union_left.trans Finset.subset_union_left)
  let M₂ : ℕ := ⌊(inst.m : ℝ) ^ ((995 : ℝ) / 1000)⌋₊
  have hM₂_le : (M₂ : ℝ) ≤ (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := Nat.floor_le (by positivity)
  have hM₂_ge : (1 : ℝ) / 2 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) ≤ (M₂ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((inst.m : ℝ) ^ ((995 : ℝ) / 1000))
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := hm_E1 inst.m hm_E1'
    dsimp only [M₂]; linarith only [hlt, h4]
  have hM₂_pos : 0 < M₂ := by
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := hm_E1 inst.m hm_E1'
    exact_mod_cast (by linarith only [hM₂_ge, h4] : (0 : ℝ) < (M₂ : ℝ))
  let N₂ : ℕ := ⌈(1 : ℝ) / 12 * p ^ 2 * (inst.m : ℝ)⌉₊
  have hN₂_avail : ∀ ae ∈ L,
      N₂ ≤ ((candVerts inst ae).filter fun w =>
        (candOther ae w).1 ∈ D' ∧ (candOther ae w).2 ∈ D').card :=
    fun ae hae => Nat.ceil_le.2 (hD'_tri ae (hL_sub hae))
  have hE_budget : L.card / M₂ + 4 * maxAugDeg L + 4 * M₂ < N₂ := by
    have hdiv_r : ((L.card / M₂ : ℕ) : ℝ) ≤ 20 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := by
      have h1 : ((L.card / M₂ : ℕ) : ℝ) ≤ (L.card : ℝ) / (M₂ : ℝ) := Nat.cast_div_le
      have hcard_le : (L.card : ℝ) ≤ 10 * (inst.m : ℝ) ^ ((199 : ℝ) / 100) := by
        have hc : (L.card : ℝ) ≤ (inst.m : ℝ) * (maxAugDeg L : ℝ) := by
          exact_mod_cast card_le_m_mul_maxAugDeg L
        have hmul := mul_le_mul_of_nonneg_left hL_deg hm_rpos.le
        have hpow : (inst.m : ℝ) * (inst.m : ℝ) ^ ((99 : ℝ) / 100) = (inst.m : ℝ) ^ ((199 : ℝ) / 100) := by
          conv_lhs => lhs; rw [← Real.rpow_one (inst.m : ℝ)]
          rw [← Real.rpow_add hm_rpos]; norm_num
        linarith only [hc, hmul, hpow]
      have hden_pos : (0 : ℝ) < (1 : ℝ) / 2 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := by positivity
      have h2 : (L.card : ℝ) / (M₂ : ℝ) ≤
          (10 * (inst.m : ℝ) ^ ((199 : ℝ) / 100)) / ((1 : ℝ) / 2 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000)) :=
        div_le_div₀ (by positivity) hcard_le hden_pos hM₂_ge
      have h3 : (10 * (inst.m : ℝ) ^ ((199 : ℝ) / 100)) / ((1 : ℝ) / 2 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000)) =
          20 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := by
        have hpow : (inst.m : ℝ) ^ ((199 : ℝ) / 100) =
            (inst.m : ℝ) ^ ((995 : ℝ) / 1000) * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := by
          rw [← Real.rpow_add hm_rpos]; norm_num
        rw [hpow]
        have hpos995 : (0 : ℝ) < (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := Real.rpow_pos_of_pos hm_rpos _
        field_simp [hpos995.ne']; ring
      linarith only [h1, h2, h3]
    have hpow_99_995 : (inst.m : ℝ) ^ ((99 : ℝ) / 100) ≤ (inst.m : ℝ) ^ ((995 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hgap : 64 * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) < (1 : ℝ) / 12 * (inst.m : ℝ) ^ ((998 : ℝ) / 1000) := by
      have h1000 : (1000 : ℝ) ≤ (inst.m : ℝ) ^ ((3 : ℝ) / 1000) := hm_E2 inst.m hm_E2'
      have hpos995 : (0 : ℝ) < (inst.m : ℝ) ^ ((995 : ℝ) / 1000) := Real.rpow_pos_of_pos hm_rpos _
      have hmul := mul_le_mul_of_nonneg_right h1000 hpos995.le
      have hpow : (inst.m : ℝ) ^ ((3 : ℝ) / 1000) * (inst.m : ℝ) ^ ((995 : ℝ) / 1000) =
          (inst.m : ℝ) ^ ((998 : ℝ) / 1000) := by
        rw [← Real.rpow_add hm_rpos]; norm_num
      rw [hpow] at hmul
      linarith only [hmul, hpos995]
    have hN₂_ge : (1 : ℝ) / 12 * (inst.m : ℝ) ^ ((998 : ℝ) / 1000) ≤ (N₂ : ℝ) := by
      calc (1 : ℝ) / 12 * (inst.m : ℝ) ^ ((998 : ℝ) / 1000)
          = (1 : ℝ) / 12 * p ^ 2 * (inst.m : ℝ) := by rw [← hp2m_eq]; ring
        _ ≤ (N₂ : ℝ) := Nat.le_ceil _
    have hlt_r : ((L.card / M₂ + 4 * maxAugDeg L + 4 * M₂ : ℕ) : ℝ) < (N₂ : ℝ) := by
      push_cast
      linarith only [hdiv_r, hL_deg, hpow_99_995, hM₂_le, hgap, hN₂_ge]
    exact_mod_cast hlt_r
  obtain ⟨𝒯_L, U₂, hU₂_sub_D', h𝒯_L_dec, _⟩ :=
    greedy_complete_in_pool inst hm_pos L D' hL_sub hD'_sub hLD'_disj M₂ N₂ hM₂_pos hN₂_avail hE_budget
  -- Step F: Exact absorption of `R ∪ (D \ U₂)` and full decomposition of `augEdges inst`
  have hU₂_sub_D : U₂ ⊆ D := hU₂_sub_D'.trans Finset.subset_union_left
  have hLU₂_disj : Disjoint L U₂ := hLD'_disj.mono_right hU₂_sub_D'
  have hU₂_bal : IsBalanced U₂ := by
    have hEq : (L ∪ U₂) \ L = U₂ := by
      ext ae; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
        fun h => ⟨Or.inr h, fun hL => Finset.disjoint_left.1 hLU₂_disj hL h⟩⟩
    rw [← hEq]
    exact IsBalanced.sdiff Finset.subset_union_left h𝒯_L_dec.isBalanced hL_bal
  let J : Finset (AugEdge inst.m inst.Q₀) := D \ U₂
  have hJ_sub_D : J ⊆ D := Finset.sdiff_subset
  have hJ_bal : IsBalanced J := IsBalanced.sdiff hU₂_sub_D hD_bal hU₂_bal
  obtain ⟨𝒯_abs, h𝒯_abs_dec⟩ := hR_abs J hJ_sub_D hJ_bal
  -- Combine `𝒯_nib`, `𝒯_L`, and `𝒯_abs`
  have hdisj_12 : Disjoint E_nib (L ∪ U₂) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.sdiff_disjoint.symm, ?_⟩
    have h1 : Disjoint B₀ (D ∪ R) := Finset.sdiff_disjoint
    exact h1.mono hE_nib_sub (hU₂_sub_D.trans Finset.subset_union_left)
  have hdec_12 : Instance.Decomposes inst (𝒯_nib ∪ 𝒯_L) (B₀ ∪ U₂) := by
    have h := Instance.Decomposes.union inst h𝒯_nib_dec h𝒯_L_dec hdisj_12
    have hEq : E_nib ∪ (L ∪ U₂) = B₀ ∪ U₂ := by
      rw [← Finset.union_assoc, Finset.union_comm E_nib L, Finset.sdiff_union_of_subset hE_nib_sub]
    rwa [hEq] at h
  have hdisj_123 : Disjoint (B₀ ∪ U₂) (R ∪ J) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    have h1 : Disjoint B₀ (D ∪ R) := Finset.sdiff_disjoint
    refine ⟨⟨h1.mono_right Finset.subset_union_right,
             h1.mono_right (hJ_sub_D.trans Finset.subset_union_left)⟩,
            ⟨hRD_disj.symm.mono_left hU₂_sub_D, Finset.sdiff_disjoint.symm⟩⟩
  have hdec_full : Instance.Decomposes inst ((𝒯_nib ∪ 𝒯_L) ∪ 𝒯_abs) (Instance.augEdges inst) := by
    have h := Instance.Decomposes.union inst hdec_12 h𝒯_abs_dec hdisj_123
    have hEq : (B₀ ∪ U₂) ∪ (R ∪ J) = Instance.augEdges inst := by
      have hUJ : U₂ ∪ J = D := by
        rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hU₂_sub_D
      calc (B₀ ∪ U₂) ∪ (R ∪ J)
          = B₀ ∪ ((U₂ ∪ J) ∪ R) := by ac_rfl
        _ = B₀ ∪ (D ∪ R) := by rw [hUJ]
        _ = Instance.augEdges inst := Finset.sdiff_union_of_subset hDR_sub
    rwa [hEq] at h
  exact Instance.hasPrescribedEdgeColoring_of_decomposes inst ⟨(𝒯_nib ∪ 𝒯_L) ∪ 𝒯_abs, hdec_full⟩

end TCC4.M6
