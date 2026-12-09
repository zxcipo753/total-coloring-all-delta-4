module

public import TCC4.M6_DensePalette.Defs

@[expose] public section

/-!
# Section 7.1: Fractional Triangle Weights via Rooted 3-Walk Transport (`FractionalWeights`)

Proves Lemma 7.1 (`exists_fractional_triangle_weights`) for the ordinary `ℓ = 3` case via the
one-shot closed-form rooted triangle-walk transport: starting from uniform weights `w₀(e, c)` on
the common remaining palette of each real edge `e`, each root `v` transports its negative
residuals `ρ⁻(v, i)` to its positive residuals `ρ⁺(v, j)` uniformly across all remaining oriented
triangles `v - x - y - v` whose interior vertices allow both `i` and `j`.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4 TCC4.SpecGate

/-- **Lemma 7.1 (Ordinary `ℓ = 3` Fractional Triangle Weights)**:
Let `B₀ ⊆ augEdges inst` be a balanced subgraph with row/column omissions at most `h * m`
(`h ≤ 1 / 5000`) and at least `(1/10) m²` remaining `B₀`-real 3-walks from every `v` to `v`.
Then there exist nonnegative weights `w` on `{T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀}`
bounded above by `7 / m` and summing to `1` on every augmented edge `ae ∈ B₀`. -/
theorem exists_fractional_triangle_weights {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    (hm : 0 < inst.m) (hη : η_p ≤ 1)
    (B₀ : Finset (AugEdge inst.m inst.Q₀)) (hB₀ : B₀ ⊆ Instance.augEdges inst)
    (hbal : IsBalanced B₀)
    (h : ℝ) (hh0 : 0 ≤ h) (hh : h ≤ 1 / 5000)
    (hrow_omit : ∀ v : Fin inst.m, ((inst.Q₀ - reqDeg B₀ v : ℕ) : ℝ) ≤ h * (inst.m : ℝ))
    (hcol_omit : ∀ c : Fin inst.Q₀, ((inst.m - colDeg B₀ c : ℕ) : ℝ) ≤ h * (inst.m : ℝ))
    (hwalks : ∀ v : Fin inst.m,
      (1 : ℝ) / 10 * ((inst.m : ℝ) ^ 2) ≤
        (((Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
            AugEdge.real s(v, xy.1) ∈ B₀ ∧
            AugEdge.real s(xy.1, xy.2) ∈ B₀ ∧
            AugEdge.real s(xy.2, v) ∈ B₀).card : ℕ) : ℝ)) :
    ∃ w : {T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀} → ℝ,
      (∀ T, 0 ≤ w T) ∧
      (∀ T, w T ≤ 7 / (inst.m : ℝ)) ∧
      (∀ ae ∈ B₀,
        ∑ T ∈ Finset.univ.filter (fun T : {T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀} =>
          ae ∈ triEdges T.1), w T = 1) := by
  classical
  have hm_pos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
  have hQ_ge : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (inst.Q₀ : ℝ) := Instance.Q₀_ge inst hm
  have hQ_le : (inst.Q₀ : ℝ) ≤ 2 * (inst.m : ℝ) := by
    have := Instance.Q₀_le inst hm; nlinarith
  have hQ_pos : (0 : ℝ) < (inst.Q₀ : ℝ) := by linarith
  -- Remaining row palettes `P₀ v` and common edge palettes `commP e`
  let P₀ : Fin inst.m → Finset (Fin inst.Q₀) := fun v =>
    Finset.univ.filter fun c : Fin inst.Q₀ => AugEdge.req v c ∈ B₀
  have hP₀_card : ∀ v : Fin inst.m, (P₀ v).card = reqDeg B₀ v := by
    intro v
    unfold reqDeg
    refine Finset.card_bij (fun c _ => AugEdge.req v c) ?_ ?_ ?_
    · intro c hc
      simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨hc, rfl⟩
    · intro c₁ _ c₂ _ heq; injection heq
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | real _ => simp [isReqRow] at hae
      | req u c =>
        have huv : u = v := hae.2; subst huv
        exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hae.1⟩, rfl⟩
  have hP₀_le_Q : ∀ v : Fin inst.m, reqDeg B₀ v ≤ inst.Q₀ := fun v => by
    rw [← hP₀_card v]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hcol_card : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun v : Fin inst.m => c ∈ P₀ v).card = colDeg B₀ c := by
    intro c
    unfold colDeg
    refine Finset.card_bij (fun v _ => AugEdge.req v c) ?_ ?_ ?_
    · intro v hv
      simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hv, rfl⟩
    · intro v₁ _ v₂ _ heq; injection heq
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | real _ => simp [isReqCol] at hae
      | req v c' =>
        have hcc : c' = c := hae.2; subst hcc
        exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v,
          Finset.mem_filter.2 ⟨Finset.mem_univ c', hae.1⟩⟩, rfl⟩
  have hcol_le_m : ∀ c : Fin inst.Q₀, colDeg B₀ c ≤ inst.m := fun c => by
    rw [← hcol_card c]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hcol_not_mem : ∀ c : Fin inst.Q₀,
      ((Finset.univ.filter fun v : Fin inst.m => c ∉ P₀ v).card : ℝ) ≤ h * (inst.m : ℝ) := by
    intro c
    have hsum : (Finset.univ.filter fun v : Fin inst.m => c ∈ P₀ v).card +
        (Finset.univ.filter fun v : Fin inst.m => c ∉ P₀ v).card = inst.m := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
      have hunion : (Finset.univ.filter fun v : Fin inst.m => c ∈ P₀ v) ∪
          (Finset.univ.filter fun v : Fin inst.m => c ∉ P₀ v) = Finset.univ := by
        ext v; simp [em]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [hcol_card c] at hsum
    have hsub : (Finset.univ.filter fun v : Fin inst.m => c ∉ P₀ v).card = inst.m - colDeg B₀ c := by
      omega
    rw [hsub]; exact hcol_omit c
  -- Common palette on an unordered pair `e : Sym2 (Fin m)`
  let commP : Sym2 (Fin inst.m) → Finset (Fin inst.Q₀) := fun e =>
    Finset.univ.filter fun c : Fin inst.Q₀ => ∀ x ∈ e, c ∈ P₀ x
  have hcommP_mk : ∀ u v : Fin inst.m, commP s(u, v) = P₀ u ∩ P₀ v := by
    intro u v; ext c; simp [commP, Sym2.mem_iff]
  have hcommP_ge : ∀ e : Sym2 (Fin inst.m),
      (inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ) ≤ ((commP e).card : ℝ) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [hcommP_mk]
      have hsub : (Finset.univ : Finset (Fin inst.Q₀)) \ (P₀ u ∩ P₀ v) ⊆
          ((Finset.univ : Finset (Fin inst.Q₀)) \ P₀ u) ∪
          ((Finset.univ : Finset (Fin inst.Q₀)) \ P₀ v) := by
        intro c hc
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_union] at hc ⊢
        tauto
      have hcard : inst.Q₀ - (P₀ u ∩ P₀ v).card ≤ (inst.Q₀ - reqDeg B₀ u) + (inst.Q₀ - reqDeg B₀ v) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          ((Finset.univ : Finset (Fin inst.Q₀)) \ P₀ u)
          ((Finset.univ : Finset (Fin inst.Q₀)) \ P₀ v)
        have h3 := h1.trans h2
        simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hP₀_card] at h3
        exact h3
      have hle : (P₀ u ∩ P₀ v).card ≤ inst.Q₀ := le_trans (Finset.card_le_univ _) (by simp)
      have hreal : (inst.Q₀ : ℝ) - ((P₀ u ∩ P₀ v).card : ℝ) ≤
          ((inst.Q₀ - reqDeg B₀ u : ℕ) : ℝ) + ((inst.Q₀ - reqDeg B₀ v : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]; exact_mod_cast hcard
      linarith [hrow_omit u, hrow_omit v]
  have hcommP_le : ∀ e : Sym2 (Fin inst.m), ((commP e).card : ℝ) ≤ (inst.Q₀ : ℝ) := fun e => by
    exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
  have hQ_sub_pos : (0 : ℝ) < (inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ) := by nlinarith
  have hcommP_pos : ∀ e : Sym2 (Fin inst.m), (0 : ℝ) < ((commP e).card : ℝ) := fun e =>
    lt_of_lt_of_le hQ_sub_pos (hcommP_ge e)
  -- Non-diagonality of real edges in B₀
  have hnd_B₀ : ∀ e, AugEdge.real e ∈ B₀ → ¬ e.IsDiag := fun e he =>
    Instance.not_isDiag_of_mem_augEdges inst (hB₀ he)
  -- Characterization of `triEdges T ⊆ B₀`
  have htri_mem : ∀ T : AugTriangle inst.m inst.Q₀,
      triEdges T ⊆ B₀ ↔ AugEdge.real T.e ∈ B₀ ∧ T.c ∈ commP T.e := by
    intro T
    constructor
    · intro hsub
      refine ⟨hsub ((mem_triEdges_real T T.e).2 rfl), ?_⟩
      simp only [commP, P₀, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      exact hsub ((mem_triEdges_req T x T.c).2 ⟨hx, rfl⟩)
    · rintro ⟨he, hc⟩ ae hae
      simp only [commP, P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      cases ae with
      | real e' => rw [(mem_triEdges_real T e').1 hae]; exact he
      | req x c' =>
        rcases (mem_triEdges_req T x c').1 hae with ⟨hx, rfl⟩
        exact hc x hx
  -- 1. Initial uniform weights `w₀` on all `AugTriangle`
  let w₀ : Sym2 (Fin inst.m) → Fin inst.Q₀ → ℝ := fun e c =>
    if AugEdge.real e ∈ B₀ ∧ c ∈ commP e then ((commP e).card : ℝ)⁻¹ else 0
  have hw₀_real_sum : ∀ e : Sym2 (Fin inst.m), AugEdge.real e ∈ B₀ →
      ∑ c : Fin inst.Q₀, w₀ e c = 1 := by
    intro e he
    have hflt : ∑ c : Fin inst.Q₀, w₀ e c = ∑ _c ∈ commP e, ((commP e).card : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext c; simp [commP, he]) fun _ _ => rfl
    rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hcommP_pos e).ne']
  -- Initial received mass `r₀(v, c)` and residuals `ρ(v, c)`
  let r₀ : Fin inst.m → Fin inst.Q₀ → ℝ := fun v c =>
    ∑ u : Fin inst.m, w₀ s(v, u) c
  let ρ : Fin inst.m → Fin inst.Q₀ → ℝ := fun v c =>
    if c ∈ P₀ v then 1 - r₀ v c else 0
  -- Exact count of B₀-real neighbors of `v`
  have hreal_nbhd_card : ∀ v : Fin inst.m,
      (Finset.univ.filter fun u : Fin inst.m => AugEdge.real s(v, u) ∈ B₀).card = realDeg B₀ v := by
    intro v
    unfold realDeg
    refine Finset.card_bij (fun u _ => AugEdge.real s(v, u)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu, Sym2.mem_mk_left v u⟩
    · intro u₁ h1 u₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hsym : s(v, u₁) = s(v, u₂) := by injection heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨_, h2v⟩
      · exact h
      · have hne : v ≠ u₁ := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ s(v, u₁) h1
        exact absurd h2v.symm hne
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | req _ _ => simp [isRealInc] at hae
      | real e =>
        rcases Sym2.mem_iff_exists.1 hae.2 with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hae.1⟩, rfl⟩
  -- Residual sum = 0 at every row `v`
  have hρ_row_sum : ∀ v : Fin inst.m, ∑ c : Fin inst.Q₀, ρ v c = 0 := by
    intro v
    have h1 : ∑ c : Fin inst.Q₀, ρ v c =
        ((P₀ v).card : ℝ) - ∑ c ∈ P₀ v, r₀ v c := by
      dsimp only [ρ]
      rw [← Finset.sum_filter, show Finset.univ.filter (fun c : Fin inst.Q₀ => c ∈ P₀ v) = P₀ v by ext; simp,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ c ∈ P₀ v, r₀ v c = (realDeg B₀ v : ℝ) := by
      dsimp only [r₀]
      rw [Finset.sum_comm]
      have hterm : ∀ u : Fin inst.m,
          ∑ c ∈ P₀ v, w₀ s(v, u) c = if AugEdge.real s(v, u) ∈ B₀ then 1 else 0 := by
        intro u
        by_cases hu : AugEdge.real s(v, u) ∈ B₀
        · rw [ite_eq_left hu]
          have hsub : ∑ c ∈ P₀ v, w₀ s(v, u) c = ∑ c : Fin inst.Q₀, w₀ s(v, u) c := by
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hnc => ?_
            have : c ∉ commP s(v, u) := by rw [hcommP_mk]; simp [hnc]
            simp [w₀, this]
          rw [hsub, hw₀_real_sum s(v, u) hu]
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun c _ => by simp [w₀, hu]
      rw [Finset.sum_congr rfl fun u _ => hterm u]
      rw [Finset.sum_boole, hreal_nbhd_card v]
    rw [h1, h2, hP₀_card v, hbal.1 v, sub_self]
  -- Residual infinity norm `|ρ v c| ≤ 20 * h`
  have hρ_abs : ∀ v : Fin inst.m, ∀ c : Fin inst.Q₀, |ρ v c| ≤ 20 * h := by
    intro v c
    dsimp only [ρ]
    by_cases hcv : c ∈ P₀ v
    · rw [ite_eq_left hcv]
      let U := Finset.univ.filter fun u : Fin inst.m => AugEdge.real s(v, u) ∈ B₀ ∧ c ∈ P₀ u
      have hr₀_eq : r₀ v c = ∑ u ∈ U, ((commP s(v, u)).card : ℝ)⁻¹ := by
        dsimp only [r₀]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun u hu => ?_
        · ext u; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hcommP_mk,
            Finset.mem_inter, hcv, true_and]
        · rfl
      have hU_le : (U.card : ℝ) ≤ (inst.Q₀ : ℝ) := by
        have h1 : U ⊆ Finset.univ.filter fun u : Fin inst.m => AugEdge.real s(v, u) ∈ B₀ :=
          fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩
        have h2 : U.card ≤ reqDeg B₀ v := by
          rw [← hbal.1 v, ← hreal_nbhd_card v]; exact Finset.card_le_card h1
        exact_mod_cast h2.trans (hP₀_le_Q v)
      have hU_ge : (inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ) ≤ (U.card : ℝ) := by
        have hsub : (Finset.univ.filter fun u : Fin inst.m => AugEdge.real s(v, u) ∈ B₀) ⊆
            U ∪ (Finset.univ.filter fun u : Fin inst.m => c ∉ P₀ u) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, U] at hu ⊢
          by_cases hcu : c ∈ P₀ u
          · left; exact ⟨hu, hcu⟩
          · right; exact hcu
        have h1 : realDeg B₀ v ≤ U.card + (Finset.univ.filter fun u : Fin inst.m => c ∉ P₀ u).card := by
          rw [← hreal_nbhd_card v]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : (reqDeg B₀ v : ℝ) ≤ (U.card : ℝ) +
            ((Finset.univ.filter fun u : Fin inst.m => c ∉ P₀ u).card : ℝ) := by
          rw [← hbal.1 v]; exact_mod_cast h1
        have h3 : (inst.Q₀ : ℝ) - h * (inst.m : ℝ) ≤ (reqDeg B₀ v : ℝ) := by
          have := hrow_omit v
          rw [Nat.cast_sub (hP₀_le_Q v)] at this
          linarith
        linarith [hcol_not_mem c]
      have hr₀_hi : r₀ v c ≤ (inst.Q₀ : ℝ) / ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) := by
        rw [hr₀_eq, div_eq_mul_inv]
        calc ∑ u ∈ U, ((commP s(v, u)).card : ℝ)⁻¹
            ≤ ∑ _u ∈ U, ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ))⁻¹ :=
              Finset.sum_le_sum fun u _ =>
                inv_anti₀ hQ_sub_pos (hcommP_ge s(v, u))
          _ = (U.card : ℝ) * ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ))⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (inst.Q₀ : ℝ) * ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hU_le (inv_nonneg.2 hQ_sub_pos.le)
      have hr₀_lo : ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) / (inst.Q₀ : ℝ) ≤ r₀ v c := by
        rw [hr₀_eq, div_eq_mul_inv]
        calc ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) * (inst.Q₀ : ℝ)⁻¹
            ≤ (U.card : ℝ) * (inst.Q₀ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hU_ge (inv_nonneg.2 hQ_pos.le)
          _ = ∑ _u ∈ U, (inst.Q₀ : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U, ((commP s(v, u)).card : ℝ)⁻¹ :=
              Finset.sum_le_sum fun u _ => inv_anti₀ (hcommP_pos s(v, u)) (hcommP_le s(v, u))
      rw [abs_le]
      constructor
      · -- `-20 * h ≤ 1 - r₀ v c` i.e. `r₀ v c - 1 ≤ 20 * h`
        have hnum : (inst.Q₀ : ℝ) / ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) - 1 ≤ 20 * h := by
          have heq : (inst.Q₀ : ℝ) / ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) - 1 =
              (2 * h * (inst.m : ℝ)) / ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) := by
            field_simp [hQ_sub_pos.ne']; ring
          rw [heq, div_le_iff₀ hQ_sub_pos]
          nlinarith
        linarith
      · -- `1 - r₀ v c ≤ 20 * h`
        have hnum : 1 - ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) / (inst.Q₀ : ℝ) ≤ 20 * h := by
          have heq : 1 - ((inst.Q₀ : ℝ) - 2 * h * (inst.m : ℝ)) / (inst.Q₀ : ℝ) =
              (2 * h * (inst.m : ℝ)) / (inst.Q₀ : ℝ) := by
            field_simp [hQ_pos.ne']; ring
          rw [heq, div_le_iff₀ hQ_pos]
          nlinarith
        linarith
    · rw [ite_eq_right hcv, abs_zero]; linarith
  -- 2. Closed-form residual transport `t(v, i, j)` and triangle-walk sets `W(v, i, j)`
  let ρpos : Fin inst.m → Fin inst.Q₀ → ℝ := fun v c => max (ρ v c) 0
  let ρneg : Fin inst.m → Fin inst.Q₀ → ℝ := fun v c => max (-ρ v c) 0
  have hρ_split : ∀ v c, ρ v c = ρpos v c - ρneg v c := fun v c => by
    dsimp [ρpos, ρneg]; rcases le_total (ρ v c) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  have hρ_abs_eq : ∀ v c, |ρ v c| = ρpos v c + ρneg v c := fun v c => by
    dsimp [ρpos, ρneg]; rcases le_total (ρ v c) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (by linarith)]; ring
  let Pv : Fin inst.m → ℝ := fun v => ∑ c : Fin inst.Q₀, ρpos v c
  have hPv_eq_neg : ∀ v : Fin inst.m, ∑ c : Fin inst.Q₀, ρneg v c = Pv v := fun v => by
    have h0 := hρ_row_sum v
    have h1 : ∑ c : Fin inst.Q₀, ρ v c = Pv v - ∑ c : Fin inst.Q₀, ρneg v c := by
      dsimp only [Pv]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => hρ_split v c
    linarith
  let trans : Fin inst.m → Fin inst.Q₀ → Fin inst.Q₀ → ℝ := fun v i j =>
    if Pv v = 0 then 0 else ρneg v i * ρpos v j / Pv v
  have htrans_nn : ∀ v i j, 0 ≤ trans v i j := fun v i j => by
    dsimp only [trans]
    split_ifs with h0
    · exact le_rfl
    · have hPnn : 0 ≤ Pv v := Finset.sum_nonneg fun c _ => le_max_right _ _
      exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hPnn
  have htrans_sum_j : ∀ v i, ∑ j : Fin inst.Q₀, trans v i j = ρneg v i := by
    intro v i
    dsimp only [trans]
    by_cases h0 : Pv v = 0
    · rw [Finset.sum_congr rfl (fun j _ => ite_eq_left h0), Finset.sum_const_zero]
      have hneg0 : ∑ c : Fin inst.Q₀, ρneg v c = 0 := (hPv_eq_neg v).trans h0
      have hle : ρneg v i ≤ ∑ c : Fin inst.Q₀, ρneg v c :=
        Finset.single_le_sum (f := fun c => ρneg v c) (fun c _ => le_max_right _ _) (Finset.mem_univ i)
      exact (le_antisymm (hneg0 ▸ hle) (show 0 ≤ ρneg v i from le_max_right _ _)).symm
    · rw [Finset.sum_congr rfl (fun j _ => ite_eq_right h0)]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      change ρneg v i * Pv v * (Pv v)⁻¹ = ρneg v i
      field_simp [h0]
  have htrans_sum_i : ∀ v j, ∑ i : Fin inst.Q₀, trans v i j = ρpos v j := by
    intro v j
    dsimp only [trans]
    by_cases h0 : Pv v = 0
    · rw [Finset.sum_congr rfl (fun i _ => ite_eq_left h0), Finset.sum_const_zero]
      have hle : ρpos v j ≤ Pv v :=
        Finset.single_le_sum (f := fun c => ρpos v c) (fun c _ => le_max_right _ _) (Finset.mem_univ j)
      exact (le_antisymm (h0 ▸ hle) (show 0 ≤ ρpos v j from le_max_right _ _)).symm
    · rw [Finset.sum_congr rfl (fun i _ => ite_eq_right h0)]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hPv_eq_neg v]
      field_simp [h0]
  have htrans_mem : ∀ v i j, trans v i j ≠ 0 → i ∈ P₀ v ∧ j ∈ P₀ v := by
    intro v i j hne
    dsimp only [trans] at hne
    by_cases h0 : Pv v = 0
    · rw [ite_eq_left h0] at hne; exact absurd rfl hne
    · rw [ite_eq_right h0] at hne
      have hi : ρneg v i ≠ 0 := fun hi0 => hne (by simp [hi0])
      have hj : ρpos v j ≠ 0 := fun hj0 => hne (by simp [hj0])
      constructor
      · by_contra hni; apply hi; simp [ρneg, ρ, hni]
      · by_contra hnj; apply hj; simp [ρpos, ρ, hnj]
  -- Valid oriented triangles at root `v` admitting both `i` and `j`
  let W : Fin inst.m → Fin inst.Q₀ → Fin inst.Q₀ → Finset (Fin inst.m × Fin inst.m) :=
    fun v i j => Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
      AugEdge.real s(v, xy.1) ∈ B₀ ∧
      AugEdge.real s(xy.1, xy.2) ∈ B₀ ∧
      AugEdge.real s(xy.2, v) ∈ B₀ ∧
      i ∈ P₀ xy.1 ∧ j ∈ P₀ xy.1 ∧ i ∈ P₀ xy.2 ∧ j ∈ P₀ xy.2
  have hW_card_ge : ∀ v i j, (1 : ℝ) / 20 * ((inst.m : ℝ) ^ 2) ≤ ((W v i j).card : ℝ) := by
    intro v i j
    let W0 := Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
      AugEdge.real s(v, xy.1) ∈ B₀ ∧ AugEdge.real s(xy.1, xy.2) ∈ B₀ ∧ AugEdge.real s(xy.2, v) ∈ B₀
    let Bi := Finset.univ.filter fun x : Fin inst.m => i ∉ P₀ x
    let Bj := Finset.univ.filter fun x : Fin inst.m => j ∉ P₀ x
    let B1 := (Bi ∪ Bj) ×ˢ (Finset.univ : Finset (Fin inst.m))
    let B2 := (Finset.univ : Finset (Fin inst.m)) ×ˢ (Bi ∪ Bj)
    have hsub : W0 ⊆ W v i j ∪ B1 ∪ B2 := by
      intro xy hxy
      simp only [W0, W, B1, B2, Bi, Bj, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_product, and_true] at hxy ⊢
      by_cases hx : i ∉ P₀ xy.1 ∨ j ∉ P₀ xy.1
      · left; right; exact hx
      by_cases hy : i ∉ P₀ xy.2 ∨ j ∉ P₀ xy.2
      · right; exact hy
      push Not at hx hy
      left; left; exact ⟨hxy.1, hxy.2.1, hxy.2.2, hx.1, hx.2, hy.1, hy.2⟩
    have hcard_le : W0.card ≤ (W v i j).card + 2 * (Bi.card + Bj.card) * inst.m := by
      have h1 : W0.card ≤ (W v i j ∪ B1 ∪ B2).card := Finset.card_le_card hsub
      have h2 : (W v i j ∪ B1 ∪ B2).card ≤ (W v i j ∪ B1).card + B2.card := Finset.card_union_le _ _
      have h3 : (W v i j ∪ B1).card ≤ (W v i j).card + B1.card := Finset.card_union_le _ _
      have hB1 : B1.card = (Bi ∪ Bj).card * inst.m := by
        dsimp only [B1]; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hB2 : B2.card = inst.m * (Bi ∪ Bj).card := by
        dsimp only [B2]; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hu : (Bi ∪ Bj).card ≤ Bi.card + Bj.card := Finset.card_union_le Bi Bj
      nlinarith
    have hreal : (W0.card : ℝ) ≤ ((W v i j).card : ℝ) +
        2 * ((Bi.card : ℝ) + (Bj.card : ℝ)) * (inst.m : ℝ) := by exact_mod_cast hcard_le
    have hw0 := hwalks v
    have hbi := hcol_not_mem i
    have hbj := hcol_not_mem j
    nlinarith
  have hW_pos : ∀ v i j, (0 : ℝ) < ((W v i j).card : ℝ) := fun v i j => by
    have hge := hW_card_ge v i j
    have hpos : (0 : ℝ) < (1 : ℝ) / 20 * ((inst.m : ℝ) ^ 2) := by positivity
    linarith
  -- Per-walk weight step `δ v i j`
  let δ : Fin inst.m → Fin inst.Q₀ → Fin inst.Q₀ → ℝ := fun v i j =>
    trans v i j / (2 * ((W v i j).card : ℝ))
  have hδ_le : ∀ v i j, δ v i j ≤ 10 * trans v i j / ((inst.m : ℝ) ^ 2) := fun v i j => by
    dsimp only [δ]
    have hdenom : (1 : ℝ) / 10 * ((inst.m : ℝ) ^ 2) ≤ 2 * ((W v i j).card : ℝ) := by
      have := hW_card_ge v i j; linarith
    have h1 : trans v i j / (2 * ((W v i j).card : ℝ)) ≤
        trans v i j / ((1 : ℝ) / 10 * ((inst.m : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (htrans_nn v i j) (by positivity) hdenom
    have heq : trans v i j / ((1 : ℝ) / 10 * ((inst.m : ℝ) ^ 2)) =
        10 * trans v i j / ((inst.m : ℝ) ^ 2) := by field_simp
    rwa [heq] at h1
  -- Per-walk signed delta on `(e, c)`
  let walkDelta : Fin inst.m → Fin inst.Q₀ → Fin inst.Q₀ → Fin inst.m × Fin inst.m →
      Sym2 (Fin inst.m) → Fin inst.Q₀ → ℝ := fun v i j xy e c =>
    ((if e = s(v, xy.1) then (1 : ℝ) else 0) +
     (if e = s(xy.2, v) then (1 : ℝ) else 0) -
     (if e = s(xy.1, xy.2) then (1 : ℝ) else 0)) *
    ((if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)) * δ v i j
  -- Total correction `Δw e c` and final weights `wFull e c`
  let Δw : Sym2 (Fin inst.m) → Fin inst.Q₀ → ℝ := fun e c =>
    ∑ v : Fin inst.m, ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
      ∑ xy ∈ W v i j, walkDelta v i j xy e c
  let wFull : Sym2 (Fin inst.m) → Fin inst.Q₀ → ℝ := fun e c => w₀ e c + Δw e c
  -- Property 1: `walkDelta` vanishes outside allowed triangles of `B₀`
  have hwalkDelta_zero_outside : ∀ v i j xy e c, xy ∈ W v i j →
      ¬ (AugEdge.real e ∈ B₀ ∧ c ∈ commP e) → walkDelta v i j xy e c = 0 := by
    intro v i j xy e c hxy hnot
    by_contra hne
    dsimp only [walkDelta] at hne
    have hδne : δ v i j ≠ 0 := fun h0 => hne (by simp [h0])
    have htne : trans v i j ≠ 0 := fun h0 => hδne (by simp [δ, h0])
    rcases htrans_mem v i j htne with ⟨hiv, hjv⟩
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rcases hxy with ⟨hvx, hxy_e, hyv, hix, hjx, hiy, hjy⟩
    have hc_ij : c = j ∨ c = i := by
      by_contra hnc; push Not at hnc; apply hne; simp [hnc.1, hnc.2]
    have he_tri : e = s(v, xy.1) ∨ e = s(xy.2, v) ∨ e = s(xy.1, xy.2) := by
      by_contra hne'; push Not at hne'; apply hne; simp [hne'.1, hne'.2.1, hne'.2.2]
    apply hnot
    rcases he_tri with rfl | rfl | rfl
    · refine ⟨hvx, ?_⟩; rw [hcommP_mk, Finset.mem_inter]
      rcases hc_ij with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    · refine ⟨hyv, ?_⟩; rw [hcommP_mk, Finset.mem_inter]
      rcases hc_ij with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    · refine ⟨hxy_e, ?_⟩; rw [hcommP_mk, Finset.mem_inter]
      rcases hc_ij with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hwFull_zero_outside : ∀ e c, ¬ (AugEdge.real e ∈ B₀ ∧ c ∈ commP e) → wFull e c = 0 := by
    intro e c hnot
    have h0 : w₀ e c = 0 := ite_eq_right hnot
    have hΔ : Δw e c = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun xy hxy =>
        hwalkDelta_zero_outside v i j xy e c hxy hnot
    dsimp only [wFull]; linarith
  -- Property 2: Real-edge sum of `Δw` is `0`
  have hΔw_real_sum : ∀ e : Sym2 (Fin inst.m), ∑ c : Fin inst.Q₀, Δw e c = 0 := by
    intro e
    dsimp only [Δw]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun xy _ => ?_
    dsimp only [walkDelta]
    have hfactor : ∑ c : Fin inst.Q₀,
        (((if e = s(v, xy.1) then (1 : ℝ) else 0) + (if e = s(xy.2, v) then 1 else 0) -
          (if e = s(xy.1, xy.2) then 1 else 0)) *
         ((if c = j then 1 else 0) - (if c = i then 1 else 0)) * δ v i j) =
        (((if e = s(v, xy.1) then (1 : ℝ) else 0) + (if e = s(xy.2, v) then 1 else 0) -
          (if e = s(xy.1, xy.2) then 1 else 0)) * δ v i j) *
        ∑ c : Fin inst.Q₀, ((if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hfactor, Finset.sum_sub_distrib]
    simp
  -- Property 3: Request sum of `Δw` at `(u, c)` equals `ρ u c`
  have hΔw_req_sum : ∀ u : Fin inst.m, ∀ c : Fin inst.Q₀,
      ∑ w : Fin inst.m, Δw s(u, w) c = ρ u c := by
    intro u c
    dsimp only [Δw]
    -- Pull `∑ w` inside to each fixed `(v, i, j, xy)`
    rw [Finset.sum_comm]
    have hinner : ∀ v : Fin inst.m,
        ∑ w : Fin inst.m, ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
          ∑ xy ∈ W v i j, walkDelta v i j xy s(u, w) c =
        if v = u then ρ u c else 0 := by
      intro v
      -- Swap `∑ w` inside `i, j, xy`
      calc ∑ w : Fin inst.m, ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
              ∑ xy ∈ W v i j, walkDelta v i j xy s(u, w) c
          = ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀, ∑ xy ∈ W v i j,
              ∑ w : Fin inst.m, walkDelta v i j xy s(u, w) c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact Finset.sum_comm
        _ = ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀, ∑ xy ∈ W v i j,
              (if v = u then (2 : ℝ) else 0) *
                ((if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)) * δ v i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun xy hxy => ?_
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
            have hne_vx : v ≠ xy.1 := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxy.1
            have hne_xy : xy.1 ≠ xy.2 := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxy.2.1
            have hne_yv : xy.2 ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxy.2.2.1
            -- Helper: for `a ≠ b`, `∑ w, (if s(u, w) = s(a, b) then 1 else 0) = if u = a ∨ u = b then 1 else 0`
            have hsum_edge : ∀ a b : Fin inst.m, a ≠ b →
                ∑ w : Fin inst.m, (if s(u, w) = s(a, b) then (1 : ℝ) else 0) =
                  if u = a ∨ u = b then 1 else 0 := by
              intro a b hab
              by_cases hua : u = a
              · subst hua
                rw [ite_eq_left (Or.inl rfl), Finset.sum_eq_single b]
                · simp
                · intro w _ hwb
                  have hne : s(u, w) ≠ s(u, b) := by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
                    · exact hwb rfl
                    · exact hab rfl
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ b) h
              · by_cases hub : u = b
                · subst hub
                  rw [ite_eq_left (Or.inr rfl), Finset.sum_eq_single a]
                  · simp [Sym2.eq_swap]
                  · intro w _ hwa
                    have hne : s(u, w) ≠ s(a, u) := by
                      intro h; rw [Sym2.eq_iff] at h
                      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                      · exact hua h1
                      · exact hwa rfl
                    simp [hne]
                  · intro h; exact absurd (Finset.mem_univ a) h
                · rw [ite_eq_right (by tauto)]
                  refine Finset.sum_eq_zero fun w _ => ?_
                  have hne : s(u, w) ≠ s(a, b) := by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hua h1
                    · exact hub h1
                  simp [hne]
            dsimp only [walkDelta]
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
              hsum_edge v xy.1 hne_vx, hsum_edge xy.2 v hne_yv, hsum_edge xy.1 xy.2 hne_xy]
            by_cases huv : v = u
            · subst huv
              simp [hne_vx, hne_yv.symm]
              ring
            · rw [ite_eq_right huv]
              by_cases hux : u = xy.1
              · subst hux; simp [hne_vx.symm, hne_xy]
              · by_cases huy : u = xy.2
                · subst huy; simp [hne_yv, hne_xy.symm]
                · simp [Ne.symm huv, hux, huy]
        _ = if v = u then ρ u c else 0 := by
            by_cases hvu : v = u
            · subst hvu
              simp only [↓reduceIte]
              have hxy_sum : ∀ i j : Fin inst.Q₀,
                  ∑ _xy ∈ W v i j, (2 : ℝ) *
                    ((if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)) * δ v i j =
                  ((if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)) * trans v i j := by
                intro i j
                rw [Finset.sum_const, nsmul_eq_mul]
                dsimp only [δ]
                have hpos := (hW_pos v i j).ne'
                field_simp [hpos]
              simp_rw [hxy_sum]
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have h1 : ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
                  (if c = j then (1 : ℝ) else 0) * trans v i j = ρpos v c := by
                calc ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
                        (if c = j then (1 : ℝ) else 0) * trans v i j
                    = ∑ i : Fin inst.Q₀, trans v i c := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.sum_eq_single c]
                      · simp
                      · intro j _ hj; simp [Ne.symm hj]
                      · intro h; exact absurd (Finset.mem_univ c) h
                  _ = ρpos v c := htrans_sum_i v c
              have h2 : ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
                  (if c = i then (1 : ℝ) else 0) * trans v i j = ρneg v c := by
                rw [Finset.sum_eq_single c]
                · simp only [↓reduceIte, one_mul]; exact htrans_sum_j v c
                · intro i _ hi; simp [Ne.symm hi]
                · intro h; exact absurd (Finset.mem_univ c) h
              rw [h1, h2, ← hρ_split v c]
            · simp [hvu]
    rw [Finset.sum_congr rfl fun v _ => hinner v]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ u) h
  -- Property 4: Entrywise bound `|Δw e c| ≤ 1200 * h / m` for every non-diagonal `e`
  have hΔw_abs : ∀ e : Sym2 (Fin inst.m), ¬ e.IsDiag → ∀ c : Fin inst.Q₀,
      |Δw e c| ≤ 1200 * h / (inst.m : ℝ) := by
    intro e hnd c
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      -- For fixed `v`, bound `|∑ i, ∑ j, ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c|`
      have hroot : ∀ v : Fin inst.m,
          |∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀, ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| ≤
            (if v = a ∨ v = b then (400 : ℝ) * h / (inst.m : ℝ)
             else (400 : ℝ) * h / ((inst.m : ℝ) ^ 2)) := by
        intro v
        -- For fixed `i, j`: bound `∑ xy ∈ W v i j, |walkDelta v i j xy s(a, b) c|`
        let hitCount : ℕ := if v = a ∨ v = b then 2 * inst.m else 2
        have hW_hit : ∀ i j,
            ((W v i j).filter fun xy =>
              s(a, b) = s(v, xy.1) ∨ s(a, b) = s(xy.2, v) ∨ s(a, b) = s(xy.1, xy.2)).card ≤
            hitCount := by
          intro i j
          by_cases hve : v = a ∨ v = b
          · simp only [hitCount, hve, ↓reduceIte]
            let other : Fin inst.m := if v = a then b else a
            have hsub : ((W v i j).filter fun xy =>
                s(a, b) = s(v, xy.1) ∨ s(a, b) = s(xy.2, v) ∨ s(a, b) = s(xy.1, xy.2)) ⊆
                (({other} : Finset (Fin inst.m)) ×ˢ (Finset.univ : Finset (Fin inst.m))) ∪
                ((Finset.univ : Finset (Fin inst.m)) ×ˢ ({other} : Finset (Fin inst.m))) := by
              intro ⟨x, y⟩ hxy
              simp only [Finset.mem_filter, W, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_product, Finset.mem_singleton, and_true, true_and] at hxy ⊢
              have hne_vx : v ≠ x := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxy.1.1
              have hne_yv : y ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxy.1.2.2.1
              rcases hve with hva | hvb
              · simp only [other, hva, ↓reduceIte]
                rcases hxy.2 with h1 | h2 | h3
                · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, hxb⟩ | ⟨_, hbv⟩
                  · left; exact hxb.symm
                  · exact absurd (hbv.trans hva) hab.symm
                · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨_, hbv⟩ | ⟨_, hby⟩
                  · exact absurd (hbv.trans hva) hab.symm
                  · right; exact hby.symm
                · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨hax, _⟩ | ⟨hay, _⟩
                  · exact absurd (hva.trans hax) hne_vx
                  · exact absurd (hay.symm.trans hva.symm) hne_yv
              · simp only [other, hvb, ite_eq_right hab.symm]
                rcases hxy.2 with h1 | h2 | h3
                · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨hav, _⟩ | ⟨hax, _⟩
                  · exact absurd (hav.trans hvb) hab
                  · left; exact hax.symm
                · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨hay, _⟩ | ⟨hav, _⟩
                  · right; exact hay.symm
                  · exact absurd (hav.trans hvb) hab
                · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨_, hby⟩ | ⟨_, hbx⟩
                  · exact absurd (hby.symm.trans hvb.symm) hne_yv
                  · exact absurd (hvb.trans hbx) hne_vx
            calc _ ≤ ((({other} : Finset (Fin inst.m)) ×ˢ (Finset.univ : Finset (Fin inst.m))) ∪
                    ((Finset.univ : Finset (Fin inst.m)) ×ˢ ({other} : Finset (Fin inst.m)))).card :=
                  Finset.card_le_card hsub
              _ ≤ (({other} : Finset (Fin inst.m)) ×ˢ (Finset.univ : Finset (Fin inst.m))).card +
                  ((Finset.univ : Finset (Fin inst.m)) ×ˢ ({other} : Finset (Fin inst.m))).card :=
                  Finset.card_union_le _ _
              _ = 2 * inst.m := by simp; omega
          · simp only [hitCount, hve, ↓reduceIte]
            have hsub : ((W v i j).filter fun xy =>
                s(a, b) = s(v, xy.1) ∨ s(a, b) = s(xy.2, v) ∨ s(a, b) = s(xy.1, xy.2)) ⊆
                {(a, b), (b, a)} := by
              intro ⟨x, y⟩ hxy
              simp only [Finset.mem_filter, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq] at hxy ⊢
              rcases hxy.2 with h1 | h2 | h3
              · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩
                · exact absurd (Or.inl h1a.symm) hve
                · exact absurd (Or.inr h1b.symm) hve
              · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨_, h2b⟩ | ⟨h2a, _⟩
                · exact absurd (Or.inr h2b.symm) hve
                · exact absurd (Or.inl h2a.symm) hve
              · rw [Sym2.eq_iff] at h3
                rcases h3 with ⟨hax, hby⟩ | ⟨hay, hbx⟩
                · left; exact ⟨hax.symm, hby.symm⟩
                · right; exact ⟨hbx.symm, hay.symm⟩
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_insert_le _ _).trans (by simp))
        -- Bound each `(i, j)` inner sum
        have hij_bound : ∀ i j : Fin inst.Q₀,
            |∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| ≤
              (hitCount : ℝ) * ((if c = j then (1 : ℝ) else 0) + (if c = i then (1 : ℝ) else 0)) *
                (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by
          intro i j
          let H := (W v i j).filter fun xy =>
            s(a, b) = s(v, xy.1) ∨ s(a, b) = s(xy.2, v) ∨ s(a, b) = s(xy.1, xy.2)
          have hzero : ∀ xy ∈ W v i j, xy ∉ H → walkDelta v i j xy s(a, b) c = 0 := by
            intro xy hxy hnH
            simp only [H, Finset.mem_filter, hxy, true_and, not_or] at hnH
            simp [walkDelta, hnH.1, hnH.2.1, hnH.2.2]
          have hsum_eq : ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c =
              ∑ xy ∈ H, walkDelta v i j xy s(a, b) c :=
            (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
          rw [hsum_eq]
          have hterm_abs : ∀ xy ∈ H, |walkDelta v i j xy s(a, b) c| ≤
              ((if c = j then (1 : ℝ) else 0) + (if c = i then (1 : ℝ) else 0)) *
                (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by
            intro xy hxy
            have hxyW : xy ∈ W v i j := (Finset.mem_filter.1 hxy).1
            simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hxyW
            have hne_vx : v ≠ xy.1 := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxyW.1
            have hne_xy : xy.1 ≠ xy.2 := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxyW.2.1
            have hne_yv : xy.2 ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ _ hxyW.2.2.1
            -- The 3 edges `s(v, xy.1), s(xy.2, v), s(xy.1, xy.2)` are pairwise distinct, so `|edgeCoeff| ≤ 1`!
            have hedg : |(if s(a, b) = s(v, xy.1) then (1 : ℝ) else 0) +
                (if s(a, b) = s(xy.2, v) then (1 : ℝ) else 0) -
                (if s(a, b) = s(xy.1, xy.2) then (1 : ℝ) else 0)| ≤ 1 := by
              have h12 : s(v, xy.1) ≠ s(xy.2, v) := by
                intro h; rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hne_yv h1.symm
                · exact hne_xy h2
              have h13 : s(v, xy.1) ≠ s(xy.1, xy.2) := by
                intro h; rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hne_vx h1
                · exact hne_yv h1.symm
              have h23 : s(xy.2, v) ≠ s(xy.1, xy.2) := by
                intro h; rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hne_xy h1.symm
                · exact hne_vx h2
              by_cases e1 : s(a, b) = s(v, xy.1)
              · rw [e1]; simp [h12, h13]
              · by_cases e2 : s(a, b) = s(xy.2, v)
                · rw [e2]; simp [h12.symm, h23]
                · by_cases e3 : s(a, b) = s(xy.1, xy.2)
                  · rw [e3]; simp [h13.symm, h23.symm]
                  · simp [e1, e2, e3]
            have hcol_abs : |(if c = j then (1 : ℝ) else 0) - (if c = i then (1 : ℝ) else 0)| ≤
                (if c = j then (1 : ℝ) else 0) + (if c = i then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have hδ_nn : 0 ≤ δ v i j :=
              div_nonneg (htrans_nn v i j) (mul_nonneg (by norm_num) (hW_pos v i j).le)
            dsimp only [walkDelta]
            rw [abs_mul, abs_mul, abs_of_nonneg hδ_nn]
            calc |((if s(a, b) = s(v, xy.1) then (1 : ℝ) else 0) +
                    (if s(a, b) = s(xy.2, v) then 1 else 0) -
                    (if s(a, b) = s(xy.1, xy.2) then 1 else 0))| *
                  |(if c = j then (1 : ℝ) else 0) - (if c = i then 1 else 0)| * δ v i j
                ≤ 1 * ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                    (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by
                  have hc_nn : 0 ≤ (if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0) := by
                    split_ifs <;> norm_num
                  have h1 : |((if s(a, b) = s(v, xy.1) then (1 : ℝ) else 0) +
                      (if s(a, b) = s(xy.2, v) then 1 else 0) -
                      (if s(a, b) = s(xy.1, xy.2) then 1 else 0))| *
                      |(if c = j then (1 : ℝ) else 0) - (if c = i then 1 else 0)| ≤
                      1 * ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) :=
                    mul_le_mul hedg hcol_abs (abs_nonneg _) zero_le_one
                  exact mul_le_mul h1 (hδ_le v i j) hδ_nn (by linarith)
              _ = ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                    (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by rw [one_mul]
          calc |∑ xy ∈ H, walkDelta v i j xy s(a, b) c|
              ≤ ∑ xy ∈ H, |walkDelta v i j xy s(a, b) c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _xy ∈ H, (((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                  (10 * trans v i j / ((inst.m : ℝ) ^ 2))) := Finset.sum_le_sum hterm_abs
            _ = (H.card : ℝ) * (((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                  (10 * trans v i j / ((inst.m : ℝ) ^ 2))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (hitCount : ℝ) * (((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                  (10 * trans v i j / ((inst.m : ℝ) ^ 2))) := by
                have hHc : (H.card : ℝ) ≤ (hitCount : ℝ) := by exact_mod_cast hW_hit i j
                have hrhs_nn : 0 ≤ ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                    (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by
                  have h1 : 0 ≤ (if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0) := by
                    split_ifs <;> norm_num
                  have h2 : 0 ≤ 10 * trans v i j / ((inst.m : ℝ) ^ 2) :=
                    div_nonneg (mul_nonneg (by norm_num) (htrans_nn v i j)) (sq_nonneg _)
                  exact mul_nonneg h1 h2
                exact mul_le_mul_of_nonneg_right hHc hrhs_nn
            _ = (hitCount : ℝ) * ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                  (10 * trans v i j / ((inst.m : ℝ) ^ 2)) := by ring
        -- Sum `hij_bound` over `i, j`
        have hsum_trans : ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
            ((if c = j then (1 : ℝ) else 0) + (if c = i then (1 : ℝ) else 0)) * trans v i j =
            |ρ v c| := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have h1 : ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
              (if c = j then (1 : ℝ) else 0) * trans v i j = ρpos v c := by
            calc _ = ∑ i : Fin inst.Q₀, trans v i c := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single c]
                  · simp
                  · intro j _ hj; simp [Ne.symm hj]
                  · intro h; exact absurd (Finset.mem_univ c) h
              _ = ρpos v c := htrans_sum_i v c
          have h2 : ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
              (if c = i then (1 : ℝ) else 0) * trans v i j = ρneg v c := by
            rw [Finset.sum_eq_single c]
            · simp only [↓reduceIte, one_mul]; exact htrans_sum_j v c
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ c) h
          rw [h1, h2, hρ_abs_eq]
        have htotal : |∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
            ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| ≤
            (hitCount : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) * (20 * h) := by
          calc |∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀, ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c|
              ≤ ∑ i : Fin inst.Q₀, |∑ j : Fin inst.Q₀, ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀, |∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
                  (hitCount : ℝ) * ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) *
                    (10 * trans v i j / ((inst.m : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij_bound i j
            _ = (hitCount : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) *
                  ∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
                    ((if c = j then (1 : ℝ) else 0) + (if c = i then 1 else 0)) * trans v i j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = (hitCount : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) * |ρ v c| := by rw [hsum_trans]
            _ ≤ (hitCount : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) * (20 * h) :=
                mul_le_mul_of_nonneg_left (hρ_abs v c) (by positivity)
        refine htotal.trans ?_
        by_cases hve : v = a ∨ v = b
        · simp only [hitCount, hve, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          have heq : (2 : ℝ) * (inst.m : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) * (20 * h) =
              400 * h / (inst.m : ℝ) := by field_simp [hm_pos.ne']; ring
          rw [heq]
        · simp only [hitCount, hve, ↓reduceIte, Nat.cast_ofNat]
          have heq : (2 : ℝ) * (10 / ((inst.m : ℝ) ^ 2)) * (20 * h) =
              400 * h / ((inst.m : ℝ) ^ 2) := by ring
          rw [heq]
      -- Sum `hroot` over all `v : Fin m`
      calc |Δw s(a, b) c|
          ≤ ∑ v : Fin inst.m, |∑ i : Fin inst.Q₀, ∑ j : Fin inst.Q₀,
              ∑ xy ∈ W v i j, walkDelta v i j xy s(a, b) c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin inst.m, (if v = a ∨ v = b then (400 : ℝ) * h / (inst.m : ℝ)
              else (400 : ℝ) * h / ((inst.m : ℝ) ^ 2)) := Finset.sum_le_sum fun v _ => hroot v
        _ ≤ ∑ v : Fin inst.m, ((if v = a then (400 : ℝ) * h / (inst.m : ℝ) else 0) +
              (if v = b then (400 : ℝ) * h / (inst.m : ℝ) else 0) +
              (400 : ℝ) * h / ((inst.m : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hnn1 : 0 ≤ (400 : ℝ) * h / (inst.m : ℝ) := by positivity
            have hnn2 : 0 ≤ (400 : ℝ) * h / ((inst.m : ℝ) ^ 2) := by positivity
            by_cases hva : v = a <;> by_cases hvb : v = b
            · rw [ite_eq_left (Or.inl hva), ite_eq_left hva, ite_eq_left hvb]; linarith
            · rw [ite_eq_left (Or.inl hva), ite_eq_left hva, ite_eq_right hvb]; linarith
            · rw [ite_eq_left (Or.inr hvb), ite_eq_right hva, ite_eq_left hvb]; linarith
            · rw [ite_eq_right (not_or.2 ⟨hva, hvb⟩), ite_eq_right hva, ite_eq_right hvb]; linarith
        _ = 1200 * h / (inst.m : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']; ring
  -- 3. Package final weights `w` on `{T // triEdges T ⊆ B₀}`
  refine ⟨fun T => wFull T.1.e T.1.c, ?_, ?_, ?_⟩
  · -- Nonnegativity: `w₀ ≥ 1 / (2 m)` and `|Δw| ≤ 1200 h / m ≤ 1 / (4 m)`
    intro ⟨T, hT⟩
    rcases (htri_mem T).1 hT with ⟨he, hc⟩
    have hw0_ge : 1 / (2 * (inst.m : ℝ)) ≤ w₀ T.e T.c := by
      simp only [w₀, he, hc, and_self, ↓reduceIte]
      rw [one_div]
      exact inv_anti₀ (hcommP_pos T.e) ((hcommP_le T.e).trans hQ_le)
    have hΔ := hΔw_abs T.e (hnd_B₀ T.e he) T.c
    rw [abs_le] at hΔ
    dsimp only [wFull]
    have hgap : 1200 * h / (inst.m : ℝ) ≤ 1 / (2 * (inst.m : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith
    linarith
  · -- Upper bound `w ≤ 7 / m`
    intro ⟨T, hT⟩
    rcases (htri_mem T).1 hT with ⟨he, hc⟩
    have hw0_le : w₀ T.e T.c ≤ 6 / (inst.m : ℝ) := by
      simp only [w₀, he, hc, and_self, ↓reduceIte]
      have hge : (1 : ℝ) / 6 * (inst.m : ℝ) ≤ ((commP T.e).card : ℝ) := by
        have := hcommP_ge T.e; nlinarith
      have h1 : ((commP T.e).card : ℝ)⁻¹ ≤ ((1 : ℝ) / 6 * (inst.m : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hge
      have heq : ((1 : ℝ) / 6 * (inst.m : ℝ))⁻¹ = 6 / (inst.m : ℝ) := by
        field_simp [hm_pos.ne']
      rwa [heq] at h1
    have hΔ := hΔw_abs T.e (hnd_B₀ T.e he) T.c
    rw [abs_le] at hΔ
    dsimp only [wFull]
    have hgap : 1200 * h / (inst.m : ℝ) ≤ 1 / (inst.m : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hsum7 : (6 : ℝ) / (inst.m : ℝ) + 1 / (inst.m : ℝ) = 7 / (inst.m : ℝ) := by ring
    linarith
  · -- Marginal sum = 1 on every `ae ∈ B₀`
    intro ae hae
    cases ae with
    | real e =>
      have hbij :
          ∑ T ∈ Finset.univ.filter (fun T : {T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀} =>
            AugEdge.real e ∈ triEdges T.1), wFull T.1.e T.1.c =
          ∑ c ∈ commP e, wFull e c := by
        refine Finset.sum_bij (fun T _ => T.1.c) ?_ ?_ ?_ ?_
        · intro ⟨T, hT⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triEdges_real] at hmem
          have hTc := ((htri_mem T).1 hT).2
          rwa [← hmem] at hTc
        · intro ⟨T₁, _⟩ h1 ⟨T₂, _⟩ h2 hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triEdges_real] at h1 h2
          apply Subtype.ext
          rcases T₁ with ⟨e₁, c₁⟩; rcases T₂ with ⟨e₂, c₂⟩
          dsimp at h1 h2 hc
          exact congrArg₂ AugTriangle.mk (h1.symm.trans h2) hc
        · intro c hc
          let T : AugTriangle inst.m inst.Q₀ := ⟨e, c⟩
          have hTB : triEdges T ⊆ B₀ := (htri_mem T).2 ⟨hae, hc⟩
          exact ⟨⟨T, hTB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_triEdges_real T e).2 rfl⟩, rfl⟩
        · intro ⟨T, _⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triEdges_real] at hmem
          rw [← hmem]
      rw [hbij]
      have hall : ∑ c ∈ commP e, wFull e c = ∑ c : Fin inst.Q₀, wFull e c :=
        Finset.sum_subset (Finset.subset_univ _) fun c _ hnc =>
          hwFull_zero_outside e c (fun h => hnc h.2)
      rw [hall]
      dsimp only [wFull]
      rw [Finset.sum_add_distrib, hw₀_real_sum e hae, hΔw_real_sum e, add_zero]
    | req v c =>
      have hcv : c ∈ P₀ v := Finset.mem_filter.2 ⟨Finset.mem_univ c, hae⟩
      let Nvc := Finset.univ.filter fun u : Fin inst.m => AugEdge.real s(v, u) ∈ B₀ ∧ c ∈ P₀ u
      have hbij :
          ∑ T ∈ Finset.univ.filter (fun T : {T : AugTriangle inst.m inst.Q₀ // triEdges T ⊆ B₀} =>
            AugEdge.req v c ∈ triEdges T.1), wFull T.1.e T.1.c =
          ∑ u ∈ Nvc, wFull s(v, u) c := by
        refine (Finset.sum_bij (fun u hu =>
          ⟨⟨s(v, u), c⟩, (htri_mem ⟨s(v, u), c⟩).2 ⟨(Finset.mem_filter.1 hu).2.1,
            by rw [hcommP_mk, Finset.mem_inter]; exact ⟨hcv, (Finset.mem_filter.1 hu).2.2⟩⟩⟩)
          ?_ ?_ ?_ ?_).symm
        · intro u _
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (mem_triEdges_req ⟨s(v, u), c⟩ v c).2 ⟨Sym2.mem_mk_left v u, rfl⟩⟩
        · intro u₁ h1 u₂ h2 heq
          simp only [Nvc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hsym : s(v, u₁) = s(v, u₂) := by
            have := congrArg (fun x => x.1.e) heq; exact this
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h⟩ | ⟨_, h2v⟩
          · exact h
          · have hne : v ≠ u₁ := by simpa [Sym2.mk_isDiag_iff] using hnd_B₀ s(v, u₁) h1.1
            exact absurd h2v.symm hne
        · intro ⟨T, hT⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triEdges_req] at hmem
          rcases hmem with ⟨hvT, hcT⟩
          rcases (htri_mem T).1 hT with ⟨heB, hcP⟩
          rcases Sym2.mem_iff_exists.1 hvT with ⟨u, hu⟩
          have hu_mem : u ∈ Nvc := by
            simp only [Nvc, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hu ▸ heB, ?_⟩
            rw [hu, hcommP_mk, Finset.mem_inter] at hcP
            exact hcT ▸ hcP.2
          refine ⟨u, hu_mem, ?_⟩
          apply Subtype.ext
          rcases T with ⟨e', c'⟩; dsimp only at hu hcT ⊢; rw [hu, hcT]
        · intro _ _; rfl
      rw [hbij]
      have hall : ∑ u ∈ Nvc, wFull s(v, u) c = ∑ u : Fin inst.m, wFull s(v, u) c :=
        Finset.sum_subset (Finset.subset_univ _) fun u _ hnu =>
          hwFull_zero_outside s(v, u) c (fun h => hnu (Finset.mem_filter.2 ⟨Finset.mem_univ u,
            h.1, by rw [hcommP_mk, Finset.mem_inter] at h; exact h.2.2⟩))
      rw [hall]
      dsimp only [wFull]
      rw [Finset.sum_add_distrib, hΔw_req_sum v c]
      change r₀ v c + ρ v c = 1
      simp [ρ, hcv]

end TCC4.M6
