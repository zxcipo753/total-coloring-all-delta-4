module

public import TCC4.Contracts
public import TCC4.M4_EarlyLLLAndReserve.ParamBounds
public import TCC4.M4_EarlyLLLAndReserve.ProbHelpers
public import TCC4.M4_EarlyLLLAndReserve.EarlyDefs

@[expose] public section

/-!
# Probabilistic Tail Bounds for the Early Phase (`EarlyTails`)

Proves the six core tail bounds on `earlyDist s`:
1. `early_tiny_prefix_tail`: small-cut tiny prospective weight `> b` (via `ExpJointTailStmt.1`).
2. `early_failMenu_weighted_tail`: stage-`t` weighted menu-failure tail (via Fubini + Chernoff).
3. `early_collided_weighted_tail`: stage-`t` weighted collision tail (via Fubini + `localConc_graph_deletion_tail`).
4. `early_failPrefix_weighted_tail`: static prefix mark tail (via `ExpJointTailStmt.1` single-anchor
   bound + `localConc_graph_deletion_tail`).
5. `early_large_col_tail` & `early_large_cross_tail`: large-cut stage-`t` column cap and truncated
   cross-pair tail (via Fubini + Chernoff).
6. `early_large_same_tail`: large-cut stage-`t` truncated same-stage pair tail (via Fubini +
   `localConc_det_V_tail`).
-/

namespace TCC4.M4

open scoped BigOperators Classical
open TCC4 TCC4.ProbTools

section StageFubini

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)

/-- Coordinates strictly preceding early stage `t`. -/
def earlierStages (t : Fin p.B) : Finset (Fin s.numEarly) :=
  Finset.univ.filter fun e : Fin s.numEarly => (st.earlyStage e).1 < t.1

lemma notMem_earlierStages_of_eq {t : Fin p.B} {e : Fin s.numEarly} (he : st.earlyStage e = t) :
    e ∉ earlierStages s st t := by
  simp [earlierStages, he]

/-- Fixed list seen by `e` (`st.earlyStage e = t`) given a prefix assignment `x` on `earlierStages s st t`. -/
noncomputable def fixedStageList (t : Fin p.B)
    (x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    (e : Fin s.numEarly) : Finset (Fin (p.mainN s.q)) :=
  earlyStageList s st (combine (earlierStages s st t) x (fun _ => 1)) e

lemma fixedStageList_nonempty {t : Fin p.B}
    (x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    (e : Fin s.numEarly) : (fixedStageList s st t x e).Nonempty :=
  earlyStageList_nonempty s st _ e

lemma earlyStageList_combine_eq {t : Fin p.B}
    (x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    (y : (k : {k // k ∉ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    {e : Fin s.numEarly} (he : st.earlyStage e = t) :
    earlyStageList s st (combine (earlierStages s st t) x y) e = fixedStageList s st t x e := by
  apply earlyStageList_dependsOn_earlier_stages s st e
  intro e' he'
  have he'm : e' ∈ earlierStages s st t := by
    simp only [earlierStages, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    rw [← he]; exact he'
  simp [combine, he'm]

lemma earlyRaw_combine_eq {t : Fin p.B}
    (x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    (y : (k : {k // k ∉ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)))
    {e : Fin s.numEarly} (he : st.earlyStage e = t) :
    earlyRaw s st (combine (earlierStages s st t) x y) e =
      firstInPerm (y ⟨e, notMem_earlierStages_of_eq s st he⟩)
        (fixedStageList s st t x e) (fixedStageList_nonempty s st x e) := by
  have hL := earlyStageList_combine_eq s st x y he
  have hnot := notMem_earlierStages_of_eq s st he
  have hy : (combine (earlierStages s st t) x y : EarlySpace s) e = y ⟨e, hnot⟩ := by
    simp [combine, hnot]
  unfold earlyRaw
  simp only [hy, hL]

/-- Standard Fubini reduction: if an event `E` has probability `≤ B` conditionally for every
assignment `x` on `earlierStages s st t`, then `(earlyDist s).probOf E ≤ B`. -/
lemma earlyDist_probOf_le_of_stage_cond (t : Fin p.B) (E : Set (EarlySpace s)) {B : ℝ}
    (hcond : ∀ x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)),
      (prodDist (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))).probOf
        {y | combine (earlierStages s st t) x y ∈ E} ≤ B) :
    (earlyDist s).probOf E ≤ B := by
  unfold earlyDist
  rw [prodDist_probOf_fubini (S := earlierStages s st t)]
  calc
    ∑ x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)),
        (prodDist (fun _ : {k // k ∈ earlierStages s st t} => permUniform (p.mainN s.q))).prob x *
        (prodDist (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))).probOf
          {y | combine (earlierStages s st t) x y ∈ E}
        ≤ ∑ x : (k : {k // k ∈ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q)),
            (prodDist (fun _ : {k // k ∈ earlierStages s st t} => permUniform (p.mainN s.q))).prob x * B :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcond x) (FinDist.nonneg _ _)
    _ = B := by rw [← Finset.sum_mul, FinDist.sum_eq_one, one_mul]

end StageFubini

/-! ### 1. Small-Cut Tiny Prospective Weight Tail -/

/-- For a small-cut block `i` and main color `c`, the prospective tiny menu weight exceeds `b`
with probability at most `(1 / 2) ^ (b * (log q)^2)`. -/
theorem early_tiny_prefix_tail (hExp : ExpJointTailStmt)
    {p : TCC4Params} (s : SiteSetup p)
    (hn_pos : 0 < p.mainN s.q) (hh : p.hstar ≤ p.mainN s.q)
    (hlog : 1 < Real.log (s.q : ℝ))
    (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)) :
    (earlyDist s).probOf {ω | TCC4Params.b <
      ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0} ≤
      ((1 : ℝ) / 2) ^ (TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2) := by
  classical
  let S : Finset (Fin s.numEarly) := tinyEarly s i
  let β : ℝ := (p.hstar : ℝ) / (p.mainN s.q : ℝ)
  let x : ℝ := (Real.log (s.q : ℝ))⁻¹ ^ 2
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.2 p.hstar_pos) (Nat.cast_pos.2 hn_pos)
  have hx_pos : 0 < x := by positivity
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have hmean_le : β * ∑ e ∈ S, s.blockWeight i (.inr e) ≤ (p.hstar : ℝ) * p.Dstar * p.K := by
    have hsum_le : ∑ e ∈ S, s.blockWeight i (.inr e) ≤ p.K * (s.q : ℝ) := by
      have h1 : ∑ e ∈ S, s.blockWeight i (.inr e) ≤ ∑ z : s.Site, s.blockWeight i z := by
        have hsub : S.image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
        rwa [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at h2
      have h2 := h1.trans (s.hweight_sum_sites i)
      exact h2.trans (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
    have hn_ge : (1 - p.r) * (s.q : ℝ) ≤ (p.mainN s.q : ℝ) := mainN_ge p s.q
    have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
      have : 0 < s.q := by have := s.hq_lo; omega
      exact_mod_cast this
    have h1r_pos : 0 < 1 - p.r := by linarith [p.r_lt_half]
    have hq_div : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := by
      unfold TCC4Params.Dstar
      rw [div_le_iff₀ (Nat.cast_pos.2 hn_pos)]
      calc
        (s.q : ℝ) = (1 - p.r)⁻¹ * ((1 - p.r) * (s.q : ℝ)) := by field_simp [h1r_pos.ne']
        _ ≤ (1 - p.r)⁻¹ * (p.mainN s.q : ℝ) := mul_le_mul_of_nonneg_left hn_ge (inv_pos.2 h1r_pos).le
    calc
      β * ∑ e ∈ S, s.blockWeight i (.inr e)
          ≤ ((p.hstar : ℝ) / (p.mainN s.q : ℝ)) * (p.K * (s.q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hβ_pos.le
      _ = (p.hstar : ℝ) * ((s.q : ℝ) / (p.mainN s.q : ℝ)) * p.K := by ring
      _ ≤ (p.hstar : ℝ) * p.Dstar * p.K := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq_div (Nat.cast_nonneg _)) p.K_pos.le
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e) :
      0 ≤ ∑ e ∈ S, s.blockWeight i (.inr e)) with hsum0 | hsum_pos
  · have hzero : ∀ ω, ∑ e ∈ S, (if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0) = 0 := by
      intro ω
      refine Finset.sum_eq_zero fun e he => ?_
      have hwe : s.blockWeight i (.inr e) = 0 :=
        le_antisymm (by linarith [Finset.single_le_sum (fun e' _ => s.hweight_nonneg i (.inr e')) he])
          (s.hweight_nonneg i (.inr e))
      simp [hwe]
    have hempty : {ω : EarlySpace s | TCC4Params.b <
        ∑ e ∈ S, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0} = ∅ := by
      ext ω; simp [hzero ω, hb_pos.le]
    rw [hempty, FinDist.probOf_empty]
    positivity
  · have hmean_pos : 0 < β * ∑ e ∈ S, s.blockWeight i (.inr e) := mul_pos hβ_pos hsum_pos
    have hratio : Real.exp 1 * (β * ∑ e ∈ S, s.blockWeight i (.inr e)) / TCC4Params.b ≤ (1 : ℝ) / 2 := by
      have h1 := early_prefix_tiny_ratio_lt p
      have h2 : Real.exp 1 * (β * ∑ e ∈ S, s.blockWeight i (.inr e)) / TCC4Params.b ≤
          Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) / TCC4Params.b := by
        gcongr
      linarith
    have hmean_lt : β * ∑ e ∈ S, s.blockWeight i (.inr e) < TCC4Params.b := by
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : Real.exp 1 * (β * ∑ e ∈ S, s.blockWeight i (.inr e)) ≤ TCC4Params.b / 2 := by
        rw [div_le_iff₀ hb_pos] at hratio; linarith
      nlinarith
    have hexp := hExp.1 (earlyDist s) S Set.univ
      (fun e => {ω : EarlySpace s | c ∈ earlyMenu s hh ω e})
      (fun e => s.blockWeight i (.inr e)) β x TCC4Params.b hβ_pos hx_pos hb_pos
      (fun e he => ⟨s.hweight_nonneg i (.inr e), (Finset.mem_filter.1 he).2.2.le⟩)
      (fun T _ => by
        simp only [Set.univ_inter, ↓reduceIte, mul_one]
        unfold earlyDist
        rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ T
          (fun e => {ω : EarlySpace s | c ∈ earlyMenu s hh ω e}) (fun e => {e})
          (fun e _ ω₁ ω₂ h => by
            have hω := h e (Finset.mem_singleton_self e)
            simp [earlyMenu, hω])
          (fun e₁ _ e₂ _ hne => Finset.disjoint_singleton.2 hne)]
        have hprob : ∀ e ∈ T,
            (prodDist (fun _ : Fin s.numEarly => permUniform (p.mainN s.q))).probOf
              {ω | c ∈ earlyMenu s hh ω e} = β := fun e _ => by
          simpa [earlyMenu, β] using
            (prodDist_probOf_coord (fun _ : Fin s.numEarly => permUniform (p.mainN s.q)) e
              {π | c ∈ menuOfPerm p.hstar hh π}).trans (menuOfPerm_mem_probOf hn_pos hh c)
        rw [Finset.prod_congr rfl hprob, Finset.prod_const])
      hmean_lt hmean_pos
    simp only [Set.univ_inter, ↓reduceIte, one_mul] at hexp
    have hexp_eq : TCC4Params.b / x = TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2 := by
      dsimp [x]; rw [inv_pow, div_inv_eq_mul]
    rw [hexp_eq] at hexp
    have hset_dec :
        {ω : EarlySpace s | TCC4Params.b <
          ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0} =
        {ω : EarlySpace s | TCC4Params.b <
          ∑ v ∈ S, @ite ℝ (ω ∈ {ω | c ∈ earlyMenu s hh ω v}) (Classical.propDecidable _)
            (s.blockWeight i (.inr v)) 0} := by
      ext ω
      have hs : (∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0) =
          ∑ v ∈ S, @ite ℝ (ω ∈ {ω | c ∈ earlyMenu s hh ω v}) (Classical.propDecidable _)
            (s.blockWeight i (.inr v)) 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hc : c ∈ earlyMenu s hh ω e <;> simp [hc]
      show (TCC4Params.b < ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0) ↔
        (TCC4Params.b < ∑ v ∈ S, @ite ℝ (ω ∈ {ω | c ∈ earlyMenu s hh ω v}) (Classical.propDecidable _)
          (s.blockWeight i (.inr v)) 0)
      rw [hs]
    rw [hset_dec]
    exact hexp.trans (Real.rpow_le_rpow (by positivity) hratio (by positivity))

/-! ### 2. Stage-`t` Menu-Failure Weighted Tail -/

/-- Stage-`t` weighted menu-failure count obeys an additive Chernoff upper tail. -/
theorem early_failMenu_weighted_tail
    {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hn_pos : 0 < p.mainN s.q) (hh : p.hstar ≤ p.mainN s.q)
    (t : Fin p.B) (S : Finset (Fin s.numEarly)) (w : Fin s.numEarly → ℝ) {W Δ : ℝ}
    (hSt : ∀ e ∈ S, st.earlyStage e = t)
    (hw : ∀ e ∈ S, 0 ≤ w e ∧ w e ≤ 1)
    (hW : ∑ e ∈ S, w e ≤ W) (hW0 : 0 ≤ W) (hΔ : 0 < Δ) :
    (earlyDist s).probOf {ω | (1 : ℝ) / 1000 * p.η * W + Δ ≤
      ∑ e ∈ S, if earlyFailMenu s st hh ω e then w e else 0} ≤
      Real.exp (- Δ ^ 2 / (2 * ((1 : ℝ) / 1000 * p.η * W) + Δ)) := by
  classical
  refine earlyDist_probOf_le_of_stage_cond s st t _ fun x => ?_
  let μge := prodDist (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
  let S' : Finset {k // k ∉ earlierStages s st t} :=
    S.attach.image fun e => ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
  let X : {k // k ∉ earlierStages s st t} →
      ((k : {k // k ∉ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q))) → ℝ :=
    fun k y => if Disjoint (menuOfPerm p.hstar hh (y k)) (fixedStageList s st t x k.1) then w k.1 else 0
  have hind : MutuallyIndepVars μge S' X :=
    MutuallyIndepVars.of_coords (fun _ => permUniform (p.mainN s.q)) S'
      (fun k π => if Disjoint (menuOfPerm p.hstar hh π) (fixedStageList s st t x k.1) then w k.1 else 0)
  have hsum_eq : ∀ y,
      (∑ e ∈ S, if earlyFailMenu s st hh (combine (earlierStages s st t) x y) e then w e else 0) =
      ∑ k ∈ S', X k y := by
    intro y
    rw [Finset.sum_image (by
      intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff := earlyFailMenu_iff_disjoint s st hh (combine (earlierStages s st t) x y) e.1
    have hL := earlyStageList_combine_eq s st x y (hSt e.1 e.2)
    have hnot := notMem_earlierStages_of_eq s st (hSt e.1 e.2)
    have hmenu : earlyMenu s hh (combine (earlierStages s st t) x y) e.1 =
        menuOfPerm p.hstar hh (y ⟨e.1, hnot⟩) := by
      simp [earlyMenu, combine, hnot]
    rw [hL, hmenu] at hiff
    dsimp [X]
    by_cases h : Disjoint (menuOfPerm p.hstar hh (y ⟨e.1, hnot⟩)) (fixedStageList s st t x e.1)
    · simp [h, hiff.2 h]
    · simp [h, mt hiff.1 h]
  have h0 : ∀ k ∈ S', ∀ y, 0 ≤ X k y := by
    intro k hk y
    rcases Finset.mem_image.1 hk with ⟨e, _, rfl⟩
    dsimp [X]; split_ifs <;> [exact (hw e.1 e.2).1; exact le_rfl]
  have h1 : ∀ k ∈ S', ∀ y, X k y ≤ 1 := by
    intro k hk y
    rcases Finset.mem_image.1 hk with ⟨e, _, rfl⟩
    dsimp [X]; split_ifs <;> [exact (hw e.1 e.2).2; exact zero_le_one]
  have hexp_le : ∑ k ∈ S', μge.expect (X k) ≤ (1 : ℝ) / 1000 * p.η * W := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    have hterm : ∀ e ∈ S.attach,
        μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩) ≤
          (1 : ℝ) / 1000 * p.η * w e.1 := by
      intro e _
      dsimp [X, μge]
      rw [prodDist_expect_coord (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
        ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
        (fun π => if Disjoint (menuOfPerm p.hstar hh π) (fixedStageList s st t x e.1) then w e.1 else 0)]
      have hrew : (fun π : Equiv.Perm (Fin (p.mainN s.q)) =>
          if Disjoint (menuOfPerm p.hstar hh π) (fixedStageList s st t x e.1) then w e.1 else 0) =
          fun π => w e.1 * FinDist.ind {π' | Disjoint (menuOfPerm p.hstar hh π') (fixedStageList s st t x e.1)} π := by
        ext π
        by_cases h : Disjoint (menuOfPerm p.hstar hh π) (fixedStageList s st t x e.1) <;>
          simp [FinDist.ind, h]
      rw [hrew, FinDist.expect_const_mul, FinDist.expect_ind]
      have hdisj := menuOfPerm_disjoint_probOf_le hn_pos (fixedStageList s st t x e.1) p.hstar hh
      have hLge := earlyStageList_card_ge s st (combine (earlierStages s st t) x (fun _ => 1)) e.1
      have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
        have : 0 < s.q := by have := s.hq_lo; omega
        exact_mod_cast this
      have hfrac : (59998 : ℝ) / 100000 ≤ ((fixedStageList s st t x e.1).card : ℝ) / (p.mainN s.q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.2 hn_pos)]
        have hn_le := mainN_le p s.q
        dsimp [fixedStageList]
        nlinarith
      have hpow : (1 - ((fixedStageList s st t x e.1).card : ℝ) / (p.mainN s.q : ℝ)) ^ p.hstar ≤
          ((1 : ℝ) - (59998 : ℝ) / 100000) ^ p.hstar := by
        apply pow_le_pow_left₀
        · have hle_n : ((fixedStageList s st t x e.1).card : ℝ) ≤ (p.mainN s.q : ℝ) := by
            exact_mod_cast (show (fixedStageList s st t x e.1).card ≤ p.mainN s.q by
              simpa using Finset.card_le_univ (fixedStageList s st t x e.1))
          have : ((fixedStageList s st t x e.1).card : ℝ) / (p.mainN s.q : ℝ) ≤ 1 :=
            (div_le_one (Nat.cast_pos.2 hn_pos)).2 hle_n
          linarith
        · linarith
      have hfail := hdisj.trans (hpow.trans (early_menu_fail_lt p).le)
      calc
        w e.1 * (permUniform (p.mainN s.q)).probOf
            {π' | Disjoint (menuOfPerm p.hstar hh π') (fixedStageList s st t x e.1)}
            ≤ w e.1 * ((1 : ℝ) / 1000 * p.η) :=
          mul_le_mul_of_nonneg_left hfail (hw e.1 e.2).1
        _ = (1 : ℝ) / 1000 * p.η * w e.1 := by ring
    calc
      ∑ e ∈ S.attach, μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩)
          ≤ ∑ e ∈ S.attach, (1 : ℝ) / 1000 * p.η * w e.1 := Finset.sum_le_sum hterm
      _ = (1 : ℝ) / 1000 * p.η * ∑ e ∈ S, w e := by
        rw [← Finset.mul_sum, Finset.sum_attach S w]
      _ ≤ (1 : ℝ) / 1000 * p.η * W :=
        mul_le_mul_of_nonneg_left hW (by positivity [p.η_pos])
  have hset : {y | combine (earlierStages s st t) x y ∈ {ω : EarlySpace s |
      (1 : ℝ) / 1000 * p.η * W + Δ ≤ ∑ e ∈ S, if earlyFailMenu s st hh ω e then w e else 0}} =
      {y | (1 : ℝ) / 1000 * p.η * W + Δ ≤ ∑ k ∈ S', X k y} := by
    ext y; simp only [Set.mem_ofPred_eq, hsum_eq y]
  rw [hset]
  exact chernoff_upper_add_le μge S' hind h0 h1 hexp_le (by positivity [p.η_pos, hW0]) hΔ

/-! ### 3. Stage-`t` Collision Weighted Tail -/

/-- Stage-`t` weighted collision count concentrates via `localConc_graph_deletion_tail`. -/
theorem early_collided_weighted_tail (hLoc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cmom : ℝ, 0 < Cmom ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
        (t : Fin p.B) (S : Finset (Fin s.numEarly)) (w : Fin s.numEarly → ℝ) {W tdev : ℝ},
        (∀ e ∈ S, st.earlyStage e = t) →
        (∀ e ∈ S, 0 ≤ w e ∧ w e ≤ 1) →
        ∑ e ∈ S, w e ≤ W → 0 ≤ W → 0 < tdev →
        (p.D_e / (p.B : ℝ) + 1 / Real.log (s.q : ℝ)) / ((599985 : ℝ) / 1000000) ≤
          (4 : ℝ) / 10000 * p.η →
        (earlyDist s).probOf {ω | (4 : ℝ) / 10000 * p.η * W + tdev ≤
          ∑ e ∈ S, if earlyCollided s st ω e then w e else 0} ≤
          Cmom * (W * 27) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) := by
  obtain ⟨Cmom, hCmom, hTail⟩ := localConc_graph_deletion_tail hLoc m
  refine ⟨Cmom, hCmom, fun {p} s st t S w W tdev hSt hw hW hW0 htdev hrate => ?_⟩
  classical
  refine earlyDist_probOf_le_of_stage_cond s st t _ fun x => ?_
  let ι := {k : Fin s.numEarly // k ∉ earlierStages s st t}
  let ν : ∀ _ : ι, FinDist (Equiv.Perm (Fin (p.mainN s.q))) :=
    fun _ => permUniform (p.mainN s.q)
  let μge := prodDist ν
  let S' : Finset ι := S.attach.image fun e => ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
  let rawOf : ∀ k : ι, Equiv.Perm (Fin (p.mainN s.q)) → Fin (p.mainN s.q) :=
    fun k π => firstInPerm π (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1)
  let relPair : ∀ k₁ k₂ : ι, Equiv.Perm (Fin (p.mainN s.q)) → Equiv.Perm (Fin (p.mainN s.q)) → Prop :=
    fun k₁ k₂ π₁ π₂ =>
      st.earlyStage k₁.1 = t ∧ st.earlyStage k₂.1 = t ∧
      s.H.Adj (.inr k₁.1) (.inr k₂.1) ∧ rawOf k₁ π₁ = rawOf k₂ π₂
  let Y : (∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))) → ℝ := fun y =>
    ∑ k ∈ S', if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0
  let Ydel : ι → (∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))) → ℝ := fun k₀ y =>
    ∑ k ∈ S'.erase k₀, if ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y k) (y k') then w k.1 else 0
  -- Check `Y y` matches `∑ e ∈ S, if earlyCollided (combine x y) e then w e else 0`
  have hY_eq : ∀ y,
      (∑ e ∈ S, if earlyCollided s st (combine (earlierStages s st t) x y) e then w e else 0) =
      Y y := by
    intro y
    dsimp [Y]
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hiff : earlyCollided s st (combine (earlierStages s st t) x y) e.1 ↔
        ∃ k' : ι, relPair ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩ k'
          (y ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩) (y k') := by
      unfold earlyCollided
      constructor
      · rintro ⟨e', hst', hadj, hraw⟩
        have hst'_t : st.earlyStage e' = t := hst'.trans (hSt e.1 e.2)
        refine ⟨⟨e', notMem_earlierStages_of_eq s st hst'_t⟩, hSt e.1 e.2, hst'_t, hadj, ?_⟩
        have hr1 := earlyRaw_combine_eq s st x y (hSt e.1 e.2)
        have hr2 := earlyRaw_combine_eq s st x y hst'_t
        dsimp [rawOf]
        rw [← hr1, ← hr2, hraw]
      · rintro ⟨k', _, hst'_t, hadj, hraw⟩
        refine ⟨k'.1, hst'_t.trans (hSt e.1 e.2).symm, hadj, ?_⟩
        have hr1 := earlyRaw_combine_eq s st x y (hSt e.1 e.2)
        have hr2 := earlyRaw_combine_eq s st x y hst'_t
        rw [hr1, hr2]
        exact hraw.symm
    by_cases hc : ∃ k' : ι, relPair ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩ k'
        (y ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩) (y k')
    · simp [hc, hiff.2 hc]
    · simp [hc, mt hiff.1 hc]
  -- Row-sum bound `≤ (4 / 10000) * p.η ≤ 2`
  have hrow_tight : ∀ (k : ι) (a : Equiv.Perm (Fin (p.mainN s.q))),
      ∑ k' ∈ Finset.univ.erase k, (ν k').probOf {b | relPair k k' a b} ≤
        (4 : ℝ) / 10000 * p.η := by
    intro k a
    by_cases hkt : st.earlyStage k.1 = t
    · let Nt : Finset ι := Finset.univ.filter fun k' : ι =>
        st.earlyStage k'.1 = t ∧ s.H.Adj (.inr k.1) (.inr k'.1)
      have hterm : ∀ k' ∈ Finset.univ.erase k,
          (ν k').probOf {b | relPair k k' a b} ≤
            if k' ∈ Nt then ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ else 0 := by
        intro k' _
        by_cases hm : k' ∈ Nt
        · simp only [hm, ↓reduceIte]
          have hsub : {b | relPair k k' a b} ⊆ {b | rawOf k' b = rawOf k a} :=
            fun b hb => hb.2.2.2.symm
          have hp1 := ((ν k').probOf_mono hsub).trans (firstInPerm_probOf_le _ _ (rawOf k a))
          have hLge := earlyStageList_card_ge s st (combine (earlierStages s st t) x (fun _ => 1)) k'.1
          have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
            have : 0 < s.q := by have := s.hq_lo; omega
            exact_mod_cast this
          exact hp1.trans (inv_anti₀ (by positivity) hLge)
        · simp only [hm, ↓reduceIte]
          have hemp : {b | relPair k k' a b} = ∅ := by
            ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hr
            exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.2.1, hr.2.2.1⟩)
          rw [hemp, FinDist.probOf_empty]
      have hNt_card : (Nt.card : ℝ) ≤ p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) := by
        have hle : Nt.card ≤ (Finset.univ.filter fun e' : Fin s.numEarly =>
            s.H.Adj (.inr k.1) (.inr e') ∧ st.earlyStage e' = t).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro k' hk'
            have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hk')).2
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.2, h1.1⟩)
          · intro a _ b _ h; exact Subtype.ext h
        exact (Nat.cast_le.2 hle).trans (st.hearly_stage_deg k.1 t)
      have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
        have : 0 < s.q := by have := s.hq_lo; omega
        exact_mod_cast this
      calc
        ∑ k' ∈ Finset.univ.erase k, (ν k').probOf {b | relPair k k' a b}
            ≤ ∑ k' ∈ Finset.univ.erase k,
                if k' ∈ Nt then ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ else 0 :=
          Finset.sum_le_sum hterm
        _ ≤ ∑ k' : ι, if k' ∈ Nt then ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun k' => by split_ifs <;> positivity
        _ = (Nt.card : ℝ) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
        _ ≤ (p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)) /
              ((599985 : ℝ) / 1000000 * (s.q : ℝ)) :=
          div_le_div_of_nonneg_right hNt_card (by positivity)
        _ = (p.D_e / (p.B : ℝ) + 1 / Real.log (s.q : ℝ)) / ((599985 : ℝ) / 1000000) := by
          field_simp [hq_pos.ne']
        _ ≤ (4 : ℝ) / 10000 * p.η := hrate
    · have h0 : ∀ k' ∈ Finset.univ.erase k, (ν k').probOf {b | relPair k k' a b} = 0 := by
        intro k' _
        have hemp : {b | relPair k k' a b} = ∅ := by
          ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hr; exact hkt hr.1
        rw [hemp, FinDist.probOf_empty]
      rw [Finset.sum_eq_zero h0]
      positivity [p.η_pos]
  have hrow_two : ∀ (k : ι) (a : Equiv.Perm (Fin (p.mainN s.q))),
      ∑ k' ∈ Finset.univ.erase k, (ν k').probOf {b | relPair k k' a b} ≤ 2 := fun k a =>
    (hrow_tight k a).trans (by linarith [η_le p])
  -- Bound `μge.expect Y ≤ (4 / 10000) * p.η * W`
  have hEY_le : μge.expect Y ≤ (4 : ℝ) / 10000 * p.η * W := by
    dsimp [Y]
    rw [μge.expect_sum]
    have hterm : ∀ k ∈ S',
        μge.expect (fun y => if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0) ≤
          (4 : ℝ) / 10000 * p.η * w k.1 := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨e, _, rfl⟩
      let k₀ : ι := ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
      have hrew : (fun y : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) =>
            if ∃ k' : ι, relPair k₀ k' (y k₀) (y k') then w e.1 else 0) =
          fun y => w e.1 * FinDist.ind {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) | ∃ k' : ι,
            relPair k₀ k' (y' k₀) (y' k')} y := by
        ext y; by_cases h : ∃ k' : ι, relPair k₀ k' (y k₀) (y k') <;> simp [FinDist.ind, h]
      rw [hrew, μge.expect_const_mul, μge.expect_ind]
      have hprob_le : μge.probOf {y' | ∃ k' : ι, relPair k₀ k' (y' k₀) (y' k')} ≤
          (4 : ℝ) / 10000 * p.η := by
        have hsub : {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
              ∃ k' : ι, relPair k₀ k' (y' k₀) (y' k')} ⊆
            ⋃ k' ∈ Finset.univ.erase k₀, {y' | relPair k₀ k' (y' k₀) (y' k')} := by
          intro y' ⟨k', hk'⟩
          have hne : k' ≠ k₀ := by
            intro heq
            rw [heq] at hk'
            exact s.H.loopless.irrefl (.inr k₀.1) hk'.2.2.1
          exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) hk'
        refine (μge.probOf_mono hsub).trans ((μge.probOf_biUnion_le _ _).trans ?_)
        -- Evaluate each pair probability via `prodDist_expect_split_one ν k₀`
        have hpair : ∀ k' ∈ Finset.univ.erase k₀,
            μge.probOf {y' | relPair k₀ k' (y' k₀) (y' k')} =
              ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν k₀).prob a * (ν k').probOf {b | relPair k₀ k' a b} := by
          intro k' hk'
          have hne : k' ≠ k₀ := (Finset.mem_erase.1 hk').1
          rw [← μge.expect_ind, prodDist_expect_split_one ν k₀]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          have heq_f : (fun z : (j : {j // j ≠ k₀}) → Equiv.Perm (Fin (p.mainN s.q)) =>
              FinDist.ind {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) | relPair k₀ k' (y' k₀) (y' k')}
                (insertCoord k₀ a z)) =
              fun z => FinDist.ind {b | relPair k₀ k' a b} (z ⟨k', hne⟩) := by
            ext z
            have h1 : (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₀ a z) k₀ = a := by
              simp [insertCoord]
            have h2 : (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₀ a z) k' = z ⟨k', hne⟩ := by
              simp [insertCoord, hne]
            unfold FinDist.ind
            have hiff : insertCoord k₀ a z ∈ {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
                  relPair k₀ k' (y' k₀) (y' k')} ↔
                z ⟨k', hne⟩ ∈ {b | relPair k₀ k' a b} := by
              show relPair k₀ k'
                (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₀ a z k₀)
                (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₀ a z k') ↔
                relPair k₀ k' a (z ⟨k', hne⟩)
              rw [h1, h2]
            by_cases hr : z ⟨k', hne⟩ ∈ {b | relPair k₀ k' a b}
            · simp [hr, hiff.2 hr]
            · simp [hr, mt hiff.1 hr]
          rw [heq_f, prodDist_expect_coord (fun j : {j // j ≠ k₀} => ν j.1) ⟨k', hne⟩
            (FinDist.ind {b | relPair k₀ k' a b}), FinDist.expect_ind]
        rw [Finset.sum_congr rfl hpair, Finset.sum_comm]
        calc
          ∑ a : Equiv.Perm (Fin (p.mainN s.q)),
              ∑ k' ∈ Finset.univ.erase k₀, (ν k₀).prob a * (ν k').probOf {b | relPair k₀ k' a b}
              = ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν k₀).prob a *
                  ∑ k' ∈ Finset.univ.erase k₀, (ν k').probOf {b | relPair k₀ k' a b} := by
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν k₀).prob a * ((4 : ℝ) / 10000 * p.η) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_tight k₀ a) ((ν k₀).nonneg a)
          _ = (4 : ℝ) / 10000 * p.η := by rw [← Finset.sum_mul, (ν k₀).sum_eq_one, one_mul]
      calc
        w e.1 * μge.probOf {y' | ∃ k' : ι, relPair k₀ k' (y' k₀) (y' k')}
            ≤ w e.1 * ((4 : ℝ) / 10000 * p.η) := mul_le_mul_of_nonneg_left hprob_le (hw e.1 e.2).1
        _ = (4 : ℝ) / 10000 * p.η * w e.1 := by ring
    calc
      ∑ k ∈ S', μge.expect (fun y => if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0)
          ≤ ∑ k ∈ S', (4 : ℝ) / 10000 * p.η * w k.1 := Finset.sum_le_sum hterm
      _ = (4 : ℝ) / 10000 * p.η * ∑ k ∈ S', w k.1 := (Finset.mul_sum _ _ _).symm
      _ = (4 : ℝ) / 10000 * p.η * ∑ e ∈ S, w e := by
        congr 1
        rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
          Finset.sum_attach S w]
      _ ≤ (4 : ℝ) / 10000 * p.η * W := mul_le_mul_of_nonneg_left hW (by positivity [p.η_pos])
  -- Verify `localConc_graph_deletion_tail` hypotheses
  have hS'_w : ∀ k ∈ S', 0 ≤ w k.1 ∧ w k.1 ≤ 1 := by
    intro k hk; rcases Finset.mem_image.1 hk with ⟨e, _, rfl⟩; exact hw e.1 e.2
  have hS'_W : ∑ k ∈ S', w k.1 ≤ W := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
      Finset.sum_attach S w]
    exact hW
  have hdel : ∀ k₀ (y₁ y₂ : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))),
      (∀ k, k ≠ k₀ → y₁ k = y₂ k) → Ydel k₀ y₁ = Ydel k₀ y₂ := by
    intro k₀ y₁ y₂ hagree
    dsimp [Ydel]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.1 hk).1
    have hiff : (∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y₁ k) (y₁ k')) ↔
        (∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y₂ k) (y₂ k')) := by
      refine exists_congr fun k' => and_congr_right fun hk' => ?_
      have hk'_ne : k' ≠ k₀ := (Finset.mem_erase.1 hk').1
      rw [hagree k hk_ne, hagree k' hk'_ne]
    by_cases h : ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y₁ k) (y₁ k')
    · simp only [h, hiff.1 h, ↓reduceIte]
    · simp only [h, mt hiff.2 h, ↓reduceIte]
  have hsymm : ∀ k₁ k₂ a b, relPair k₁ k₂ a b ↔ relPair k₂ k₁ b a := by
    intro k₁ k₂ a b
    dsimp [relPair]
    constructor
    · rintro ⟨h1, h2, hadj, heq⟩; exact ⟨h2, h1, hadj.symm, heq.symm⟩
    · rintro ⟨h1, h2, hadj, heq⟩; exact ⟨h2, h1, hadj.symm, heq.symm⟩
  have hosc : ∀ k₀ y,
      |Y y - Ydel k₀ y| ≤
        (if k₀ ∈ S' then w k₀.1 else 0) +
          ∑ k ∈ S'.erase k₀, if relPair k₀ k (y k₀) (y k) then w k.1 else 0 := by
    intro k₀ y
    have hY_split : Y y =
        (if k₀ ∈ S' then (if ∃ k' : ι, relPair k₀ k' (y k₀) (y k') then w k₀.1 else 0) else 0) +
        ∑ k ∈ S'.erase k₀, if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0 := by
      by_cases hm : k₀ ∈ S'
      · simp only [hm, ↓reduceIte, Y]
        exact (Finset.add_sum_erase S' _ hm).symm
      · simp only [hm, ↓reduceIte, zero_add, Y, Finset.erase_eq_of_notMem hm]
    have hdiff_nn : 0 ≤ Y y - Ydel k₀ y := by
      rw [hY_split]
      dsimp [Ydel]
      have hhead : 0 ≤ (if k₀ ∈ S' then (if ∃ k' : ι, relPair k₀ k' (y k₀) (y k') then w k₀.1 else 0) else 0) := by
        split_ifs with h1 h2
        · exact (hS'_w k₀ h1).1
        · exact le_rfl
        · exact le_rfl
      have hrest : ∑ k ∈ S'.erase k₀, (if ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y k) (y k') then w k.1 else 0) ≤
          ∑ k ∈ S'.erase k₀, (if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · rcases h1 with ⟨k', _, hr⟩; exact absurd ⟨k', hr⟩ h2
        · exact (hS'_w k (Finset.mem_of_mem_erase hk)).1
        · exact le_rfl
      linarith
    rw [abs_of_nonneg hdiff_nn, hY_split]
    dsimp [Ydel]
    have hhead_le : (if k₀ ∈ S' then (if ∃ k' : ι, relPair k₀ k' (y k₀) (y k') then w k₀.1 else 0) else 0) ≤
        if k₀ ∈ S' then w k₀.1 else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (hS'_w k₀ h1).1
      · exact le_rfl
    have hrest_le :
        (∑ k ∈ S'.erase k₀, if ∃ k' : ι, relPair k k' (y k) (y k') then w k.1 else 0) -
        (∑ k ∈ S'.erase k₀, if ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y k) (y k') then w k.1 else 0) ≤
        ∑ k ∈ S'.erase k₀, if relPair k₀ k (y k₀) (y k) then w k.1 else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hwk := (hS'_w k (Finset.mem_of_mem_erase hk)).1
      by_cases h2 : ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y k) (y k')
      · rcases h2 with ⟨k', hk', hr⟩
        have h1 : ∃ k' : ι, relPair k k' (y k) (y k') := ⟨k', hr⟩
        simp only [h1, ↓reduceIte, show ∃ k' ∈ Finset.univ.erase k₀, relPair k k' (y k) (y k') from ⟨k', hk', hr⟩, sub_self]
        split_ifs <;> [exact hwk; exact le_rfl]
      · by_cases h1 : ∃ k' : ι, relPair k k' (y k) (y k')
        · rcases h1 with ⟨k', hr⟩
          have hk'eq : k' = k₀ := by
            by_contra hne
            exact h2 ⟨k', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, hr⟩
          subst hk'eq
          have hr_symm : relPair k' k (y k') (y k) := (hsymm k k' (y k) (y k')).1 hr
          simp only [show ∃ k'' : ι, relPair k k'' (y k) (y k'') from ⟨k', hr⟩, h2, hr_symm, ↓reduceIte, sub_zero, le_refl]
        · simp only [h1, h2, ↓reduceIte, sub_self]
          split_ifs <;> [exact hwk; exact le_rfl]
    linarith
  have hsub : {y | combine (earlierStages s st t) x y ∈ {ω : EarlySpace s |
        (4 : ℝ) / 10000 * p.η * W + tdev ≤ ∑ e ∈ S, if earlyCollided s st ω e then w e else 0}} ⊆
      {y | tdev ≤ |Y y - μge.expect Y|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, hY_eq y] at hy ⊢
    have h1 : tdev ≤ Y y - μge.expect Y := by linarith
    exact h1.trans (le_abs_self _)
  have htail := hTail ν S' (fun k => w k.1) Y Ydel relPair (W := W) (M := 2) (tdev := tdev)
    hS'_w hS'_W hW0 (by norm_num) htdev hdel hsymm hrow_two (fun k₀ y =>
      (hosc k₀ y).trans_eq (by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : relPair k₀ k (y k₀) (y k) <;> simp [h]))
  have h27 : (1 + (2 : ℝ)) ^ 3 = 27 := by norm_num
  rw [h27] at htail
  exact (μge.probOf_mono hsub).trans htail

/-! ### 4. Static Prefix Single-Anchor Expectation & Weighted Tail -/

/-- Single-anchor prefix mark probability `< 0.001 * p.η`. -/
lemma earlyFailPrefix_probOf_lt (hExp : ExpJointTailStmt)
    {p : TCC4Params} (s : SiteSetup p)
    (hn_pos : 0 < p.mainN s.q) (hh : p.hstar ≤ p.mainN s.q)
    (e : Fin s.numEarly) :
    (earlyDist s).probOf {ω | earlyFailPrefix s hh ω e} < (1 : ℝ) / 1000 * p.η := by
  classical
  -- Split off coordinate `e` (its menu is independent of all other coordinates `e' ≠ e`!)
  let ν : ∀ _ : Fin s.numEarly, FinDist (Equiv.Perm (Fin (p.mainN s.q))) :=
    fun _ => permUniform (p.mainN s.q)
  unfold earlyDist
  rw [← (prodDist ν).expect_ind, prodDist_expect_split_one ν e]
  have hcond : ∀ a : Equiv.Perm (Fin (p.mainN s.q)),
      (prodDist (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q))).probOf
        {y | earlyFailPrefix s hh (insertCoord e a y) e} ≤
        (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b := by
    intro a
    let μrest := prodDist (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q))
    let Btouch : Finset (Fin s.numBlocks) :=
      Finset.univ.filter fun i : Fin s.numBlocks => s.cutRatio i < TCC4Params.κ ∧ e ∈ nontinyEarly s i
    let M_a : Finset (Fin (p.mainN s.q)) := menuOfPerm p.hstar hh a
    have hsub : {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) |
          earlyFailPrefix s hh (insertCoord e a y) e} ⊆
        ⋃ i ∈ Btouch, ⋃ c ∈ M_a,
          {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) | 28 * TCC4Params.b <
            ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
              if c ∈ menuOfPerm p.hstar hh
                (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
              then s.blockWeight i (.inr e') else 0} := by
      intro y hy
      rcases hy with ⟨i, c, hsmall, heN, hcM, hgt⟩
      have hce : c ∈ M_a := by
        simpa [M_a, earlyMenu, insertCoord] using hcM
      refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsmall, heN⟩) ?_
      refine Set.mem_biUnion hce ?_
      change 28 * TCC4Params.b < _
      -- Split `weightLe s i e' e` into `e' = e` (weight `≤ b`) and `weightLt s i e' e`!
      let Afull := (nontinyEarly s i).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh (insertCoord e a y) e')
      let Altp := (nontinyEarly s i).filter (fun e' => weightLt s i e' e ∧ c ∈ earlyMenu s hh (insertCoord e a y) e')
      have hsub_full : Afull ⊆ insert e Altp := by
        intro e' he'
        rcases Finset.mem_filter.1 he' with ⟨he'N, hle, hc'⟩
        rcases hle with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨he'N, hlt, hc'⟩)
      have hsum_le : ∑ e' ∈ Afull, s.blockWeight i (.inr e') ≤
          s.blockWeight i (.inr e) + ∑ e' ∈ Altp, s.blockWeight i (.inr e') := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_full
          fun e' _ _ => s.hweight_nonneg i (.inr e')
        have he_not : e ∉ Altp := by
          intro hm
          have hlt := (Finset.mem_filter.1 hm).2.1
          rcases hlt with h1 | ⟨_, h2⟩ <;> [exact lt_irrefl _ h1; exact lt_irrefl _ h2]
        rwa [Finset.sum_insert he_not] at h1
      have hwb : s.blockWeight i (.inr e) ≤ TCC4Params.b := (Finset.mem_filter.1 heN).2.2
      have hAltp_eq : ∑ e' ∈ Altp, s.blockWeight i (.inr e') =
          ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
            if c ∈ menuOfPerm p.hstar hh
              (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
            then s.blockWeight i (.inr e') else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e'
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, and_assoc]
        rfl
      rw [← hAltp_eq]
      have hb_eq : (6 : ℝ) / 1000 - TCC4Params.b - TCC4Params.b = 28 * TCC4Params.b := by
        unfold TCC4Params.b; norm_num
      linarith
    have hpair_bound : ∀ i ∈ Btouch, ∀ c ∈ M_a,
        μrest.probOf {y | 28 * TCC4Params.b <
          ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
            if c ∈ menuOfPerm p.hstar hh
              (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
            then s.blockWeight i (.inr e') else 0} ≤
        (s.blockWeight i (.inr e) / TCC4Params.b) * (2 * p.ζ) ^ 28 := by
      intro i hi c _
      have heN : e ∈ nontinyEarly s i := (Finset.mem_filter.1 hi).2.2
      have hxe_pos : 0 < s.blockWeight i (.inr e) := by
        have h1 : (Real.log (s.q : ℝ))⁻¹ ^ 2 ≤ s.blockWeight i (.inr e) := (Finset.mem_filter.1 heN).2.1
        have h2 : 0 < (Real.log (s.q : ℝ))⁻¹ ^ 2 := by
          have hlog_ne : Real.log (s.q : ℝ) ≠ 0 := by
            have hq2 : (1 : ℝ) < (s.q : ℝ) := by
              have : 2 ≤ s.q := by have := s.hd_pos; have := s.hq_lo; omega
              exact_mod_cast this
            exact (Real.log_pos hq2).ne'
          positivity
        linarith
      have hxe_le_b : s.blockWeight i (.inr e) ≤ TCC4Params.b := (Finset.mem_filter.1 heN).2.2
      let T0 : Finset (Fin s.numEarly) := (nontinyEarly s i).filter (fun e' => weightLt s i e' e)
      have hnot_e : ∀ e' ∈ T0, e' ≠ e := by
        intro e' he' heq; subst heq
        rcases (Finset.mem_filter.1 he').2 with h1 | ⟨_, h2⟩ <;> exact lt_irrefl _ (by assumption)
      let T' : Finset {k // k ≠ e} := T0.attach.image fun k => ⟨k.1, hnot_e k.1 k.2⟩
      have hsum_eq : ∀ y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)),
          (∑ e' ∈ T0, if c ∈ menuOfPerm p.hstar hh
            (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
            then s.blockWeight i (.inr e') else 0) =
          ∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0 := by
        intro y
        rw [Finset.sum_image (by intro u _ v _ h; exact Subtype.ext (Subtype.mk.inj h)),
          ← Finset.sum_attach T0]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne := hnot_e k.1 k.2
        simp [insertCoord, hne]
      have hset_eq : {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) | 28 * TCC4Params.b <
          ∑ e' ∈ T0, if c ∈ menuOfPerm p.hstar hh
            (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
            then s.blockWeight i (.inr e') else 0} =
          {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) | 28 * TCC4Params.b <
            ∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0} := by
        ext y; simp only [Set.mem_ofPred_eq, hsum_eq y]
      rw [hset_eq]
      let β : ℝ := (p.hstar : ℝ) / (p.mainN s.q : ℝ)
      have hβ_pos : 0 < β := div_pos (Nat.cast_pos.2 p.hstar_pos) (Nat.cast_pos.2 hn_pos)
      have ht'_pos : (0 : ℝ) < 28 * TCC4Params.b := by unfold TCC4Params.b; norm_num
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ => s.hweight_nonneg i (.inr k.1) :
          0 ≤ ∑ k ∈ T', s.blockWeight i (.inr k.1)) with hsum0 | hsum_pos
      · have hzero : ∀ y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)),
            ∑ k ∈ T', (if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0) = 0 := by
          intro y
          refine Finset.sum_eq_zero fun k hk => ?_
          have hwk : s.blockWeight i (.inr k.1) = 0 :=
            le_antisymm (by linarith [Finset.single_le_sum (fun k' _ => s.hweight_nonneg i (.inr k'.1)) hk])
              (s.hweight_nonneg i (.inr k.1))
          simp [hwk]
        have hempty : {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) |
            28 * TCC4Params.b < ∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0} = ∅ := by
          ext y; simp [hzero y, ht'_pos.le]
        rw [hempty, FinDist.probOf_empty]
        have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
        positivity [p.hζ_pos]
      · have hmean_le : β * ∑ k ∈ T', s.blockWeight i (.inr k.1) ≤ (p.hstar : ℝ) * p.Dstar * p.K := by
          have hsum_le : ∑ k ∈ T', s.blockWeight i (.inr k.1) ≤ p.K * (s.q : ℝ) := by
            have h1 : ∑ k ∈ T', s.blockWeight i (.inr k.1) ≤ ∑ z : s.Site, s.blockWeight i z := by
              have hsub2 : T'.image (fun k => (Sum.inr k.1 : s.Site)) ⊆ Finset.univ := Finset.subset_univ _
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun z _ _ => s.hweight_nonneg i z
              rwa [Finset.sum_image (fun u _ v _ h => Subtype.ext (Sum.inr.inj h))] at h2
            exact (h1.trans (s.hweight_sum_sites i)).trans
              (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
          have hn_ge : (1 - p.r) * (s.q : ℝ) ≤ (p.mainN s.q : ℝ) := mainN_ge p s.q
          have h1r_pos : 0 < 1 - p.r := by linarith [p.r_lt_half]
          have hq_div : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := by
            unfold TCC4Params.Dstar
            rw [div_le_iff₀ (Nat.cast_pos.2 hn_pos)]
            calc
              (s.q : ℝ) = (1 - p.r)⁻¹ * ((1 - p.r) * (s.q : ℝ)) := by field_simp [h1r_pos.ne']
              _ ≤ (1 - p.r)⁻¹ * (p.mainN s.q : ℝ) := mul_le_mul_of_nonneg_left hn_ge (inv_pos.2 h1r_pos).le
          calc
            β * ∑ k ∈ T', s.blockWeight i (.inr k.1)
                ≤ ((p.hstar : ℝ) / (p.mainN s.q : ℝ)) * (p.K * (s.q : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le hβ_pos.le
            _ = (p.hstar : ℝ) * ((s.q : ℝ) / (p.mainN s.q : ℝ)) * p.K := by ring
            _ ≤ (p.hstar : ℝ) * p.Dstar * p.K :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_div (Nat.cast_nonneg _)) p.K_pos.le
        have hratio : Real.exp 1 * (β * ∑ k ∈ T', s.blockWeight i (.inr k.1)) / (28 * TCC4Params.b) ≤ 2 * p.ζ := by
          have h1 := early_prefix_ratio_lt p
          have h2 : Real.exp 1 * (β * ∑ k ∈ T', s.blockWeight i (.inr k.1)) / (28 * TCC4Params.b) ≤
              Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) / (28 * TCC4Params.b) := by gcongr
          linarith
        have hmean_lt : β * ∑ k ∈ T', s.blockWeight i (.inr k.1) < 28 * TCC4Params.b := by
          have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2ζ : 2 * p.ζ < 1 := by linarith [p.hζ_le]
          have h1 : Real.exp 1 * (β * ∑ k ∈ T', s.blockWeight i (.inr k.1)) ≤ 2 * p.ζ * (28 * TCC4Params.b) := by
            rwa [div_le_iff₀ ht'_pos] at hratio
          nlinarith
        have hexp := hExp.1 μrest T' Set.univ
          (fun k => {y | c ∈ menuOfPerm p.hstar hh (y k)})
          (fun k => s.blockWeight i (.inr k.1)) β (s.blockWeight i (.inr e)) (28 * TCC4Params.b)
          hβ_pos hxe_pos ht'_pos
          (fun k hk => by
            rcases Finset.mem_image.1 hk with ⟨k', _, rfl⟩
            exact ⟨s.hweight_nonneg i (.inr k'.1), weight_le_of_weightLt s i (Finset.mem_filter.1 k'.2).2⟩)
          (fun U _ => by
            simp only [Set.univ_inter, ↓reduceIte, mul_one]
            dsimp [μrest]
            rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ U
              (fun k => {y | c ∈ menuOfPerm p.hstar hh (y k)}) (fun k => {k})
              (fun k _ y₁ y₂ h => by
                have hy := h k (Finset.mem_singleton_self k)
                simp [hy])
              (fun k₁ _ k₂ _ hne => Finset.disjoint_singleton.2 hne)]
            have hprob : ∀ k ∈ U,
                (prodDist (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q))).probOf
                  {y | c ∈ menuOfPerm p.hstar hh (y k)} = β := fun k _ => by
              simpa [β] using
                (prodDist_probOf_coord (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q)) k
                  {π | c ∈ menuOfPerm p.hstar hh π}).trans (menuOfPerm_mem_probOf hn_pos hh c)
            rw [Finset.prod_congr rfl hprob, Finset.prod_const])
          hmean_lt (mul_pos hβ_pos hsum_pos)
        simp only [Set.univ_inter, ↓reduceIte, one_mul] at hexp
        have hset_dec :
            {y : (k : {k // k ≠ e}) → Equiv.Perm (Fin (p.mainN s.q)) |
              28 * TCC4Params.b < ∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0} =
            {y | 28 * TCC4Params.b <
              ∑ k ∈ T', @ite ℝ (y ∈ {y | c ∈ menuOfPerm p.hstar hh (y k)}) (Classical.propDecidable _)
                (s.blockWeight i (.inr k.1)) 0} := by
          ext y
          have hs : (∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0) =
              ∑ k ∈ T', @ite ℝ (y ∈ {y | c ∈ menuOfPerm p.hstar hh (y k)}) (Classical.propDecidable _)
                (s.blockWeight i (.inr k.1)) 0 :=
            Finset.sum_congr rfl fun k _ => by by_cases hc : c ∈ menuOfPerm p.hstar hh (y k) <;> simp [hc]
          show (28 * TCC4Params.b < ∑ k ∈ T', if c ∈ menuOfPerm p.hstar hh (y k) then s.blockWeight i (.inr k.1) else 0) ↔
            (28 * TCC4Params.b < ∑ k ∈ T', @ite ℝ (y ∈ {y | c ∈ menuOfPerm p.hstar hh (y k)}) (Classical.propDecidable _)
              (s.blockWeight i (.inr k.1)) 0)
          rw [hs]
        rw [hset_dec]
        exact hexp.trans
          ((Real.rpow_le_rpow (by positivity) hratio (by positivity)).trans
            (early_prefix_rpow_le p hxe_pos hxe_le_b))
    calc
      μrest.probOf {y | earlyFailPrefix s hh (insertCoord e a y) e}
          ≤ μrest.probOf (⋃ i ∈ Btouch, ⋃ c ∈ M_a,
              {y | 28 * TCC4Params.b <
                ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
                  if c ∈ menuOfPerm p.hstar hh
                    (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
                  then s.blockWeight i (.inr e') else 0}) :=
        μrest.probOf_mono hsub
      _ ≤ ∑ i ∈ Btouch, μrest.probOf (⋃ c ∈ M_a,
              {y | 28 * TCC4Params.b <
                ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
                  if c ∈ menuOfPerm p.hstar hh
                    (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
                  then s.blockWeight i (.inr e') else 0}) :=
        μrest.probOf_biUnion_le _ _
      _ ≤ ∑ i ∈ Btouch, ∑ c ∈ M_a, μrest.probOf
              {y | 28 * TCC4Params.b <
                ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLt s i e' e),
                  if c ∈ menuOfPerm p.hstar hh
                    (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) e a y e')
                  then s.blockWeight i (.inr e') else 0} :=
        Finset.sum_le_sum fun i _ => μrest.probOf_biUnion_le _ _
      _ ≤ ∑ i ∈ Btouch, ∑ _c ∈ M_a, (s.blockWeight i (.inr e) / TCC4Params.b) * (2 * p.ζ) ^ 28 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun c hc => hpair_bound i hi c hc
      _ = ((p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b) * ∑ i ∈ Btouch, s.blockWeight i (.inr e) := by
        have hMc : M_a.card = p.hstar := menuOfPerm_card p.hstar hh a
        simp_rw [Finset.sum_const, hMc, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ((p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b) * 1 := by
        have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
        refine mul_le_mul_of_nonneg_left ?_ (by positivity [p.hζ_pos])
        exact (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i (.inr e)).trans
          (s.hweight_sum_blocks (.inr e))
      _ = (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b := mul_one _
  calc
    ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν e).prob a *
        (prodDist (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q))).expect
          (fun y => FinDist.ind {ω | earlyFailPrefix s hh ω e} (insertCoord e a y))
        = ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν e).prob a *
            (prodDist (fun _ : {k // k ≠ e} => permUniform (p.mainN s.q))).probOf
              {y | earlyFailPrefix s hh (insertCoord e a y) e} := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← FinDist.expect_ind]
      congr 1
    _ ≤ ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν e).prob a *
          ((p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond a) ((ν e).nonneg a)
    _ = (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b := by
      rw [← Finset.sum_mul, (ν e).sum_eq_one, one_mul]
    _ < (1 : ℝ) / 1000 * p.η := early_prefix_anchor_lt p

/-- Global weighted static prefix mark count concentrates via `localConc_graph_deletion_tail`. -/
theorem early_failPrefix_weighted_tail (hLoc : LocalConcentrationStmt) (hExp : ExpJointTailStmt) (m : ℕ) :
    ∃ Cmom : ℝ, 0 < Cmom ∧
      ∀ {p : TCC4Params} (s : SiteSetup p),
        0 < p.mainN s.q → ∀ (hh : p.hstar ≤ p.mainN s.q),
        1 ≤ Real.log (s.q : ℝ) →
        ∀ (S : Finset (Fin s.numEarly)) (w : Fin s.numEarly → ℝ) {W tdev : ℝ},
        (∀ e ∈ S, 0 ≤ w e ∧ w e ≤ 1) →
        ∑ e ∈ S, w e ≤ W → 0 ≤ W → 0 < tdev →
        (earlyDist s).probOf {ω | (1 : ℝ) / 1000 * p.η * W + tdev ≤
          ∑ e ∈ S, if earlyFailPrefix s hh ω e then w e else 0} ≤
          Cmom * (W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) := by
  obtain ⟨Cmom, hCmom, hTail⟩ := localConc_graph_deletion_tail hLoc m
  refine ⟨Cmom, hCmom, fun {p} s hn_pos hh hlog S w W tdev hw hW hW0 htdev => ?_⟩
  classical
  let ν : ∀ _ : Fin s.numEarly, FinDist (Equiv.Perm (Fin (p.mainN s.q))) :=
    fun _ => permUniform (p.mainN s.q)
  let μ := earlyDist s
  let relPair : ∀ e₁ e₂ : Fin s.numEarly,
      Equiv.Perm (Fin (p.mainN s.q)) → Equiv.Perm (Fin (p.mainN s.q)) → Prop :=
    fun e₁ e₂ π₁ π₂ =>
      (∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧ e₁ ∈ nontinyEarly s i ∧ e₂ ∈ nontinyEarly s i) ∧
      ¬ Disjoint (menuOfPerm p.hstar hh π₁) (menuOfPerm p.hstar hh π₂)
  let markWithout : Fin s.numEarly → EarlySpace s → Fin s.numEarly → Prop := fun e₀ ω e =>
    ∃ (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)),
      s.cutRatio i < TCC4Params.κ ∧ e ∈ nontinyEarly s i ∧ c ∈ earlyMenu s hh ω e ∧
      (6 : ℝ) / 1000 - TCC4Params.b <
        ∑ e' ∈ ((nontinyEarly s i).erase e₀).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω e'),
          s.blockWeight i (.inr e')
  let Y : EarlySpace s → ℝ := fun ω => ∑ e ∈ S, if earlyFailPrefix s hh ω e then w e else 0
  let Ydel : Fin s.numEarly → EarlySpace s → ℝ := fun e₀ ω =>
    ∑ e ∈ S.erase e₀, if markWithout e₀ ω e then w e else 0
  -- Row-sum bound `≤ (Real.log s.q)^4`!
  have hrow : ∀ (e₁ : Fin s.numEarly) (π₁ : Equiv.Perm (Fin (p.mainN s.q))),
      ∑ e₂ ∈ Finset.univ.erase e₁, (ν e₂).probOf {π₂ | relPair e₁ e₂ π₁ π₂} ≤
        (Real.log (s.q : ℝ)) ^ 4 := by
    intro e₁ π₁
    let B1 : Finset (Fin s.numBlocks) :=
      Finset.univ.filter fun i : Fin s.numBlocks => s.cutRatio i < TCC4Params.κ ∧ e₁ ∈ nontinyEarly s i
    let E1 : Finset (Fin s.numEarly) := B1.biUnion (nontinyEarly s)
    have hlog_pos : 0 < Real.log (s.q : ℝ) := lt_of_lt_of_le zero_lt_one hlog
    have hB1_card : (B1.card : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 := by
      have h1 : (B1.card : ℝ) * (Real.log (s.q : ℝ))⁻¹ ^ 2 ≤ ∑ i ∈ B1, s.blockWeight i (.inr e₁) := by
        calc
          (B1.card : ℝ) * (Real.log (s.q : ℝ))⁻¹ ^ 2
              = ∑ _i ∈ B1, (Real.log (s.q : ℝ))⁻¹ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B1, s.blockWeight i (.inr e₁) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 (Finset.mem_filter.1 hi).2.2).2.1
      have h2 : ∑ i ∈ B1, s.blockWeight i (.inr e₁) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i (.inr e₁)).trans
          (s.hweight_sum_blocks (.inr e₁))
      have h3 : (B1.card : ℝ) / (Real.log (s.q : ℝ)) ^ 2 ≤ 1 := by
        simpa [div_eq_mul_inv, inv_pow] using h1.trans h2
      rwa [div_le_one (pow_pos hlog_pos 2)] at h3
    have hNT_card : ∀ i ∈ B1, ((nontinyEarly s i).card : ℝ) ≤ p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      intro i _
      have h1 : ((nontinyEarly s i).card : ℝ) * (Real.log (s.q : ℝ))⁻¹ ^ 2 ≤
          ∑ e' ∈ nontinyEarly s i, s.blockWeight i (.inr e') := by
        calc
          ((nontinyEarly s i).card : ℝ) * (Real.log (s.q : ℝ))⁻¹ ^ 2
              = ∑ _e' ∈ nontinyEarly s i, (Real.log (s.q : ℝ))⁻¹ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ e' ∈ nontinyEarly s i, s.blockWeight i (.inr e') :=
            Finset.sum_le_sum fun e' he' => (Finset.mem_filter.1 he').2.1
      have h2 : ∑ e' ∈ nontinyEarly s i, s.blockWeight i (.inr e') ≤ p.K * (s.q : ℝ) := by
        have hsub : (nontinyEarly s i).image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
        have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
        exact (ha.trans (s.hweight_sum_sites i)).trans
          (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
      have h3 : ((nontinyEarly s i).card : ℝ) / (Real.log (s.q : ℝ)) ^ 2 ≤ p.K * (s.q : ℝ) := by
        simpa [div_eq_mul_inv, inv_pow] using h1.trans h2
      rwa [div_le_iff₀ (pow_pos hlog_pos 2)] at h3
    have hE1_card : (E1.card : ℝ) ≤ p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by
      have h1 : (E1.card : ℝ) ≤ ∑ i ∈ B1, ((nontinyEarly s i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : E1.card ≤ ∑ i ∈ B1, (nontinyEarly s i).card)
      calc
        (E1.card : ℝ) ≤ ∑ i ∈ B1, ((nontinyEarly s i).card : ℝ) := h1
        _ ≤ ∑ _i ∈ B1, p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := Finset.sum_le_sum hNT_card
        _ = (B1.card : ℝ) * (p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (s.q : ℝ)) ^ 2 * (p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hB1_card (by positivity [p.K_pos])
        _ = p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by ring
    have hpair_le : ∀ e₂ ∈ Finset.univ.erase e₁,
        (ν e₂).probOf {π₂ | relPair e₁ e₂ π₁ π₂} ≤
          if e₂ ∈ E1 then ((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ) else 0 := by
      intro e₂ _
      by_cases hm : e₂ ∈ E1
      · simp only [hm, ↓reduceIte]
        have hsub : {π₂ | relPair e₁ e₂ π₁ π₂} ⊆
            ⋃ c ∈ menuOfPerm p.hstar hh π₁, {π₂ | c ∈ menuOfPerm p.hstar hh π₂} := by
          intro π₂ hrel
          have hnd := hrel.2
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨c, hc1, hc2⟩
          exact Set.mem_biUnion hc1 hc2
        calc
          (ν e₂).probOf {π₂ | relPair e₁ e₂ π₁ π₂}
              ≤ (ν e₂).probOf (⋃ c ∈ menuOfPerm p.hstar hh π₁, {π₂ | c ∈ menuOfPerm p.hstar hh π₂}) :=
            (ν e₂).probOf_mono hsub
          _ ≤ ∑ c ∈ menuOfPerm p.hstar hh π₁, (ν e₂).probOf {π₂ | c ∈ menuOfPerm p.hstar hh π₂} :=
            (ν e₂).probOf_biUnion_le _ _
          _ = ∑ _c ∈ menuOfPerm p.hstar hh π₁, (p.hstar : ℝ) / (p.mainN s.q : ℝ) :=
            Finset.sum_congr rfl fun c _ => menuOfPerm_mem_probOf hn_pos hh c
          _ = ((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ) := by
            rw [Finset.sum_const, menuOfPerm_card, nsmul_eq_mul]; ring
      · simp only [hm, ↓reduceIte]
        have hemp : {π₂ | relPair e₁ e₂ π₁ π₂} = ∅ := by
          ext π₂; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨i, hsm, h1, h2⟩, _⟩
          exact hm (Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsm, h1⟩, h2⟩)
        rw [hemp, FinDist.probOf_empty]
    have hq_div : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := by
      have hn_ge : (1 - p.r) * (s.q : ℝ) ≤ (p.mainN s.q : ℝ) := mainN_ge p s.q
      have h1r_pos : 0 < 1 - p.r := by linarith [p.r_lt_half]
      unfold TCC4Params.Dstar
      rw [div_le_iff₀ (Nat.cast_pos.2 hn_pos)]
      calc
        (s.q : ℝ) = (1 - p.r)⁻¹ * ((1 - p.r) * (s.q : ℝ)) := by field_simp [h1r_pos.ne']
        _ ≤ (1 - p.r)⁻¹ * (p.mainN s.q : ℝ) := mul_le_mul_of_nonneg_left hn_ge (inv_pos.2 h1r_pos).le
    have hconst_le : p.K * p.Dstar * ((p.hstar : ℝ) ^ 2) ≤ 1 := by
      have hprod := early_prefix_prod_le p
      have hhle := hstar_le p
      have hpos := p.hζ_pos
      calc
        p.K * p.Dstar * ((p.hstar : ℝ) ^ 2)
            = ((p.hstar : ℝ) * p.Dstar * p.K) * (p.hstar : ℝ) := by ring
        _ ≤ ((26 : ℝ) / 10000 * p.ζ) * ((5 : ℝ) / 100 / p.ζ) :=
          mul_le_mul hprod hhle (Nat.cast_nonneg _) (by positivity)
        _ = (13 : ℝ) / 100000 := by field_simp [hpos.ne']; norm_num
        _ ≤ 1 := by norm_num
    calc
      ∑ e₂ ∈ Finset.univ.erase e₁, (ν e₂).probOf {π₂ | relPair e₁ e₂ π₁ π₂}
          ≤ ∑ e₂ ∈ Finset.univ.erase e₁,
              if e₂ ∈ E1 then ((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ) else 0 :=
        Finset.sum_le_sum hpair_le
      _ ≤ ∑ e₂ : Fin s.numEarly,
            if e₂ ∈ E1 then ((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ) else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun e₂ => by split_ifs <;> positivity
      _ = (E1.card : ℝ) * (((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ)) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.K * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4) * (((p.hstar : ℝ) ^ 2) / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hE1_card (by positivity)
      _ = (p.K * ((s.q : ℝ) / (p.mainN s.q : ℝ)) * (p.hstar : ℝ) ^ 2) * (Real.log (s.q : ℝ)) ^ 4 := by ring
      _ ≤ (p.K * p.Dstar * (p.hstar : ℝ) ^ 2) * (Real.log (s.q : ℝ)) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_div p.K_pos.le) (by positivity)
      _ ≤ 1 * (Real.log (s.q : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = (Real.log (s.q : ℝ)) ^ 4 := one_mul _
  -- Check `μ.expect Y ≤ (1 / 1000) * p.η * W`
  have hEY_le : μ.expect Y ≤ (1 : ℝ) / 1000 * p.η * W := by
    dsimp [Y]
    rw [μ.expect_sum]
    have hterm : ∀ e ∈ S,
        μ.expect (fun ω => if earlyFailPrefix s hh ω e then w e else 0) ≤
          (1 : ℝ) / 1000 * p.η * w e := by
      intro e he
      have hrew : (fun ω => if earlyFailPrefix s hh ω e then w e else 0) =
          fun ω => w e * FinDist.ind {ω' | earlyFailPrefix s hh ω' e} ω := by
        ext ω; by_cases h : earlyFailPrefix s hh ω e <;> simp [FinDist.ind, h]
      rw [hrew, μ.expect_const_mul, μ.expect_ind]
      have hlt := (earlyFailPrefix_probOf_lt hExp s hn_pos hh e).le
      calc
        w e * μ.probOf {ω' | earlyFailPrefix s hh ω' e} ≤ w e * ((1 : ℝ) / 1000 * p.η) :=
          mul_le_mul_of_nonneg_left hlt (hw e he).1
        _ = (1 : ℝ) / 1000 * p.η * w e := by ring
    calc
      ∑ e ∈ S, μ.expect (fun ω => if earlyFailPrefix s hh ω e then w e else 0)
          ≤ ∑ e ∈ S, (1 : ℝ) / 1000 * p.η * w e := Finset.sum_le_sum hterm
      _ = (1 : ℝ) / 1000 * p.η * ∑ e ∈ S, w e := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 : ℝ) / 1000 * p.η * W := mul_le_mul_of_nonneg_left hW (by positivity [p.η_pos])
  -- Check `Ydel` independence, symmetry, and oscillation
  have hdel : ∀ e₀ (ω₁ ω₂ : EarlySpace s), (∀ e, e ≠ e₀ → ω₁ e = ω₂ e) → Ydel e₀ ω₁ = Ydel e₀ ω₂ := by
    intro e₀ ω₁ ω₂ hagree
    dsimp [Ydel]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_ne : e ≠ e₀ := (Finset.mem_erase.1 he).1
    have hiff : markWithout e₀ ω₁ e ↔ markWithout e₀ ω₂ e := by
      dsimp [markWithout]
      refine exists_congr fun i => exists_congr fun c =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      have hωe : ω₁ e = ω₂ e := hagree e he_ne
      have hfilt :
          ((nontinyEarly s i).erase e₀).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω₁ e') =
          ((nontinyEarly s i).erase e₀).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω₂ e') := by
        ext e'
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine and_congr_right fun he' => and_congr_right fun _ => ?_
        simp only [earlyMenu, hagree e' he'.1]
      rw [hfilt]; simp only [earlyMenu, hωe]
    by_cases h : markWithout e₀ ω₁ e
    · simp [h, hiff.1 h]
    · simp [h, mt hiff.2 h]
  have hsymm : ∀ e₁ e₂ π₁ π₂, relPair e₁ e₂ π₁ π₂ ↔ relPair e₂ e₁ π₂ π₁ := by
    intro e₁ e₂ π₁ π₂
    dsimp [relPair]
    constructor
    · rintro ⟨⟨i, hsm, h1, h2⟩, hnd⟩
      exact ⟨⟨i, hsm, h2, h1⟩, fun hd => hnd hd.symm⟩
    · rintro ⟨⟨i, hsm, h1, h2⟩, hnd⟩
      exact ⟨⟨i, hsm, h2, h1⟩, fun hd => hnd hd.symm⟩
  have hosc : ∀ e₀ ω,
      |Y ω - Ydel e₀ ω| ≤
        (if e₀ ∈ S then w e₀ else 0) +
          ∑ e ∈ S.erase e₀, if relPair e₀ e (ω e₀) (ω e) then w e else 0 := by
    intro e₀ ω
    have hY_split : Y ω =
        (if e₀ ∈ S then (if earlyFailPrefix s hh ω e₀ then w e₀ else 0) else 0) +
        ∑ e ∈ S.erase e₀, if earlyFailPrefix s hh ω e then w e else 0 := by
      by_cases hm : e₀ ∈ S
      · simp only [hm, ↓reduceIte, Y]
        exact (Finset.add_sum_erase S _ hm).symm
      · simp only [hm, ↓reduceIte, zero_add, Y, Finset.erase_eq_of_notMem hm]
    have hmono : ∀ e, markWithout e₀ ω e → earlyFailPrefix s hh ω e := by
      intro e ⟨i, c, hsm, heN, hcM, hgt⟩
      refine ⟨i, c, hsm, heN, hcM, lt_of_lt_of_le hgt ?_⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e' _ _ => s.hweight_nonneg i (.inr e'))
      exact Finset.filter_subset_filter _ (Finset.erase_subset e₀ _)
    have hdiff_nn : 0 ≤ Y ω - Ydel e₀ ω := by
      rw [hY_split]
      dsimp [Ydel]
      have hhead : 0 ≤ (if e₀ ∈ S then (if earlyFailPrefix s hh ω e₀ then w e₀ else 0) else 0) := by
        split_ifs with h1 h2 <;> [exact (hw e₀ h1).1; exact le_rfl; exact le_rfl]
      have hrest : ∑ e ∈ S.erase e₀, (if markWithout e₀ ω e then w e else 0) ≤
          ∑ e ∈ S.erase e₀, (if earlyFailPrefix s hh ω e then w e else 0) := by
        refine Finset.sum_le_sum fun e he => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hmono e h1) h2
        · exact (hw e (Finset.mem_of_mem_erase he)).1
        · exact le_rfl
      linarith
    rw [abs_of_nonneg hdiff_nn, hY_split]
    dsimp [Ydel]
    have hhead_le : (if e₀ ∈ S then (if earlyFailPrefix s hh ω e₀ then w e₀ else 0) else 0) ≤
        if e₀ ∈ S then w e₀ else 0 := by
      split_ifs with h1 h2 <;> [exact le_rfl; exact (hw e₀ h1).1; exact le_rfl]
    have hrest_le :
        (∑ e ∈ S.erase e₀, if earlyFailPrefix s hh ω e then w e else 0) -
        (∑ e ∈ S.erase e₀, if markWithout e₀ ω e then w e else 0) ≤
        ∑ e ∈ S.erase e₀, if relPair e₀ e (ω e₀) (ω e) then w e else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have hwe := (hw e (Finset.mem_of_mem_erase he)).1
      by_cases h2 : markWithout e₀ ω e
      · simp only [hmono e h2, h2, ↓reduceIte, sub_self]
        split_ifs <;> [exact hwe; exact le_rfl]
      · by_cases h1 : earlyFailPrefix s hh ω e
        · -- `earlyFailPrefix` holds but `markWithout e₀` fails, so `e₀` MUST contribute to the sum!
          rcases h1 with ⟨i, c, hsm, heN, hcM, hgt⟩
          have hrel : relPair e₀ e (ω e₀) (ω e) := by
            by_contra hnot
            apply h2
            refine ⟨i, c, hsm, heN, hcM, ?_⟩
            have heq_filt :
                ((nontinyEarly s i).erase e₀).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω e') =
                (nontinyEarly s i).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω e') := by
              ext e'
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, he'N⟩, hle, hc'⟩; exact ⟨he'N, hle, hc'⟩
              · rintro ⟨he'N, hle, hc'⟩
                refine ⟨⟨?_, he'N⟩, hle, hc'⟩
                intro heq; subst heq
                apply hnot
                refine ⟨⟨i, hsm, he'N, heN⟩, ?_⟩
                rw [Finset.not_disjoint_iff]
                exact ⟨c, hc', hcM⟩
            rw [heq_filt]
            exact hgt
          simp only [show earlyFailPrefix s hh ω e from ⟨i, c, hsm, heN, hcM, hgt⟩, h2, hrel, ↓reduceIte, sub_zero, le_refl]
        · simp only [h1, h2, ↓reduceIte, sub_self]
          split_ifs <;> [exact hwe; exact le_rfl]
    linarith
  have hsub : {ω | (1 : ℝ) / 1000 * p.η * W + tdev ≤ Y ω} ⊆ {ω | tdev ≤ |Y ω - μ.expect Y|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : tdev ≤ Y ω - μ.expect Y := by linarith
    exact h1.trans (le_abs_self _)
  exact (μ.probOf_mono hsub).trans
    (hTail ν S w Y Ydel relPair hw hW hW0 (by positivity) htdev hdel hsymm hrow
      (fun e₀ ω => (hosc e₀ ω).trans_eq (by
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : relPair e₀ e (ω e₀) (ω e) <;> simp [h])))

/-! ### 5. Large-Cut Column Cap, Cross-Pair Tail, and Same-Stage Pair Tail -/

/-- Stage-`t` early sites in `blockEarlySupp s i`. -/
noncomputable def blockStageEarly {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (i : Fin s.numBlocks) (t : Fin p.B) : Finset (Fin s.numEarly) :=
  (blockEarlySupp s i).filter fun e => st.earlyStage e = t

/-- Stage-`t` large-cut column mass at `(i, c)` exceeds `(log q)^2` with probability
at most `exp(- (log q)^2 / 6)`. -/
theorem early_large_col_tail {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (i : Fin s.numBlocks) (t : Fin p.B) (c : Fin (p.mainN s.q))
    (hlog : 4 ≤ (Real.log (s.q : ℝ)) ^ 2) :
    (earlyDist s).probOf {ω | (Real.log (s.q : ℝ)) ^ 2 ≤
      ∑ e ∈ blockStageEarly s st i t,
        if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0} ≤
      Real.exp (- ((Real.log (s.q : ℝ)) ^ 2) / 6) := by
  classical
  refine earlyDist_probOf_le_of_stage_cond s st t _ fun x => ?_
  let μge := prodDist (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
  let S := blockStageEarly s st i t
  have hSt : ∀ e ∈ S, st.earlyStage e = t := fun e he => (Finset.mem_filter.1 he).2
  let S' : Finset {k // k ∉ earlierStages s st t} :=
    S.attach.image fun e => ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
  let X : {k // k ∉ earlierStages s st t} →
      ((k : {k // k ∉ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q))) → ℝ :=
    fun k y =>
      if firstInPerm (y k) (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1) = c
      then s.blockWeight i (.inr k.1) else 0
  have hind : MutuallyIndepVars μge S' X :=
    MutuallyIndepVars.of_coords (fun _ => permUniform (p.mainN s.q)) S'
      (fun k π =>
        if firstInPerm π (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1) = c
        then s.blockWeight i (.inr k.1) else 0)
  have hsum_eq : ∀ y,
      (∑ e ∈ S, if earlyRaw s st (combine (earlierStages s st t) x y) e = c
        then s.blockWeight i (.inr e) else 0) =
      ∑ k ∈ S', X k y := by
    intro y
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
      ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [earlyRaw_combine_eq s st x y (hSt e.1 e.2)]
  have h0 : ∀ k ∈ S', ∀ y, 0 ≤ X k y := fun k _ y => by
    dsimp [X]; split_ifs <;> [exact s.hweight_nonneg i (.inr k.1); exact le_rfl]
  have h1 : ∀ k ∈ S', ∀ y, X k y ≤ 1 := fun k _ y => by
    dsimp [X]; split_ifs <;>
      [exact (s.hweight_le_U i (.inr k.1)).trans (Ustar_le_one p); exact zero_le_one]
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hEY : ∑ k ∈ S', μge.expect (X k) ≤ 2 := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    have hterm : ∀ e ∈ S.attach,
        μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩) ≤
          s.blockWeight i (.inr e.1) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
      intro e _
      dsimp [X, μge]
      rw [prodDist_expect_coord (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
        ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
        (fun π => if firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1) = c
          then s.blockWeight i (.inr e.1) else 0)]
      have hrew : (fun π : Equiv.Perm (Fin (p.mainN s.q)) =>
          if firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1) = c
          then s.blockWeight i (.inr e.1) else 0) =
          fun π => s.blockWeight i (.inr e.1) *
            FinDist.ind {π' | firstInPerm π' (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1) = c} π := by
        ext π
        by_cases h : firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1) = c <;>
          simp [FinDist.ind, h]
      rw [hrew, FinDist.expect_const_mul, FinDist.expect_ind, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (s.hweight_nonneg i (.inr e.1))
      exact (firstInPerm_probOf_le _ _ c).trans
        (inv_anti₀ (by positivity) (earlyStageList_card_ge s st _ e.1))
    have hW_le : ∑ e ∈ S, s.blockWeight i (.inr e) ≤ p.K * (s.q : ℝ) := by
      have hsub : S.image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
      exact (ha.trans (s.hweight_sum_sites i)).trans
        (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
    calc
      ∑ e ∈ S.attach, μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩)
          ≤ ∑ e ∈ S.attach, s.blockWeight i (.inr e.1) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = (∑ e ∈ S, s.blockWeight i (.inr e)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_attach S (fun e => s.blockWeight i (.inr e))]
      _ ≤ (p.K * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) :=
        div_le_div_of_nonneg_right hW_le (by positivity)
      _ = p.K / ((599985 : ℝ) / 1000000) := by field_simp [hq_pos.ne']
      _ ≤ 2 := by
        have hK := K_le_const p
        rw [div_le_iff₀ (by norm_num)]
        norm_num at hK ⊢; linarith
  let L : ℝ := (Real.log (s.q : ℝ)) ^ 2
  have hΔ : 0 < L - 2 := by dsimp [L]; linarith
  have hset : {y | combine (earlierStages s st t) x y ∈ {ω : EarlySpace s |
      L ≤ ∑ e ∈ S, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0}} =
      {y | 2 + (L - 2) ≤ ∑ k ∈ S', X k y} := by
    ext y; simp only [Set.mem_ofPred_eq, hsum_eq y, add_sub_cancel]
  rw [hset]
  refine (chernoff_upper_add_le μge S' hind h0 h1 hEY (by norm_num) hΔ).trans (Real.exp_le_exp.2 ?_)
  have hden : 0 < 2 * (2 : ℝ) + (L - 2) := by dsimp [L]; linarith
  have hstep : L / 6 ≤ (L - 2) ^ 2 / (2 * (2 : ℝ) + (L - 2)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    dsimp [L] at hlog ⊢
    nlinarith
  rw [neg_div, neg_div]
  linarith

/-- Frozen previous column mass at `(i, c)` before stage `t` (ordinary + earlier tentative early). -/
noncomputable def prevColMass {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (ω : EarlySpace s) (i : Fin s.numBlocks) (t : Fin p.B) (c : Fin (p.mainN s.q)) : ℝ := by
  classical
  exact (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = some c),
      s.blockWeight i (.inl u)) +
    (∑ e' ∈ (blockEarlySupp s i).filter (fun e' => (st.earlyStage e').1 < t.1 ∧ earlyTent s st t.1 ω e' = some c),
      s.blockWeight i (.inr e'))

lemma prevColMass_dependsOn_earlier {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (i : Fin s.numBlocks) (t : Fin p.B) (c : Fin (p.mainN s.q)) :
    ProbTools.DependsOn (fun ω => prevColMass s st ω i t c) (earlierStages s st t) := by
  intro ω₁ ω₂ hagree
  unfold prevColMass
  rw [add_right_inj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e'
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have ht : earlyTent s st t.1 ω₁ e' = earlyTent s st t.1 ω₂ e' :=
    earlyTent_dependsOn_earlier_stages s st t.1 e' ω₁ ω₂ hagree
  rw [ht]

lemma sum_prevColMass_le {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (ω : EarlySpace s) (i : Fin s.numBlocks) (t : Fin p.B) :
    ∑ c : Fin (p.mainN s.q), prevColMass s st ω i t c ≤ s.cutRatio i * (s.q : ℝ) := by
  classical
  unfold prevColMass
  rw [Finset.sum_add_distrib]
  have h1 : (∑ c : Fin (p.mainN s.q),
      ∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = some c),
        s.blockWeight i (.inl u)) ≤ ∑ u : {v : Fin s.N // v ∈ s.S}, s.blockWeight i (.inl u) := by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_univ_sum_of_nonneg fun u => s.hweight_nonneg i (.inl u)
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.1 hu1).2
      have h2 := (Finset.mem_filter.1 hu2).2
      exact hne (Option.some.inj (h1.symm.trans h2))
  have h2 : (∑ c : Fin (p.mainN s.q),
      ∑ e' ∈ (blockEarlySupp s i).filter (fun e' => (st.earlyStage e').1 < t.1 ∧ earlyTent s st t.1 ω e' = some c),
        s.blockWeight i (.inr e')) ≤ ∑ e' : Fin s.numEarly, s.blockWeight i (.inr e') := by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_univ_sum_of_nonneg fun e' => s.hweight_nonneg i (.inr e')
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e' he1 he2
      have h1 := (Finset.mem_filter.1 he1).2.2
      have h2 := (Finset.mem_filter.1 he2).2.2
      exact hne (Option.some.inj (h1.symm.trans h2))
  have htot : (∑ u : {v : Fin s.N // v ∈ s.S}, s.blockWeight i (.inl u)) +
      (∑ e' : Fin s.numEarly, s.blockWeight i (.inr e')) = ∑ z : s.Site, s.blockWeight i z :=
    (Fintype.sum_sum_type _).symm
  linarith [s.hweight_sum_sites i]

/-- Truncated stage-`t` cross-pair sum at large-cut block `i`. -/
noncomputable def truncCrossSum {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (ω : EarlySpace s) (i : Fin s.numBlocks) (t : Fin p.B) : ℝ :=
  ∑ e ∈ blockStageEarly s st i t,
    s.blockWeight i (.inr e) *
      min (prevColMass s st ω i t (earlyRaw s st ω e)) (3 * (Real.log (s.q : ℝ)) ^ 10)

/-- Stage-`t` truncated cross-pair tail via Fubini + additive Chernoff. -/
theorem early_large_cross_tail {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (i : Fin s.numBlocks) (t : Fin p.B) (hlog : 2 ≤ Real.log (s.q : ℝ)) :
    let Xt : ℝ := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
    (earlyDist s).probOf {ω |
      Xt * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
        (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
      truncCrossSum s st ω i t} ≤
      Real.exp (- (s.q : ℝ) / (40 * (Real.log (s.q : ℝ)) ^ 12)) := by
  classical
  intro Xt
  refine earlyDist_probOf_le_of_stage_cond s st t _ fun x => ?_
  let μge := prodDist (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
  let S := blockStageEarly s st i t
  have hSt : ∀ e ∈ S, st.earlyStage e = t := fun e he => (Finset.mem_filter.1 he).2
  let S' : Finset {k // k ∉ earlierStages s st t} :=
    S.attach.image fun e => ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
  let cap : ℝ := 3 * (Real.log (s.q : ℝ)) ^ 10
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hcap_pos : 0 < cap := by positivity
  let Mfixed : Fin (p.mainN s.q) → ℝ :=
    fun c => prevColMass s st (combine (earlierStages s st t) x (fun _ => 1)) i t c
  let X : {k // k ∉ earlierStages s st t} →
      ((k : {k // k ∉ earlierStages s st t}) → Equiv.Perm (Fin (p.mainN s.q))) → ℝ :=
    fun k y =>
      s.blockWeight i (.inr k.1) *
        min (Mfixed (firstInPerm (y k) (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1))) cap / cap
  have hind : MutuallyIndepVars μge S' X :=
    MutuallyIndepVars.of_coords (fun _ => permUniform (p.mainN s.q)) S'
      (fun k π =>
        s.blockWeight i (.inr k.1) *
          min (Mfixed (firstInPerm π (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1))) cap / cap)
  have hsum_eq : ∀ y,
      truncCrossSum s st (combine (earlierStages s st t) x y) i t / cap = ∑ k ∈ S', X k y := by
    intro y
    unfold truncCrossSum
    rw [Finset.sum_div, Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
      ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hr := earlyRaw_combine_eq s st x y (hSt e.1 e.2)
    have hM : prevColMass s st (combine (earlierStages s st t) x y) i t (earlyRaw s st (combine (earlierStages s st t) x y) e.1) =
        Mfixed (firstInPerm (y ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩)
          (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1)) := by
      rw [hr]
      exact prevColMass_dependsOn_earlier s st i t _ _ _ fun k hk => by simp [combine, hk]
    rw [hM]
  have hM_nn : ∀ c, 0 ≤ Mfixed c := fun c => by
    unfold Mfixed prevColMass
    exact add_nonneg (Finset.sum_nonneg fun _ _ => s.hweight_nonneg i _)
      (Finset.sum_nonneg fun _ _ => s.hweight_nonneg i _)
  have h0 : ∀ k ∈ S', ∀ y, 0 ≤ X k y := fun k _ y =>
    div_nonneg (mul_nonneg (s.hweight_nonneg i (.inr k.1)) (le_min (hM_nn _) hcap_pos.le)) hcap_pos.le
  have h1 : ∀ k ∈ S', ∀ y, X k y ≤ 1 := fun k _ y => by
    dsimp [X]
    rw [div_le_one hcap_pos]
    calc
      s.blockWeight i (.inr k.1) * min (Mfixed _) cap
          ≤ 1 * cap := mul_le_mul ((s.hweight_le_U i (.inr k.1)).trans (Ustar_le_one p))
            (min_le_right _ _) (le_min (hM_nn _) hcap_pos.le) zero_le_one
      _ = cap := one_mul cap
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  let μ0 : ℝ := Xt * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) / cap
  have hμ0_nn : 0 ≤ μ0 := by
    have hXt_nn : 0 ≤ Xt := Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)
    positivity [s.hcut_nonneg i]
  have hEY : ∑ k ∈ S', μge.expect (X k) ≤ μ0 := by
    rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
    have hterm : ∀ e ∈ S.attach,
        μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩) ≤
          s.blockWeight i (.inr e.1) * (s.cutRatio i * (s.q : ℝ)) /
            ((599985 : ℝ) / 1000000 * (s.q : ℝ)) / cap := by
      intro e _
      dsimp [X, μge]
      rw [prodDist_expect_coord (fun _ : {k // k ∉ earlierStages s st t} => permUniform (p.mainN s.q))
        ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
        (fun π => s.blockWeight i (.inr e.1) *
          min (Mfixed (firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1))) cap / cap)]
      have hrew : (fun π : Equiv.Perm (Fin (p.mainN s.q)) =>
          s.blockWeight i (.inr e.1) *
            min (Mfixed (firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1))) cap / cap) =
          fun π => (s.blockWeight i (.inr e.1) / cap) *
            min (Mfixed (firstInPerm π (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1))) cap := by
        ext π; ring
      rw [hrew, FinDist.expect_const_mul,
        firstInPerm_expect_eq (fixedStageList s st t x e.1) (fixedStageList_nonempty s st x e.1)
          (fun c => min (Mfixed c) cap)]
      have hsumM : ∑ c ∈ fixedStageList s st t x e.1, min (Mfixed c) cap ≤ s.cutRatio i * (s.q : ℝ) := by
        calc
          ∑ c ∈ fixedStageList s st t x e.1, min (Mfixed c) cap
              ≤ ∑ c ∈ fixedStageList s st t x e.1, Mfixed c :=
            Finset.sum_le_sum fun c _ => min_le_left _ _
          _ ≤ ∑ c : Fin (p.mainN s.q), Mfixed c :=
            Finset.sum_le_univ_sum_of_nonneg hM_nn
          _ ≤ s.cutRatio i * (s.q : ℝ) := sum_prevColMass_le s st _ i t
      have hLge := earlyStageList_card_ge s st (combine (earlierStages s st t) x (fun _ => 1)) e.1
      have hinv : ((fixedStageList s st t x e.1).card : ℝ)⁻¹ ≤ ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hLge
      calc
        (s.blockWeight i (.inr e.1) / cap) *
            (((fixedStageList s st t x e.1).card : ℝ)⁻¹ * ∑ c ∈ fixedStageList s st t x e.1, min (Mfixed c) cap)
            ≤ (s.blockWeight i (.inr e.1) / cap) *
                (((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ * (s.cutRatio i * (s.q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (s.hweight_nonneg i (.inr e.1)) hcap_pos.le)
          exact mul_le_mul hinv hsumM
            (Finset.sum_nonneg fun c _ => le_min (hM_nn c) hcap_pos.le) (by positivity)
        _ = s.blockWeight i (.inr e.1) * (s.cutRatio i * (s.q : ℝ)) /
              ((599985 : ℝ) / 1000000 * (s.q : ℝ)) / cap := by ring
    calc
      ∑ e ∈ S.attach, μge.expect (X ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩)
          ≤ ∑ e ∈ S.attach,
              s.blockWeight i (.inr e.1) * (s.cutRatio i * (s.q : ℝ)) /
                ((599985 : ℝ) / 1000000 * (s.q : ℝ)) / cap :=
        Finset.sum_le_sum hterm
      _ = μ0 := by
        dsimp [μ0, Xt]
        rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
          Finset.sum_attach S (fun e => s.blockWeight i (.inr e))]
  let Δ : ℝ := (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) / cap
  have hΔ_pos : 0 < Δ := by positivity
  have hset : {y | combine (earlierStages s st t) x y ∈ {ω : EarlySpace s |
      Xt * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
        (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤ truncCrossSum s st ω i t}} =
      {y | μ0 + Δ ≤ ∑ k ∈ S', X k y} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← hsum_eq y]
    dsimp [μ0, Δ]
    rw [← add_div, div_le_div_iff_of_pos_right hcap_pos]
  rw [hset]
  refine (chernoff_upper_add_le μge S' hind h0 h1 hEY hμ0_nn hΔ_pos).trans (Real.exp_le_exp.2 ?_)
  -- Bound `μ0 ≤ (s.q : ℝ) / cap` since `Xt ≤ K * q` and `cutRatio i ≤ K`!
  have hμ0_le : μ0 ≤ (s.q : ℝ) / cap := by
    have hXt_le : Xt ≤ p.K * (s.q : ℝ) := by
      have hsub : S.image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
      exact (ha.trans (s.hweight_sum_sites i)).trans
        (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
    have hC_le : s.cutRatio i * (s.q : ℝ) ≤ p.K * (s.q : ℝ) :=
      mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _)
    have hK := K_le_const p
    dsimp [μ0]
    refine div_le_div_of_nonneg_right ?_ hcap_pos.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : Xt * (s.cutRatio i * (s.q : ℝ)) ≤ (p.K * (s.q : ℝ)) * (p.K * (s.q : ℝ)) :=
      mul_le_mul hXt_le hC_le (mul_nonneg (s.hcut_nonneg i) (Nat.cast_nonneg _)) (by positivity [p.K_pos])
    have hK2 : p.K * p.K ≤ (599985 : ℝ) / 1000000 := by
      have hKp := p.K_pos
      norm_num at hK ⊢; nlinarith
    calc
      Xt * (s.cutRatio i * (s.q : ℝ)) ≤ (p.K * p.K) * ((s.q : ℝ) * (s.q : ℝ)) := by nlinarith
      _ ≤ (599985 : ℝ) / 1000000 * ((s.q : ℝ) * (s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = (s.q : ℝ) * ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by ring
  -- Now `2 * μ0 + Δ ≤ 3 * q / cap`, so `Δ^2 / (2 * μ0 + Δ) ≥ (q / (2 log q))^2 / (3 * q * cap) = q / (36 * log^12 q) ≥ q / (40 * log^12 q)`!
  have hΔ_le : Δ ≤ (s.q : ℝ) / cap := by
    dsimp [Δ]
    refine div_le_div_of_nonneg_right ?_ hcap_pos.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hden_le : 2 * μ0 + Δ ≤ 3 * (s.q : ℝ) / cap := by rw [mul_div_assoc]; linarith
  have hden_pos : 0 < 2 * μ0 + Δ := by linarith
  have hlb : (s.q : ℝ) / (40 * (Real.log (s.q : ℝ)) ^ 12) ≤ Δ ^ 2 / (2 * μ0 + Δ) := by
    have h1 : Δ ^ 2 / (3 * (s.q : ℝ) / cap) ≤ Δ ^ 2 / (2 * μ0 + Δ) :=
      div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos hden_le
    have h2 : Δ ^ 2 / (3 * (s.q : ℝ) / cap) = (s.q : ℝ) / (36 * (Real.log (s.q : ℝ)) ^ 12) := by
      dsimp [Δ, cap]
      field_simp [hq_pos.ne', hlog_pos.ne']
      ring
    rw [h2] at h1
    have h3 : (s.q : ℝ) / (40 * (Real.log (s.q : ℝ)) ^ 12) ≤
        (s.q : ℝ) / (36 * (Real.log (s.q : ℝ)) ^ 12) :=
      div_le_div_of_nonneg_left hq_pos.le (by positivity) (by nlinarith [pow_pos hlog_pos 12])
    exact h3.trans h1
  rw [neg_div, neg_div]
  linarith

/-- Truncated stage-`t` same-stage ordered pair sum at large-cut block `i`. -/
noncomputable def truncSameSum {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (ω : EarlySpace s) (i : Fin s.numBlocks) (t : Fin p.B) : ℝ := by
  classical
  let S := blockStageEarly s st i t
  exact (∑ c : Fin (p.mainN s.q),
      (min (∑ e ∈ S, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0)
        ((Real.log (s.q : ℝ)) ^ 2)) ^ 2) -
    ∑ e ∈ S, (s.blockWeight i (.inr e)) ^ 2

/-- Stage-`t` truncated same-stage pair tail via Fubini + `localConc_det_V_tail`. -/
theorem early_large_same_tail (hLoc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
        (i : Fin s.numBlocks) (t : Fin p.B), 2 ≤ Real.log (s.q : ℝ) →
        let Xt : ℝ := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
        (earlyDist s).probOf {ω |
          Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
            truncSameSum s st ω i t} ≤
          Cp * (9 * (Real.log (s.q : ℝ)) ^ 4 * (s.q : ℝ)) ^ (2 ^ m) /
            ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp, hTail⟩ := localConc_det_V_tail hLoc m
  refine ⟨Cp, hCp, fun {p} s st i t hlog => ?_⟩
  classical
  intro Xt
  refine earlyDist_probOf_le_of_stage_cond s st t _ fun x => ?_
  let ι := {k : Fin s.numEarly // k ∉ earlierStages s st t}
  let ν : ∀ _ : ι, FinDist (Equiv.Perm (Fin (p.mainN s.q))) :=
    fun _ => permUniform (p.mainN s.q)
  let μge := prodDist ν
  let S := blockStageEarly s st i t
  have hSt : ∀ e ∈ S, st.earlyStage e = t := fun e he => (Finset.mem_filter.1 he).2
  let S' : Finset ι := S.attach.image fun e => ⟨e.1, notMem_earlierStages_of_eq s st (hSt e.1 e.2)⟩
  let rawOf : ∀ k : ι, Equiv.Perm (Fin (p.mainN s.q)) → Fin (p.mainN s.q) :=
    fun k π => firstInPerm π (fixedStageList s st t x k.1) (fixedStageList_nonempty s st x k.1)
  let Lcap : ℝ := (Real.log (s.q : ℝ)) ^ 2
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hLcap_ge : 4 ≤ Lcap := by dsimp [Lcap]; nlinarith
  let Acol : Finset ι → (∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))) → Fin (p.mainN s.q) → ℝ :=
    fun T y c => ∑ k ∈ T, if rawOf k (y k) = c then s.blockWeight i (.inr k.1) else 0
  let Y : (∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))) → ℝ := fun y =>
    (∑ c : Fin (p.mainN s.q), (min (Acol S' y c) Lcap) ^ 2) - ∑ k ∈ S', (s.blockWeight i (.inr k.1)) ^ 2
  let Ydel : ι → (∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))) → ℝ := fun k₀ y =>
    (∑ c : Fin (p.mainN s.q), (min (Acol (S'.erase k₀) y c) Lcap) ^ 2) -
      ∑ k ∈ S'.erase k₀, (s.blockWeight i (.inr k.1)) ^ 2
  have hY_eq : ∀ y, truncSameSum s st (combine (earlierStages s st t) x y) i t = Y y := by
    intro y
    unfold truncSameSum
    dsimp [Y, Acol]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      congr 2
      rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
        ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [earlyRaw_combine_eq s st x y (hSt e.1 e.2)]
    · rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
        Finset.sum_attach S (fun e => (s.blockWeight i (.inr e)) ^ 2)]
  -- Upper bound on `μge.expect Y`: drop `min _ Lcap`, expand square minus diagonal!
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hEY_le : μge.expect Y ≤ Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
    have hpt : ∀ y, Y y ≤ ∑ k₁ ∈ S', ∑ k₂ ∈ S'.erase k₁,
        if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
          s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1)
        else 0 := by
      intro y
      have hmin : ∀ c, (min (Acol S' y c) Lcap) ^ 2 ≤ (Acol S' y c) ^ 2 := fun c =>
        pow_le_pow_left₀ (le_min (Finset.sum_nonneg fun k _ => by
          split_ifs <;> [exact s.hweight_nonneg i (.inr k.1); exact le_rfl]) (by linarith))
          (min_le_left _ _) 2
      have hexpand : (∑ c : Fin (p.mainN s.q), (Acol S' y c) ^ 2) - ∑ k ∈ S', (s.blockWeight i (.inr k.1)) ^ 2 =
          ∑ k₁ ∈ S', ∑ k₂ ∈ S'.erase k₁,
            if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
              s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1)
            else 0 := by
        have hsq : ∀ c : Fin (p.mainN s.q), (Acol S' y c) ^ 2 =
            ∑ k₁ ∈ S', ∑ k₂ ∈ S',
              (if rawOf k₁ (y k₁) = c then s.blockWeight i (.inr k₁.1) else 0) *
              (if rawOf k₂ (y k₂) = c then s.blockWeight i (.inr k₂.1) else 0) := fun c => by
          dsimp [Acol]; rw [sq, Finset.sum_mul_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        have hswap2 : (∑ k₁ ∈ S', ∑ c : Fin (p.mainN s.q), ∑ k₂ ∈ S',
              (if rawOf k₁ (y k₁) = c then s.blockWeight i (.inr k₁.1) else 0) *
              (if rawOf k₂ (y k₂) = c then s.blockWeight i (.inr k₂.1) else 0)) =
            ∑ k₁ ∈ S', ∑ k₂ ∈ S',
              if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
                s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1)
              else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.sum_eq_single (rawOf k₁ (y k₁))]
          · by_cases h : rawOf k₁ (y k₁) = rawOf k₂ (y k₂)
            · simp [h]
            · simp [h, Ne.symm h]
          · intro c _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hswap2]
        have hdiag : ∀ k₁ ∈ S',
            (∑ k₂ ∈ S', if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
                s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) else 0) =
            (s.blockWeight i (.inr k₁.1)) ^ 2 +
            ∑ k₂ ∈ S'.erase k₁, if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
              s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) else 0 := by
          intro k₁ hk₁
          rw [← Finset.add_sum_erase S' _ hk₁, sq]
          simp only [↓reduceIte]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
        ring
      calc
        Y y ≤ (∑ c : Fin (p.mainN s.q), (Acol S' y c) ^ 2) - ∑ k ∈ S', (s.blockWeight i (.inr k.1)) ^ 2 :=
          sub_le_sub_right (Finset.sum_le_sum fun c _ => hmin c) _
        _ = _ := hexpand
    calc
      μge.expect Y ≤ μge.expect (fun y => ∑ k₁ ∈ S', ∑ k₂ ∈ S'.erase k₁,
          if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
            s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1)
          else 0) := μge.expect_mono hpt
      _ = ∑ k₁ ∈ S', ∑ k₂ ∈ S'.erase k₁,
            s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) *
              μge.probOf {y | rawOf k₁ (y k₁) = rawOf k₂ (y k₂)} := by
        rw [μge.expect_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [μge.expect_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        have hrew : (fun y : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) =>
              if rawOf k₁ (y k₁) = rawOf k₂ (y k₂) then
                s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) else 0) =
            fun y => (s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1)) *
              FinDist.ind {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
                rawOf k₁ (y' k₁) = rawOf k₂ (y' k₂)} y := by
          ext y; by_cases h : rawOf k₁ (y k₁) = rawOf k₂ (y k₂) <;> simp [FinDist.ind, h]
        rw [hrew, μge.expect_const_mul, μge.expect_ind]
      _ ≤ ∑ k₁ ∈ S', ∑ k₂ ∈ S'.erase k₁,
            s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) /
              ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
        refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        have hne : k₂ ≠ k₁ := (Finset.mem_erase.1 hk₂).1
        rw [div_eq_mul_inv (s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1))]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (s.hweight_nonneg i (.inr k₁.1)) (s.hweight_nonneg i (.inr k₂.1)))
        rw [← μge.expect_ind, prodDist_expect_split_one ν k₁]
        calc
          ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν k₁).prob a *
              (prodDist (fun _ : {j // j ≠ k₁} => permUniform (p.mainN s.q))).expect
                (fun z => FinDist.ind {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
                  rawOf k₁ (y' k₁) = rawOf k₂ (y' k₂)} (insertCoord k₁ a z))
              ≤ ∑ a : Equiv.Perm (Fin (p.mainN s.q)), (ν k₁).prob a *
                  ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((ν k₁).nonneg a)
            have heq_f : (fun z : (j : {j // j ≠ k₁}) → Equiv.Perm (Fin (p.mainN s.q)) =>
                FinDist.ind {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
                  rawOf k₁ (y' k₁) = rawOf k₂ (y' k₂)} (insertCoord k₁ a z)) =
                fun z => FinDist.ind {b | rawOf k₂ b = rawOf k₁ a} (z ⟨k₂, hne⟩) := by
              ext z
              have h1 : (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₁ a z) k₁ = a := by
                simp [insertCoord]
              have h2 : (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₁ a z) k₂ = z ⟨k₂, hne⟩ := by
                simp [insertCoord, hne]
              unfold FinDist.ind
              have hiff : insertCoord k₁ a z ∈ {y' : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q)) |
                    rawOf k₁ (y' k₁) = rawOf k₂ (y' k₂)} ↔
                  z ⟨k₂, hne⟩ ∈ {b | rawOf k₂ b = rawOf k₁ a} := by
                show rawOf k₁ (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₁ a z k₁) =
                  rawOf k₂ (insertCoord (α := fun _ => Equiv.Perm (Fin (p.mainN s.q))) k₁ a z k₂) ↔
                  rawOf k₂ (z ⟨k₂, hne⟩) = rawOf k₁ a
                rw [h1, h2]; exact eq_comm
              by_cases hr : z ⟨k₂, hne⟩ ∈ {b | rawOf k₂ b = rawOf k₁ a}
              · simp [hr, hiff.2 hr]
              · simp [hr, mt hiff.1 hr]
            rw [heq_f, prodDist_expect_coord (fun _ : {j // j ≠ k₁} => permUniform (p.mainN s.q))
              ⟨k₂, hne⟩ (FinDist.ind {b | rawOf k₂ b = rawOf k₁ a}), FinDist.expect_ind]
            exact (firstInPerm_probOf_le _ _ (rawOf k₁ a)).trans
              (inv_anti₀ (by positivity) (earlyStageList_card_ge s st _ k₂.1))
          _ = ((599985 : ℝ) / 1000000 * (s.q : ℝ))⁻¹ := by
            rw [← Finset.sum_mul, (ν k₁).sum_eq_one, one_mul]
      _ ≤ ∑ k₁ ∈ S', ∑ k₂ ∈ S',
            s.blockWeight i (.inr k₁.1) * s.blockWeight i (.inr k₂.1) /
              ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
        refine Finset.sum_le_sum fun k₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k₁ S') fun k₂ _ _ =>
            div_nonneg (mul_nonneg (s.hweight_nonneg i (.inr k₁.1)) (s.hweight_nonneg i (.inr k₂.1))) (by positivity)
      _ = Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) := by
        have hXt_eq : ∑ k ∈ S', s.blockWeight i (.inr k.1) = Xt := by
          dsimp [Xt]
          rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)),
            Finset.sum_attach S (fun e => s.blockWeight i (.inr e))]
        simp_rw [← Finset.sum_div, ← Finset.mul_sum, hXt_eq, ← Finset.sum_mul, hXt_eq, sq]
  -- Deterministic `V ≤ 9 * (log q)^4 * q`
  have hdel : ∀ k₀ (y₁ y₂ : ∀ _ : ι, Equiv.Perm (Fin (p.mainN s.q))),
      (∀ k, k ≠ k₀ → y₁ k = y₂ k) → Ydel k₀ y₁ = Ydel k₀ y₂ := by
    intro k₀ y₁ y₂ hagree
    dsimp [Ydel]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    dsimp [Acol]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hagree k (Finset.mem_erase.1 hk).1]
  have hV_le : ∀ y, ∑ k₀ : ι, (Y y - Ydel k₀ y) ^ 2 ≤ 9 * (Real.log (s.q : ℝ)) ^ 4 * (s.q : ℝ) := by
    intro y
    have hosc : ∀ k₀ : ι, |Y y - Ydel k₀ y| ≤
        if k₀ ∈ S' then 3 * Lcap * s.blockWeight i (.inr k₀.1) else 0 := by
      intro k₀
      by_cases hm : k₀ ∈ S'
      · simp only [hm, ↓reduceIte]
        let c₀ := rawOf k₀ (y k₀)
        have hcol_eq : ∀ c : Fin (p.mainN s.q), c ≠ c₀ →
            Acol S' y c = Acol (S'.erase k₀) y c := by
          intro c hne
          dsimp [Acol]
          rw [← Finset.add_sum_erase S' _ hm]
          have : ¬ rawOf k₀ (y k₀) = c := fun h => hne h.symm
          simp [this]
        have hcol_c₀ : Acol S' y c₀ = s.blockWeight i (.inr k₀.1) + Acol (S'.erase k₀) y c₀ := by
          dsimp [Acol]
          rw [← Finset.add_sum_erase S' _ hm]
          simp only [c₀, ↓reduceIte]
        have hsum_diff :
            (∑ c : Fin (p.mainN s.q), (min (Acol S' y c) Lcap) ^ 2) -
            (∑ c : Fin (p.mainN s.q), (min (Acol (S'.erase k₀) y c) Lcap) ^ 2) =
            (min (Acol S' y c₀) Lcap) ^ 2 - (min (Acol (S'.erase k₀) y c₀) Lcap) ^ 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c₀]
          · intro c _ hne; rw [hcol_eq c hne, sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdiag_diff :
            (∑ k ∈ S', (s.blockWeight i (.inr k.1)) ^ 2) -
            (∑ k ∈ S'.erase k₀, (s.blockWeight i (.inr k.1)) ^ 2) =
            (s.blockWeight i (.inr k₀.1)) ^ 2 := by
          rw [← Finset.add_sum_erase S' _ hm]; ring
        have hY_diff : Y y - Ydel k₀ y =
            ((min (Acol S' y c₀) Lcap) ^ 2 - (min (Acol (S'.erase k₀) y c₀) Lcap) ^ 2) -
            (s.blockWeight i (.inr k₀.1)) ^ 2 := by
          dsimp [Y, Ydel]; linarith
        rw [hY_diff]
        set a := min (Acol (S'.erase k₀) y c₀) Lcap
        set b := min (Acol S' y c₀) Lcap
        set xw := s.blockWeight i (.inr k₀.1)
        have hxw0 : 0 ≤ xw := s.hweight_nonneg i (.inr k₀.1)
        have hxw1 : xw ≤ 1 := (s.hweight_le_U i (.inr k₀.1)).trans (Ustar_le_one p)
        have ha0 : 0 ≤ a := le_min (Finset.sum_nonneg fun k _ => by
          split_ifs <;> [exact s.hweight_nonneg i (.inr k.1); exact le_rfl]) (by linarith)
        have hab : a ≤ b := min_le_min_right Lcap (by linarith)
        have hbL : b ≤ Lcap := min_le_right _ _
        have haL : a ≤ Lcap := min_le_right _ _
        have hba : b - a ≤ xw := by
          rcases le_total (Acol (S'.erase k₀) y c₀) Lcap with h1 | h1
          · have ha_eq : a = Acol (S'.erase k₀) y c₀ := min_eq_left h1
            have hb_le : b ≤ Acol S' y c₀ := min_le_left _ _
            linarith
          · have ha_eq : a = Lcap := min_eq_right h1
            have hb_eq : b = Lcap := min_eq_right (by linarith)
            linarith
        have hsq_lo : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
        have hsq_hi : b ^ 2 - a ^ 2 ≤ 2 * Lcap * xw := by nlinarith
        have hxw_sq : xw ^ 2 ≤ Lcap * xw := by nlinarith
        rw [abs_le]
        constructor <;> nlinarith
      · simp only [hm, ↓reduceIte, Y, Ydel, Finset.erase_eq_of_notMem hm, sub_self, abs_zero, le_refl]
    have hsum_w : ∑ k₀ ∈ S', s.blockWeight i (.inr k₀.1) ≤ s.q := by
      have h1 : ∑ k₀ ∈ S', s.blockWeight i (.inr k₀.1) ≤ p.K * (s.q : ℝ) := by
        have hsub : S'.image (fun k => (Sum.inr k.1 : s.Site)) ⊆ Finset.univ := Finset.subset_univ _
        have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
        rw [Finset.sum_image (fun u _ v _ h => Subtype.ext (Sum.inr.inj h))] at ha
        exact (ha.trans (s.hweight_sum_sites i)).trans
          (mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _))
      have hK := K_le_const p
      norm_num at hK; nlinarith
    calc
      ∑ k₀ : ι, (Y y - Ydel k₀ y) ^ 2
          = ∑ k₀ : ι, |Y y - Ydel k₀ y| ^ 2 := by
        refine Finset.sum_congr rfl fun k₀ _ => (sq_abs _).symm
      _ ≤ ∑ k₀ : ι, (if k₀ ∈ S' then 3 * Lcap * s.blockWeight i (.inr k₀.1) else 0) ^ 2 :=
        Finset.sum_le_sum fun k₀ _ => pow_le_pow_left₀ (abs_nonneg _) (hosc k₀) 2
      _ = ∑ k₀ ∈ S', (9 * Lcap ^ 2) * (s.blockWeight i (.inr k₀.1)) ^ 2 := by
        have hrew : ∀ k₀ : ι,
            (if k₀ ∈ S' then 3 * Lcap * s.blockWeight i (.inr k₀.1) else 0) ^ 2 =
            if k₀ ∈ S' then (9 * Lcap ^ 2) * (s.blockWeight i (.inr k₀.1)) ^ 2 else 0 := by
          intro k₀; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun k₀ _ => hrew k₀, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ k₀ ∈ S', (9 * Lcap ^ 2) * s.blockWeight i (.inr k₀.1) := by
        refine Finset.sum_le_sum fun k₀ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h0 := s.hweight_nonneg i (.inr k₀.1)
        have h1 := (s.hweight_le_U i (.inr k₀.1)).trans (Ustar_le_one p)
        nlinarith
      _ = (9 * (Real.log (s.q : ℝ)) ^ 4) * ∑ k₀ ∈ S', s.blockWeight i (.inr k₀.1) := by
        rw [← Finset.mul_sum]; dsimp [Lcap]; ring
      _ ≤ 9 * (Real.log (s.q : ℝ)) ^ 4 * (s.q : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_w (by positivity)
  have hsub : {y | combine (earlierStages s st t) x y ∈ {ω : EarlySpace s |
        Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
          truncSameSum s st ω i t}} ⊆
      {y | (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤ |Y y - μge.expect Y|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, hY_eq y] at hy ⊢
    have h1 : (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤ Y y - μge.expect Y := by linarith
    exact h1.trans (le_abs_self _)
  exact (μge.probOf_mono hsub).trans
    (hTail ν Y Ydel hdel hV_le (by positivity) (by positivity))

end TCC4.M4
