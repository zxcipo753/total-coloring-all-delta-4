module

public import TCC4.Contracts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Section 3 & Section 6 Exponential Joint-Bound MGF Lemmas

Proves `TCC4.ExpJointTailStmt`:
1. `exp_joint_prefix_tail`: Exponential prefix tail for weighted events with joint probability
   `≤ β ^ |T|` (and optional anchor factor `β`), giving `(e * mean / t') ^ (t' / x)`.
2. `exp_joint_cut_traffic_mgf`: Cut-traffic MGF `E[exp(Y / 4)] ≤ exp(lam / 3)` for mutually
   exclusive per-site choices contributing `k v c ≤ 2` incidences with joint probability `≤ β ^ |T|`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.ProbTools

section PrefixTail

private lemma exp_mul_le_linear_unit {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (t * u) ≤ 1 + (Real.exp t - 1) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1 - u by linarith) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm] at hconv
  linarith

open Classical in
/-- **Part 1 of `ExpJointTailStmt`**: Prefix tail for events with joint probability `≤ β^|T|`. -/
theorem exp_joint_prefix_tail
    {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : FinDist Ω) (S : Finset ι) (A : Set Ω)
    (E : ι → Set Ω) (w : ι → ℝ) (β x t' : ℝ)
    (hβ : 0 < β) (hx : 0 < x) (ht' : 0 < t')
    (hw : ∀ v ∈ S, 0 ≤ w v ∧ w v ≤ x)
    (hjoint : ∀ T : Finset ι, T ⊆ S →
      μ.probOf (A ∩ ⋂ v ∈ T, E v) ≤ β ^ T.card * (if A = Set.univ then 1 else β))
    (hmean_lt : β * ∑ v ∈ S, w v < t')
    (hmean_pos : 0 < β * ∑ v ∈ S, w v) :
    μ.probOf (A ∩ {ω : Ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0}) ≤
      (if A = Set.univ then 1 else β) *
        (Real.exp 1 * (β * ∑ v ∈ S, w v) / t') ^ (t' / x) := by
  set mean : ℝ := β * ∑ v ∈ S, w v
  set cA : ℝ := if A = Set.univ then 1 else β
  have hcA_pos : 0 < cA := by
    dsimp [cA]
    split_ifs <;> linarith
  let lam : ℝ := Real.log (t' / mean) / x
  have hratio_gt : 1 < t' / mean := (one_lt_div hmean_pos).2 hmean_lt
  have hlam_pos : 0 < lam := div_pos (Real.log_pos hratio_gt) hx
  have hexp_lamx : Real.exp (lam * x) = t' / mean := by
    have hmul : lam * x = Real.log (t' / mean) := div_mul_cancel₀ _ hx.ne'
    rw [hmul, Real.exp_log (div_pos ht' hmean_pos)]
  let a : ι → ℝ := fun v => Real.exp (lam * w v) - 1
  have ha_nonneg : ∀ v ∈ S, 0 ≤ a v := fun v hv => by
    dsimp [a]
    have h1 : 1 ≤ Real.exp (lam * w v) := Real.one_le_exp (mul_nonneg hlam_pos.le (hw v hv).1)
    linarith
  -- Step 1: Pointwise expansion of `exp (lam * Y ω)` over subsets `T ⊆ S`.
  have hexp_expand : ∀ ω : Ω,
      Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0) =
        ∑ T ∈ S.powerset, (∏ v ∈ T, a v) * FinDist.ind (⋂ v ∈ T, E v) ω := by
    intro ω
    have hprod :
        Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0) =
          ∏ v ∈ S, (1 + a v * FinDist.ind (E v) ω) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : ω ∈ E v
      · simp [hv, a]
      · simp [hv]
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, FinDist.ind_biInter]
  -- Step 2: MGF bound on `ind A * exp (lam * Y)`.
  have hmgf :
      μ.expect (fun ω => FinDist.ind A ω * Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0)) ≤
        cA * Real.exp ((t' - mean) / x) := by
    have hpt :
        (fun ω => FinDist.ind A ω * Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0)) =
          fun ω => ∑ T ∈ S.powerset, (∏ v ∈ T, a v) * FinDist.ind (A ∩ ⋂ v ∈ T, E v) ω := by
      ext ω
      rw [hexp_expand ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [FinDist.ind_inter]
      ring
    rw [hpt, μ.expect_sum]
    calc
      ∑ T ∈ S.powerset, μ.expect (fun ω => (∏ v ∈ T, a v) * FinDist.ind (A ∩ ⋂ v ∈ T, E v) ω) =
          ∑ T ∈ S.powerset, (∏ v ∈ T, a v) * μ.probOf (A ∩ ⋂ v ∈ T, E v) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [μ.expect_const_mul, μ.expect_ind]
      _ ≤ ∑ T ∈ S.powerset, (∏ v ∈ T, a v) * (β ^ T.card * cA) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTS : T ⊆ S := Finset.mem_powerset.1 hT
        have hprod_nn : 0 ≤ ∏ v ∈ T, a v := Finset.prod_nonneg fun v hv => ha_nonneg v (hTS hv)
        exact mul_le_mul_of_nonneg_left (hjoint T hTS) hprod_nn
      _ = cA * ∑ T ∈ S.powerset, ∏ v ∈ T, (β * a v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        ring
      _ = cA * ∏ v ∈ S, (1 + β * a v) := by
        rw [Finset.prod_one_add]
      _ ≤ cA * ∏ v ∈ S, Real.exp (β * (w v / x) * (Real.exp (lam * x) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcA_pos.le
        refine Finset.prod_le_prod₀
          (fun v hv => by have := ha_nonneg v hv; positivity)
          fun v hv => ?_
        have hu0 : 0 ≤ w v / x := div_nonneg (hw v hv).1 hx.le
        have hu1 : w v / x ≤ 1 := (div_le_one hx).2 (hw v hv).2
        have hconv := exp_mul_le_linear_unit (t := lam * x) hu0 hu1
        have harg : (lam * x) * (w v / x) = lam * w v := by field_simp [hx.ne']
        rw [harg] at hconv
        have ha_le : a v ≤ (Real.exp (lam * x) - 1) * (w v / x) := by dsimp [a]; linarith
        have h1 : 1 + β * a v ≤ Real.exp (β * a v) := by
          linarith [Real.add_one_le_exp (β * a v)]
        have h2 : Real.exp (β * a v) ≤ Real.exp (β * (w v / x) * (Real.exp (lam * x) - 1)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [ha_le, hβ]
        exact h1.trans h2
      _ = cA * Real.exp ((t' - mean) / x) := by
        congr 1
        rw [← Real.exp_sum]
        congr 1
        rw [hexp_lamx]
        have hsum_eq :
            ∑ v ∈ S, β * (w v / x) * (t' / mean - 1) =
              (β * ∑ v ∈ S, w v) / x * (t' / mean - 1) := by
          calc
            ∑ v ∈ S, β * (w v / x) * (t' / mean - 1) =
                ∑ v ∈ S, (β / x * (t' / mean - 1)) * w v := by
              refine Finset.sum_congr rfl fun v _ => by ring
            _ = (β / x * (t' / mean - 1)) * ∑ v ∈ S, w v := (Finset.mul_sum _ _ _).symm
            _ = (β * ∑ v ∈ S, w v) / x * (t' / mean - 1) := by ring
        rw [hsum_eq]
        change mean / x * (t' / mean - 1) = (t' - mean) / x
        field_simp [hx.ne', hmean_pos.ne']
  -- Step 3: Exponential Markov inequality.
  have hsub :
      A ∩ {ω : Ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0} ⊆
        {ω : Ω | Real.exp (lam * t') ≤
          FinDist.ind A ω * Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0)} := by
    intro ω ⟨hA, hgt⟩
    change Real.exp (lam * t') ≤
      FinDist.ind A ω * Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0)
    rw [FinDist.ind_apply_mem hA, one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hgt) hlam_pos.le)
  have hmarkov :=
    probOf_ge_le_expect_div μ
      (fun ω => FinDist.ind A ω * Real.exp (lam * ∑ v ∈ S, if ω ∈ E v then w v else 0))
      (fun ω => mul_nonneg (FinDist.ind_nonneg A ω) (Real.exp_pos _).le)
      (Real.exp_pos (lam * t'))
  have hcalc :
      cA * Real.exp ((t' - mean) / x) / Real.exp (lam * t') ≤
        cA * (Real.exp 1 * mean / t') ^ (t' / x) := by
    have hdiv_eq :
        cA * Real.exp ((t' - mean) / x) / Real.exp (lam * t') =
          cA * Real.exp ((t' - mean) / x - lam * t') := by
      rw [mul_div_assoc, ← Real.exp_sub]
    rw [hdiv_eq]
    refine mul_le_mul_of_nonneg_left ?_ hcA_pos.le
    have hrpow : (Real.exp 1 * mean / t') ^ (t' / x) =
        Real.exp ((t' / x) * Real.log (Real.exp 1 * mean / t')) := by
      rw [Real.rpow_def_of_pos (div_pos (mul_pos (Real.exp_pos 1) hmean_pos) ht'), mul_comm]
    rw [hrpow]
    refine Real.exp_le_exp.2 ?_
    have hlog_eq : Real.log (Real.exp 1 * mean / t') = 1 - Real.log (t' / mean) := by
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hmean_pos).ne' ht'.ne',
        Real.log_mul (Real.exp_pos 1).ne' hmean_pos.ne', Real.log_exp,
        Real.log_div ht'.ne' hmean_pos.ne']
      ring
    rw [hlog_eq]
    have hmean_div_pos : 0 < mean / x := div_pos hmean_pos hx
    dsimp [lam]
    have halg : (t' - mean) / x - Real.log (t' / mean) / x * t' =
        t' / x * (1 - Real.log (t' / mean)) - mean / x := by
      field_simp [hx.ne']
      ring
    linarith
  exact ((μ.probOf_mono hsub).trans hmarkov).trans
    ((div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le).trans hcalc)

end PrefixTail

section CutTrafficMGF

private lemma exp_quarter_sub_one_le : Real.exp ((1 : ℝ) / 4) - 1 ≤ (1 : ℝ) / 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp ((1 : ℝ) / 4)) ^ 4 < ((4 : ℝ) / 3) ^ 4 := by
    rw [← Real.exp_nat_mul]
    have h1 : (4 : ℕ) * ((1 : ℝ) / 4) = 1 := by norm_num
    rw [h1]
    linarith [show (2.7182818286 : ℝ) < ((4 : ℝ) / 3) ^ 4 by norm_num]
  have hlt : Real.exp ((1 : ℝ) / 4) < (4 : ℝ) / 3 := by
    by_contra hge
    push Not at hge
    have : ((4 : ℝ) / 3) ^ 4 ≤ (Real.exp ((1 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  linarith

private lemma exp_half_sub_one_le : Real.exp ((1 : ℝ) / 2) - 1 ≤ (2 : ℝ) / 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp ((1 : ℝ) / 2)) ^ 2 < ((5 : ℝ) / 3) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h1]
    linarith [show (2.7182818286 : ℝ) < ((5 : ℝ) / 3) ^ 2 by norm_num]
  have hlt : Real.exp ((1 : ℝ) / 2) < (5 : ℝ) / 3 := by
    by_contra hge
    push Not at hge
    have : ((5 : ℝ) / 3) ^ 2 ≤ (Real.exp ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  linarith

private lemma exp_div_four_sub_one_le {k : ℕ} (hk : k ≤ 2) :
    Real.exp ((k : ℝ) / 4) - 1 ≤ (k : ℝ) / 3 := by
  match k with
  | 0 => simp
  | 1 => simpa using exp_quarter_sub_one_le
  | 2 =>
    have h2 : ((2 : ℕ) : ℝ) / 4 = (1 : ℝ) / 2 := by norm_num
    rw [h2]
    simpa using exp_half_sub_one_le
  | k + 3 => omega

open Classical in
/-- **Part 2 of `ExpJointTailStmt`**: Cut-traffic MGF `E[exp(Y / 4)] ≤ exp(lam / 3)`. -/
theorem exp_joint_cut_traffic_mgf
    {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (μ : FinDist Ω) (S : Finset ι) (C : Finset κ)
    (choose : ι → κ → Set Ω) (k : ι → κ → ℕ) (β : ℝ)
    (hβ : 0 ≤ β)
    (hdisj : ∀ v ∈ S, ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (choose v c₁) (choose v c₂))
    (hk : ∀ v ∈ S, ∀ c ∈ C, k v c ≤ 2)
    (hjoint : ∀ (T : Finset ι) (col : ι → κ), T ⊆ S → (∀ v ∈ T, col v ∈ C) →
      μ.probOf (⋂ v ∈ T, choose v (col v)) ≤ β ^ T.card) :
    μ.expect (fun ω =>
      Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4)) ≤
      Real.exp ((β * ∑ v ∈ S, ∑ c ∈ C, (k v c : ℝ)) / 3) := by
  let a : ι → κ → ℝ := fun v c => Real.exp ((k v c : ℝ) / 4) - 1
  have ha_nn : ∀ v c, 0 ≤ a v c := fun v c => by
    dsimp [a]
    have h1 : 1 ≤ Real.exp ((k v c : ℝ) / 4) := Real.one_le_exp (by positivity)
    linarith
  -- Step 1: Single-site identity via pairwise disjointness of `choose v c`.
  have hsite : ∀ v ∈ S, ∀ ω : Ω,
      Real.exp ((∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4) =
        1 + ∑ c ∈ C, a v c * FinDist.ind (choose v c) ω := by
    intro v hv ω
    by_cases hex : ∃ c₀ ∈ C, ω ∈ choose v c₀
    · rcases hex with ⟨c₀, hc₀, hmem₀⟩
      have huniq : ∀ c ∈ C, c ≠ c₀ → ω ∉ choose v c := fun c hc hne hmem =>
        Set.disjoint_left.1 (hdisj v hv c hc c₀ hc₀ hne) hmem hmem₀
      have hsum1 : (∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) = (k v c₀ : ℝ) := by
        rw [Finset.sum_eq_single c₀]
        · simp [hmem₀]
        · intro c hc hne
          simp [huniq c hc hne]
        · intro hnot; exact absurd hc₀ hnot
      have hsum2 : (∑ c ∈ C, a v c * FinDist.ind (choose v c) ω) = a v c₀ := by
        rw [Finset.sum_eq_single c₀]
        · simp [FinDist.ind_apply_mem hmem₀]
        · intro c hc hne
          simp [FinDist.ind_apply_notMem (huniq c hc hne)]
        · intro hnot; exact absurd hc₀ hnot
      rw [hsum1, hsum2]
      dsimp [a]
      ring
    · push Not at hex
      have hsum1 : (∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [hex c hc]
      have hsum2 : (∑ c ∈ C, a v c * FinDist.ind (choose v c) ω) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [FinDist.ind_apply_notMem (hex c hc)]
      rw [hsum1, hsum2]
      simp
  -- Step 2: Expand the product over `T ∈ S.powerset` and `col : T → C`.
  have hprod_expand : ∀ ω : Ω,
      Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4) =
        ∑ T ∈ S.powerset, ∑ col : (v : {v // v ∈ T}) → {c // c ∈ C},
          (∏ v : {v // v ∈ T}, a v.1 (col v).1) *
            FinDist.ind (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) ω := by
    intro ω
    have h1 :
        Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4) =
          ∏ v ∈ S, (1 + ∑ c ∈ C, a v c * FinDist.ind (choose v c) ω) := by
      have hdiv : (∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4 =
          ∑ v ∈ S, (∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4 := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hdiv, Real.exp_sum]
      exact Finset.prod_congr rfl fun v hv => hsite v hv ω
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.prod_coe_sort T (fun v => ∑ c ∈ C, a v c * FinDist.ind (choose v c) ω)]
    have hsum_coe : ∀ v : {v // v ∈ T},
        (∑ c ∈ C, a v.1 c * FinDist.ind (choose v.1 c) ω) =
          ∑ c : {c // c ∈ C}, a v.1 c.1 * FinDist.ind (choose v.1 c.1) ω := by
      intro v
      exact (Finset.sum_coe_sort C (fun c => a v.1 c * FinDist.ind (choose v.1 c) ω)).symm
    simp_rw [hsum_coe]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hind_iInter :
        FinDist.ind (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) ω =
          ∏ v : {v // v ∈ T}, FinDist.ind (choose v.1 (col v).1) ω := by
      have hEq : (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) =
          ⋂ v ∈ (Finset.univ : Finset {v // v ∈ T}), choose v.1 (col v).1 := by
        ext z; simp
      rw [hEq, FinDist.ind_biInter]
    rw [hind_iInter]
  -- Step 3: Expectation bound via `hjoint`.
  have hexp_le :
      μ.expect (fun ω =>
        Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4)) ≤
        ∏ v ∈ S, (1 + β * ∑ c ∈ C, a v c) := by
    have hEq :
        (fun ω => Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4)) =
          fun ω => ∑ T ∈ S.powerset, ∑ col : (v : {v // v ∈ T}) → {c // c ∈ C},
            (∏ v : {v // v ∈ T}, a v.1 (col v).1) *
              FinDist.ind (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) ω :=
      funext hprod_expand
    rw [hEq, μ.expect_sum]
    rw [Finset.prod_one_add]
    refine Finset.sum_le_sum fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.1 hT
    rw [μ.expect_sum]
    rcases C.eq_empty_or_nonempty with hC_empty | ⟨c₀, hc₀⟩
    · rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
      · have huniq : Unique ((v : {v // v ∈ (∅ : Finset ι)}) → {c // c ∈ C}) :=
          { default := fun v => False.elim (Finset.notMem_empty v.1 v.2)
            uniq := fun f => by ext v; exact False.elim (Finset.notMem_empty v.1 v.2) }
        rw [Finset.prod_empty]
        simp
      · have hisEmpty : IsEmpty ((v : {v // v ∈ T}) → {c // c ∈ C}) :=
          ⟨fun f => by
            let x : κ := (f ⟨v₀, hv₀⟩).1
            have hm : x ∈ C := (f ⟨v₀, hv₀⟩).2
            rw [hC_empty] at hm
            exact Finset.notMem_empty x hm⟩
        simp [hC_empty, Finset.prod_eq_zero hv₀]
    · have hterm_le :
          ∀ col : (v : {v // v ∈ T}) → {c // c ∈ C},
            μ.expect (fun ω => (∏ v : {v // v ∈ T}, a v.1 (col v).1) *
              FinDist.ind (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) ω) ≤
              (∏ v : {v // v ∈ T}, a v.1 (col v).1) * β ^ T.card := by
        intro col
        rw [μ.expect_const_mul, μ.expect_ind]
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun v _ => ha_nn v.1 (col v).1)
        let colExt : ι → κ := fun v => if h : v ∈ T then (col ⟨v, h⟩).1 else c₀
        have hcol_mem : ∀ v ∈ T, colExt v ∈ C := fun v hv => by
          simp [colExt, hv, (col ⟨v, hv⟩).2]
        have hset_eq :
            (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) =
              ⋂ v ∈ T, choose v (colExt v) := by
          ext ω
          simp only [Set.mem_iInter]
          constructor
          · intro h v hv
            simpa [colExt, hv] using h ⟨v, hv⟩
          · intro h v
            simpa [colExt, v.2] using h v.1 v.2
        rw [hset_eq]
        exact hjoint T colExt hTS hcol_mem
      calc
        ∑ col : (v : {v // v ∈ T}) → {c // c ∈ C},
            μ.expect (fun ω => (∏ v : {v // v ∈ T}, a v.1 (col v).1) *
              FinDist.ind (⋂ v : {v // v ∈ T}, choose v.1 (col v).1) ω) ≤
          ∑ col : (v : {v // v ∈ T}) → {c // c ∈ C},
            (∏ v : {v // v ∈ T}, a v.1 (col v).1) * β ^ T.card :=
          Finset.sum_le_sum fun col _ => hterm_le col
        _ = (∑ col : (v : {v // v ∈ T}) → {c // c ∈ C}, ∏ v : {v // v ∈ T}, a v.1 (col v).1) *
              β ^ T.card := (Finset.sum_mul _ _ _).symm
        _ = (∏ v : {v // v ∈ T}, ∑ c : {c // c ∈ C}, a v.1 c.1) * β ^ T.card := by
          rw [Fintype.prod_sum]
        _ = (∏ v ∈ T, ∑ c ∈ C, a v c) * β ^ T.card := by
          congr 1
          rw [← Finset.prod_coe_sort T (fun v => ∑ c ∈ C, a v c)]
          refine Fintype.prod_congr _ _ fun v => ?_
          exact Finset.sum_coe_sort C (fun c => a v.1 c)
        _ = ∏ v ∈ T, (β * ∑ c ∈ C, a v c) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  -- Step 4: Bound `1 + β * ∑ c, a v c ≤ exp (β * ∑ c, k v c / 3)`.
  calc
    μ.expect (fun ω =>
        Real.exp ((∑ v ∈ S, ∑ c ∈ C, if ω ∈ choose v c then (k v c : ℝ) else 0) / 4)) ≤
      ∏ v ∈ S, (1 + β * ∑ c ∈ C, a v c) := hexp_le
    _ ≤ ∏ v ∈ S, Real.exp (β * ∑ c ∈ C, ((k v c : ℝ) / 3)) := by
      refine Finset.prod_le_prod₀
        (fun v _ => by
          have hsum_nn : 0 ≤ ∑ c ∈ C, a v c := Finset.sum_nonneg fun c _ => ha_nn v c
          linarith [mul_nonneg hβ hsum_nn])
        fun v hv => ?_
      have h1 : 1 + β * ∑ c ∈ C, a v c ≤ Real.exp (β * ∑ c ∈ C, a v c) := by
        linarith [Real.add_one_le_exp (β * ∑ c ∈ C, a v c)]
      have h2 : Real.exp (β * ∑ c ∈ C, a v c) ≤ Real.exp (β * ∑ c ∈ C, ((k v c : ℝ) / 3)) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
        exact Finset.sum_le_sum fun c hc => exp_div_four_sub_one_le (hk v hv c hc)
      exact h1.trans h2
    _ = Real.exp ((β * ∑ v ∈ S, ∑ c ∈ C, (k v c : ℝ)) / 3) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      ring

/-- Combined export of `TCC4.ExpJointTailStmt`. -/
theorem exp_joint_tail : TCC4.ExpJointTailStmt :=
  ⟨fun μ S A E w β x t' hβ hx ht' hw hjoint hml hmp =>
    exp_joint_prefix_tail μ S A E w β x t' hβ hx ht' hw hjoint hml hmp,
   fun μ S C choose k β hβ hdisj hk hjoint =>
    exp_joint_cut_traffic_mgf μ S C choose k β hβ hdisj hk hjoint⟩

end CutTrafficMGF

end TCC4.M2
