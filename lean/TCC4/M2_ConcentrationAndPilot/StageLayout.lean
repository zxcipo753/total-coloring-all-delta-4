module

public import TCC4.M2_ConcentrationAndPilot.PilotStep1LLL

@[expose] public section

/-!
# Stage-0 Random Layout (Steps 2–4) and Assembly of `OrdinaryStageState s 0`

Given a deterministic Step-1 equalized pilot configuration `res : PilotStep1Result s`, this module
executes three sequential applications of the symmetric Lovász Local Lemma:
1. **Step 2 (`exists_ordStage`)**: Uniform assignment `ordStage : OrdV s → Fin p.B` controlling
   per-stage degree credit, aligned head incidences, block-stage weights, normalized cut-layout
   sums `hcut_layout_E`, and neighborhood head-tail counts `U_{v,k}`.
2. **Step 3 (`exists_earlyStage`)**: Uniform assignment `earlyStage : Fin s.numEarly → Fin p.B`
   controlling early-site degrees within each stage.
3. **Step 4 (`exists_headCap`)**: Independent `Bernoulli(π₂)` capacity assignment
   `cap : s.Head → Fin 2` controlling reserve-flag incidences, head-type counts on `W_k(v)` and
   `U_{k,c}(v)`, and two-sided Stage-0 occupancy tails `htails_W`, `htails_U`.

Combining Steps 1–4 establishes `TCC4.M2.stage0_exists`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.SpecGate TCC4.ProbTools

section LayoutHelpers

private lemma sum_div_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]

/-- Elementary decay bound: for every `c > 0`, eventually `2 * exp(-c * q / (log q)^2) ≤ 1 / q^100`. -/
lemma exists_two_exp_neg_div_log_sq_le {c : ℝ} (hc : 0 < c) :
    ∃ q₀ : ℕ, 20 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      2 * Real.exp (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) ≤ 1 / (q : ℝ) ^ 100 := by
  let q₀ : ℕ := max 20 (Nat.ceil (Real.exp (2424 / c)))
  refine ⟨q₀, le_max_left _ _, fun q hq => ?_⟩
  have hq20 : 20 ≤ q := le_trans (le_max_left _ _) hq
  have hq_exp : Real.exp (2424 / c) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hL_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hL_ge : 2424 / c ≤ Real.log (q : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hq_exp
    rwa [Real.log_exp] at this
  have hpow4 : (Real.log (q : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) ≤ (q : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (Real.log (q : ℝ)) hL_pos.le 4
    rwa [Real.exp_log hq_pos] at h
  have h24 : (Real.log (q : ℝ)) ^ 4 ≤ 24 * (q : ℝ) := by
    norm_num [Nat.factorial] at hpow4
    linarith
  have hcL : 2424 ≤ Real.log (q : ℝ) * c := (div_le_iff₀ hc).1 hL_ge
  have hcube : 101 * (Real.log (q : ℝ)) ^ 3 ≤ c * (q : ℝ) := by
    have hmul : 101 * (Real.log (q : ℝ)) ^ 4 ≤ c * (q : ℝ) * Real.log (q : ℝ) := by
      have : 101 * (24 * (q : ℝ)) ≤ (Real.log (q : ℝ) * c) * (q : ℝ) := by nlinarith
      linarith
    nlinarith
  have hexp_arg : -c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 ≤ -101 * Real.log (q : ℝ) := by
    rw [div_le_iff₀ (pow_pos hL_pos 2)]
    nlinarith
  have hexp_r : Real.exp (-101 * Real.log (q : ℝ)) = 1 / (q : ℝ) ^ 101 := by
    rw [show -101 * Real.log (q : ℝ) = -(((101 : ℕ) : ℝ) * Real.log (q : ℝ)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq_pos, one_div]
  calc
    2 * Real.exp (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2)
        ≤ 2 * Real.exp (-101 * Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_arg) (by norm_num)
    _ = 2 / (q : ℝ) ^ 101 := by rw [hexp_r]; ring
    _ ≤ 1 / (q : ℝ) ^ 100 := by
          rw [div_le_div_iff₀ (pow_pos hq_pos 101) (pow_pos hq_pos 100)]
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
          have hp : (0 : ℝ) < (q : ℝ) ^ 100 := pow_pos hq_pos 100
          nlinarith [show (q : ℝ) ^ 101 = (q : ℝ) * (q : ℝ) ^ 100 by ring]

/-- Elementary decay bound: for every `c > 0`, eventually `exp(-c * q) ≤ 1 / q^100`. -/
lemma exists_exp_neg_linear_le {c : ℝ} (hc : 0 < c) :
    ∃ q₀ : ℕ, 20 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      Real.exp (-c * (q : ℝ)) ≤ 1 / (q : ℝ) ^ 100 := by
  obtain ⟨q₀, hq₀, hbound⟩ := exists_two_exp_neg_div_log_sq_le hc
  refine ⟨q₀, hq₀, fun q hq => ?_⟩
  have hq20 : 20 ≤ q := le_trans hq₀ hq
  have h3q : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  have he3 : Real.exp 1 ≤ (q : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
  have hL1 : 1 ≤ Real.log (q : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
  have hL2 : 1 ≤ (Real.log (q : ℝ)) ^ 2 := by nlinarith
  have hcq : 0 ≤ c * (q : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg q)
  have harg : -c * (q : ℝ) ≤ -c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (q : ℝ)) ^ 2)]
    nlinarith
  have h1 := Real.exp_le_exp.2 harg
  have h2 := hbound q hq
  have hp := Real.exp_pos (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2)
  linarith

/-- Elementary growth bound: for every `C > 0`, eventually `C * log q ≤ q`. -/
lemma exists_const_mul_log_le {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℕ, 20 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → C * Real.log (q : ℝ) ≤ (q : ℝ) := by
  let q₀ : ℕ := max 20 (Nat.ceil (Real.exp (2 * C)))
  refine ⟨q₀, le_max_left _ _, fun q hq => ?_⟩
  have hq_exp : Real.exp (2 * C) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hq_exp
  have hL_ge : 2 * C ≤ Real.log (q : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hq_exp
  have hL_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by linarith) hL_ge
  have hsq : (Real.log (q : ℝ)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ (q : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (Real.log (q : ℝ)) hL_pos.le 2
    rwa [Real.exp_log hq_pos] at h
  norm_num [Nat.factorial] at hsq
  nlinarith

/-- Expectation of a function under `FinDist.uniform (Fin B)`. -/
lemma uniform_fin_expect {B : ℕ} (hB : 0 < B) (f : Fin B → ℝ) :
    haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    (FinDist.uniform (Fin B)).expect f = (∑ b : Fin B, f b) / (B : ℝ) := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  unfold FinDist.expect FinDist.uniform
  simp only [Fintype.card_fin, ← Finset.mul_sum, div_eq_inv_mul]

/-- Expectation of a point-mass weighted indicator under `FinDist.uniform (Fin B)`. -/
lemma uniform_fin_expect_ite {B : ℕ} (hB : 0 < B) (k : Fin B) (w : ℝ) :
    haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    (FinDist.uniform (Fin B)).expect (fun b => if b = k then w else 0) = w / (B : ℝ) := by
  rw [uniform_fin_expect hB]
  simp

/-- Strict upper Hoeffding tail for a sum of independent `[0, 1]`-valued coordinate functions on `A`,
with upper bound `|A| ≤ qCap`. -/
lemma hoeffding_coord_upper_gt {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (A : Finset ι) (g : ∀ i, α i → ℝ)
    (hg0 : ∀ i ∈ A, ∀ x, 0 ≤ g i x) (hg1 : ∀ i ∈ A, ∀ x, g i x ≤ 1)
    {m qCap t : ℝ} (hm : ∑ i ∈ A, (d i).expect (g i) = m)
    (hA : (A.card : ℝ) ≤ qCap) (_hq : 0 < qCap) (ht : 0 < t) :
    (prodDist d).probOf {ω | t < (∑ i ∈ A, g i (ω i)) - m} ≤
      Real.exp (-2 * t ^ 2 / qCap) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty] at hm ⊢
    subst hm
    have hemp : {ω : ∀ i, α i | t < 0 - 0} = ∅ := by
      ext ω; simp [not_lt.2 ht.le]
    rw [hemp, FinDist.probOf_empty]
    exact (Real.exp_pos _).le
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hne.card_pos
    have hind : MutuallyIndepVars (prodDist d) A (fun i ω => g i (ω i)) :=
      MutuallyIndepVars.of_coords d A g
    have hexp_eq : ∑ i ∈ A, (prodDist d).expect (fun ω => g i (ω i)) = m := by
      rw [← hm]
      exact Finset.sum_congr rfl fun i _ => prodDist_expect_coord d i (g i)
    have hsub : {ω : ∀ i, α i | t < (∑ i ∈ A, g i (ω i)) - m} ⊆
        {ω | t ≤ ∑ i ∈ A, (g i (ω i) - (prodDist d).expect (fun ω' => g i (ω' i)))} := by
      intro ω hω
      change t < (∑ i ∈ A, g i (ω i)) - m at hω
      change t ≤ ∑ i ∈ A, (g i (ω i) - (prodDist d).expect (fun ω' => g i (ω' i)))
      rw [Finset.sum_sub_distrib, hexp_eq]
      exact hω.le
    have hhoef := hoeffding_upper_le (prodDist d) A hind
      (fun i hi ω => hg0 i hi (ω i)) (fun i hi ω => hg1 i hi (ω i)) hne zero_lt_one ht.le
    have harg : -2 * t ^ 2 / ((A.card : ℝ) * (1 : ℝ) ^ 2) ≤ -2 * t ^ 2 / qCap := by
      simp only [one_pow, mul_one, neg_mul, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hA_pos hA
    exact ((prodDist d).probOf_mono hsub).trans (hhoef.trans (Real.exp_le_exp.2 harg))

/-- Strict two-sided Hoeffding tail for a sum of independent `[0, 1]`-valued coordinate functions. -/
lemma hoeffding_coord_abs_gt {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (A : Finset ι) (g : ∀ i, α i → ℝ)
    (hg0 : ∀ i ∈ A, ∀ x, 0 ≤ g i x) (hg1 : ∀ i ∈ A, ∀ x, g i x ≤ 1)
    {m qCap t : ℝ} (hm : ∑ i ∈ A, (d i).expect (g i) = m)
    (hA : (A.card : ℝ) ≤ qCap) (hq : 0 < qCap) (ht : 0 < t) :
    (prodDist d).probOf {ω | t < |(∑ i ∈ A, g i (ω i)) - m|} ≤
      2 * Real.exp (-2 * t ^ 2 / qCap) := by
  let g' : ∀ i, α i → ℝ := fun i x => 1 - g i x
  have hm' : ∑ i ∈ A, (d i).expect (g' i) = (A.card : ℝ) - m := by
    have hterm : ∀ i ∈ A, (d i).expect (g' i) = 1 - (d i).expect (g i) := fun i _ => by
      dsimp [g']
      rw [(d i).expect_sub, (d i).expect_const]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, hm]
  have hsub : {ω : ∀ i, α i | t < |(∑ i ∈ A, g i (ω i)) - m|} ⊆
      {ω | t < (∑ i ∈ A, g i (ω i)) - m} ∪
      {ω | t < (∑ i ∈ A, g' i (ω i)) - ((A.card : ℝ) - m)} := by
    intro ω hω
    change t < |(∑ i ∈ A, g i (ω i)) - m| at hω
    rcases lt_abs.1 hω with hpos | hneg
    · exact Or.inl hpos
    · right
      change t < (∑ i ∈ A, (1 - g i (ω i))) - ((A.card : ℝ) - m)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
  have hup := hoeffding_coord_upper_gt d A g hg0 hg1 hm hA hq ht
  have hlo := hoeffding_coord_upper_gt d A g'
    (fun i hi x => sub_nonneg.2 (hg1 i hi x))
    (fun i hi x => by dsimp [g']; linarith [hg0 i hi x])
    hm' hA hq ht
  exact ((prodDist d).probOf_mono hsub).trans
    (((prodDist d).probOf_union_le _ _).trans (by linarith))

lemma targetHead_eq_inl_adj {p : TCC4Params} (s : SiteSetup p) (u : OrdV s)
    (c : Fin (p.mainN s.q)) (w : Fin s.N) (h : s.targetHead u c = .inl w) :
    s.G.Adj u.1 w := by
  have hr : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
    unfold SiteSetup.targetHead at h
    cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
    | none => simp [hrh] at h
    | some w' => simp [hrh] at h; exact congrArg some h
  exact ((realHead_eq_some_iff s).1 hr).1

lemma realHead_inj_color {p : TCC4Params} (s : SiteSetup p) (u w : Fin s.N)
    {c₁ c₂ : Fin s.q} (h₁ : s.realHead u c₁ = some w) (h₂ : s.realHead u c₂ = some w) :
    c₁ = c₂ := by
  obtain ⟨_, hφ₁⟩ := (realHead_eq_some_iff s).1 h₁
  obtain ⟨_, hφ₂⟩ := (realHead_eq_some_iff s).1 h₂
  exact Option.some.inj (hφ₁.symm.trans hφ₂)

private lemma card_ord_sending_to_real_in_bin_le {p : TCC4Params} (s : SiteSetup p)
    (w : Fin s.N) (k : Fin p.B) (hq_pos : 0 < s.q) :
    (Finset.univ.filter fun u : OrdV s =>
      ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card ≤ binSize p s.q k := by
  classical
  unfold binSize
  refine Finset.card_le_card_of_injOn
    (fun u => if h : ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w
      then Classical.choose h else ⟨0, mainN_pos_of_pos p hq_pos⟩) ?_ ?_
  · intro u hu
    have hex := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
    simp only [Finset.mem_coe, dite_eq_left hex]
    exact (Classical.choose_spec hex).1
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hex₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 hu₁)).2
    have hex₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 hu₂)).2
    simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
    have ht₁ := (Classical.choose_spec hex₁).2
    have ht₂ := (Classical.choose_spec hex₂).2
    rw [hEq] at ht₁
    exact targetHead_injective_tail s _ (ht₁.trans ht₂.symm)

private lemma card_ord_adj_block_le' {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks) :
    (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card ≤
      2 * s.q ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w) ⊆
      (s.blockVerts i).biUnion fun w => Finset.univ.filter fun u : OrdV s => s.G.Adj w u.1 := by
    intro u hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨w, hw, hadj⟩
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj.symm⟩⟩
  have hblock_le : (s.blockVerts i).card ≤ 2 * s.q := by
    have h1 := s.hblock_card_hi i
    have hε := p.ε₀_le
    have h2 : ((s.blockVerts i).card : ℝ) ≤ 2 * (s.q : ℝ) := by
      unfold TCC4Params.a at h1
      norm_num at hε h1 ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) s.q]
    exact_mod_cast h2
  have hdeg : ∀ w : Fin s.N, (Finset.univ.filter fun u : OrdV s => s.G.Adj w u.1).card ≤ s.q := by
    intro w
    have hinj : (Finset.univ.filter fun u : OrdV s => s.G.Adj w u.1).card ≤
        (Finset.univ.filter fun x : Fin s.N => s.G.Adj w x).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ u.1,
          (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2⟩))
        (fun _ _ _ _ h => Subtype.ext h)
    rw [card_G_neighbors_eq s w] at hinj
    have := s.hq_lo
    omega
  calc
    _ ≤ ∑ w ∈ s.blockVerts i, (Finset.univ.filter fun u : OrdV s => s.G.Adj w u.1).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ s.blockVerts i, s.q := Finset.sum_le_sum fun w _ => hdeg w
    _ = (s.blockVerts i).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * s.q) * s.q := Nat.mul_le_mul_right s.q hblock_le
    _ = 2 * s.q ^ 2 := by ring

private lemma card_ord_pos_blockWeight_le' {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks) :
    (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).card ≤ 2 * s.q ^ 2 := by
  refine (Finset.card_le_card fun u hu => ?_).trans (card_ord_adj_block_le' s i)
  obtain ⟨v, hv, w, hw, hadj⟩ := s.hweight_support i (.inl u) (Finset.mem_filter.1 hu).2
  simp only [Finset.mem_singleton] at hv
  subst hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ u, w, hw, hadj⟩

lemma card_ord_targetHead_eq_le {p : TCC4Params} (s : SiteSetup p) (h₀ : s.Head) :
    (Finset.univ.filter fun u : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead u c = h₀).card ≤ s.q := by
  classical
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  cases h₀ with
  | inl w => exact (card_sendersOf_le s w).trans hdq
  | inr vc =>
    have hsub : (Finset.univ.filter fun u : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead u c = .inr vc) ⊆
        {vc.1} := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨c, hc⟩
      unfold SiteSetup.targetHead at hc
      cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
      | some w => simp [hrh] at hc
      | none => simp [hrh] at hc; exact Finset.mem_singleton.2 (Prod.mk.inj hc).1
    exact (Finset.card_le_card hsub).trans (by simp; have := s.hq_lo; omega)

lemma binSize_ge_div_sub_one (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    (p.mainN q : ℝ) / (p.B : ℝ) - 1 ≤ (binSize p q k : ℝ) := by
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hlo : p.mainN q / p.B ≤ binSize p q k := (binSize_bounds p q k).1
  have hdiv : p.mainN q < p.B * (p.mainN q / p.B + 1) := by
    have h1 := Nat.div_add_mod (p.mainN q) p.B
    have h2 := Nat.mod_lt (p.mainN q) p.B_pos
    nlinarith
  have hdiv_r : (p.mainN q : ℝ) ≤ (p.B : ℝ) * ((p.mainN q / p.B : ℕ) : ℝ) + (p.B : ℝ) := by
    have : (p.mainN q : ℝ) < (p.B : ℝ) * (((p.mainN q / p.B : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
    linarith
  have hlo_r : ((p.mainN q / p.B : ℕ) : ℝ) ≤ (binSize p q k : ℝ) := by exact_mod_cast hlo
  rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]
  nlinarith

lemma blockStageWeight_eq_sum_supp {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks)
    (k : Fin p.B) (ordStage : OrdV s → Fin p.B) :
    (∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k), s.blockWeight i (.inl u)) =
      ∑ u ∈ Finset.univ.filter (fun u : OrdV s => 0 < s.blockWeight i (.inl u)),
        if ordStage u = k then s.blockWeight i (.inl u) else 0 := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hpos : 0 < s.blockWeight i (.inl u)
  · simp [hpos]
  · have hzero : s.blockWeight i (.inl u) = 0 :=
      le_antisymm (not_lt.1 hpos) (s.hweight_nonneg i (.inl u))
    simp [hzero]

lemma cutLayoutE_eq_sum_supp {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks)
    (ordStage : OrdV s → Fin p.B) :
    (∑ k : Fin p.B,
      ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k),
        ((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
        (binSize p s.q k : ℝ)) =
      ∑ u ∈ Finset.univ.filter (fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w),
        (((colorBin p s.q (ordStage u)).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) /
          (binSize p s.q (ordStage u) : ℝ) := by
  classical
  let a : OrdV s → Fin p.B → ℝ := fun u k =>
    (((colorBin p s.q k).filter fun c =>
      ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) /
      (binSize p s.q k : ℝ)
  have hlhs :
      (∑ k : Fin p.B,
        ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k),
          ((colorBin p s.q k).filter fun c =>
            ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
          (binSize p s.q k : ℝ)) =
        ∑ u : OrdV s, a u (ordStage u) := by
    have h1 : ∀ k : Fin p.B,
        ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k),
          ((colorBin p s.q k).filter fun c =>
            ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
          (binSize p s.q k : ℝ) =
          ∑ u : OrdV s, if ordStage u = k then a u k else 0 := by
      intro k
      rw [Nat.cast_sum, sum_div_real, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by simp
  rw [hlhs]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hadj : ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w
  · simp [hadj, a]
  · simp only [hadj, ↓reduceIte, a]
    have hemp : ((colorBin p s.q (ordStage u)).filter fun c =>
        ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro c _ ⟨w, hw, ht⟩
      exact hadj ⟨w, hw, targetHead_eq_inl_adj s u c w ht⟩
    simp [hemp]

lemma sum_colorBin_filter_card {p : TCC4Params} (q : ℕ) (P : Fin (p.mainN q) → Prop)
    [DecidablePred P] :
    ∑ k : Fin p.B, ((colorBin p q k).filter P).card = (Finset.univ.filter P).card := by
  classical
  have hEq : (Finset.univ : Finset (Fin p.B)).biUnion (fun k => (colorBin p q k).filter P) =
      Finset.univ.filter P := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, colorBin]
    exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨binOf p q c, rfl, hp⟩⟩
  rw [← hEq, Finset.card_biUnion]
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  simp only [Finset.mem_filter, colorBin, Finset.mem_univ, true_and] at hc₁ hc₂
  exact hne (hc₁.1.symm.trans hc₂.1)

end LayoutHelpers

section Step2OrdStage

open Classical in
/-- Deterministic output of Step 2 (`ordStage` LLL). -/
structure OrdStageResult {p : TCC4Params} (s : SiteSetup p) (res : PilotStep1Result s) where
  ordStage : OrdV s → Fin p.B
  hdeg_credit : ∀ v (k : Fin p.B),
    (((Finset.univ.filter fun u : OrdV s =>
      s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s res.z) ∧ ordStage u = k).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * p.Dstar * (binSize p s.q k : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  haligned_head : ∀ (w : Fin s.N) (k : Fin p.B),
    (((Finset.univ.filter fun u : OrdV s =>
      u ∈ VremSet s (toOffer s res.z) ∧ ordStage u = k ∧
        ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * (binSize p s.q k : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hblock_stage_weight : ∀ (i : Fin s.numBlocks) (k : Fin p.B),
    (∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k),
        s.blockWeight i (.inl u)) ≤
      (101 : ℝ) / 100 * p.Dstar *
        (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
        (binSize p s.q k : ℝ)
  hcut_layout_E : ∀ i : Fin s.numBlocks,
    (∑ k : Fin p.B,
      ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => ordStage u = k),
        ((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
        (binSize p s.q k : ℝ)) ≤
      p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  htails_U_mid : ∀ (v : OrdV s) (k : Fin p.B) (c : Fin (p.mainN s.q)),
    let Uvk := Finset.univ.filter fun u : OrdV s =>
      s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s res.z) ∧ ordStage u = k
    |((Uvk.filter fun u => JBit s res.z (s.targetHead u c) = true).card : ℝ) -
        TCC4Params.γ * (Uvk.card : ℝ)| ≤
      (s.q : ℝ) / (4 * Real.log (s.q : ℝ))

private lemma probOf_s2BlockWeight_le {p : TCC4Params} (s : SiteSetup p)
    (hq5 : 1000 * p.B + 200 ≤ s.q)
    (hdecay : Real.exp (-(min TCC4Params.κ p.K / (1000000 * (p.B : ℝ))) * (s.q : ℝ)) ≤ 1 / (s.q : ℝ) ^ 100)
    (i : Fin s.numBlocks) (k : Fin p.B) :
    haveI : Nonempty (Fin p.B) := ⟨⟨0, p.B_pos⟩⟩
    (prodDist fun _ : OrdV s => FinDist.uniform (Fin p.B)).probOf
      {σ | (101 : ℝ) / 100 * p.Dstar *
        (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) * (binSize p s.q k : ℝ) <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k), s.blockWeight i (.inl u)} ≤
      1 / (s.q : ℝ) ^ 100 := by
  classical
  have hB_pos : 0 < p.B := p.B_pos
  have : Nonempty (Fin p.B) := ⟨⟨0, hB_pos⟩⟩
  have hB_r : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 hB_pos
  have hq_pos_nat : 0 < s.q := by omega
  have hq_r : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  let dCoord : OrdV s → FinDist (Fin p.B) := fun _ => FinDist.uniform (Fin p.B)
  let A := Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
  let fCoord : OrdV s → Fin p.B → ℝ := fun u b => if b = k then s.blockWeight i (.inl u) else 0
  let Mi : ℝ := if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K
  have hMi_cut : s.cutRatio i ≤ Mi := by dsimp [Mi]; split_ifs with h <;> [exact le_rfl; exact s.hcut_le i]
  have hMi_lo : min TCC4Params.κ p.K ≤ Mi := by
    dsimp [Mi]; split_ifs with h <;> [exact (min_le_left _ _).trans h; exact min_le_right _ _]
  have hMi_pos : 0 < Mi := lt_of_lt_of_le (lt_min κ_pos p.K_pos) hMi_lo
  let μ_ub : ℝ := Mi * (s.q : ℝ) / (p.B : ℝ)
  have hμ_pos : 0 < μ_ub := by positivity
  have hexp_le : ∑ u ∈ A, (prodDist dCoord).expect (fun σ => fCoord u (σ u)) ≤ μ_ub := by
    have hterm : ∀ u ∈ A, (prodDist dCoord).expect (fun σ => fCoord u (σ u)) =
        s.blockWeight i (.inl u) / (p.B : ℝ) := fun u _ => by
      rw [prodDist_expect_coord dCoord u (fCoord u)]
      exact uniform_fin_expect_ite hB_pos k _
    rw [Finset.sum_congr rfl hterm, ← sum_div_real]
    have hsum_w : ∑ u ∈ A, s.blockWeight i (.inl u) ≤ s.cutRatio i * (s.q : ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg fun u => s.hweight_nonneg i (.inl u)).trans (sum_ord_blockWeight_le s i)
    exact div_le_div_of_nonneg_right (hsum_w.trans (by nlinarith)) hB_r.le
  have hDm : (499 : ℝ) / 500 * ((s.q : ℝ) / (p.B : ℝ)) ≤ p.Dstar * (binSize p s.q k : ℝ) := by
    have h1 := binSize_ge_div_sub_one p s.q k
    have h2 : (s.q : ℝ) ≤ p.Dstar * (p.mainN s.q : ℝ) := by
      have := q_div_mainN_le_Dstar p hq_pos_nat
      rwa [div_le_iff₀ (Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos_nat))] at this
    have hD2 : p.Dstar < 2 := Dstar_lt_two p
    have hqB : 1000 * (p.B : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1000 * p.B ≤ s.q)
    have hmul : p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ) - 1) ≤ p.Dstar * (binSize p s.q k : ℝ) :=
      mul_le_mul_of_nonneg_left h1 p.Dstar_pos.le
    have hqdiv : (s.q : ℝ) / (p.B : ℝ) ≤ p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hB_r.le
    have h2le : (2 : ℝ) ≤ (1 : ℝ) / 500 * ((s.q : ℝ) / (p.B : ℝ)) := by
      rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
    linarith [show p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ) - 1) =
      p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ)) - p.Dstar by ring]
  have hthr : (1 + (1 : ℝ) / 200) * μ_ub ≤ (101 : ℝ) / 100 * p.Dstar * Mi * (binSize p s.q k : ℝ) := by
    have hrew : μ_ub = Mi * ((s.q : ℝ) / (p.B : ℝ)) := by dsimp [μ_ub]; ring
    rw [hrew]
    nlinarith
  have hsub : {σ : OrdV s → Fin p.B | (101 : ℝ) / 100 * p.Dstar * Mi * (binSize p s.q k : ℝ) <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k), s.blockWeight i (.inl u)} ⊆
      {σ | (1 + (1 : ℝ) / 200) * μ_ub < ∑ u ∈ A, fCoord u (σ u)} := by
    intro σ hσ
    change (101 : ℝ) / 100 * p.Dstar * Mi * (binSize p s.q k : ℝ) < _ at hσ
    rw [blockStageWeight_eq_sum_supp] at hσ
    exact lt_of_le_of_lt hthr hσ
  have hf0 : ∀ u ∈ A, ∀ σ : OrdV s → Fin p.B, 0 ≤ fCoord u (σ u) := fun u _ σ => by
    change 0 ≤ if σ u = k then s.blockWeight i (.inl u) else 0
    split_ifs <;> [exact s.hweight_nonneg i (.inl u); exact le_rfl]
  have hf1 : ∀ u ∈ A, ∀ σ : OrdV s → Fin p.B, fCoord u (σ u) ≤ 1 := fun u _ σ => by
    change (if σ u = k then s.blockWeight i (.inl u) else 0) ≤ 1
    split_ifs <;> [exact ord_blockWeight_le_one s i u; exact zero_le_one]
  have hch := chernoff_upper_lt (prodDist dCoord) A
    (MutuallyIndepVars.of_coords dCoord A fCoord) hf0 hf1 hexp_le hμ_pos.le
    (δ := (1 : ℝ) / 200) (by norm_num)
  have harg : -(((1 : ℝ) / 200) ^ 2 / (2 + (1 : ℝ) / 200)) * μ_ub ≤
      -(min TCC4Params.κ p.K / (1000000 * (p.B : ℝ))) * (s.q : ℝ) := by
    have hc1 : (1 : ℝ) / 1000000 ≤ ((1 : ℝ) / 200) ^ 2 / (2 + (1 : ℝ) / 200) := by norm_num
    have hc2 : min TCC4Params.κ p.K * ((s.q : ℝ) / (p.B : ℝ)) ≤ μ_ub := by
      dsimp [μ_ub]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hMi_lo (by positivity)
    have hrew : (1 : ℝ) / 1000000 * (min TCC4Params.κ p.K * ((s.q : ℝ) / (p.B : ℝ))) =
        min TCC4Params.κ p.K / (1000000 * (p.B : ℝ)) * (s.q : ℝ) := by ring
    have hpos1 : 0 < min TCC4Params.κ p.K * ((s.q : ℝ) / (p.B : ℝ)) :=
      mul_pos (lt_min κ_pos p.K_pos) (div_pos hq_r hB_r)
    nlinarith
  exact ((prodDist dCoord).probOf_mono hsub).trans (hch.trans ((Real.exp_le_exp.2 harg).trans hdecay))

private lemma probOf_s2CutLayoutE_le {p : TCC4Params} (s : SiteSetup p)
    (hq5 : 1000 * p.B + 200 ≤ s.q)
    (hlin : (16 * (p.B : ℝ) + 8) * Real.log (s.q : ℝ) ≤ (s.q : ℝ))
    (hqK : Real.exp (1 / p.K) ≤ (s.q : ℝ))
    (hdecay : 2 * Real.exp (-((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) ≤ 1 / (s.q : ℝ) ^ 100)
    (i : Fin s.numBlocks) :
    haveI : Nonempty (Fin p.B) := ⟨⟨0, p.B_pos⟩⟩
    (prodDist fun _ : OrdV s => FinDist.uniform (Fin p.B)).probOf
      {σ | p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        ∑ k : Fin p.B,
          ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k),
            ((colorBin p s.q k).filter fun c =>
              ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
            (binSize p s.q k : ℝ)} ≤
      1 / (s.q : ℝ) ^ 100 := by
  classical
  have hB_pos : 0 < p.B := p.B_pos
  have : Nonempty (Fin p.B) := ⟨⟨0, hB_pos⟩⟩
  have hB_r : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 hB_pos
  have hq_pos_nat : 0 < s.q := by omega
  have hq_r : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hL_pos : 0 < Real.log (s.q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s.q))
  let dCoord : OrdV s → FinDist (Fin p.B) := fun _ => FinDist.uniform (Fin p.B)
  let A := Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w
  let g : OrdV s → Fin p.B → ℝ := fun u k =>
    (((colorBin p s.q k).filter fun c =>
      ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) /
      (binSize p s.q k : ℝ)
  have hn_half : (s.q : ℝ) / 2 ≤ (p.mainN s.q : ℝ) := mainN_ge_half_q p s.q
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := by linarith
  have hqB : 1000 * (p.B : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1000 * p.B ≤ s.q)
  have hnB_pos : (0 : ℝ) < (p.mainN s.q : ℝ) - (p.B : ℝ) := by linarith
  have hmk_pos : ∀ k : Fin p.B, (0 : ℝ) < (binSize p s.q k : ℝ) := fun k => by
    have := binSize_ge_div_sub_one p s.q k
    have : (2 : ℝ) ≤ (p.mainN s.q : ℝ) / (p.B : ℝ) := by rw [le_div_iff₀ hB_r]; linarith
    linarith
  let M : ℝ := p.Dstar * p.K * (s.q : ℝ) + 8 * (p.B : ℝ)
  have hM_pos : 0 < M := by have := p.Dstar_pos; have := p.K_pos; positivity
  have hexp_le : ∑ u ∈ A, (prodDist dCoord).expect (fun σ => g u (σ u)) ≤ M := by
    have hBm : ∀ k : Fin p.B, 1 / ((p.B : ℝ) * (binSize p s.q k : ℝ)) ≤
        1 / ((p.mainN s.q : ℝ) - (p.B : ℝ)) := fun k => by
      refine one_div_le_one_div_of_le hnB_pos ?_
      have h1 := binSize_ge_div_sub_one p s.q k
      have h2 := mul_le_mul_of_nonneg_left h1 hB_r.le
      field_simp [hB_r.ne'] at h2
      linarith
    have hterm : ∀ u ∈ A, (prodDist dCoord).expect (fun σ => g u (σ u)) ≤
        (∑ k : Fin p.B, (((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ)) /
          ((p.mainN s.q : ℝ) - (p.B : ℝ)) := fun u _ => by
      rw [prodDist_expect_coord dCoord u (g u), uniform_fin_expect hB_pos, sum_div_real, sum_div_real]
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [g]
      rw [div_div, mul_comm (binSize p s.q k : ℝ) (p.B : ℝ)]
      have hnn : (0 : ℝ) ≤ (((colorBin p s.q k).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) := Nat.cast_nonneg _
      simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left (hBm k) hnn
    have htot : ∑ u ∈ A, ∑ k : Fin p.B, (((colorBin p s.q k).filter fun c =>
        ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) ≤ p.K * (s.q : ℝ) ^ 2 := by
      have hinner : ∀ u : OrdV s,
          ∑ k : Fin p.B, (((colorBin p s.q k).filter fun c =>
            ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) =
          ((Finset.univ.filter fun c : Fin (p.mainN s.q) =>
            ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ) := fun u => by
        rw [← Nat.cast_sum, sum_colorBin_filter_card]
      simp_rw [hinner]
      have hall : (∑ u : OrdV s, ((Finset.univ.filter fun c : Fin (p.mainN s.q) =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℝ)) ≤ s.cutRatio i * (s.q : ℝ) ^ 2 := by
        rw [← Nat.cast_sum]
        exact sum_card_block_sends_le s i
      have h1 := (Finset.sum_le_univ_sum_of_nonneg (s := A) fun _ => (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)).trans hall
      exact h1.trans (mul_le_mul_of_nonneg_right (s.hcut_le i) (sq_nonneg _))
    have hqnB : p.K * (s.q : ℝ) ^ 2 / ((p.mainN s.q : ℝ) - (p.B : ℝ)) ≤ M := by
      have hident : (s.q : ℝ) / ((p.mainN s.q : ℝ) - (p.B : ℝ)) =
          (s.q : ℝ) / (p.mainN s.q : ℝ) +
            (s.q : ℝ) * (p.B : ℝ) / ((p.mainN s.q : ℝ) * ((p.mainN s.q : ℝ) - (p.B : ℝ))) := by
        field_simp [hn_pos.ne', hnB_pos.ne']; ring
      have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := q_div_mainN_le_Dstar p hq_pos_nat
      have hK1 : p.K < 1 := K_lt_one p
      have hrem : (s.q : ℝ) / ((p.mainN s.q : ℝ) - (p.B : ℝ)) ≤ p.Dstar + 8 * (p.B : ℝ) / (s.q : ℝ) := by
        rw [hident]
        have hfrac : (s.q : ℝ) * (p.B : ℝ) / ((p.mainN s.q : ℝ) * ((p.mainN s.q : ℝ) - (p.B : ℝ))) ≤
            8 * (p.B : ℝ) / (s.q : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hn_pos hnB_pos) hq_r]
          have hq4 : (s.q : ℝ) / 4 ≤ (p.mainN s.q : ℝ) - (p.B : ℝ) := by linarith
          have : (s.q : ℝ) * (s.q : ℝ) ≤ 8 * ((p.mainN s.q : ℝ) * ((p.mainN s.q : ℝ) - (p.B : ℝ))) := by nlinarith
          nlinarith
        linarith
      calc
        p.K * (s.q : ℝ) ^ 2 / ((p.mainN s.q : ℝ) - (p.B : ℝ))
            = (p.K * (s.q : ℝ)) * ((s.q : ℝ) / ((p.mainN s.q : ℝ) - (p.B : ℝ))) := by ring
        _ ≤ (p.K * (s.q : ℝ)) * (p.Dstar + 8 * (p.B : ℝ) / (s.q : ℝ)) :=
              mul_le_mul_of_nonneg_left hrem (mul_nonneg p.K_pos.le hq_r.le)
        _ = p.Dstar * p.K * (s.q : ℝ) + p.K * (8 * (p.B : ℝ)) := by field_simp [hq_r.ne']
        _ ≤ M := by dsimp [M]; nlinarith
    exact ((Finset.sum_le_sum hterm).trans (by rw [← sum_div_real]; exact div_le_div_of_nonneg_right htot hnB_pos.le)).trans hqnB
  let δ : ℝ := (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) / M
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one hM_pos]
    have hLK : 1 / p.K ≤ Real.log (s.q : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hqK
    have hKL : 1 ≤ Real.log (s.q : ℝ) * p.K := (div_le_iff₀ p.K_pos).1 hLK
    have h1 : (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤ p.K * (s.q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hD1 := p.Dstar_gt_one
    have hKq : 0 < p.K * (s.q : ℝ) := mul_pos p.K_pos hq_r
    dsimp [M]; nlinarith
  have h8B : 8 * (p.B : ℝ) ≤ (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hthr : (1 + δ) * M ≤ p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) := by
    have h1 : (1 + δ) * M = M + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) := by
      dsimp [δ]; field_simp [hM_pos.ne']
    have h2 : (s.q : ℝ) / Real.log (s.q : ℝ) = 2 * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by ring
    rw [h1, h2]; dsimp [M]; linarith
  have hsub : {σ : OrdV s → Fin p.B | p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        ∑ k : Fin p.B,
          ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k),
            ((colorBin p s.q k).filter fun c =>
              ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
            (binSize p s.q k : ℝ)} ⊆
      {σ | (1 + δ) * M < ∑ u ∈ A, g u (σ u)} := by
    intro σ hσ
    change p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) < _ at hσ
    rw [cutLayoutE_eq_sum_supp] at hσ
    exact lt_of_le_of_lt hthr hσ
  have hg1 : ∀ u ∈ A, ∀ σ : OrdV s → Fin p.B, g u (σ u) ≤ 1 := fun u _ σ => by
    dsimp [g]; rw [div_le_one (hmk_pos (σ u))]
    exact_mod_cast Finset.card_filter_le (colorBin p s.q (σ u)) _
  have hch := chernoff_upper_lt (prodDist dCoord) A
    (MutuallyIndepVars.of_coords dCoord A g) (fun u _ σ => by dsimp [g]; positivity) hg1
    hexp_le hM_pos.le hδ_pos.le
  have hM_le3q : M ≤ 3 * (s.q : ℝ) := by
    have hKq : 0 < p.K * (s.q : ℝ) := mul_pos p.K_pos hq_r
    have hD2 : p.Dstar < 2 := Dstar_lt_two p
    have hK1 : p.K < 1 := K_lt_one p
    dsimp [M]; nlinarith
  have harg : -(δ ^ 2 / (2 + δ)) * M ≤ -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by
    have hstep1 : δ ^ 2 / 3 * M ≤ δ ^ 2 / (2 + δ) * M :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)) hM_pos.le
    have hstep2 : δ ^ 2 / 3 * M = (s.q : ℝ) ^ 2 / (12 * (Real.log (s.q : ℝ)) ^ 2 * M) := by
      dsimp [δ]; field_simp [hM_pos.ne', hL_pos.ne']; ring
    have hstep3 : (s.q : ℝ) / (36 * (Real.log (s.q : ℝ)) ^ 2) ≤
        (s.q : ℝ) ^ 2 / (12 * (Real.log (s.q : ℝ)) ^ 2 * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : (0 : ℝ) < 12 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by positivity
      nlinarith
    linarith [show -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
      -((s.q : ℝ) / (36 * (Real.log (s.q : ℝ)) ^ 2)) by ring]
  have hp := Real.exp_pos (-((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2)
  linarith [((prodDist dCoord).probOf_mono hsub).trans (hch.trans (Real.exp_le_exp.2 harg))]

private lemma B_ge_two (p : TCC4Params) : (2 : ℝ) ≤ (p.B : ℝ) := by
  unfold TCC4Params.B
  have hh : (500 : ℝ) ≤ (p.hstar : ℝ) := by exact_mod_cast p.hstar_ge_500
  have hm_pos : 0 < min p.η p.σ := lt_min p.η_pos p.σ_pos
  have hm_le : min p.η p.σ ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    unfold TCC4Params.η
    linarith [p.r_lt_half]
  have hge : (2 : ℝ) ≤ (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 / min p.η p.σ := by
    rw [le_div_iff₀ hm_pos]
    have : (250000 : ℝ) ≤ (p.hstar : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact hge.trans (Nat.le_ceil _)

private lemma step2_tails_U_arith (p : TCC4Params) {a1 a2 u1 u2 t : ℝ} (ht : 0 ≤ t)
    (h1 : |a1 - u1 / (p.B : ℝ)| ≤ t)
    (h2 : |a2 - u2 / (p.B : ℝ)| ≤ t)
    (hpre : |u1 - TCC4Params.γ * u2| ≤ t) :
    |a1 - TCC4Params.γ * a2| ≤ 2 * t := by
  have hB2 : (2 : ℝ) ≤ (p.B : ℝ) := B_ge_two p
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := by linarith
  have hsplit : a1 - TCC4Params.γ * a2 =
      (a1 - u1 / (p.B : ℝ)) +
      (1 / (p.B : ℝ)) * (u1 - TCC4Params.γ * u2) +
      TCC4Params.γ * (u2 / (p.B : ℝ) - a2) := by ring
  rw [hsplit]
  have htri := (abs_add_le
      ((a1 - u1 / (p.B : ℝ)) + (1 / (p.B : ℝ)) * (u1 - TCC4Params.γ * u2))
      (TCC4Params.γ * (u2 / (p.B : ℝ) - a2))).trans
    (add_le_add (abs_add_le (a1 - u1 / (p.B : ℝ))
      ((1 / (p.B : ℝ)) * (u1 - TCC4Params.γ * u2))) le_rfl)
  have ht2 : |(1 / (p.B : ℝ)) * (u1 - TCC4Params.γ * u2)| ≤ (1 : ℝ) / 2 * t := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hB_pos)]
    have hinv : 1 / (p.B : ℝ) ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hB2
    exact (mul_le_mul hinv hpre (abs_nonneg _) (by norm_num))
  have ht3 : |TCC4Params.γ * (u2 / (p.B : ℝ) - a2)| ≤ (1 : ℝ) / 100 * t := by
    rw [abs_mul, abs_of_pos γ_pos, abs_sub_comm, ← γ_eq]
    exact mul_le_mul_of_nonneg_left h2 γ_pos.le
  linarith

abbrev Step2Idx {p : TCC4Params} (s : SiteSetup p) :=
  (OrdV s × Fin p.B) ⊕
  (Fin s.N × Fin p.B) ⊕
  (Fin s.numBlocks × Fin p.B) ⊕
  Fin s.numBlocks ⊕
  (OrdV s × Fin p.B) ⊕
  (OrdV s × Fin p.B × Fin (p.mainN s.q))

open Classical in
theorem exists_ordStage (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p) (res : PilotStep1Result s),
      d₀ ≤ s.d → Nonempty (OrdStageResult s res) := by
  have hB_pos : 0 < p.B := p.B_pos
  have : Nonempty (Fin p.B) := ⟨⟨0, hB_pos⟩⟩
  have hB_r : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 hB_pos
  obtain ⟨q_log, _, hdecay_log⟩ := exists_two_exp_neg_div_log_sq_le (c := (1 : ℝ) / 36) (by norm_num)
  let c_blk : ℝ := min TCC4Params.κ p.K / (1000000 * (p.B : ℝ))
  have hc_blk : 0 < c_blk := div_pos (lt_min κ_pos p.K_pos) (by positivity)
  obtain ⟨q_blk, _, hdecay_blk⟩ := exists_exp_neg_linear_le hc_blk
  obtain ⟨q_lin, _, hlin⟩ := exists_const_mul_log_le (C := 16 * (p.B : ℝ) + 8) (by positivity)
  let q_K : ℕ := Nat.ceil (Real.exp (1 / p.K))
  let d₀ : ℕ := max (max q_log q_blk) (max (max q_lin q_K) (1000 * p.B + 200))
  refine ⟨d₀, fun s res hd => ?_⟩
  have hq_ge_d₀ : d₀ ≤ s.q := le_trans hd (le_trans (Nat.le_succ _) s.hq_lo)
  have hq1_le : q_log ≤ s.q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge_d₀
  have hq2_le : q_blk ≤ s.q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge_d₀
  have hq3_le : q_lin ≤ s.q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hq_ge_d₀
  have hq4_le : q_K ≤ s.q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hq_ge_d₀
  have hq5_le : 1000 * p.B + 200 ≤ s.q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge_d₀
  have hq_pos_nat : 0 < s.q := by omega
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  have hnq : p.mainN s.q ≤ s.q := mainN_le_q p s.q
  have hq_r : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hL_pos : 0 < Real.log (s.q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s.q))
  have hdecay1 := hdecay_log s.q hq1_le
  have hB1 : (1 : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast hB_pos
  let ω := toOffer s res.z
  let Vrem := VremSet s ω
  let dCoord : OrdV s → FinDist (Fin p.B) := fun _ => FinDist.uniform (Fin p.B)
  let supp : Step2Idx s → Finset (OrdV s)
    | .inl (v, _) => Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
    | .inr (.inl (w, k)) => Finset.univ.filter fun u : OrdV s =>
        u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w
    | .inr (.inr (.inl (i, _))) => Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
    | .inr (.inr (.inr (.inl i))) => Finset.univ.filter fun u : OrdV s =>
        ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w
    | .inr (.inr (.inr (.inr (.inl (v, _))))) =>
        Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
    | .inr (.inr (.inr (.inr (.inr (v, _, _))))) =>
        Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
  let bad : Step2Idx s → Set (OrdV s → Fin p.B)
    | .inl (v, k) =>
        let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
        {σ | (A.card : ℝ) / (p.B : ℝ) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) <
          ((A.filter fun u => σ u = k).card : ℝ)}
    | .inr (.inl (w, k)) =>
        let A := Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w
        {σ | (A.card : ℝ) / (p.B : ℝ) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) <
          ((A.filter fun u => σ u = k).card : ℝ)}
    | .inr (.inr (.inl (i, k))) =>
        {σ | (101 : ℝ) / 100 * p.Dstar *
          (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) * (binSize p s.q k : ℝ) <
          ∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k), s.blockWeight i (.inl u)}
    | .inr (.inr (.inr (.inl i))) =>
        {σ | p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
          ∑ k : Fin p.B,
            ((∑ u ∈ Finset.univ.filter (fun u : OrdV s => σ u = k),
              ((colorBin p s.q k).filter fun c =>
                ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
              (binSize p s.q k : ℝ)}
    | .inr (.inr (.inr (.inr (.inl (v, k))))) =>
        let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
        {σ | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) <
          |((A.filter fun u => σ u = k).card : ℝ) - (A.card : ℝ) / (p.B : ℝ)|}
    | .inr (.inr (.inr (.inr (.inr (v, k, c))))) =>
        let A := Finset.univ.filter fun u : OrdV s =>
          s.Ho.Adj v u ∧ u ∈ Vrem ∧ JBit s res.z (s.targetHead u c) = true
        {σ | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) <
          |((A.filter fun u => σ u = k).card : ℝ) - (A.card : ℝ) / (p.B : ℝ)|}
  have hfilt_up : ∀ (A : Finset (OrdV s)) (k : Fin p.B), A.card ≤ s.q →
      (prodDist dCoord).probOf {σ | (A.card : ℝ) / (p.B : ℝ) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) <
        ((A.filter fun u => σ u = k).card : ℝ)} ≤ 1 / (s.q : ℝ) ^ 100 := by
    intro A k hA
    let g : OrdV s → Fin p.B → ℝ := fun _ b => if b = k then 1 else 0
    have hsum : ∀ σ : OrdV s → Fin p.B, ((A.filter fun u => σ u = k).card : ℝ) = ∑ u ∈ A, g u (σ u) :=
      fun σ => by rw [Finset.card_filter, Nat.cast_sum]; simp [g]
    have hm : ∑ u ∈ A, (dCoord u).expect (g u) = (A.card : ℝ) / (p.B : ℝ) := by
      simp_rw [show ∀ u, (dCoord u).expect (g u) = 1 / (p.B : ℝ) from fun _ => uniform_fin_expect_ite hB_pos k 1]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have heq : {σ : OrdV s → Fin p.B | (A.card : ℝ) / (p.B : ℝ) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) <
          ((A.filter fun u => σ u = k).card : ℝ)} =
        {σ | (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) < (∑ u ∈ A, g u (σ u)) - (A.card : ℝ) / (p.B : ℝ)} := by
      ext σ; simp only [Set.mem_ofPred_eq, hsum]; constructor <;> intro h <;> linarith
    rw [heq]
    have h1 := hoeffding_coord_upper_gt dCoord A g
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      hm (by exact_mod_cast hA) hq_r (t := (s.q : ℝ) / (2 * Real.log (s.q : ℝ))) (by positivity)
    have harg : -2 * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) ≤
        -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by
      have h1' : -2 * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) =
          -((1 : ℝ) / 2) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by field_simp [hq_r.ne', hL_pos.ne']
      have h2' : -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
          -((1 : ℝ) / 36) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by ring
      rw [h1', h2']
      have : 0 ≤ (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by positivity
      linarith
    have hp := Real.exp_pos (-((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2)
    linarith [h1.trans (Real.exp_le_exp.2 harg)]
  have hfilt_abs : ∀ (A : Finset (OrdV s)) (k : Fin p.B), A.card ≤ s.q →
      (prodDist dCoord).probOf {σ | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) <
        |((A.filter fun u => σ u = k).card : ℝ) - (A.card : ℝ) / (p.B : ℝ)|} ≤ 1 / (s.q : ℝ) ^ 100 := by
    intro A k hA
    let g : OrdV s → Fin p.B → ℝ := fun _ b => if b = k then 1 else 0
    have hsum : ∀ σ : OrdV s → Fin p.B, ((A.filter fun u => σ u = k).card : ℝ) = ∑ u ∈ A, g u (σ u) :=
      fun σ => by rw [Finset.card_filter, Nat.cast_sum]; simp [g]
    have hm : ∑ u ∈ A, (dCoord u).expect (g u) = (A.card : ℝ) / (p.B : ℝ) := by
      simp_rw [show ∀ u, (dCoord u).expect (g u) = 1 / (p.B : ℝ) from fun _ => uniform_fin_expect_ite hB_pos k 1]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    simp_rw [hsum]
    have h1 := hoeffding_coord_abs_gt dCoord A g
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      hm (by exact_mod_cast hA) hq_r (t := (s.q : ℝ) / (8 * Real.log (s.q : ℝ))) (by positivity)
    have harg : -2 * ((s.q : ℝ) / (8 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) ≤
        -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by
      have h1' : -2 * ((s.q : ℝ) / (8 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) =
          -((1 : ℝ) / 32) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by field_simp [hq_r.ne', hL_pos.ne']; ring
      have h2' : -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
          -((1 : ℝ) / 36) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by ring
      rw [h1', h2']
      have : 0 ≤ (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by positivity
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) (by norm_num)).trans hdecay1)
  have hdep : ∀ idx : Step2Idx s, EventDependsOn (bad idx) (supp idx) := by
    intro idx σ₁ σ₂ hEq
    rcases idx with ⟨v, k⟩ | ⟨w, k⟩ | ⟨i, k⟩ | i | ⟨v, k⟩ | ⟨v, k, c⟩
    · have hf : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem).filter (fun u => σ₁ u = k) =
          (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem).filter (fun u => σ₂ u = k) :=
        Finset.filter_congr fun u hu => by rw [hEq u hu]
      simp only [bad, Set.mem_ofPred_eq]; rw [hf]
    · have hf : (Finset.univ.filter fun u : OrdV s => u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).filter (fun u => σ₁ u = k) =
          (Finset.univ.filter fun u : OrdV s => u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).filter (fun u => σ₂ u = k) :=
        Finset.filter_congr fun u hu => by rw [hEq u hu]
      simp only [bad, Set.mem_ofPred_eq]; rw [hf]
    · simp only [bad, Set.mem_ofPred_eq, blockStageWeight_eq_sum_supp]
      rw [Finset.sum_congr rfl fun u hu => by rw [hEq u hu]]
    · simp only [bad, Set.mem_ofPred_eq, cutLayoutE_eq_sum_supp]
      rw [Finset.sum_congr rfl fun u hu => by rw [hEq u hu]]
    · simp only [bad, Set.mem_ofPred_eq]
      rw [Finset.filter_congr fun u hu => by rw [hEq u hu]]
    · simp only [bad, Set.mem_ofPred_eq]
      rw [Finset.filter_congr fun u hu => by
        rcases (Finset.mem_filter.1 hu).2 with ⟨h1, h2, _⟩
        rw [hEq u (Finset.mem_filter.2 ⟨Finset.mem_univ u, h1, h2⟩)]]
  have hprob : ∀ idx : Step2Idx s, (prodDist dCoord).probOf (bad idx) ≤ 1 / (s.q : ℝ) ^ 100 := by
    intro idx
    rcases idx with ⟨v, k⟩ | ⟨w, k⟩ | ⟨i, k⟩ | i | ⟨v, k⟩ | ⟨v, k, c⟩
    · exact hfilt_up _ k (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq)
    · have h1 : (Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card ≤ binSize p s.q k :=
        (Finset.card_le_card fun u hu =>
          Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.2⟩).trans
          (card_ord_sending_to_real_in_bin_le s w k hq_pos_nat)
      have h2 : binSize p s.q k ≤ p.mainN s.q := by simpa [binSize] using Finset.card_le_univ (colorBin p s.q k)
      exact hfilt_up _ k (h1.trans (h2.trans hnq))
    · exact probOf_s2BlockWeight_le s hq5_le (hdecay_blk s.q hq2_le) i k
    · exact probOf_s2CutLayoutE_le s hq5_le (hlin s.q hq3_le)
        ((Nat.le_ceil _).trans (by exact_mod_cast hq4_le)) hdecay1 i
    · exact hfilt_abs _ k (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq)
    · exact hfilt_abs _ k (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq)
  have hsupp_card : ∀ idx : Step2Idx s, (supp idx).card ≤ 2 * s.q ^ 2 := by
    have hq_sq : s.q ≤ 2 * s.q ^ 2 := by nlinarith
    intro idx
    rcases idx with ⟨v, _⟩ | ⟨w, k⟩ | ⟨i, _⟩ | i | ⟨v, _⟩ | ⟨v, _, _⟩
    · exact (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq).trans hq_sq
    · dsimp only [supp]
      have h1 : (Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card ≤ binSize p s.q k :=
        (Finset.card_le_card fun u hu =>
          Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.2⟩).trans
          (card_ord_sending_to_real_in_bin_le s w k hq_pos_nat)
      have h2 : binSize p s.q k ≤ p.mainN s.q := by simpa [binSize] using Finset.card_le_univ (colorBin p s.q k)
      exact (h1.trans (h2.trans hnq)).trans hq_sq
    · exact card_ord_pos_blockWeight_le' s i
    · exact card_ord_adj_block_le' s i
    · exact (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq).trans hq_sq
    · exact (((Finset.card_le_card fun u hu =>
        Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq).trans hq_sq
  have hinc : ∀ u₀ : OrdV s, (Finset.univ.filter fun idx : Step2Idx s => u₀ ∈ supp idx).card ≤
      (5 * p.B + 1) * s.q ^ 2 := by
    intro u₀
    have hq12 : s.q ≤ s.q ^ 2 := by nlinarith
    have hHo : (Finset.univ.filter fun v : OrdV s => s.Ho.Adj v u₀).card ≤ s.q := by
      have hsym : (Finset.univ.filter fun v : OrdV s => s.Ho.Adj v u₀) =
          Finset.univ.filter fun v : OrdV s => s.Ho.Adj u₀ v := by ext v; simp [SimpleGraph.adj_comm]
      rw [hsym]; exact (card_Ho_neighbors_le s u₀).trans hdq
    have hG : (Finset.univ.filter fun w : Fin s.N => s.G.Adj u₀.1 w).card ≤ s.q :=
      (le_of_eq (card_G_neighbors_eq s u₀.1)).trans hdq
    have hBp := (card_blocks_pos_blockWeight_le s u₀).trans hdq
    have hBa := (card_blocks_adj_ord_le s u₀).trans hdq
    simp only [card_filter_sum]
    have hc1 : (Finset.univ.filter fun vk : OrdV s × Fin p.B => u₀ ∈ supp (.inl vk)).card ≤ p.B * s.q := by
      have hsub : (Finset.univ.filter fun vk : OrdV s × Fin p.B => u₀ ∈ supp (.inl vk)) ⊆
          Finset.univ.filter fun vk : OrdV s × Fin p.B => s.Ho.Adj vk.1 u₀ := fun vk h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ vk, (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_prod_fst (P := fun v : OrdV s => s.Ho.Adj v u₀), Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p.B hHo
    have hc2 : (Finset.univ.filter fun wk : Fin s.N × Fin p.B => u₀ ∈ supp (.inr (.inl wk))).card ≤ p.B * s.q := by
      have hsub : (Finset.univ.filter fun wk : Fin s.N × Fin p.B => u₀ ∈ supp (.inr (.inl wk))) ⊆
          Finset.univ.filter fun wk : Fin s.N × Fin p.B => s.G.Adj u₀.1 wk.1 := by
        intro wk h
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).2.2 with ⟨c, _, ht⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ wk, targetHead_eq_inl_adj s u₀ c wk.1 ht⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_prod_fst (P := fun w : Fin s.N => s.G.Adj u₀.1 w), Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p.B hG
    have hc3 : (Finset.univ.filter fun ik : Fin s.numBlocks × Fin p.B =>
        u₀ ∈ supp (.inr (.inr (.inl ik)))).card ≤ p.B * s.q := by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_filter_prod_fst (P := fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u₀)), Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p.B hBp
    have hc4 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        u₀ ∈ supp (.inr (.inr (.inr (.inl i))))).card ≤ s.q := by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hBa
    have hc5 : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        u₀ ∈ supp (.inr (.inr (.inr (.inr (.inl vk)))))).card ≤ p.B * s.q := hc1
    have hc6 : (Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) =>
        u₀ ∈ supp (.inr (.inr (.inr (.inr (.inr vkc)))))).card ≤ p.B * s.q ^ 2 := by
      have hsub : (Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) =>
          u₀ ∈ supp (.inr (.inr (.inr (.inr (.inr vkc)))))) ⊆
          Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) => s.Ho.Adj vkc.1 u₀ := fun vkc h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ vkc, (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_prod_fst (P := fun v : OrdV s => s.Ho.Adj v u₀), Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      calc
        _ ≤ s.q * (p.B * s.q) := Nat.mul_le_mul hHo (Nat.mul_le_mul_left p.B hnq)
        _ = p.B * s.q ^ 2 := by ring
    have hBq : p.B * s.q ≤ p.B * s.q ^ 2 := Nat.mul_le_mul_left p.B hq12
    linarith [show (5 * p.B + 1) * s.q ^ 2 = 5 * (p.B * s.q ^ 2) + s.q ^ 2 by ring]
  let D_lll : ℕ := (2 * s.q ^ 2) * ((5 * p.B + 1) * s.q ^ 2)
  have hdeg : ∀ idx : Step2Idx s,
      (Finset.univ.filter fun j : Step2Idx s => j ≠ idx ∧ ¬ Disjoint (supp idx) (supp j)).card ≤ D_lll :=
    fun idx => card_overlapping_supp_le supp idx (hsupp_card idx) (fun u _ => hinc u)
  have hlll : 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) ≤ 1 := by
    have hD_nat : 4 * (D_lll + 1) ≤ s.q ^ 100 := by
      have h1 : 4 * (D_lll + 1) = (40 * p.B + 8) * s.q ^ 4 + 4 := by dsimp [D_lll]; ring
      have hq4 : 1 ≤ s.q ^ 4 := Nat.one_le_pow 4 s.q hq_pos_nat
      have h2 : (40 * p.B + 8) * s.q ^ 4 + 4 ≤ (1000 * p.B + 200) * s.q ^ 4 := by nlinarith
      have h3 : (1000 * p.B + 200) * s.q ^ 4 ≤ s.q ^ 5 := by
        calc
          _ ≤ s.q * s.q ^ 4 := Nat.mul_le_mul_right _ hq5_le
          _ = s.q ^ 5 := by ring
      exact h1.le.trans (h2.trans (h3.trans (Nat.pow_le_pow_right hq_pos_nat (by norm_num))))
    have hD_r : 4 * ((D_lll : ℝ) + 1) ≤ (s.q : ℝ) ^ 100 := by exact_mod_cast hD_nat
    rw [show 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) = 4 * ((D_lll : ℝ) + 1) / (s.q : ℝ) ^ 100 by ring,
      div_le_one (pow_pos hq_r 100)]
    exact hD_r
  obtain ⟨_, ordStage, hgood⟩ := prodDist_symmetric_lll_four_add_one dCoord bad supp hdep hprob hdeg hlll
  refine ⟨⟨ordStage, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v k
    have h1 := hgood (.inl (v, k))
    simp only [bad, Set.mem_ofPred_eq, not_lt, Finset.filter_filter] at h1
    have h2 := res.hdeg_credit_pre v
    have h1g_nn : 0 ≤ 1 - TCC4Params.g := by linarith [g_lt_01]
    have h1g_le : 1 - TCC4Params.g ≤ 1 := by linarith [TCC4Params.g_pos]
    have hd_div : (s.d : ℝ) / (p.B : ℝ) ≤ p.Dstar * (binSize p s.q k : ℝ) + 2 := by
      have hqn : (s.q : ℝ) ≤ p.Dstar * (p.mainN s.q : ℝ) := by
        have := q_div_mainN_le_Dstar p hq_pos_nat
        rwa [div_le_iff₀ (Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos_nat))] at this
      have hm := binSize_ge_div_sub_one p s.q k
      have hmul := mul_le_mul_of_nonneg_left hm p.Dstar_pos.le
      have hdq_r : (s.d : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hdq
      have : (s.d : ℝ) / (p.B : ℝ) ≤ p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hdq_r.trans hqn) hB_r.le
      linarith [Dstar_lt_two p, show p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ) - 1) =
        p.Dstar * ((p.mainN s.q : ℝ) / (p.B : ℝ)) - p.Dstar by ring]
    have hdivB : ((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem).card : ℝ) / (p.B : ℝ) ≤
        (1 - TCC4Params.g) * ((s.d : ℝ) / (p.B : ℝ)) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) := by
      have h := div_le_div_of_nonneg_right h2 hB_r.le
      have hqdiv : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) / (p.B : ℝ) ≤ (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) :=
        div_le_self (by positivity) hB1
      have hrew : ((1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))) / (p.B : ℝ) =
          (1 - TCC4Params.g) * ((s.d : ℝ) / (p.B : ℝ)) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) / (p.B : ℝ) := by ring
      have hstep : ((1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))) / (p.B : ℝ) ≤
          (1 - TCC4Params.g) * ((s.d : ℝ) / (p.B : ℝ)) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) := by linarith
      dsimp only [Vrem, ω] at h1 ⊢
      convert h.trans hstep using 2
    have h2le : (2 : ℝ) ≤ (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have := hlin s.q hq3_le
      nlinarith
    have hcard_eq : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem ∧ ordStage u = k).card =
        (Finset.univ.filter fun u : OrdV s => (s.Ho.Adj v u ∧ u ∈ Vrem) ∧ ordStage u = k).card := by
      congr 1; ext u; simp [and_assoc]
    have hcard_eq' : ((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem ∧ ordStage u = k).card : ℝ) =
        ((Finset.univ.filter fun u : OrdV s => (s.Ho.Adj v u ∧ u ∈ Vrem) ∧ ordStage u = k).card : ℝ) := by
      exact_mod_cast hcard_eq
    have hqL_rew : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) +
        (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) = (s.q : ℝ) / Real.log (s.q : ℝ) := by ring
    have hprod : (1 - TCC4Params.g) * ((s.d : ℝ) / (p.B : ℝ)) ≤
        (1 - TCC4Params.g) * p.Dstar * (binSize p s.q k : ℝ) + 2 := by nlinarith
    dsimp only [Vrem, ω] at hcard_eq' h1 hdivB
    have htot : ((Finset.univ.filter fun u : OrdV s =>
          (s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s res.z)) ∧ ordStage u = k).card : ℝ) ≤
        (1 - TCC4Params.g) * p.Dstar * (binSize p s.q k : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) := by linarith
    convert hcard_eq'.le.trans htot using 2
  · intro w k
    have h1 := hgood (.inr (.inl (w, k)))
    simp only [bad, Set.mem_ofPred_eq, not_lt, Finset.filter_filter] at h1
    have h2 := res.haligned_head_pre w k
    have hdiv := div_le_div_of_nonneg_right h2 hB_r.le
    have hqdiv : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) / (p.B : ℝ) ≤ (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) :=
      div_le_self (by positivity) hB1
    have hcard_eq : (Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ordStage u = k ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card =
        (Finset.univ.filter fun u : OrdV s =>
          (u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w) ∧ ordStage u = k).card := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hcard_eq' : ((Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ordStage u = k ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℝ) =
        ((Finset.univ.filter fun u : OrdV s =>
          (u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w) ∧ ordStage u = k).card : ℝ) := by
      exact_mod_cast hcard_eq
    have h2' : ((Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℝ) / (p.B : ℝ) ≤
        ((1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))) / (p.B : ℝ) := by
      convert hdiv using 3
    have hqL : 0 ≤ (s.q : ℝ) / Real.log (s.q : ℝ) := by positivity
    have hbound : ((Finset.univ.filter fun u : OrdV s =>
          u ∈ Vrem ∧ ordStage u = k ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℝ) ≤
        (1 - TCC4Params.g) * (binSize p s.q k : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) := by
      linarith [show ((1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))) / (p.B : ℝ) =
        (1 - TCC4Params.g) * (binSize p s.q k : ℝ) / (p.B : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) / (p.B : ℝ) by ring,
        show (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) = (1 : ℝ) / 4 * ((s.q : ℝ) / Real.log (s.q : ℝ)) by ring,
        show (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) = (1 : ℝ) / 2 * ((s.q : ℝ) / Real.log (s.q : ℝ)) by ring]
    convert hbound using 2
  · intro i k
    have h := hgood (.inr (.inr (.inl (i, k))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at h
    exact h
  · intro i
    have h := hgood (.inr (.inr (.inr (.inl i))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at h
    exact h
  · intro v k c
    dsimp only
    let Uv := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem
    let UvJ := Finset.univ.filter fun u : OrdV s =>
      s.Ho.Adj v u ∧ u ∈ Vrem ∧ JBit s res.z (s.targetHead u c) = true
    have hc_card := hgood (.inr (.inr (.inr (.inr (.inl (v, k))))))
    have hc_hit := hgood (.inr (.inr (.inr (.inr (.inr (v, k, c))))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hc_card hc_hit
    have hpre : |(UvJ.card : ℝ) - TCC4Params.γ * (Uv.card : ℝ)| ≤ (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) := by
      have hraw := res.htails_U_pre v c
      have hsum_eq : (∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ Vrem then (if JBit s res.z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) =
          (UvJ.card : ℝ) - TCC4Params.γ * (Uv.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have h1 : (Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u)).filter (fun u => u ∈ Vrem) = Uv := by
          ext u; simp [Uv]
        rw [h1]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext u; simp [Uv, UvJ, and_assoc]
      have hraw' : |(∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ Vrem then (if JBit s res.z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0)| ≤
          (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) := by convert hraw
      rwa [hsum_eq] at hraw'
    let Uvk := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem ∧ ordStage u = k
    have hf1 : (Uv.filter fun u => ordStage u = k).card = Uvk.card := by
      congr 1; ext u; simp [Uv, Uvk, and_assoc]
    have hf2 : (UvJ.filter fun u => ordStage u = k).card =
        (Uvk.filter fun u => JBit s res.z (s.targetHead u c) = true).card := by
      congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, UvJ, Uvk]; tauto
    change |((Uv.filter fun u => ordStage u = k).card : ℝ) - (Uv.card : ℝ) / (p.B : ℝ)| ≤ _ at hc_card
    change |((UvJ.filter fun u => ordStage u = k).card : ℝ) - (UvJ.card : ℝ) / (p.B : ℝ)| ≤ _ at hc_hit
    rw [hf1] at hc_card
    rw [hf2] at hc_hit
    let a1 := ((Uvk.filter fun u => JBit s res.z (s.targetHead u c) = true).card : ℝ)
    let a2 := (Uvk.card : ℝ)
    have hnn : 0 ≤ (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) := by positivity
    have hab : |a1 - TCC4Params.γ * a2| ≤ (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) := by
      have h := step2_tails_U_arith p hnn hc_hit hc_card hpre
      have h2x : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) = 2 * ((s.q : ℝ) / (8 * Real.log (s.q : ℝ))) := by ring
      linarith
    convert hab

end Step2OrdStage

section Step3EarlyStage

open Classical in
/-- Step 3 LLL: uniform early-site stage assignment `earlyStage : Fin s.numEarly → Fin p.B`. -/
theorem exists_earlyStage (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ s : SiteSetup p, d₀ ≤ s.d →
      ∃ earlyStage : Fin s.numEarly → Fin p.B,
        ∀ (e : Fin s.numEarly) (t : Fin p.B),
          (((Finset.univ.filter fun e' : Fin s.numEarly =>
            s.H.Adj (.inr e) (.inr e') ∧ earlyStage e' = t).card : ℕ) : ℝ) ≤
            p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) := by
  have hB_pos : 0 < p.B := p.B_pos
  have : Nonempty (Fin p.B) := ⟨⟨0, hB_pos⟩⟩
  have hB_r : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 hB_pos
  obtain ⟨q_log, _, hdecay_log⟩ := exists_two_exp_neg_div_log_sq_le (c := (1 : ℝ) / 36) (by norm_num)
  let d₀ : ℕ := max q_log (10 * p.B + 20)
  refine ⟨d₀, fun s hd => ?_⟩
  have hq_ge : d₀ ≤ s.q := le_trans hd (le_trans (Nat.le_succ _) s.hq_lo)
  have hq1_le : q_log ≤ s.q := le_trans (le_max_left _ _) hq_ge
  have hq2_le : 10 * p.B + 20 ≤ s.q := le_trans (le_max_right _ _) hq_ge
  have hq_pos_nat : 0 < s.q := by omega
  have hq_r : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hL_pos : 0 < Real.log (s.q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s.q))
  have hdeg_e_r : ∀ e : Fin s.numEarly,
      ((Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card : ℝ) ≤
        p.D_e * (s.q : ℝ) := by
    intro e
    have hinj : (Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card ≤
        (Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x).card :=
      Finset.card_le_card_of_injOn Sum.inr
        (fun e' he' => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2⟩))
        (fun _ _ _ _ h => Sum.inr.inj h)
    have heq : (Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x).card =
        @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) := by
      have h1 := @SimpleGraph.card_neighborFinset_eq_degree _ s.H (.inr e) (by classical infer_instance)
      rw [← h1]; congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [heq] at hinj
    exact (Nat.cast_le.2 hinj).trans (s.hH_deg_early e)
  have hdeg_e : ∀ e : Fin s.numEarly,
      (Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card ≤ s.q := fun e => by
    have h1 := hdeg_e_r e
    have h2 : ((Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card : ℝ) ≤ (s.q : ℝ) :=
      h1.trans (by nlinarith [D_e_lt_one p])
    exact_mod_cast h2
  let dCoord : Fin s.numEarly → FinDist (Fin p.B) := fun _ => FinDist.uniform (Fin p.B)
  let supp : Fin s.numEarly × Fin p.B → Finset (Fin s.numEarly) := fun et =>
    Finset.univ.filter fun e' => s.H.Adj (.inr et.1) (.inr e')
  let bad : Fin s.numEarly × Fin p.B → Set (Fin s.numEarly → Fin p.B) := fun et =>
    {σ | p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
      (((supp et).filter fun e' => σ e' = et.2).card : ℝ)}
  have hdep : ∀ et, EventDependsOn (bad et) (supp et) := fun et σ₁ σ₂ hEq => by
    simp only [bad, Set.mem_ofPred_eq]
    rw [Finset.filter_congr fun e' he' => by rw [hEq e' he']]
  have hprob : ∀ et, (prodDist dCoord).probOf (bad et) ≤ 1 / (s.q : ℝ) ^ 100 := by
    rintro ⟨e, t⟩
    let A := supp (e, t)
    let g : Fin s.numEarly → Fin p.B → ℝ := fun _ b => if b = t then 1 else 0
    have hsum : ∀ σ : Fin s.numEarly → Fin p.B, ((A.filter fun e' => σ e' = t).card : ℝ) = ∑ e' ∈ A, g e' (σ e') :=
      fun σ => by rw [Finset.card_filter, Nat.cast_sum]; simp [g]
    have hm : ∑ e' ∈ A, (dCoord e').expect (g e') = (A.card : ℝ) / (p.B : ℝ) := by
      simp_rw [show ∀ e', (dCoord e').expect (g e') = 1 / (p.B : ℝ) from fun _ => uniform_fin_expect_ite hB_pos t 1]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hsub : bad (e, t) ⊆ {σ | (s.q : ℝ) / Real.log (s.q : ℝ) < (∑ e' ∈ A, g e' (σ e')) - (A.card : ℝ) / (p.B : ℝ)} := by
      intro σ hσ
      change p.D_e * (s.q : ℝ) / (p.B : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) < ((A.filter fun e' => σ e' = t).card : ℝ) at hσ
      rw [hsum σ] at hσ
      have hAB : (A.card : ℝ) / (p.B : ℝ) ≤ p.D_e * (s.q : ℝ) / (p.B : ℝ) :=
        div_le_div_of_nonneg_right (hdeg_e_r e) hB_r.le
      change (s.q : ℝ) / Real.log (s.q : ℝ) < _
      linarith
    have h1 := hoeffding_coord_upper_gt dCoord A g
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      (fun _ _ b => by dsimp [g]; split_ifs <;> norm_num)
      hm (by exact_mod_cast hdeg_e e) hq_r (t := (s.q : ℝ) / Real.log (s.q : ℝ)) (by positivity)
    have harg : -2 * ((s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2 / (s.q : ℝ) ≤
        -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by
      have h1' : -2 * ((s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2 / (s.q : ℝ) =
          -(2 : ℝ) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by field_simp [hq_r.ne', hL_pos.ne']
      have h2' : -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
          -((1 : ℝ) / 36) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by ring
      rw [h1', h2']
      have : 0 ≤ (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by positivity
      linarith
    have hd1 := hdecay_log s.q hq1_le
    have hp := Real.exp_pos (-((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2)
    linarith [((prodDist dCoord).probOf_mono hsub).trans (h1.trans (Real.exp_le_exp.2 harg))]
  let D_lll : ℕ := s.q * (p.B * s.q)
  have hdeg : ∀ et, (Finset.univ.filter fun j => j ≠ et ∧ ¬ Disjoint (supp et) (supp j)).card ≤ D_lll := by
    intro et
    refine card_overlapping_supp_le supp et (hdeg_e et.1) fun e₀ _ => ?_
    have heq : (Finset.univ.filter fun j : Fin s.numEarly × Fin p.B => e₀ ∈ supp j) =
        Finset.univ.filter fun j : Fin s.numEarly × Fin p.B => s.H.Adj (.inr e₀) (.inr j.1) := by
      ext j; simp [supp, SimpleGraph.adj_comm]
    rw [heq, card_filter_prod_fst (P := fun e : Fin s.numEarly => s.H.Adj (.inr e₀) (.inr e)),
      Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left p.B (hdeg_e e₀)
  have hlll : 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) ≤ 1 := by
    have hD_nat : 4 * (D_lll + 1) ≤ s.q ^ 100 := by
      have h1 : 4 * (D_lll + 1) = 4 * p.B * s.q ^ 2 + 4 := by dsimp [D_lll]; ring
      have hq2 : 1 ≤ s.q ^ 2 := Nat.one_le_pow 2 s.q hq_pos_nat
      have h2 : 4 * p.B * s.q ^ 2 + 4 ≤ (10 * p.B + 20) * s.q ^ 2 := by nlinarith
      have h3 : (10 * p.B + 20) * s.q ^ 2 ≤ s.q ^ 3 := by
        calc
          _ ≤ s.q * s.q ^ 2 := Nat.mul_le_mul_right _ hq2_le
          _ = s.q ^ 3 := by ring
      exact h1.le.trans (h2.trans (h3.trans (Nat.pow_le_pow_right hq_pos_nat (by norm_num))))
    have hD_r : 4 * ((D_lll : ℝ) + 1) ≤ (s.q : ℝ) ^ 100 := by exact_mod_cast hD_nat
    rw [show 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) = 4 * ((D_lll : ℝ) + 1) / (s.q : ℝ) ^ 100 by ring,
      div_le_one (pow_pos hq_r 100)]
    exact hD_r
  obtain ⟨_, earlyStage, hgood⟩ := prodDist_symmetric_lll_four_add_one dCoord bad supp hdep hprob hdeg hlll
  refine ⟨earlyStage, fun e t => ?_⟩
  have h := hgood (e, t)
  simp only [bad, supp, Set.mem_ofPred_eq, not_lt, Finset.filter_filter] at h
  exact h

end Step3EarlyStage

section Step4HeadCap

open Classical in
/-- Deterministic output of Step 4 (`cap` LLL). -/
structure HeadCapResult {p : TCC4Params} (s : SiteSetup p) (res : PilotStep1Result s)
    (ordRes : OrdStageResult s res) where
  cap : s.Head → Fin 2
  hreserve_flags : ∀ u : Fin s.N,
    (((Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧
      ∃ w : Fin s.N, s.realHead u c = some w ∧ cap (.inl w) = 1).card : ℕ) : ℝ) ≤
      (45 : ℝ) / 100 * (p.rq s.q : ℝ)
  hhead_types_W : ∀ v (k : Fin p.B) (b' : Fin 2),
    let W : Finset s.Head := (LremSet s (toOffer s res.z) v ∩ colorBin p s.q k).image (fun c => s.targetHead v c)
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    |((W.filter fun h => cap h = b').card : ℝ) - π * (W.card : ℝ)| ≤
      (s.q : ℝ) / Real.log (s.q : ℝ)
  hhead_types_U : ∀ v (k : Fin p.B) (c : Fin (p.mainN s.q)) (b' : Fin 2),
    let U : Finset s.Head :=
      (Finset.univ.filter fun u : OrdV s =>
        s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s res.z) ∧ ordRes.ordStage u = k).image (fun u => s.targetHead u c)
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    |((U.filter fun h => cap h = b').card : ℝ) - π * (U.card : ℝ)| ≤
      (s.q : ℝ) / Real.log (s.q : ℝ)
  htails_W : ∀ v (k : Fin p.B), 0 ≤ k.1 → ∀ (b' : Fin 2) (l : ℕ), 1 ≤ l → l ≤ b'.1 + 1 →
    let W : Finset s.Head := (LremSet s (toOffer s res.z) v ∩ colorBin p s.q k).image (fun c => s.targetHead v c)
    let nb : Finset s.Head := W.filter fun h => cap h = b'
    |((nb.filter fun h => l ≤ Iaux0 s res.z h).card : ℝ) - (nb.card : ℝ) * p.QBench 0 l| ≤
      ((0 : ℕ) : ℝ) * p.v₀ * (nb.card : ℝ) + ((0 + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
  htails_U : ∀ v (k : Fin p.B), 0 ≤ k.1 → ∀ (c : Fin (p.mainN s.q)) (b' : Fin 2) (l : ℕ),
    1 ≤ l → l ≤ b'.1 + 1 →
    let U : Finset s.Head :=
      (Finset.univ.filter fun u : OrdV s =>
        s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s res.z) ∧ ordRes.ordStage u = k).image (fun u => s.targetHead u c)
    let nb : Finset s.Head := U.filter fun h => cap h = b'
    |((nb.filter fun h => l ≤ Iaux0 s res.z h).card : ℝ) - (nb.card : ℝ) * p.QBench 0 l| ≤
      ((0 : ℕ) : ℝ) * p.v₀ * (nb.card : ℝ) + ((0 + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))

abbrev Step4Idx {p : TCC4Params} (s : SiteSetup p) :=
  Fin s.N ⊕
  (OrdV s × Fin p.B) ⊕
  (OrdV s × Fin p.B × Fin (p.mainN s.q)) ⊕
  (OrdV s × Fin p.B) ⊕
  (OrdV s × Fin p.B × Fin (p.mainN s.q))

private lemma abs_cap_filter_of_bool {α : Type*} [DecidableEq α] (S : Finset α)
    (cb : α → Bool) {t : ℝ}
    (h : |((S.filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)| ≤ t)
    (b' : Fin 2) :
    let cap : α → Fin 2 := fun x => if cb x then 1 else 0
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    |((S.filter fun x => cap x = b').card : ℝ) - π * (S.card : ℝ)| ≤ t := by
  classical
  dsimp only
  fin_cases b'
  · change |((S.filter fun x => (if cb x then (1 : Fin 2) else 0) = 0).card : ℝ) -
        TCC4Params.π₁ * (S.card : ℝ)| ≤ t
    have hcomp : ((S.filter fun x => (if cb x then (1 : Fin 2) else 0) = 0).card : ℝ) =
        (S.card : ℝ) - ((S.filter fun x => cb x = true).card : ℝ) := by
      have h1 : (S.filter fun x => (if cb x then (1 : Fin 2) else 0) = 0) =
          S.filter fun x => ¬ (cb x = true) := by
        ext x; cases cb x <;> simp
      rw [h1]
      have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun x => cb x = true)
      have h2r : ((S.filter fun x => cb x = true).card : ℝ) +
          ((S.filter fun x => ¬ (cb x = true)).card : ℝ) = (S.card : ℝ) := by exact_mod_cast h2
      linarith
    rw [hcomp]
    have hrew : (S.card : ℝ) - ((S.filter fun x => cb x = true).card : ℝ) - TCC4Params.π₁ * (S.card : ℝ) =
        -(((S.filter fun x => cb x = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)) := by
      nlinarith [π₁_add_π₂]
    rwa [hrew, abs_neg]
  · change |((S.filter fun x => (if cb x then (1 : Fin 2) else 0) = 1).card : ℝ) -
        TCC4Params.π₂ * (S.card : ℝ)| ≤ t
    have h1 : (S.filter fun x => (if cb x then (1 : Fin 2) else 0) = 1) =
        S.filter fun x => cb x = true := by
      ext x; cases cb x <;> simp
    rwa [h1]

private lemma tail_combine_of_caps {p : TCC4Params} (s : SiteSetup p) (z : PilotSpace s)
    (S : Finset s.Head) (cb : s.Head → Bool) {qL : ℝ} (hqL : 0 ≤ qL)
    (hpre : |((S.filter fun h => JBit s z h = true).card : ℝ) - TCC4Params.γ * (S.card : ℝ)| ≤ qL / 4)
    (hS : |((S.filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)| ≤ qL / 4)
    (hSJ : |(((S.filter fun h => JBit s z h = true).filter fun h => cb h = true).card : ℝ) -
        TCC4Params.π₂ * ((S.filter fun h => JBit s z h = true).card : ℝ)| ≤ qL / 4)
    (b' : Fin 2) (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ b'.1 + 1) :
    let cap : s.Head → Fin 2 := fun h => if cb h then 1 else 0
    let nb : Finset s.Head := S.filter fun h => cap h = b'
    |((nb.filter fun h => l ≤ Iaux0 s z h).card : ℝ) - (nb.card : ℝ) * p.QBench 0 l| ≤
      ((0 : ℕ) : ℝ) * p.v₀ * (nb.card : ℝ) + ((0 + 1 : ℕ) : ℝ) * qL := by
  classical
  dsimp only
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
  have hl : l = 1 ∨ l = 2 := by have := b'.2; omega
  rcases hl with rfl | rfl
  · have hQ1 : p.QBench 0 1 = TCC4Params.γ := by
      unfold TCC4Params.QBench TCC4Params.benchState; simp
    rw [hQ1]
    let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
    have hπ0 : 0 ≤ π := by dsimp [π]; split_ifs <;> [exact π₁_pos.le; exact π₂_pos.le]
    have hπ1 : π ≤ 1 := by dsimp [π]; split_ifs <;> [exact π₁_le_one; exact π₂_le_one]
    have hbS := abs_cap_filter_of_bool S cb hS b'
    have hbSJ := abs_cap_filter_of_bool (S.filter fun h => JBit s z h = true) cb hSJ b'
    dsimp only at hbS hbSJ
    have hfeq : ((S.filter fun h => (if cb h then (1 : Fin 2) else 0) = b').filter fun h => 1 ≤ Iaux0 s z h) =
        (S.filter fun h => JBit s z h = true).filter fun h => (if cb h then (1 : Fin 2) else 0) = b' := by
      rw [Finset.filter_comm]
      congr 1
      refine Finset.filter_congr fun h _ => ?_
      unfold Iaux0
      cases JBit s z h <;> simp
    rw [hfeq]
    let SJ := S.filter fun h => JBit s z h = true
    let nb := S.filter fun h => (if cb h then (1 : Fin 2) else 0) = b'
    let nbJ := SJ.filter fun h => (if cb h then (1 : Fin 2) else 0) = b'
    have hsplit : (nbJ.card : ℝ) - (nb.card : ℝ) * TCC4Params.γ =
        ((nbJ.card : ℝ) - π * (SJ.card : ℝ)) +
        π * ((SJ.card : ℝ) - TCC4Params.γ * (S.card : ℝ)) +
        TCC4Params.γ * (π * (S.card : ℝ) - (nb.card : ℝ)) := by ring
    change |(nbJ.card : ℝ) - (nb.card : ℝ) * TCC4Params.γ| ≤ qL
    rw [hsplit]
    have ht2 : |π * ((SJ.card : ℝ) - TCC4Params.γ * (S.card : ℝ))| ≤ qL / 4 := by
      rw [abs_mul, abs_of_nonneg hπ0]
      exact (mul_le_mul_of_nonneg_left hpre hπ0).trans (by nlinarith)
    have ht3 : |TCC4Params.γ * (π * (S.card : ℝ) - (nb.card : ℝ))| ≤ qL / 4 := by
      rw [abs_mul, abs_of_pos γ_pos, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hbS γ_pos.le).trans (by nlinarith [γ_lt_one])
    have hab := (abs_add_le
        (((nbJ.card : ℝ) - π * (SJ.card : ℝ)) + π * ((SJ.card : ℝ) - TCC4Params.γ * (S.card : ℝ)))
        (TCC4Params.γ * (π * (S.card : ℝ) - (nb.card : ℝ)))).trans
      (add_le_add (abs_add_le ((nbJ.card : ℝ) - π * (SJ.card : ℝ))
        (π * ((SJ.card : ℝ) - TCC4Params.γ * (S.card : ℝ)))) le_rfl)
    linarith
  · have hQ2 : p.QBench 0 2 = 0 := by
      unfold TCC4Params.QBench TCC4Params.benchState; simp
    have hemp : ((S.filter fun h => (if cb h then (1 : Fin 2) else 0) = b').filter fun h => 2 ≤ Iaux0 s z h) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro h _; unfold Iaux0; split_ifs <;> omega
    rw [hQ2, hemp]
    simpa using hqL

open Classical in
/-- Step 4 LLL: independent `Bernoulli(π₂)` head capacity assignment `cap : s.Head → Fin 2`. -/
theorem exists_headCap (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p) (res : PilotStep1Result s) (ordRes : OrdStageResult s res),
      d₀ ≤ s.d → Nonempty (HeadCapResult s res ordRes) := by
  obtain ⟨q_log, _, hdecay_log⟩ := exists_two_exp_neg_div_log_sq_le (c := (1 : ℝ) / 36) (by norm_num)
  obtain ⟨q_res, _, hdecay_res⟩ := exists_exp_neg_linear_le (c := p.r / 10000) (by have := p.r_pos; positivity)
  let q_r2 : ℕ := Nat.ceil (2 / p.r)
  let d₀ : ℕ := max (max q_log q_res) (max q_r2 (20 * p.B + 20))
  refine ⟨d₀, fun s res ordRes hd => ?_⟩
  have hq_ge : d₀ ≤ s.q := le_trans hd (le_trans (Nat.le_succ _) s.hq_lo)
  have hq1_le : q_log ≤ s.q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hq2_le : q_res ≤ s.q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  have hq3_le : q_r2 ≤ s.q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge
  have hq4_le : 20 * p.B + 20 ≤ s.q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge
  have hq_pos_nat : 0 < s.q := by omega
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  have hnq : p.mainN s.q ≤ s.q := mainN_le_q p s.q
  have hq_r : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hL_pos : 0 < Real.log (s.q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s.q))
  have hdecay1 := hdecay_log s.q hq1_le
  let ω := toOffer s res.z
  let Vrem := VremSet s ω
  let Lrem := LremSet s ω
  let resHeads : Fin s.N → Finset s.Head := fun u =>
    (Finset.univ.filter fun w : Fin s.N =>
      ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u c = some w).image Sum.inl
  let Wset : OrdV s → Fin p.B → Finset s.Head := fun v k =>
    (Lrem v ∩ colorBin p s.q k).image (fun c => s.targetHead v c)
  let UvkSet : OrdV s → Fin p.B → Finset (OrdV s) := fun v k =>
    Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ Vrem ∧ ordRes.ordStage u = k
  let Uset : OrdV s → Fin p.B → Fin (p.mainN s.q) → Finset s.Head := fun v k c =>
    (UvkSet v k).image (fun u => s.targetHead u c)
  have hres_card : ∀ u : Fin s.N, (resHeads u).card ≤ p.rq s.q := by
    intro u
    let C := Finset.univ.filter fun c : Fin s.q => p.mainN s.q ≤ c.1
    have hmain_add : p.mainN s.q + p.rq s.q = s.q := Nat.sub_add_cancel (rq_le_q p s.q)
    have hC_card : C.card = p.rq s.q := by
      have hbij : C.card = (Finset.range (p.rq s.q)).card := by
        refine Finset.card_bij (fun c _ => c.1 - p.mainN s.q) ?_ ?_ ?_
        · intro c hc
          have h1 : p.mainN s.q ≤ c.1 := (Finset.mem_filter.1 hc).2
          have h2 : c.1 < s.q := c.2
          rw [Finset.mem_range]; omega
        · intro c₁ hc₁ c₂ hc₂ hEq
          have h1 : p.mainN s.q ≤ c₁.1 := (Finset.mem_filter.1 hc₁).2
          have h2 : p.mainN s.q ≤ c₂.1 := (Finset.mem_filter.1 hc₂).2
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨p.mainN s.q + m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> (dsimp only; omega)
      simpa using hbij
    rw [← hC_card]
    refine Finset.card_image_le.trans ?_
    refine Finset.card_le_card_of_injOn
      (fun w => if h : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u c = some w
        then Classical.choose h else ⟨0, hq_pos_nat⟩) ?_ ?_
    · intro w hw
      have hex : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u c = some w :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      simp only [Finset.mem_coe, dite_eq_left hex]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Classical.choose_spec hex).1⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hex₁ : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u c = some w₁ :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hw₁)).2
      have hex₂ : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u c = some w₂ :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hw₂)).2
      simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
      have hr₁ := (Classical.choose_spec hex₁).2
      have hr₂ := (Classical.choose_spec hex₂).2
      rw [hEq] at hr₁
      exact Option.some.inj (hr₁.symm.trans hr₂)
  have hres_eq : ∀ (u : Fin s.N) (cb : s.Head → Bool),
      (Finset.univ.filter fun c : Fin s.q =>
        p.mainN s.q ≤ c.1 ∧ ∃ w : Fin s.N, s.realHead u c = some w ∧ (if cb (.inl w) then (1 : Fin 2) else 0) = 1).card =
      ((resHeads u).filter fun h => cb h = true).card := by
    intro u cb
    refine Finset.card_bij
      (fun c hc => Sum.inl (Classical.choose (Finset.mem_filter.1 hc).2.2)) ?_ ?_ ?_
    · intro c hc
      have hge := (Finset.mem_filter.1 hc).2.1
      have hex := (Finset.mem_filter.1 hc).2.2
      have hspec := Classical.choose_spec hex
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hge, hspec.1⟩, rfl⟩, ?_⟩
      cases hcb : cb (.inl (Classical.choose hex))
      · have h2 := hspec.2
        rw [hcb] at h2
        simp at h2
      · rfl
    · intro c₁ hc₁ c₂ hc₂ hEq
      have hw := Sum.inl.inj hEq
      have hr₁ := (Classical.choose_spec (Finset.mem_filter.1 hc₁).2.2).1
      have hr₂ := (Classical.choose_spec (Finset.mem_filter.1 hc₂).2.2).1
      rw [hw] at hr₁
      exact realHead_inj_color s u _ hr₁ hr₂
    · intro h hh
      rcases Finset.mem_filter.1 hh with ⟨hmem, hcb⟩
      rcases Finset.mem_image.1 hmem with ⟨w, hw, rfl⟩
      rcases (Finset.mem_filter.1 hw).2 with ⟨c, hge, hr⟩
      have hc : c ∈ Finset.univ.filter fun c : Fin s.q =>
          p.mainN s.q ≤ c.1 ∧ ∃ w : Fin s.N, s.realHead u c = some w ∧ (if cb (.inl w) then (1 : Fin 2) else 0) = 1 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hge, w, hr, by simp [hcb]⟩
      refine ⟨c, hc, congrArg Sum.inl ?_⟩
      have hr' := (Classical.choose_spec (Finset.mem_filter.1 hc).2.2).1
      exact Option.some.inj (hr'.symm.trans hr)
  have hW_card : ∀ v k, (Wset v k).card ≤ s.q := fun v k =>
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simpa using hnq))
  have hU_card : ∀ v k c, (Uset v k c).card ≤ s.q := fun v k c =>
    Finset.card_image_le.trans
      (((Finset.card_le_card fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩).trans
        (card_Ho_neighbors_le s v)).trans hdq)
  let dCoord : s.Head → FinDist Bool := fun _ => FinDist.bernoulli TCC4Params.π₂ π₂_pos.le π₂_le_one
  let supp : Step4Idx s → Finset s.Head
    | .inl u => resHeads u
    | .inr (.inl (v, k)) => Wset v k
    | .inr (.inr (.inl (v, k, c))) => Uset v k c
    | .inr (.inr (.inr (.inl (v, k)))) => (Wset v k).filter fun h => JBit s res.z h = true
    | .inr (.inr (.inr (.inr (v, k, c)))) => (Uset v k c).filter fun h => JBit s res.z h = true
  let bad : Step4Idx s → Set (s.Head → Bool)
    | .inl u => {cb | (45 : ℝ) / 100 * (p.rq s.q : ℝ) < (((resHeads u).filter fun h => cb h = true).card : ℝ)}
    | .inr (.inl (v, k)) =>
        {cb | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
          |(((Wset v k).filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * ((Wset v k).card : ℝ)|}
    | .inr (.inr (.inl (v, k, c))) =>
        {cb | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
          |(((Uset v k c).filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * ((Uset v k c).card : ℝ)|}
    | .inr (.inr (.inr (.inl (v, k)))) =>
        let S := (Wset v k).filter fun h => JBit s res.z h = true
        {cb | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
          |((S.filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)|}
    | .inr (.inr (.inr (.inr (v, k, c)))) =>
        let S := (Uset v k c).filter fun h => JBit s res.z h = true
        {cb | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
          |((S.filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)|}
  have hbern_abs : ∀ S : Finset s.Head, S.card ≤ s.q →
      (prodDist dCoord).probOf {cb | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
        |((S.filter fun h => cb h = true).card : ℝ) - TCC4Params.π₂ * (S.card : ℝ)|} ≤
      1 / (s.q : ℝ) ^ 100 := by
    intro S hS
    let g : s.Head → Bool → ℝ := fun _ b => if b then 1 else 0
    have hsum : ∀ cb : s.Head → Bool, ((S.filter fun h => cb h = true).card : ℝ) = ∑ h ∈ S, g h (cb h) :=
      fun cb => by rw [Finset.card_filter, Nat.cast_sum]; simp [g]
    have hm : ∑ h ∈ S, (dCoord h).expect (g h) = TCC4Params.π₂ * (S.card : ℝ) := by
      have ht : ∀ h : s.Head, (dCoord h).expect (g h) = TCC4Params.π₂ := fun _ => by
        dsimp only [dCoord, g]; unfold FinDist.expect FinDist.bernoulli; simp
      simp_rw [ht, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hsum]
    have h1 := hoeffding_coord_abs_gt dCoord S g
      (fun _ _ b => by cases b <;> simp [g])
      (fun _ _ b => by cases b <;> simp [g])
      hm (by exact_mod_cast hS) hq_r (t := (s.q : ℝ) / (4 * Real.log (s.q : ℝ))) (by positivity)
    have harg : -2 * ((s.q : ℝ) / (4 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) ≤
        -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by
      have h1' : -2 * ((s.q : ℝ) / (4 * Real.log (s.q : ℝ))) ^ 2 / (s.q : ℝ) =
          -((1 : ℝ) / 8) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by field_simp [hq_r.ne', hL_pos.ne']; ring
      have h2' : -((1 : ℝ) / 36) * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
          -((1 : ℝ) / 36) * ((s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by ring
      rw [h1', h2']
      have : 0 ≤ (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 := by positivity
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) (by norm_num)).trans hdecay1)
  have hdep : ∀ idx : Step4Idx s, EventDependsOn (bad idx) (supp idx) := by
    intro idx cb₁ cb₂ hEq
    rcases idx with u | ⟨v, k⟩ | ⟨v, k, c⟩ | ⟨v, k⟩ | ⟨v, k, c⟩ <;>
    · simp only [bad, Set.mem_ofPred_eq]
      rw [Finset.filter_congr fun h hh => by rw [hEq h hh]]
  have hprob : ∀ idx : Step4Idx s, (prodDist dCoord).probOf (bad idx) ≤ 1 / (s.q : ℝ) ^ 100 := by
    intro idx
    rcases idx with u | ⟨v, k⟩ | ⟨v, k, c⟩ | ⟨v, k⟩ | ⟨v, k, c⟩
    · let S := resHeads u
      have hrq_ge : p.r * (s.q : ℝ) / 2 ≤ (p.rq s.q : ℝ) := by
        have h1 := rq_gt_real_sub_one p s.q
        have h2 : 2 / p.r ≤ (s.q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq3_le)
        have h3 : 2 ≤ (s.q : ℝ) * p.r := (div_le_iff₀ p.r_pos).1 h2
        linarith
      have hrq_pos : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by have := p.r_pos; positivity) hrq_ge
      let g : s.Head → Bool → ℝ := fun _ b => if b then 1 else 0
      have hsum : ∀ cb : s.Head → Bool, ((S.filter fun h => cb h = true).card : ℝ) = ∑ h ∈ S, g h (cb h) :=
        fun cb => by rw [Finset.card_filter, Nat.cast_sum]; simp [g]
      have hm : ∑ h ∈ S, (dCoord h).expect (g h) = TCC4Params.π₂ * (S.card : ℝ) := by
        have ht : ∀ h : s.Head, (dCoord h).expect (g h) = TCC4Params.π₂ := fun _ => by
          dsimp only [dCoord, g]; unfold FinDist.expect FinDist.bernoulli; simp
        simp_rw [ht, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsub : bad (.inl u) ⊆ {cb | (1 : ℝ) / 100 * (p.rq s.q : ℝ) < (∑ h ∈ S, g h (cb h)) - TCC4Params.π₂ * (S.card : ℝ)} := by
        intro cb hcb
        change (45 : ℝ) / 100 * (p.rq s.q : ℝ) < ((S.filter fun h => cb h = true).card : ℝ) at hcb
        rw [hsum cb] at hcb
        have hSc : (S.card : ℝ) ≤ (p.rq s.q : ℝ) := by exact_mod_cast hres_card u
        change (1 : ℝ) / 100 * (p.rq s.q : ℝ) < _
        unfold TCC4Params.π₂
        linarith
      have h1 := hoeffding_coord_upper_gt dCoord S g
        (fun _ _ b => by cases b <;> simp [g])
        (fun _ _ b => by cases b <;> simp [g])
        hm (by exact_mod_cast hres_card u) hrq_pos (t := (1 : ℝ) / 100 * (p.rq s.q : ℝ)) (by positivity)
      have harg : -2 * ((1 : ℝ) / 100 * (p.rq s.q : ℝ)) ^ 2 / (p.rq s.q : ℝ) ≤ -(p.r / 10000) * (s.q : ℝ) := by
        have : -2 * ((1 : ℝ) / 100 * (p.rq s.q : ℝ)) ^ 2 / (p.rq s.q : ℝ) = -(1 : ℝ) / 5000 * (p.rq s.q : ℝ) := by
          field_simp [hrq_pos.ne']; ring
        rw [this]; linarith
      exact ((prodDist dCoord).probOf_mono hsub).trans (h1.trans ((Real.exp_le_exp.2 harg).trans (hdecay_res s.q hq2_le)))
    · exact hbern_abs _ (hW_card v k)
    · exact hbern_abs _ (hU_card v k c)
    · exact hbern_abs _ ((Finset.card_filter_le _ _).trans (hW_card v k))
    · exact hbern_abs _ ((Finset.card_filter_le _ _).trans (hU_card v k c))
  have hsupp_card : ∀ idx : Step4Idx s, (supp idx).card ≤ s.q := by
    intro idx
    rcases idx with u | ⟨v, k⟩ | ⟨v, k, c⟩ | ⟨v, k⟩ | ⟨v, k, c⟩
    · exact (hres_card u).trans (rq_le_q p s.q)
    · exact hW_card v k
    · exact hU_card v k c
    · exact (Finset.card_filter_le _ _).trans (hW_card v k)
    · exact (Finset.card_filter_le _ _).trans (hU_card v k c)
  have hinc : ∀ h₀ : s.Head, (Finset.univ.filter fun idx : Step4Idx s => h₀ ∈ supp idx).card ≤
      (4 * p.B + 1) * s.q ^ 3 := by
    intro h₀
    have hq12 : s.q ≤ s.q ^ 2 := by nlinarith
    have hq13 : s.q ≤ s.q ^ 3 := by nlinarith
    have hU0 := card_ord_targetHead_eq_le s h₀
    let U0 := Finset.univ.filter fun u : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead u c = h₀
    have hV0 : (Finset.univ.filter fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u).card ≤ s.q ^ 2 := by
      have hsub : (Finset.univ.filter fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u) ⊆
          U0.biUnion fun u => Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v := by
        intro v hv
        rcases (Finset.mem_filter.1 hv).2 with ⟨u, hu, hadj⟩
        exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ v, hadj.symm⟩⟩
      calc
        _ ≤ ∑ u ∈ U0, (Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U0, s.q := Finset.sum_le_sum fun u _ => (card_Ho_neighbors_le s u).trans hdq
        _ = U0.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s.q * s.q := Nat.mul_le_mul_right s.q hU0
        _ = s.q ^ 2 := by ring
    simp only [card_filter_sum]
    have hc1 : (Finset.univ.filter fun u : Fin s.N => h₀ ∈ supp (.inl u)).card ≤ s.q := by
      cases h₀ with
      | inr val =>
        have hemp : (Finset.univ.filter fun u : Fin s.N => Sum.inr val ∈ resHeads u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro u _ hm
          rcases Finset.mem_image.1 hm with ⟨_, _, h⟩; exact absurd h (by simp)
        simp [supp, hemp]
      | inl w₀ =>
        have hsub : (Finset.univ.filter fun u : Fin s.N => Sum.inl w₀ ∈ resHeads u) ⊆
            Finset.univ.filter fun u : Fin s.N => s.G.Adj w₀ u := by
          intro u hu
          rcases Finset.mem_image.1 (Finset.mem_filter.1 hu).2 with ⟨w, hw, hEq⟩
          have := Sum.inl.inj hEq; subst this
          rcases (Finset.mem_filter.1 hw).2 with ⟨c, _, hr⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ u, ((realHead_eq_some_iff s).1 hr).1.symm⟩
        exact ((Finset.card_le_card hsub).trans (le_of_eq (card_G_neighbors_eq s w₀))).trans hdq
    have hcW : (Finset.univ.filter fun vk : OrdV s × Fin p.B => h₀ ∈ Wset vk.1 vk.2).card ≤ p.B * s.q := by
      have hsub : (Finset.univ.filter fun vk : OrdV s × Fin p.B => h₀ ∈ Wset vk.1 vk.2) ⊆
          Finset.univ.filter fun vk : OrdV s × Fin p.B => ∃ c : Fin (p.mainN s.q), s.targetHead vk.1 c = h₀ := by
        intro vk h
        rcases Finset.mem_image.1 (Finset.mem_filter.1 h).2 with ⟨c, _, ht⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ vk, c, ht⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_prod_fst (P := fun v : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead v c = h₀),
        Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p.B hU0
    have hcU : (Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) =>
        h₀ ∈ Uset vkc.1 vkc.2.1 vkc.2.2).card ≤ p.B * s.q ^ 3 := by
      have hsub : (Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) =>
          h₀ ∈ Uset vkc.1 vkc.2.1 vkc.2.2) ⊆
          Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) => ∃ u ∈ U0, s.Ho.Adj vkc.1 u := by
        intro vkc h
        rcases Finset.mem_image.1 (Finset.mem_filter.1 h).2 with ⟨u, hu, ht⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ vkc, u,
          Finset.mem_filter.2 ⟨Finset.mem_univ u, vkc.2.2, ht⟩, (Finset.mem_filter.1 hu).2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [card_filter_prod_fst (P := fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u),
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc
        _ ≤ s.q ^ 2 * (p.B * s.q) := Nat.mul_le_mul hV0 (Nat.mul_le_mul_left p.B hnq)
        _ = p.B * s.q ^ 3 := by ring
    have hcWJ : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        h₀ ∈ (Wset vk.1 vk.2).filter fun h => JBit s res.z h = true).card ≤ p.B * s.q :=
      (Finset.card_le_card fun vk h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ vk, (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).1⟩).trans hcW
    have hcUJ : (Finset.univ.filter fun vkc : OrdV s × Fin p.B × Fin (p.mainN s.q) =>
        h₀ ∈ (Uset vkc.1 vkc.2.1 vkc.2.2).filter fun h => JBit s res.z h = true).card ≤ p.B * s.q ^ 3 :=
      (Finset.card_le_card fun vkc h =>
        Finset.mem_filter.2 ⟨Finset.mem_univ vkc, (Finset.mem_filter.1 (Finset.mem_filter.1 h).2).1⟩).trans hcU
    have hBq : p.B * s.q ≤ p.B * s.q ^ 3 := Nat.mul_le_mul_left p.B hq13
    dsimp only [supp]
    linarith [show (4 * p.B + 1) * s.q ^ 3 = 4 * (p.B * s.q ^ 3) + s.q ^ 3 by ring]
  let D_lll : ℕ := s.q * ((4 * p.B + 1) * s.q ^ 3)
  have hdeg : ∀ idx : Step4Idx s,
      (Finset.univ.filter fun j : Step4Idx s => j ≠ idx ∧ ¬ Disjoint (supp idx) (supp j)).card ≤ D_lll :=
    fun idx => card_overlapping_supp_le supp idx (hsupp_card idx) (fun h _ => hinc h)
  have hlll : 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) ≤ 1 := by
    have hD_nat : 4 * (D_lll + 1) ≤ s.q ^ 100 := by
      have h1 : 4 * (D_lll + 1) = (16 * p.B + 4) * s.q ^ 4 + 4 := by dsimp [D_lll]; ring
      have hq4 : 1 ≤ s.q ^ 4 := Nat.one_le_pow 4 s.q hq_pos_nat
      have h2 : (16 * p.B + 4) * s.q ^ 4 + 4 ≤ (20 * p.B + 20) * s.q ^ 4 := by nlinarith
      have h3 : (20 * p.B + 20) * s.q ^ 4 ≤ s.q ^ 5 := by
        calc
          _ ≤ s.q * s.q ^ 4 := Nat.mul_le_mul_right _ hq4_le
          _ = s.q ^ 5 := by ring
      exact h1.le.trans (h2.trans (h3.trans (Nat.pow_le_pow_right hq_pos_nat (by norm_num))))
    have hD_r : 4 * ((D_lll : ℝ) + 1) ≤ (s.q : ℝ) ^ 100 := by exact_mod_cast hD_nat
    rw [show 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) = 4 * ((D_lll : ℝ) + 1) / (s.q : ℝ) ^ 100 by ring,
      div_le_one (pow_pos hq_r 100)]
    exact hD_r
  obtain ⟨_, cb, hgood⟩ := prodDist_symmetric_lll_four_add_one dCoord bad supp hdep hprob hdeg hlll
  let cap : s.Head → Fin 2 := fun h => if cb h then 1 else 0
  have hqL_nn : 0 ≤ (s.q : ℝ) / Real.log (s.q : ℝ) := by positivity
  have hq4_rew : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) = ((s.q : ℝ) / Real.log (s.q : ℝ)) / 4 := by ring
  refine ⟨⟨cap, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    have hg := hgood (.inl u)
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hg
    convert hg using 2
    exact_mod_cast hres_eq u cb
  · intro v k b'
    have hg := hgood (.inr (.inl (v, k)))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hg
    have h := abs_cap_filter_of_bool (Wset v k) cb hg b'
    dsimp only at h ⊢
    exact h.trans (by linarith)
  · intro v k c b'
    have hg := hgood (.inr (.inr (.inl (v, k, c))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hg
    have h := abs_cap_filter_of_bool (Uset v k c) cb hg b'
    dsimp only at h ⊢
    have hle : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) ≤ (s.q : ℝ) / Real.log (s.q : ℝ) := by linarith
    convert h.trans hle
  · intro v k _ b' l hl1 hl2
    have hpreW : |(((Wset v k).filter fun h => JBit s res.z h = true).card : ℝ) -
        TCC4Params.γ * ((Wset v k).card : ℝ)| ≤ ((s.q : ℝ) / Real.log (s.q : ℝ)) / 4 := by
      have hinj := targetHead_injective_color s v
      have hcard1 : (Wset v k).card = (Lrem v ∩ colorBin p s.q k).card :=
        Finset.card_image_of_injective _ hinj
      have hcard2 : ((Wset v k).filter fun h => JBit s res.z h = true).card =
          ((Lrem v ∩ colorBin p s.q k).filter fun c => JBit s res.z (s.targetHead v c) = true).card := by
        dsimp [Wset]; rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have hsum : (∑ c ∈ colorBin p s.q k,
          if c ∈ Lrem v then (if JBit s res.z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) =
          (((Wset v k).filter fun h => JBit s res.z h = true).card : ℝ) - TCC4Params.γ * ((Wset v k).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hf : (colorBin p s.q k).filter (fun c => c ∈ Lrem v) = Lrem v ∩ colorBin p s.q k := by
          ext c; simp [and_comm]
        rw [hf, hcard1, hcard2]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hraw := res.htails_W_pre v k
      rw [hsum] at hraw
      linarith
    have hS := hgood (.inr (.inl (v, k)))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hS
    have hSJ := hgood (.inr (.inr (.inr (.inl (v, k)))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hSJ
    exact tail_combine_of_caps s res.z (Wset v k) cb hqL_nn hpreW (by linarith) (by linarith) b' l hl1 hl2
  · intro v k _ c b' l hl1 hl2
    have hpreU : |(((Uset v k c).filter fun h => JBit s res.z h = true).card : ℝ) -
        TCC4Params.γ * ((Uset v k c).card : ℝ)| ≤ ((s.q : ℝ) / Real.log (s.q : ℝ)) / 4 := by
      have hinj := targetHead_injective_tail s c
      have hcard1 : (Uset v k c).card = (UvkSet v k).card := Finset.card_image_of_injective _ hinj
      have hcard2 : ((Uset v k c).filter fun h => JBit s res.z h = true).card =
          ((UvkSet v k).filter fun u => JBit s res.z (s.targetHead u c) = true).card := by
        dsimp [Uset]; rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      rw [hcard1, hcard2]
      have hmid := ordRes.htails_U_mid v k c
      dsimp only at hmid
      have hmid' : |(((UvkSet v k).filter fun u => JBit s res.z (s.targetHead u c) = true).card : ℝ) -
          TCC4Params.γ * ((UvkSet v k).card : ℝ)| ≤ (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) := by convert hmid
      linarith
    have hS := hgood (.inr (.inr (.inl (v, k, c))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hS
    have hSJ := hgood (.inr (.inr (.inr (.inr (v, k, c)))))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at hSJ
    convert tail_combine_of_caps s res.z (Uset v k c) cb hqL_nn hpreU (by linarith) (by linarith) b' l hl1 hl2

end Step4HeadCap

section Stage0Assembly

/-- **Stage-0 Existence Theorem**: For every `p : TCC4Params`, there exists `d₀(p)` such that
every `s : SiteSetup p` with `d₀ ≤ s.d` admits a valid deterministic `OrdinaryStageState s 0`. -/
theorem stage0_exists (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d → Nonempty (OrdinaryStageState s 0) := by
  obtain ⟨d1, _, hstep1⟩ := exists_pilotStep1Result p
  obtain ⟨d2, hstep2⟩ := exists_ordStage p
  obtain ⟨d3, hstep3⟩ := exists_earlyStage p
  obtain ⟨d4, hstep4⟩ := exists_headCap p
  refine ⟨max (max d1 d2) (max d3 d4), fun s hd => ?_⟩
  have hd1 : d1 ≤ s.d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : d2 ≤ s.d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd3 : d3 ≤ s.d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd4 : d4 ≤ s.d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  obtain ⟨res⟩ := hstep1 s hd1
  obtain ⟨ordRes⟩ := hstep2 s res hd2
  obtain ⟨earlyStage, hearly⟩ := hstep3 s hd3
  obtain ⟨capRes⟩ := hstep4 s res ordRes hd4
  let ω := toOffer s res.z
  refine ⟨{
    hj_le := Nat.zero_le p.B
    ordStage := ordRes.ordStage
    earlyStage := earlyStage
    cap := capRes.cap
    V_rem := VremSet s ω
    L_rem := LremSet s ω
    f_pilot := fPilot s ω
    pilotBlanks := pilotBlanksSet s ω
    hpilot_proper := fPilot_proper s ω
    hpilot_dom := fPilot_dom s ω
    hpilot_blanks_sub := fun u hu => by simpa [pilotBlanksSet] using hu
    hpilot_blanks_cover := fun u hv hf => by simpa [pilotBlanksSet] using And.intro hv hf
    hL_rem_def := fun v c => by simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and]
    hlist_credit := res.hlist_credit
    hdeg_credit := ordRes.hdeg_credit
    haligned_head := ordRes.haligned_head
    hreserve_flags := capRes.hreserve_flags
    hearly_stage_deg := hearly
    hblock_stage_weight := ordRes.hblock_stage_weight
    hpilot_bin_mass := res.hpilot_bin_mass
    hcut_layout_E := ordRes.hcut_layout_E
    hhead_types_W := capRes.hhead_types_W
    hhead_types_U := capRes.hhead_types_U
    hpilot_blank_deg := res.hpilot_blank_deg
    hpilot_blank_res_head := res.hpilot_blank_res_head
    hpilot_blank_block := res.hpilot_blank_block
    f_ord := fPilot s ω
    I_aux := Iaux0 s res.z
    hf_proper := fPilot_proper s ω
    hf_extends_pilot := fun _ _ h => h
    hf_dom := fun _ _ h => Or.inl h
    hload_le_aux := partialOrdRealLoad_le_Iaux0 s res.z
    haux_le_cap := fun h => Iaux0_le_headCapVal s res.z h (capRes.cap h)
    htails_W := capRes.htails_W
    htails_U := capRes.htails_U
    hord_unfin_deg := fun _ k hk => absurd hk (Nat.not_lt_zero k.1)
    hord_unfin_res_head := fun _ k hk => absurd hk (Nat.not_lt_zero k.1)
    hord_unfin_block := fun _ k hk => absurd hk (Nat.not_lt_zero k.1)
    hsmall_pilot_light := res.hsmall_pilot_light
    hsmall_ord_light := fun i _ c => by
      have hemp : (Finset.univ.filter fun u : OrdV s =>
          u ∈ VremSet s ω ∧ fPilot s ω u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro u _ ⟨hv, hf, _⟩
        exact fPilot_dom s ω u c hf hv
      rw [hemp, Finset.sum_empty]
      norm_num
    hpilot_large_col_mass := res.hpilot_large_col_mass
    hlarge_col_mass := fun i hcut c => by
      have h1 := res.hpilot_large_col_mass i hcut c
      have hlog : 0 ≤ (Real.log (s.q : ℝ)) ^ 10 :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast (by have := s.hd_pos; have := s.hq_lo; omega : 1 ≤ s.q))) 10
      linarith
    hlarge_prod := fun i hcut => by
      have hemp : (Finset.univ.filter fun k : Fin p.B => k.1 < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; exact Nat.not_lt_zero k.1
      dsimp only
      rw [hemp, Finset.sum_empty, add_zero, Nat.cast_one, one_mul]
      exact res.hlarge_prod_0 i hcut
    hcut_traffic := fun i => by
      have hemp : (Finset.univ.filter fun k : Fin p.B => k.1 < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; exact Nat.not_lt_zero k.1
      dsimp only
      rw [hemp, Finset.sum_empty, add_zero, Nat.cast_one, one_mul]
      exact res.hcut_traffic_0 i
  }⟩

end Stage0Assembly

end TCC4.M2
