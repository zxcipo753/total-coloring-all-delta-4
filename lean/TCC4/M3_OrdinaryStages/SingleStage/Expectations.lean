module

public import TCC4.M3_OrdinaryStages.SingleStage.Setup

@[expose] public section

/-!
# Single-Stage Expectations and Deterministic Closure Bridges (`SingleStage/Expectations`)

Establishes all expectation bounds and deterministic Stage-`j → j + 1` closure lemmas
for `StageCtx p`:
1. Elementary real inequality `rpow_le_div_of_le_exp_neg_one`.
2. Exact single-head transition probability `prob_nextI_aux_ge`, two-sided occupancy
   expectation `expect_tails_bounds`, and closure `next_tails_of_conc`.
3. Per-vertex unfinished ordinary probability bounds:
   - `prob_nibbleColor_none_lt` (`< 0.003 η`),
   - `prob_overflowErased_lt` (`< 0.003 η`),
   - `prob_prefixErased_lt` (`< 0.001 η`, via `ExpJointTailStmt.1`),
   - `prob_nextF_ord_none_lt` (`< 0.007 η`),
   - plus previous-stage preservation `next_unfin_prev_stage`.
4. Provisional stage-`j` large-cut product increment `prodInc`, its deterministic closure
   `next_large_prod_of_inc`, and its expectation `expect_prodInc_le`.
5. Provisional stage-`j` cut-traffic increment `cutInc` and its deterministic closure
   `next_cut_traffic_of_inc`.
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

noncomputable section

/-! ### 1. Elementary Real Helper -/

/-- For `0 < y ≤ exp (-1)` and `1 ≤ r`, `y ^ r ≤ y / r`. -/
lemma rpow_le_div_of_le_exp_neg_one {y r : ℝ} (hy0 : 0 < y) (hy1 : y ≤ Real.exp (-1)) (hr : 1 ≤ r) :
    y ^ r ≤ y / r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hlog : Real.log y ≤ -1 := by
    have h1 := Real.log_le_log hy0 hy1
    rwa [Real.log_exp] at h1
  have hr1 : 0 ≤ r - 1 := by linarith
  have hmul : (r - 1) * Real.log y ≤ -(r - 1) := by nlinarith
  have hexp_le : Real.exp ((r - 1) * Real.log y) ≤ Real.exp (-(r - 1)) :=
    Real.exp_le_exp.2 hmul
  have hr_le_exp : r ≤ Real.exp (r - 1) := by
    have h := Real.add_one_le_exp (r - 1)
    linarith
  have hinv_le : Real.exp (-(r - 1)) ≤ r⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hr0).2 hr_le_exp
  have hrpow_sub : y ^ (r - 1) ≤ r⁻¹ := by
    rw [Real.rpow_def_of_pos hy0, mul_comm]
    exact hexp_le.trans hinv_le
  have hrpow_eq : y ^ r = y * y ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add hy0, Real.rpow_one]
  rw [hrpow_eq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hrpow_sub hy0.le

namespace StageCtx

variable {p : TCC4Params} (ctx : StageCtx p)

/-! ### 2. Head-Coin Marginal & Occupancy Recurrence -/

lemma headCoinDist_probOf_true (h : ctx.s.Head) :
    ctx.headCoinDist.probOf {hc | hc h = true} =
      match h with
      | .inl w => ctx.ghostProb w
      | .inr _ => p.uBench ctx.j := by
  unfold headCoinDist
  rw [show {hc : ctx.s.Head → Bool | hc h = true} = {hc | hc h ∈ ({b : Bool | b = true} : Set Bool)} from rfl]
  rw [prodDist_probOf_coord]
  cases h with
  | inl w =>
    change (FinDist.bernoulli (ctx.ghostProb w) (ctx.ghostProb_nonneg w) (ctx.ghostProb_le_one w)).probOf
      {b : Bool | b = true} = ctx.ghostProb w
    exact FinDist.bernoulli_probOf_true _ _ _
  | inr vc =>
    change (FinDist.bernoulli (p.uBench ctx.j) ctx.uBench_nonneg ctx.uBench_lt_one.le).probOf
      {b : Bool | b = true} = p.uBench ctx.j
    exact FinDist.bernoulli_probOf_true _ _ _

/-- Exact / upper-bounded transition probability for `l ≤ nextI_aux z h`. -/
lemma prob_nextI_aux_ge (h : ctx.s.Head) {l : ℕ} (_hl1 : 1 ≤ l)
    (hlcap : l ≤ headCapVal (ctx.st.cap h)) :
    (l ≤ ctx.st.I_aux h → ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = 1) ∧
    (ctx.st.I_aux h + 1 = l → ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = p.uBench ctx.j) ∧
    (ctx.st.I_aux h + 1 < l → ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} ≤ p.v₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have huniv : {z : ctx.StageSample | l ≤ ctx.nextI_aux z h} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hle.trans (ctx.nextI_aux_ge_prev z h)
    rw [huniv, FinDist.probOf_univ]
  · intro hstep
    have hunsat : ctx.st.I_aux h < headCapVal (ctx.st.cap h) := by omega
    rw [← FinDist.expect_ind, ctx.stageDist_expect_split]
    cases h with
    | inl w =>
      have hinner : ∀ n : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
          ctx.headCoinDist.expect (fun hc =>
            FinDist.ind {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)}
              (ctx.splitStageEquiv.symm (n, hc))) =
          if 1 ≤ ctx.provArrivals n w then (1 : ℝ) else ctx.ghostProb w := by
        intro n
        have hmem_iff : ∀ hc : ctx.s.Head → Bool,
            ctx.splitStageEquiv.symm (n, hc) ∈ {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)} ↔
              1 ≤ ctx.provArrivals n w ∨ (ctx.provArrivals n w = 0 ∧ hc (.inl w) = true) := by
          intro hc
          simp only [Set.mem_ofPred_eq]
          unfold nextI_aux
          simp only [hunsat, ite_true]
          change l ≤ min (headCapVal (ctx.st.cap (.inl w)))
            (ctx.st.I_aux (.inl w) + ctx.provArrivals n w +
              if ctx.provArrivals n w = 0 ∧ hc (.inl w) = true then 1 else 0) ↔ _
          rw [le_min_iff]
          constructor
          · intro hmin
            have h2 := hmin.2
            by_cases haw : 1 ≤ ctx.provArrivals n w
            · exact Or.inl haw
            · right
              have haw0 : ctx.provArrivals n w = 0 := by omega
              refine ⟨haw0, ?_⟩
              by_contra hfl
              have : ¬ (ctx.provArrivals n w = 0 ∧ hc (.inl w) = true) := fun h => hfl h.2
              simp [this] at h2
              omega
          · rintro (haw | ⟨haw0, htrue⟩)
            · exact ⟨hlcap, by omega⟩
            · refine ⟨hlcap, ?_⟩
              simp [haw0, htrue]
              omega
        by_cases haw : 1 ≤ ctx.provArrivals n w
        · simp only [haw, ite_true]
          have hfn : (fun hc : ctx.s.Head → Bool =>
              FinDist.ind {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)}
                (ctx.splitStageEquiv.symm (n, hc))) = fun _ => 1 := by
            ext hc
            have hmem : ctx.splitStageEquiv.symm (n, hc) ∈
                {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)} := (hmem_iff hc).2 (Or.inl haw)
            simp [FinDist.ind, hmem]
          rw [hfn, FinDist.expect_const]
        · simp only [haw, ite_false]
          have haw0 : ctx.provArrivals n w = 0 := by omega
          have hfn : (fun hc : ctx.s.Head → Bool =>
              FinDist.ind {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)}
                (ctx.splitStageEquiv.symm (n, hc))) =
              FinDist.ind {hc : ctx.s.Head → Bool | hc (.inl w) = true} := by
            ext hc
            by_cases htrue : hc (.inl w) = true
            · have hmem : ctx.splitStageEquiv.symm (n, hc) ∈
                  {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)} :=
                (hmem_iff hc).2 (Or.inr ⟨haw0, htrue⟩)
              simp [FinDist.ind, hmem, htrue]
            · have hnot : ctx.splitStageEquiv.symm (n, hc) ∉
                  {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)} := by
                intro hmem
                rcases (hmem_iff hc).1 hmem with h1 | ⟨_, h2⟩
                · exact haw h1
                · exact htrue h2
              simp [FinDist.ind, hnot, htrue]
          rw [hfn, FinDist.expect_ind]
          exact ctx.headCoinDist_probOf_true (.inl w)
      simp_rw [hinner]
      have hdecomp :
          (∑ n : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
            ctx.stageDat.nibbleDist.prob n * (if 1 ≤ ctx.provArrivals n w then (1 : ℝ) else ctx.ghostProb w)) =
          ctx.qj w + (1 - ctx.qj w) * ctx.ghostProb w := by
        have h1 : (fun n : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) =>
            if 1 ≤ ctx.provArrivals n w then (1 : ℝ) else ctx.ghostProb w) =
            fun n => ctx.ghostProb w + (1 - ctx.ghostProb w) *
              FinDist.ind {ω | 1 ≤ ctx.provArrivals ω w} n := by
          ext n
          by_cases h : 1 ≤ ctx.provArrivals n w <;> simp [FinDist.ind, h]
        change ctx.stageDat.nibbleDist.expect
          (fun n => if 1 ≤ ctx.provArrivals n w then (1 : ℝ) else ctx.ghostProb w) = _
        rw [h1, FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul, FinDist.expect_ind]
        change ctx.ghostProb w + (1 - ctx.ghostProb w) * ctx.qj w = _
        ring
      rw [hdecomp]
      unfold ghostProb
      have hden : 1 - ctx.qj w ≠ 0 := by linarith [ctx.qj_le_uBench w, ctx.uBench_lt_one]
      field_simp [hden]
      ring
    | inr vc =>
      have hinner : ∀ n : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
          ctx.headCoinDist.expect (fun hc =>
            FinDist.ind {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inr vc)}
              (ctx.splitStageEquiv.symm (n, hc))) = p.uBench ctx.j := by
        intro n
        have hfn : (fun hc : ctx.s.Head → Bool =>
            FinDist.ind {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inr vc)}
              (ctx.splitStageEquiv.symm (n, hc))) =
            FinDist.ind {hc : ctx.s.Head → Bool | hc (.inr vc) = true} := by
          ext hc
          have hmem_iff : ctx.splitStageEquiv.symm (n, hc) ∈
              {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inr vc)} ↔ hc (.inr vc) = true := by
            simp only [Set.mem_ofPred_eq]
            unfold nextI_aux
            simp only [hunsat, ite_true]
            change l ≤ min (headCapVal (ctx.st.cap (.inr vc)))
              (ctx.st.I_aux (.inr vc) + if hc (.inr vc) = true then 1 else 0) ↔ _
            rw [le_min_iff]
            by_cases ht : hc (.inr vc) = true <;> simp [ht, hlcap] <;> omega
          by_cases ht : hc (.inr vc) = true
          · simp [FinDist.ind, hmem_iff, ht]
          · simp [FinDist.ind, hmem_iff, ht]
        rw [hfn, FinDist.expect_ind]
        exact ctx.headCoinDist_probOf_true (.inr vc)
      simp_rw [hinner]
      change ctx.stageDat.nibbleDist.expect (fun _ => p.uBench ctx.j) = p.uBench ctx.j
      exact FinDist.expect_const _ _
  · intro hgap
    have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
    cases h with
    | inl w =>
      have hsub : {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inl w)} ⊆
          {z : ctx.StageSample | ctx.nibOf z ∈ {ω | 2 ≤ ctx.provArrivals ω w}} := by
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz ⊢
        unfold nextI_aux at hz
        by_cases hunsat : ctx.st.I_aux (.inl w) < headCapVal (ctx.st.cap (.inl w))
        · simp only [hunsat, ite_true] at hz
          have h2 : l ≤ ctx.st.I_aux (.inl w) + ctx.provArrivals (ctx.nibOf z) w +
              (if ctx.provArrivals (ctx.nibOf z) w = 0 ∧ ctx.headCoinOf z (.inl w) = true then 1 else 0) :=
            (le_min_iff.1 hz).2
          by_contra hlt2
          push Not at hlt2
          by_cases haw0 : ctx.provArrivals (ctx.nibOf z) w = 0
          · split_ifs at h2 <;> omega
          · have hnot : ¬ (ctx.provArrivals (ctx.nibOf z) w = 0 ∧ ctx.headCoinOf z (.inl w) = true) :=
              fun h => haw0 h.1
            simp [hnot] at h2
            omega
        · simp only [hunsat, ite_false] at hz
          omega
      exact (ctx.stageDist.probOf_mono hsub).trans <| by
        rw [ctx.stageDist_probOf_nibble]
        exact ctx.prob_provArrivals_ge_two_le w
    | inr vc =>
      have hempty : {z : ctx.StageSample | l ≤ ctx.nextI_aux z (.inr vc)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        unfold nextI_aux at hz
        by_cases hunsat : ctx.st.I_aux (.inr vc) < headCapVal (ctx.st.cap (.inr vc))
        · simp only [hunsat, ite_true] at hz
          have h2 := (le_min_iff.1 hz).2
          split_ifs at h2 <;> omega
        · simp only [hunsat, ite_false] at hz
          omega
      rw [hempty, FinDist.probOf_empty]
      exact hv0_nn

open Classical in
/-- Two-sided expectation bounds for the Stage-`(j + 1)` occupancy count on any cap-`b'` head set `nb`. -/
lemma expect_tails_bounds (Hset : Finset ctx.s.Head) (b' : Fin 2) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ b'.1 + 1) :
    let nb := Hset.filter fun h => ctx.st.cap h = b'
    let N' : ctx.StageSample → ℝ := fun z => ((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)
    let Nl : ℝ := ((nb.filter fun h => l ≤ ctx.st.I_aux h).card : ℝ)
    let Nlm1 : ℝ := ((nb.filter fun h => l - 1 ≤ ctx.st.I_aux h).card : ℝ)
    let M : ℝ := (1 - p.uBench ctx.j) * Nl + p.uBench ctx.j * Nlm1
    M ≤ ctx.stageDist.expect N' ∧ ctx.stageDist.expect N' ≤ M + p.v₀ * (nb.card : ℝ) := by
  intro nb N' Nl Nlm1 M
  have hN'_sum : ∀ z : ctx.StageSample,
      N' z = ∑ h ∈ nb, FinDist.ind {z' : ctx.StageSample | l ≤ ctx.nextI_aux z' h} z := by
    intro z
    dsimp only [N']
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hle : l ≤ ctx.nextI_aux z h <;> simp [FinDist.ind, hle]
  have hexp_eq : ctx.stageDist.expect N' =
      ∑ h ∈ nb, ctx.stageDist.probOf {z : ctx.StageSample | l ≤ ctx.nextI_aux z h} := by
    have hfun : N' = fun z => ∑ h ∈ nb, FinDist.ind {z' | l ≤ ctx.nextI_aux z' h} z := funext hN'_sum
    rw [hfun, FinDist.expect_sum]
    refine Finset.sum_congr rfl fun h _ => FinDist.expect_ind _ _
  let A := nb.filter fun h => l ≤ ctx.st.I_aux h
  let B := nb.filter fun h => ctx.st.I_aux h + 1 = l
  let C := nb.filter fun h => ctx.st.I_aux h + 1 < l
  have hAB : Disjoint A B := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hAC : Disjoint A C := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hBC : Disjoint B C := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have hpart : A ∪ B ∪ C = nb := by
    ext h; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hh, _⟩ | ⟨hh, _⟩) | ⟨hh, _⟩) <;> exact hh
    · intro hh
      by_cases h1 : l ≤ ctx.st.I_aux h
      · exact Or.inl (Or.inl ⟨hh, h1⟩)
      · by_cases h2 : ctx.st.I_aux h + 1 = l
        · exact Or.inl (Or.inr ⟨hh, h2⟩)
        · exact Or.inr ⟨hh, by omega⟩
  have hlm1_eq : A ∪ B = nb.filter fun h => l - 1 ≤ ctx.st.I_aux h := by
    ext h; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hh, h1⟩ | ⟨hh, h2⟩) <;> exact ⟨hh, by omega⟩
    · rintro ⟨hh, h1⟩
      by_cases h2 : l ≤ ctx.st.I_aux h
      · exact Or.inl ⟨hh, h2⟩
      · exact Or.inr ⟨hh, by omega⟩
  have hNlm1_eq : Nlm1 = (A.card : ℝ) + (B.card : ℝ) := by
    dsimp only [Nlm1]
    rw [← hlm1_eq, Finset.card_union_of_disjoint hAB, Nat.cast_add]
  have hM_eq : M = (A.card : ℝ) + (B.card : ℝ) * p.uBench ctx.j := by
    dsimp only [M, Nl]
    rw [hNlm1_eq]
    change (1 - p.uBench ctx.j) * (A.card : ℝ) + p.uBench ctx.j * ((A.card : ℝ) + (B.card : ℝ)) = _
    ring
  have hsum_split :
      (∑ h ∈ nb, ctx.stageDist.probOf {z : ctx.StageSample | l ≤ ctx.nextI_aux z h}) =
      (∑ h ∈ A, ctx.stageDist.probOf {z : ctx.StageSample | l ≤ ctx.nextI_aux z h}) +
      (∑ h ∈ B, ctx.stageDist.probOf {z : ctx.StageSample | l ≤ ctx.nextI_aux z h}) +
      (∑ h ∈ C, ctx.stageDist.probOf {z : ctx.StageSample | l ≤ ctx.nextI_aux z h}) := by
    rw [← hpart, Finset.sum_union hABC, Finset.sum_union hAB]
  have hcap_of_nb : ∀ h ∈ nb, l ≤ headCapVal (ctx.st.cap h) := by
    intro h hh
    have hc : ctx.st.cap h = b' := (Finset.mem_filter.1 hh).2
    rw [hc]; exact hl2
  have hsumA : ∑ h ∈ A, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = (A.card : ℝ) := by
    have h1 : ∀ h ∈ A, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = 1 := by
      intro h hh
      obtain ⟨hnb, hle⟩ := Finset.mem_filter.1 hh
      exact (ctx.prob_nextI_aux_ge h hl1 (hcap_of_nb h hnb)).1 hle
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumB : ∑ h ∈ B, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = (B.card : ℝ) * p.uBench ctx.j := by
    have h1 : ∀ h ∈ B, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} = p.uBench ctx.j := by
      intro h hh
      obtain ⟨hnb, hstep⟩ := Finset.mem_filter.1 hh
      exact (ctx.prob_nextI_aux_ge h hl1 (hcap_of_nb h hnb)).2.1 hstep
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hsumC_lo : 0 ≤ ∑ h ∈ C, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} :=
    Finset.sum_nonneg fun _ _ => FinDist.probOf_nonneg _ _
  have hsumC_hi : ∑ h ∈ C, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} ≤ p.v₀ * (nb.card : ℝ) := by
    have h1 : ∑ h ∈ C, ctx.stageDist.probOf {z | l ≤ ctx.nextI_aux z h} ≤ ∑ _h ∈ C, p.v₀ := by
      refine Finset.sum_le_sum fun h hh => ?_
      obtain ⟨hnb, hgap⟩ := Finset.mem_filter.1 hh
      exact (ctx.prob_nextI_aux_ge h hl1 (hcap_of_nb h hnb)).2.2 hgap
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hC_le : (C.card : ℝ) ≤ (nb.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))
    have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
    nlinarith
  rw [hexp_eq, hsum_split, hsumA, hsumB, hM_eq]
  constructor <;> linarith

open Classical in
/-- Deterministic closure of Stage-`(j + 1)` occupancy tail `htails_W` / `htails_U` from
concentration `|N' z - E[N']| ≤ q / log q`. -/
lemma next_tails_of_conc (z : ctx.StageSample) (Hset : Finset ctx.s.Head) (b' : Fin 2) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ b'.1 + 1)
    (hprev : ∀ l' : ℕ, 1 ≤ l' → l' ≤ b'.1 + 1 →
      let nb := Hset.filter fun h => ctx.st.cap h = b'
      |((nb.filter fun h => l' ≤ ctx.st.I_aux h).card : ℝ) - (nb.card : ℝ) * p.QBench ctx.j l'| ≤
        (ctx.j : ℝ) * p.v₀ * (nb.card : ℝ) +
          ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)))
    (hconc :
      let nb := Hset.filter fun h => ctx.st.cap h = b'
      let N' : ctx.StageSample → ℝ := fun z' => ((nb.filter fun h => l ≤ ctx.nextI_aux z' h).card : ℝ)
      |N' z - ctx.stageDist.expect N'| ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) :
    let nb := Hset.filter fun h => ctx.st.cap h = b'
    |((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) - (nb.card : ℝ) * p.QBench (ctx.j + 1) l| ≤
      ((ctx.j + 1 : ℕ) : ℝ) * p.v₀ * (nb.card : ℝ) +
        ((ctx.j + 1 + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
  intro nb
  let N' : ctx.StageSample → ℝ := fun z' => ((nb.filter fun h => l ≤ ctx.nextI_aux z' h).card : ℝ)
  let Nl : ℝ := ((nb.filter fun h => l ≤ ctx.st.I_aux h).card : ℝ)
  let Nlm1 : ℝ := ((nb.filter fun h => l - 1 ≤ ctx.st.I_aux h).card : ℝ)
  let M : ℝ := (1 - p.uBench ctx.j) * Nl + p.uBench ctx.j * Nlm1
  have hexp := ctx.expect_tails_bounds Hset b' hl1 hl2
  have hQstep : p.QBench (ctx.j + 1) l =
      (1 - p.uBench ctx.j) * p.QBench ctx.j l + p.uBench ctx.j * p.QBench ctx.j (l - 1) :=
    QBench_step p ctx.j hl1 (by omega : l ≤ 2)
  have hu0 : 0 ≤ p.uBench ctx.j := ctx.uBench_nonneg
  have hu1 : 0 ≤ 1 - p.uBench ctx.j := by linarith [ctx.uBench_lt_one]
  let Eprev : ℝ := (ctx.j : ℝ) * p.v₀ * (nb.card : ℝ) +
    ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ))
  have hEprev_nn : 0 ≤ Eprev := by
    have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    dsimp only [Eprev]; positivity
  have herr_l : |Nl - (nb.card : ℝ) * p.QBench ctx.j l| ≤ Eprev := hprev l hl1 hl2
  have herr_lm1 : |Nlm1 - (nb.card : ℝ) * p.QBench ctx.j (l - 1)| ≤ Eprev := by
    by_cases hl_eq1 : l = 1
    · subst hl_eq1
      have hN0 : Nlm1 = (nb.card : ℝ) := by
        dsimp only [Nlm1]
        have hEq : (nb.filter fun h => 0 ≤ ctx.st.I_aux h) = nb := by
          ext h; simp
        rw [hEq]
      have hQ0 : p.QBench ctx.j 0 = 1 := rfl
      rw [hN0, hQ0, mul_one, sub_self, abs_zero]
      exact hEprev_nn
    · exact hprev (l - 1) (by omega) (by omega)
  have hM_diff : |M - (nb.card : ℝ) * p.QBench (ctx.j + 1) l| ≤ Eprev := by
    have hid : M - (nb.card : ℝ) * p.QBench (ctx.j + 1) l =
        (1 - p.uBench ctx.j) * (Nl - (nb.card : ℝ) * p.QBench ctx.j l) +
        p.uBench ctx.j * (Nlm1 - (nb.card : ℝ) * p.QBench ctx.j (l - 1)) := by
      dsimp only [M]; rw [hQstep]; ring
    rw [hid]
    calc
      |(1 - p.uBench ctx.j) * (Nl - (nb.card : ℝ) * p.QBench ctx.j l) +
          p.uBench ctx.j * (Nlm1 - (nb.card : ℝ) * p.QBench ctx.j (l - 1))|
          ≤ |(1 - p.uBench ctx.j) * (Nl - (nb.card : ℝ) * p.QBench ctx.j l)| +
            |p.uBench ctx.j * (Nlm1 - (nb.card : ℝ) * p.QBench ctx.j (l - 1))| := abs_add_le _ _
      _ = (1 - p.uBench ctx.j) * |Nl - (nb.card : ℝ) * p.QBench ctx.j l| +
          p.uBench ctx.j * |Nlm1 - (nb.card : ℝ) * p.QBench ctx.j (l - 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu1, abs_of_nonneg hu0]
      _ ≤ (1 - p.uBench ctx.j) * Eprev + p.uBench ctx.j * Eprev :=
        add_le_add (mul_le_mul_of_nonneg_left herr_l hu1) (mul_le_mul_of_nonneg_left herr_lm1 hu0)
      _ = Eprev := by ring
  have hexp_diff : |ctx.stageDist.expect N' - M| ≤ p.v₀ * (nb.card : ℝ) := by
    rw [abs_le]
    have hv0_nn : 0 ≤ p.v₀ * (nb.card : ℝ) := by
      have : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
      positivity
    constructor <;> linarith [hexp.1, hexp.2]
  have htri : |N' z - (nb.card : ℝ) * p.QBench (ctx.j + 1) l| ≤
      |N' z - ctx.stageDist.expect N'| + |ctx.stageDist.expect N' - M| +
      |M - (nb.card : ℝ) * p.QBench (ctx.j + 1) l| := by
    have h1 := abs_sub_le (N' z) (ctx.stageDist.expect N') ((nb.card : ℝ) * p.QBench (ctx.j + 1) l)
    have h2 := abs_sub_le (ctx.stageDist.expect N') M ((nb.card : ℝ) * p.QBench (ctx.j + 1) l)
    linarith
  have hconc' : |N' z - ctx.stageDist.expect N'| ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := hconc
  calc
    |N' z - (nb.card : ℝ) * p.QBench (ctx.j + 1) l|
        ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) + p.v₀ * (nb.card : ℝ) + Eprev := by linarith
    _ = ((ctx.j + 1 : ℕ) : ℝ) * p.v₀ * (nb.card : ℝ) +
          ((ctx.j + 1 + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
      dsimp only [Eprev]; push_cast; ring

/-! ### 3. Unfinished Ordinary Probability Bounds (`< 0.007 η`) -/

/-- Frozen-list nibble vacancy probability is strictly `< 0.003 η`. -/
lemma prob_nibbleColor_none_lt (u : ctx.stageDat.V) :
    ctx.stageDat.nibbleDist.probOf {ω | ctx.stageDat.nibbleColor ω u = none} <
      (3 : ℝ) / 1000 * p.η :=
  lt_of_le_of_lt (ctx.stageDat.nibble_vacancy_bound u) ctx.hlarge.hvac_lt

/-- Overflow erasure probability is strictly `< 0.003 η`. -/
lemma prob_overflowErased_lt (u : ctx.stageDat.V) :
    ctx.stageDist.probOf {z | ctx.overflowErased z u} < (3 : ℝ) / 1000 * p.η := by
  classical
  have hsub_nib : {z : ctx.StageSample | ctx.overflowErased z u} =
      {z : ctx.StageSample | ctx.nibOf z ∈ {ω | ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u}} := rfl
  rw [hsub_nib, ctx.stageDist_probOf_nibble]
  -- Pair index `(c, u')` with `c ∈ frozenLists u`, `targetHead u c = .inl w`, `u' ∈ (alignedInc w).erase u`.
  let pairSet : Finset (Fin (p.mainN ctx.s.q) × ctx.stageDat.V) :=
    (ctx.frozenLists u).biUnion fun c =>
      match ctx.s.targetHead u.1 c with
      | .inl w => ((ctx.alignedInc w).erase u).image fun u' => (c, u')
      | .inr _ => ∅
  have hsub : {ω | ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u} ⊆
      ⋃ cu' ∈ pairSet, {ω | ctx.stageDat.nibbleColor ω u = some cu'.1 ∧
        ∃ c' ∈ ctx.Qj, ctx.s.targetHead cu'.2.1 c' = ctx.s.targetHead u.1 cu'.1 ∧
          ctx.stageDat.nibbleColor ω cu'.2 = some c'} := by
    intro ω hω
    rcases hω with ⟨c, hcol, w, htar, hov⟩
    have hc_fr : c ∈ ctx.frozenLists u := (ctx.stageDat.nibbleColorGen_mem hcol).2
    have hc_all : c ∈ ctx.allowed u.1 := ctx.frozenLists_subset_allowed u hc_fr
    have hlt_cap : ctx.st.I_aux (.inl w) < headCapVal (ctx.st.cap (.inl w)) := by
      have h := (Finset.mem_filter.1 hc_all).2
      rwa [htar] at h
    let Sω := Finset.univ.filter fun u' : ctx.stageDat.V =>
      ∃ c' : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor ω u' = some c' ∧
        ctx.s.targetHead u'.1 c' = .inl w
    have hov' : headCapVal (ctx.st.cap (.inl w)) < ctx.st.I_aux (.inl w) + Sω.card := by
      convert hov using 2
    have hSω_ge2 : 1 < Sω.card := by omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.1 hSω_ge2
    have hex_other : ∃ u' ∈ Sω, u' ≠ u := by
      by_cases h1 : u₁ = u
      · exact ⟨u₂, hu₂, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨u₁, hu₁, h1⟩
    obtain ⟨u', hu'S, hu'ne⟩ := hex_other
    obtain ⟨c', hcol', htar'⟩ := (Finset.mem_filter.1 hu'S).2
    have hc'Q : c' ∈ ctx.Qj :=
      (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u'
        (ctx.stageDat.nibbleColorGen_mem hcol').2)).1).2
    have hu'A : u' ∈ ctx.alignedInc w :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, c', hc'Q, htar'⟩
    have hcu'_mem : (c, u') ∈ pairSet := by
      refine Finset.mem_biUnion.2 ⟨c, hc_fr, ?_⟩
      rw [htar]
      exact Finset.mem_image.2 ⟨u', Finset.mem_erase.2 ⟨hu'ne, hu'A⟩, rfl⟩
    refine Set.mem_biUnion hcu'_mem ?_
    exact ⟨hcol, c', hc'Q, htar'.trans htar.symm, hcol'⟩
  have hpair_prob : ∀ cu' ∈ pairSet,
      ctx.stageDat.nibbleDist.probOf {ω | ctx.stageDat.nibbleColor ω u = some cu'.1 ∧
        ∃ c' ∈ ctx.Qj, ctx.s.targetHead cu'.2.1 c' = ctx.s.targetHead u.1 cu'.1 ∧
          ctx.stageDat.nibbleColor ω cu'.2 = some c'} ≤
        ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
    intro cu' hmem
    rcases Finset.mem_biUnion.1 hmem with ⟨c, hc_fr, hinner⟩
    cases htar : ctx.s.targetHead u.1 c with
    | inr vc => rw [htar] at hinner; exact absurd hinner (Finset.notMem_empty _)
    | inl w =>
      rw [htar] at hinner
      rcases Finset.mem_image.1 hinner with ⟨u', hu', heq⟩
      obtain ⟨hu'ne, hu'A⟩ := Finset.mem_erase.1 hu'
      obtain ⟨c', hc'Q, htar'⟩ := (Finset.mem_filter.1 hu'A).2
      have hc_eq : cu'.1 = c := congrArg Prod.fst heq.symm
      have hu'_eq : cu'.2 = u' := congrArg Prod.snd heq.symm
      let col : ctx.stageDat.V → Fin (p.mainN ctx.s.q) := fun v => if v = u then c else c'
      have hsub_ev :
          {ω | ctx.stageDat.nibbleColor ω u = some cu'.1 ∧
            ∃ c'' ∈ ctx.Qj, ctx.s.targetHead cu'.2.1 c'' = ctx.s.targetHead u.1 cu'.1 ∧
              ctx.stageDat.nibbleColor ω cu'.2 = some c''} ⊆
          {ω | ∀ v ∈ ({u, u'} : Finset ctx.stageDat.V), ctx.stageDat.nibbleColor ω v = some (col v)} := by
        intro ω hω v hv
        rw [hc_eq, hu'_eq, htar] at hω
        rcases Finset.mem_insert.1 hv with rfl | hv'
        · simp [col, hω.1]
        · rw [Finset.mem_singleton.1 hv']
          rcases hω.2 with ⟨c'', _, htar'', hcol''⟩
          have hc''_eq : c'' = c' := targetHead_unique_color_real ctx.s htar'' htar'
          subst hc''_eq
          simp [col, hu'ne, hcol'']
      have hcard2 : ({u, u'} : Finset ctx.stageDat.V).card = 2 := by
        rw [Finset.card_pair hu'ne.symm]
      have hjb := ctx.stageDat.nibble_joint_bound {u, u'} col
      rw [hcard2] at hjb
      have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
        have hα0 := p.α_pos
        have : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
        positivity
      exact (ctx.stageDat.nibbleDist.probOf_mono hsub_ev).trans <|
        hjb.trans (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le 2)
  have hcard_pair : (pairSet.card : ℝ) ≤ (ctx.mj : ℝ) * ((ctx.mj : ℝ) / (p.B : ℝ)) := by
    have h1 : pairSet.card ≤ ∑ c ∈ ctx.frozenLists u,
        (match ctx.s.targetHead u.1 c with
          | .inl w => ((ctx.alignedInc w).erase u).image (fun u' => (c, u'))
          | .inr _ => ∅).card := Finset.card_biUnion_le
    have h2 : (pairSet.card : ℝ) ≤ ∑ c ∈ ctx.frozenLists u,
        ((match ctx.s.targetHead u.1 c with
          | .inl w => ((ctx.alignedInc w).erase u).image (fun u' => (c, u'))
          | .inr _ => ∅).card : ℝ) := by exact_mod_cast h1
    have hterm : ∀ c ∈ ctx.frozenLists u,
        ((match ctx.s.targetHead u.1 c with
          | .inl w => ((ctx.alignedInc w).erase u).image (fun u' => (c, u'))
          | .inr _ => ∅).card : ℝ) ≤ (ctx.mj : ℝ) / (p.B : ℝ) := by
      intro c _
      cases htar : ctx.s.targetHead u.1 c with
      | inr _ =>
        simp only [Finset.card_empty, Nat.cast_zero]
        have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
        positivity
      | inl w =>
        have hle : (((ctx.alignedInc w).erase u).image (fun u' => (c, u'))).card ≤ (ctx.alignedInc w).card :=
          Finset.card_image_le.trans (Finset.card_erase_le)
        exact (Nat.cast_le.2 hle).trans (ctx.alignedInc_card_le_mj_div_B w)
    have hfr_le_mj : ((ctx.frozenLists u).card : ℝ) ≤ (ctx.mj : ℝ) := by
      have hsubQ : ctx.frozenLists u ⊆ ctx.Qj := fun c hc =>
        (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u hc)).1).2
      exact_mod_cast Finset.card_le_card hsubQ
    calc
      (pairSet.card : ℝ) ≤ ∑ _c ∈ ctx.frozenLists u, ((ctx.mj : ℝ) / (p.B : ℝ)) :=
        h2.trans (Finset.sum_le_sum hterm)
      _ = ((ctx.frozenLists u).card : ℝ) * ((ctx.mj : ℝ) / (p.B : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ctx.mj : ℝ) * ((ctx.mj : ℝ) / (p.B : ℝ)) := by
        have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
        exact mul_le_mul_of_nonneg_right hfr_le_mj (by positivity)
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hstep : ctx.stageDat.nibbleDist.probOf {ω | ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u} ≤
      ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) := by
    calc
      ctx.stageDat.nibbleDist.probOf {ω | ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u}
          ≤ ∑ cu' ∈ pairSet, ctx.stageDat.nibbleDist.probOf
              {ω | ctx.stageDat.nibbleColor ω u = some cu'.1 ∧
                ∃ c' ∈ ctx.Qj, ctx.s.targetHead cu'.2.1 c' = ctx.s.targetHead u.1 cu'.1 ∧
                  ctx.stageDat.nibbleColor ω cu'.2 = some c'} :=
        (ctx.stageDat.nibbleDist.probOf_mono hsub).trans (ctx.stageDat.nibbleDist.probOf_biUnion_le _ _)
      _ ≤ ∑ _cu' ∈ pairSet, ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := Finset.sum_le_sum hpair_prob
      _ = (pairSet.card : ℝ) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((ctx.mj : ℝ) * ((ctx.mj : ℝ) / (p.B : ℝ))) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_pair (sq_nonneg _)
      _ = ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) := by field_simp [hm_pos.ne', hB_pos.ne']
  have hov_bud := overflow_budget_lt p
  have hsq_nn : 0 ≤ ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) := by positivity
  have hov_rw : 2 * ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) = 2 * (((p.hstar : ℝ) ^ 2) / (p.B : ℝ)) := by ring
  linarith

/-- Small-cut nontiny prefix erasure probability is strictly `< 0.001 η` (via `ExpJointTailStmt.1`). -/
lemma prob_prefixErased_lt (hexp : ExpJointTailStmt) (u : ctx.stageDat.V) :
    ctx.stageDist.probOf {z | ctx.prefixErased z u} < (1 : ℝ) / 1000 * p.η := by
  classical
  have hsub_nib : {z : ctx.StageSample | ctx.prefixErased z u} =
      {z : ctx.StageSample | ctx.nibOf z ∈ {ω | ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u}} := rfl
  rw [hsub_nib, ctx.stageDist_probOf_nibble]
  let Iu : Finset (Fin ctx.s.numBlocks) := Finset.univ.filter fun i => ctx.nontinyWeight i u.1
  let pairSet : Finset (Fin (p.mainN ctx.s.q) × Fin ctx.s.numBlocks) := (ctx.frozenLists u) ×ˢ Iu
  have hsub : {ω | ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u} ⊆
      ⋃ ci ∈ pairSet, {ω | ctx.stageDat.nibbleColor ω u = some ci.1 ∧
        (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) ci.2 ci.1 u} := by
    intro ω hω
    rcases hω with ⟨c, hcol, i, hnt, hgt⟩
    have hc_fr : c ∈ ctx.frozenLists u := (ctx.stageDat.nibbleColorGen_mem hcol).2
    have hi_mem : i ∈ Iu := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnt⟩
    exact Set.mem_biUnion (x := (c, i)) (Finset.mem_product.2 ⟨hc_fr, hi_mem⟩) ⟨hcol, hgt⟩
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hh_pos : (0 : ℝ) < (p.hstar : ℝ) := Nat.cast_pos.2 p.hstar_pos
  have hβ_pos : 0 < (p.hstar : ℝ) / (ctx.mj : ℝ) := div_pos hh_pos hm_pos
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have h2ζ_pos : 0 < 2 * p.ζ := by linarith [p.hζ_pos]
  have h2ζ28_le_exp : (2 * p.ζ) ^ 28 ≤ Real.exp (-1) := by
    have h1 : 2 * p.ζ ≤ (1 : ℝ) / 4 := by linarith [p.hζ_le]
    have h2 : (2 * p.ζ) ^ 28 ≤ ((1 : ℝ) / 4) ^ 28 := pow_le_pow_left₀ h2ζ_pos.le h1 28
    have h3 : ((1 : ℝ) / 4) ^ 28 ≤ (1 : ℝ) / 3 := by norm_num
    have h4 : (1 : ℝ) / 3 < Real.exp (-1) := by
      have he := exp_1_lt_272
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    linarith
  have hpair_bound : ∀ ci ∈ pairSet,
      ctx.stageDat.nibbleDist.probOf {ω | ctx.stageDat.nibbleColor ω u = some ci.1 ∧
        (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) ci.2 ci.1 u} ≤
        ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) *
          ctx.s.blockWeight ci.2 (.inl u.1) := by
    intro ci hci
    obtain ⟨hc_fr, hi_mem⟩ := Finset.mem_product.1 hci
    obtain ⟨hcut_lt, hwu_lo, hwu_hi⟩ := (Finset.mem_filter.1 hi_mem).2
    let c := ci.1
    let i := ci.2
    let x : ℝ := ctx.s.blockWeight i (.inl u.1)
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    have hx_pos : 0 < x := lt_trans (by positivity) hwu_lo
    let S : Finset ctx.stageDat.V :=
      Finset.univ.filter fun v : ctx.stageDat.V => v ≠ u ∧ ctx.nontinyWeight i v.1 ∧ ctx.ltPref i v u
    let A : Set (∀ v : ctx.stageDat.V, ctx.stageDat.VInput v) :=
      {ω | ctx.stageDat.nibbleColor ω u = some c}
    let E : ctx.stageDat.V → Set (∀ v : ctx.stageDat.V, ctx.stageDat.VInput v) :=
      fun v => {ω | ctx.stageDat.nibbleColor ω v = some c}
    let w : ctx.stageDat.V → ℝ := fun v => ctx.s.blockWeight i (.inl v.1)
    let t' : ℝ := 28 * TCC4Params.b
    have ht'_pos : 0 < t' := by dsimp [t']; positivity
    have hsub_ev :
        {ω | ctx.stageDat.nibbleColor ω u = some c ∧
          (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u} ⊆
        A ∩ {ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0} := by
      intro ω hω
      refine ⟨hω.1, ?_⟩
      have hgt := hω.2
      -- Split `prefSumOf` into `u` plus strict predecessors `S`.
      let Pω := Finset.univ.filter fun v : ctx.stageDat.V =>
        ctx.nontinyWeight i v.1 ∧ ctx.stageDat.nibbleColor ω v = some c ∧ (ctx.ltPref i v u ∨ v = u)
      have hP_sub : Pω ⊆ insert u (S.filter fun v => ω ∈ E v) := by
        intro v hv
        obtain ⟨hnt_v, hcol_v, hord⟩ := (Finset.mem_filter.1 hv).2
        rcases hord with hlt | rfl
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hnt_v, hlt⟩, hcol_v⟩)
          intro heq; subst heq; exact ctx.ltPref_irrefl i v hlt
        · exact Finset.mem_insert_self _ _
      have hu_notMem : u ∉ S.filter fun v => ω ∈ E v := fun h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2.1 rfl
      have hsum_le : ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u ≤
          x + ∑ v ∈ S, if ω ∈ E v then w v else 0 := by
        have h1 : ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u = ∑ v ∈ Pω, w v := by
          unfold prefSumOf; congr 1
        rw [h1]
        calc
          ∑ v ∈ Pω, w v ≤ ∑ v ∈ insert u (S.filter fun v => ω ∈ E v), w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun v _ _ => ctx.s.hweight_nonneg i _
          _ = x + ∑ v ∈ S.filter (fun v => ω ∈ E v), w v := Finset.sum_insert hu_notMem
          _ = x + ∑ v ∈ S, if ω ∈ E v then w v else 0 := by rw [Finset.sum_filter]
      have ht'_eq : (6 : ℝ) / 1000 - TCC4Params.b - TCC4Params.b = t' := by
        dsimp [t']; unfold TCC4Params.b; norm_num
      have hx_le_b : x ≤ TCC4Params.b := hwu_hi
      show t' < ∑ v ∈ S, if ω ∈ E v then w v else 0
      linarith
    by_cases hsum_zero : ∑ v ∈ S, w v = 0
    · have hw_zero : ∀ v ∈ S, w v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => ctx.s.hweight_nonneg i _).1 hsum_zero
      have hempty : A ∩ {ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hgt
        have h0 : (∑ v ∈ S, if ω ∈ E v then w v else 0) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          split_ifs <;> [exact hw_zero v hv; rfl]
        linarith
      have hprob0 : ctx.stageDat.nibbleDist.probOf
          {ω | ctx.stageDat.nibbleColor ω u = some c ∧
            (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u} = 0 := by
        have hle := ctx.stageDat.nibbleDist.probOf_mono hsub_ev
        rw [hempty, FinDist.probOf_empty] at hle
        exact le_antisymm hle (FinDist.probOf_nonneg _ _)
      rw [hprob0]
      positivity
    · have hsum_pos : 0 < ∑ v ∈ S, w v :=
        lt_of_le_of_ne (Finset.sum_nonneg fun v _ => ctx.s.hweight_nonneg i _) (Ne.symm hsum_zero)
      let β : ℝ := (p.hstar : ℝ) / (ctx.mj : ℝ)
      let mean : ℝ := β * ∑ v ∈ S, w v
      have hmean_pos : 0 < mean := mul_pos hβ_pos hsum_pos
      -- Bound `∑_{v ∈ S} w v ≤ 1.01 * D_* * K * m_j`.
      have hsumS_le : ∑ v ∈ S, w v ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ) := by
        have hsub_stage : (S.image (fun v : ctx.stageDat.V => v.1)) ⊆
            Finset.univ.filter (fun v : {v : Fin ctx.s.N // v ∈ ctx.s.S} => ctx.st.ordStage v = ctx.jFin) := by
          intro v hv
          rcases Finset.mem_image.1 hv with ⟨v', _, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 v'.2).2⟩
        have hstage := ctx.st.hblock_stage_weight i ctx.jFin
        have hnotκ : ¬ (TCC4Params.κ ≤ ctx.s.cutRatio i) := not_le.2 hcut_lt
        simp only [hnotκ, ite_false] at hstage
        calc
          ∑ v ∈ S, w v = ∑ v ∈ S.image (fun v : ctx.stageDat.V => v.1), ctx.s.blockWeight i (.inl v) :=
            (Finset.sum_image (g := fun v : ctx.stageDat.V => v.1)
              (f := fun v => ctx.s.blockWeight i (.inl v)) (fun _ _ _ _ h => Subtype.ext h)).symm
          _ ≤ ∑ v ∈ Finset.univ.filter (fun v : {v : Fin ctx.s.N // v ∈ ctx.s.S} =>
                ctx.st.ordStage v = ctx.jFin), ctx.s.blockWeight i (.inl v) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_stage fun _ _ _ => ctx.s.hweight_nonneg i _
          _ ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ) := hstage
      have hmean_le : mean ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) := by
        dsimp only [mean, β]
        calc
          (p.hstar : ℝ) / (ctx.mj : ℝ) * ∑ v ∈ S, w v
              ≤ (p.hstar : ℝ) / (ctx.mj : ℝ) * ((101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ)) :=
            mul_le_mul_of_nonneg_left hsumS_le hβ_pos.le
          _ = (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) := by field_simp [hm_pos.ne']
      have henv := (prefix_envelope_bounds p).1
      have hratio_lt : Real.exp 1 * mean / t' < 2 * p.ζ := by
        have h1 : Real.exp 1 * mean / t' ≤
            Real.exp 1 * ((101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ)) / t' :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmean_le (Real.exp_pos 1).le) ht'_pos.le
        exact lt_of_le_of_lt h1 henv
      have hmean_lt_t' : mean < t' := by
        have he1 : (1 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
          linarith
        have h2ζ_lt1 : 2 * p.ζ < 1 := by linarith [p.hζ_le]
        have h1 : Real.exp 1 * mean < 2 * p.ζ * t' := (div_lt_iff₀ ht'_pos).1 hratio_lt
        nlinarith
      -- Show `A ≠ Set.univ` via `nibble_marginal_bound` (`Pr(A) ≤ 1.0001 / L_j < 1`).
      have hA_ne_univ : A ≠ Set.univ := by
        intro hAeq
        have h1 : ctx.stageDat.nibbleDist.probOf A = 1 := by rw [hAeq, FinDist.probOf_univ]
        have hmb := ctx.stageDat.nibble_marginal_bound u c
        have hL_ge64 : (64 : ℝ) ≤ (ctx.Lj : ℝ) := by
          have := ctx.Lj_ge_032_mj; have := ctx.mj_ge_200; linarith
        have hL_pos : (0 : ℝ) < (ctx.Lj : ℝ) := by linarith
        have herr := ctx.hlarge.hmarg_err
        have hlt1 : (1 + (nibbleH ctx.s.q : ℝ) ^ 2 * (nibbleT p : ℝ) *
            Real.exp (- nibbleBadRate p * (nibbleH ctx.s.q : ℝ))) / (ctx.Lj : ℝ) < 1 := by
          rw [div_lt_one hL_pos]; linarith
        linarith
      -- Joint bound for `A ∩ ⋂ v ∈ T, E v` (`T ⊆ S`, so `u ∉ T`).
      have hjoint : ∀ T : Finset ctx.stageDat.V, T ⊆ S →
          ctx.stageDat.nibbleDist.probOf (A ∩ ⋂ v ∈ T, E v) ≤
            β ^ T.card * (if A = Set.univ then 1 else β) := by
        intro T hTS
        simp only [hA_ne_univ, ite_false]
        have huT : u ∉ T := fun h => (Finset.mem_filter.1 (hTS h)).2.1 rfl
        have hEq : A ∩ ⋂ v ∈ T, E v =
            {ω | ∀ v ∈ insert u T, ctx.stageDat.nibbleColor ω v = some c} := by
          ext ω; simp only [A, E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_insert]
          constructor
          · rintro ⟨hu, hT⟩ v (rfl | hv); exacts [hu, hT v hv]
          · intro hall; exact ⟨hall u (Or.inl rfl), fun v hv => hall v (Or.inr hv)⟩
        rw [hEq]
        have hjb := ctx.stageDat.nibble_joint_bound (insert u T) (fun _ => c)
        rw [Finset.card_insert_of_notMem huT, pow_succ] at hjb
        have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
          have hα0 := p.α_pos
          have : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
          positivity
        have hpow : (Real.log (2 / p.α) / (ctx.Lj : ℝ)) ^ T.card * (Real.log (2 / p.α) / (ctx.Lj : ℝ)) ≤
            β ^ T.card * β :=
          mul_le_mul (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le T.card)
            ctx.log_two_div_α_div_Lj_le hlog_nn (pow_nonneg hβ_pos.le _)
        exact hjb.trans hpow
      have hw_bounds : ∀ v ∈ S, 0 ≤ w v ∧ w v ≤ x := by
        intro v hv
        refine ⟨ctx.s.hweight_nonneg i _, ?_⟩
        rcases (Finset.mem_filter.1 hv).2.2.2 with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have htail := hexp.1 ctx.stageDat.nibbleDist S A E w β x t'
        hβ_pos hx_pos ht'_pos hw_bounds hjoint hmean_lt_t' hmean_pos
      simp only [hA_ne_univ, ite_false] at htail
      have htail' : ctx.stageDat.nibbleDist.probOf (A ∩ {ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0}) ≤
          β * (Real.exp 1 * mean / t') ^ (t' / x) := by
        convert htail using 2
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_right fun _ => ?_
        have hsum_eq : (∑ v ∈ S, if ω ∈ E v then w v else 0) =
            (∑ x ∈ S, @ite ℝ (ω ∈ E x) (Classical.propDecidable (ω ∈ E x)) (w x) 0) :=
          Finset.sum_congr rfl fun v _ => by by_cases h : ω ∈ E v <;> simp [h]
        rw [hsum_eq]
      -- Bound `(e * mean / t') ^ (t' / x) ≤ (2 * ζ) ^ (28 * (b / x)) ≤ (2 * ζ)^28 * (x / b)`.
      let r : ℝ := TCC4Params.b / x
      have hr_ge1 : 1 ≤ r := (one_le_div hx_pos).2 hwu_hi
      have ht'x_eq : t' / x = (28 : ℝ) * r := by dsimp [t', r]; ring
      have hratio_nn : 0 ≤ Real.exp 1 * mean / t' := by positivity
      have hrpow1 : (Real.exp 1 * mean / t') ^ (t' / x) ≤ ((2 * p.ζ) ^ 28) ^ r := by
        rw [ht'x_eq]
        have h1 : (Real.exp 1 * mean / t') ^ ((28 : ℝ) * r) ≤ (2 * p.ζ) ^ ((28 : ℝ) * r) :=
          Real.rpow_le_rpow hratio_nn hratio_lt.le (by positivity)
        have h2 : (2 * p.ζ) ^ ((28 : ℝ) * r) = ((2 * p.ζ) ^ 28) ^ r := by
          rw [← Real.rpow_natCast (2 * p.ζ) 28, ← Real.rpow_mul h2ζ_pos.le]
          norm_cast
        linarith
      have hrpow2 : ((2 * p.ζ) ^ 28) ^ r ≤ (2 * p.ζ) ^ 28 / r :=
        rpow_le_div_of_le_exp_neg_one (pow_pos h2ζ_pos 28) h2ζ28_le_exp hr_ge1
      have hdiv_r : (2 * p.ζ) ^ 28 / r = ((2 * p.ζ) ^ 28 / TCC4Params.b) * x := by
        dsimp [r]; field_simp [hx_pos.ne', hb_pos.ne']
      calc
        ctx.stageDat.nibbleDist.probOf {ω | ctx.stageDat.nibbleColor ω u = some c ∧
            (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u}
            ≤ ctx.stageDat.nibbleDist.probOf (A ∩ {ω | t' < ∑ v ∈ S, if ω ∈ E v then w v else 0}) :=
          ctx.stageDat.nibbleDist.probOf_mono hsub_ev
        _ ≤ β * (Real.exp 1 * mean / t') ^ (t' / x) := htail'
        _ ≤ β * (((2 * p.ζ) ^ 28 / TCC4Params.b) * x) :=
          mul_le_mul_of_nonneg_left (hrpow1.trans (hrpow2.trans (le_of_eq hdiv_r))) hβ_pos.le
        _ = ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) * x := by ring
  have hfr_le_mj : ((ctx.frozenLists u).card : ℝ) ≤ (ctx.mj : ℝ) := by
    have hsubQ : ctx.frozenLists u ⊆ ctx.Qj := fun c hc =>
      (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u hc)).1).2
    exact_mod_cast Finset.card_le_card hsubQ
  have hsum_blocks : ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u.1) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iu) fun i _ _ =>
      ctx.s.hweight_nonneg i _).trans (ctx.s.hweight_sum_blocks (.inl u.1))
  have hbound : ctx.stageDat.nibbleDist.probOf {ω | ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u} ≤
      (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b := by
    calc
      ctx.stageDat.nibbleDist.probOf {ω | ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u}
          ≤ ∑ ci ∈ pairSet, ctx.stageDat.nibbleDist.probOf {ω | ctx.stageDat.nibbleColor ω u = some ci.1 ∧
              (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf (ctx.stageDat.nibbleColor ω) ci.2 ci.1 u} :=
        (ctx.stageDat.nibbleDist.probOf_mono hsub).trans (ctx.stageDat.nibbleDist.probOf_biUnion_le _ _)
      _ ≤ ∑ ci ∈ pairSet, ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) *
            ctx.s.blockWeight ci.2 (.inl u.1) := Finset.sum_le_sum hpair_bound
      _ = ∑ _c ∈ ctx.frozenLists u, ∑ i ∈ Iu,
            ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) *
              ctx.s.blockWeight i (.inl u.1) := by
        dsimp only [pairSet]; rw [Finset.sum_product]
      _ = ((ctx.frozenLists u).card : ℝ) *
            (((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) *
              ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u.1)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (ctx.mj : ℝ) * (((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) * 1) := by
        have hconst_nn : 0 ≤ ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) := by positivity
        have hsum_nn : 0 ≤ ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u.1) :=
          Finset.sum_nonneg fun i _ => ctx.s.hweight_nonneg i _
        have h1 : ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) *
            ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u.1) ≤
            ((p.hstar : ℝ) / (ctx.mj : ℝ)) * ((2 * p.ζ) ^ 28 / TCC4Params.b) * 1 :=
          mul_le_mul_of_nonneg_left hsum_blocks hconst_nn
        exact mul_le_mul hfr_le_mj h1 (mul_nonneg hconst_nn hsum_nn) hm_pos.le
      _ = (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b := by field_simp [hm_pos.ne', hb_pos.ne']
  exact lt_of_le_of_lt hbound (prefix_anchor_loss_lt p)

/-- Combined per-vertex unfinished probability at Stage `j`: `Pr(nextF_ord u = none) < 0.007 η`. -/
lemma prob_nextF_ord_none_lt (hexp : ExpJointTailStmt) (u : ctx.stageDat.V) :
    ctx.stageDist.probOf {z | ctx.nextF_ord z u.1 = none} < (7 : ℝ) / 1000 * p.η := by
  have hsub : {z : ctx.StageSample | ctx.nextF_ord z u.1 = none} ⊆
      ({z : ctx.StageSample | ctx.stageDat.nibbleColor (ctx.nibOf z) u = none} ∪
       {z : ctx.StageSample | ctx.overflowErased z u}) ∪
       {z : ctx.StageSample | ctx.prefixErased z u} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    unfold nextF_ord retainedOf at hz
    simp only [u.2, dite_true, Subtype.eta] at hz
    by_cases her : ctx.overflowErased z u ∨ ctx.prefixErased z u
    · rcases her with ho | hp
      · exact Or.inl (Or.inr ho)
      · exact Or.inr hp
    · have her' : ¬ (ctx.overflowErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u ∨
          ctx.prefixErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u) := her
      simp only [her', ite_false] at hz
      exact Or.inl (Or.inl hz)
  have h1 := ctx.stageDist.probOf_mono hsub
  have h2 := ctx.stageDist.probOf_union_le
    ({z | ctx.stageDat.nibbleColor (ctx.nibOf z) u = none} ∪ {z | ctx.overflowErased z u})
    {z | ctx.prefixErased z u}
  have h3 := ctx.stageDist.probOf_union_le
    {z | ctx.stageDat.nibbleColor (ctx.nibOf z) u = none}
    {z | ctx.overflowErased z u}
  have hnib : ctx.stageDist.probOf {z | ctx.stageDat.nibbleColor (ctx.nibOf z) u = none} <
      (3 : ℝ) / 1000 * p.η := by
    have hEq : {z : ctx.StageSample | ctx.stageDat.nibbleColor (ctx.nibOf z) u = none} =
        {z | ctx.nibOf z ∈ {ω | ctx.stageDat.nibbleColor ω u = none}} := rfl
    rw [hEq, ctx.stageDist_probOf_nibble]
    exact ctx.prob_nibbleColor_none_lt u
  have hov := ctx.prob_overflowErased_lt u
  have hpr := ctx.prob_prefixErased_lt hexp u
  linarith

/-- For previous stages `k.1 < j`, `nextF_ord z u = st.f_ord u` on every `u ∈ V_rem` with `ordStage u = k`. -/
lemma nextF_ord_eq_prev_of_stage_lt (z : ctx.StageSample) {k : Fin p.B} (hk : k.1 < ctx.j)
    {u : {v : Fin ctx.s.N // v ∈ ctx.s.S}} (huS : ctx.st.ordStage u = k) :
    ctx.nextF_ord z u = ctx.st.f_ord u := by
  refine ctx.nextF_ord_of_notMem_Vj z fun hmem => ?_
  have hEq : ctx.st.ordStage u = ctx.jFin := (Finset.mem_filter.1 hmem).2
  rw [huS] at hEq
  have : k.1 = ctx.j := congrArg Fin.val hEq
  omega

/-! ### 4. Large-Cut Provisional Product Increment `prodInc` -/

open Classical in
/-- Provisional Stage-`j` off-diagonal product increment `prodInc i ω` (within-stage pairs plus
`2 ×` cross pairs with `f_pilot` colors in `Q_j`). -/
def prodInc (i : Fin ctx.s.numBlocks)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) : ℝ :=
  (∑ u : ctx.stageDat.V,
    ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
        v ≠ u ∧ ∃ c, ctx.stageDat.nibbleColor ω u = some c ∧ ctx.stageDat.nibbleColor ω v = some c),
      ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1)) +
  2 * (∑ u : ctx.stageDat.V,
    ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ ctx.stageDat.nibbleColor ω u = some c),
      ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v))

open Classical in
/-- Deterministic decomposition: `D_prod(nextF_ord z) ≤ D_prod(st.f_ord) + prodInc i (nibOf z)`. -/
lemma next_large_prod_le_add_prodInc (z : ctx.StageSample) (i : Fin ctx.s.numBlocks) :
    (∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S},
      ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          v ≠ u ∧ ∃ c, ctx.nextF_ord z u = some c ∧ ctx.nextF_ord z v = some c),
        ctx.s.blockWeight i (.inl u) * ctx.s.blockWeight i (.inl v)) ≤
    (∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S},
      ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          v ≠ u ∧ ∃ c, ctx.st.f_ord u = some c ∧ ctx.st.f_ord v = some c),
        ctx.s.blockWeight i (.inl u) * ctx.s.blockWeight i (.inl v)) +
    ctx.prodInc i (ctx.nibOf z) := by
  let S := {x : Fin ctx.s.N // x ∈ ctx.s.S}
  let w : S → ℝ := fun u => ctx.s.blockWeight i (.inl u)
  have hw_nn : ∀ u v : S, 0 ≤ w u * w v := fun u v =>
    mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
  let Pnew : Finset (S × S) := Finset.univ.filter fun uv =>
    uv.2 ≠ uv.1 ∧ ∃ c, ctx.nextF_ord z uv.1 = some c ∧ ctx.nextF_ord z uv.2 = some c
  let Pold : Finset (S × S) := Finset.univ.filter fun uv =>
    uv.2 ≠ uv.1 ∧ ∃ c, ctx.st.f_ord uv.1 = some c ∧ ctx.st.f_ord uv.2 = some c
  let Pvv : Finset (S × S) := (Finset.univ.filter fun uv : ctx.stageDat.V × ctx.stageDat.V =>
    uv.2 ≠ uv.1 ∧ ∃ c, ctx.stageDat.nibbleColor (ctx.nibOf z) uv.1 = some c ∧
      ctx.stageDat.nibbleColor (ctx.nibOf z) uv.2 = some c).image fun uv => (uv.1.1, uv.2.1)
  let Pvp : Finset (S × S) := (Finset.univ.filter fun uv : ctx.stageDat.V × S =>
    ∃ c ∈ ctx.Qj, ctx.st.f_pilot uv.2 = some c ∧
      ctx.stageDat.nibbleColor (ctx.nibOf z) uv.1 = some c).image fun uv => (uv.1.1, uv.2)
  let Ppv : Finset (S × S) := Pvp.image Prod.swap
  have hsub : Pnew ⊆ Pold ∪ Pvv ∪ Pvp ∪ Ppv := by
    intro uv huv
    obtain ⟨hne, c, hcu, hcv⟩ := (Finset.mem_filter.1 huv).2
    by_cases hu : uv.1 ∈ ctx.Vj <;> by_cases hv : uv.2 ∈ ctx.Vj
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      refine Finset.mem_image.2 ⟨(⟨uv.1, hu⟩, ⟨uv.2, hv⟩), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h),
        c, (ctx.nextF_ord_eq_nibble_of_some (u := ⟨uv.1, hu⟩) hcu).1,
           (ctx.nextF_ord_eq_nibble_of_some (u := ⟨uv.2, hv⟩) hcv).1⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [ctx.nextF_ord_of_notMem_Vj z hv] at hcv
      have hcQ : c ∈ ctx.Qj := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ctx.nextF_ord_binOf_of_Vj (u := ⟨uv.1, hu⟩) hcu⟩
      have hpil : ctx.st.f_pilot uv.2 = some c := by
        rcases ctx.st.hf_dom uv.2 c hcv with hp | ⟨_, hlt, hbin⟩
        · exact hp
        · have hcbin : binOf p ctx.s.q c = ctx.jFin := (Finset.mem_filter.1 hcQ).2
          rw [hbin] at hcbin
          have : (ctx.st.ordStage uv.2).1 = ctx.j := congrArg Fin.val hcbin
          omega
      refine Finset.mem_image.2 ⟨(⟨uv.1, hu⟩, uv.2), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcQ, hpil,
        (ctx.nextF_ord_eq_nibble_of_some (u := ⟨uv.1, hu⟩) hcu).1⟩
    · refine Finset.mem_union_right _ ?_
      rw [ctx.nextF_ord_of_notMem_Vj z hu] at hcu
      have hcQ : c ∈ ctx.Qj := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ctx.nextF_ord_binOf_of_Vj (u := ⟨uv.2, hv⟩) hcv⟩
      have hpil : ctx.st.f_pilot uv.1 = some c := by
        rcases ctx.st.hf_dom uv.1 c hcu with hp | ⟨_, hlt, hbin⟩
        · exact hp
        · have hcbin : binOf p ctx.s.q c = ctx.jFin := (Finset.mem_filter.1 hcQ).2
          rw [hbin] at hcbin
          have : (ctx.st.ordStage uv.1).1 = ctx.j := congrArg Fin.val hcbin
          omega
      refine Finset.mem_image.2 ⟨(uv.2, uv.1), ?_, rfl⟩
      refine Finset.mem_image.2 ⟨(⟨uv.2, hv⟩, uv.1), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcQ, hpil,
        (ctx.nextF_ord_eq_nibble_of_some (u := ⟨uv.2, hv⟩) hcv).1⟩
    · rw [ctx.nextF_ord_of_notMem_Vj z hu] at hcu
      rw [ctx.nextF_ord_of_notMem_Vj z hv] at hcv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, c, hcu, hcv⟩
  have hsum_union_le : ∀ A B : Finset (S × S),
      (∑ uv ∈ A ∪ B, w uv.1 * w uv.2) ≤ (∑ uv ∈ A, w uv.1 * w uv.2) + (∑ uv ∈ B, w uv.1 * w uv.2) := by
    intro A B
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun uv => w uv.1 * w uv.2)
    have h2 : 0 ≤ ∑ uv ∈ A ∩ B, w uv.1 * w uv.2 := Finset.sum_nonneg fun uv _ => hw_nn uv.1 uv.2
    linarith
  have hPnew_eq : (∑ uv ∈ Pnew, w uv.1 * w uv.2) =
      ∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S =>
        v ≠ u ∧ ∃ c, ctx.nextF_ord z u = some c ∧ ctx.nextF_ord z v = some c), w u * w v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  have hPold_eq : (∑ uv ∈ Pold, w uv.1 * w uv.2) =
      ∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S =>
        v ≠ u ∧ ∃ c, ctx.st.f_ord u = some c ∧ ctx.st.f_ord v = some c), w u * w v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  have hPvv_eq : (∑ uv ∈ Pvv, w uv.1 * w uv.2) =
      ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
        v ≠ u ∧ ∃ c, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
          ctx.stageDat.nibbleColor (ctx.nibOf z) v = some c), w u.1 * w v.1 := by
    dsimp only [Pvv]
    rw [Finset.sum_image (fun a _ b _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  have hPvp_eq : (∑ uv ∈ Pvp, w uv.1 * w uv.2) =
      ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : S =>
        ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
          ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c), w u.1 * w v := by
    dsimp only [Pvp]
    rw [Finset.sum_image (g := fun uv : ctx.stageDat.V × S => (uv.1.1, uv.2))
      (f := fun uv : S × S => w uv.1 * w uv.2)
      (fun a _ b _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (Subtype.ext h1) h2)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  have hPpv_eq : (∑ uv ∈ Ppv, w uv.1 * w uv.2) = ∑ uv ∈ Pvp, w uv.1 * w uv.2 := by
    dsimp only [Ppv]
    rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun uv _ => mul_comm _ _
  calc
    (∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S =>
        v ≠ u ∧ ∃ c, ctx.nextF_ord z u = some c ∧ ctx.nextF_ord z v = some c), w u * w v)
        = ∑ uv ∈ Pnew, w uv.1 * w uv.2 := hPnew_eq.symm
    _ ≤ ∑ uv ∈ Pold ∪ Pvv ∪ Pvp ∪ Ppv, w uv.1 * w uv.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun uv _ _ => hw_nn uv.1 uv.2
    _ ≤ (∑ uv ∈ Pold, w uv.1 * w uv.2) + (∑ uv ∈ Pvv, w uv.1 * w uv.2) +
        (∑ uv ∈ Pvp, w uv.1 * w uv.2) + (∑ uv ∈ Ppv, w uv.1 * w uv.2) := by
      have h1 := hsum_union_le (Pold ∪ Pvv ∪ Pvp) Ppv
      have h2 := hsum_union_le (Pold ∪ Pvv) Pvp
      have h3 := hsum_union_le Pold Pvv
      linarith
    _ = (∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S =>
          v ≠ u ∧ ∃ c, ctx.st.f_ord u = some c ∧ ctx.st.f_ord v = some c), w u * w v) +
        ctx.prodInc i (ctx.nibOf z) := by
      rw [hPold_eq, hPvv_eq, hPpv_eq, hPvp_eq]
      unfold prodInc
      dsimp only [w]
      ring

/-- Expectation upper bound on `prodInc i`:
`E[prodInc i] ≤ h_*^2 * X_j^2 / m_j + 2 * h_* * X_j * P_j / m_j`. -/
lemma expect_prodInc_le (i : Fin ctx.s.numBlocks) :
    let Xj : ℝ := ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ctx.st.ordStage u = ctx.jFin), ctx.s.blockWeight i (.inl u)
    let Pj : ℝ := ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c ∈ ctx.Qj, ctx.st.f_pilot u = some c), ctx.s.blockWeight i (.inl u)
    ctx.stageDat.nibbleDist.expect (ctx.prodInc i) ≤
      ((p.hstar : ℝ) ^ 2) * (Xj ^ 2) / (ctx.mj : ℝ) +
        2 * (p.hstar : ℝ) * Xj * Pj / (ctx.mj : ℝ) := by
  classical
  intro Xj Pj
  let w : {x : Fin ctx.s.N // x ∈ ctx.s.S} → ℝ := fun u => ctx.s.blockWeight i (.inl u)
  have hw_nn : ∀ u, 0 ≤ w u := fun u => ctx.s.hweight_nonneg i (.inl u)
  have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
    have hα0 := p.α_pos
    have : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
    positivity
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hVj_le_Xj : (∑ u : ctx.stageDat.V, w u.1) ≤ Xj := by
    have hsub : (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1) ⊆
        Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin) := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨u', _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u'.2).2⟩
    calc
      ∑ u : ctx.stageDat.V, w u.1
          = ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1), w u :=
        (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
      _ ≤ Xj := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw_nn u
  have hVj_nn : 0 ≤ ∑ u : ctx.stageDat.V, w u.1 := Finset.sum_nonneg fun u _ => hw_nn u.1
  have hXj_nn : 0 ≤ Xj := hVj_nn.trans hVj_le_Xj
  -- Split `expect (prodInc i)` into within-stage term + `2 *` cross-pilot term.
  let T1 : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ := fun ω =>
    ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
        v ≠ u ∧ ∃ c, ctx.stageDat.nibbleColor ω u = some c ∧ ctx.stageDat.nibbleColor ω v = some c),
      w u.1 * w v.1
  let T2 : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ := fun ω =>
    ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ ctx.stageDat.nibbleColor ω u = some c),
      w u.1 * w v
  have hsplit : ctx.stageDat.nibbleDist.expect (ctx.prodInc i) =
      ctx.stageDat.nibbleDist.expect T1 + 2 * ctx.stageDat.nibbleDist.expect T2 := by
    have hfun : ctx.prodInc i = fun ω => T1 ω + 2 * T2 ω := by
      ext ω; unfold prodInc; rfl
    rw [hfun, FinDist.expect_add, FinDist.expect_const_mul]
  -- Bound `E[T1] ≤ (h_*^2 / m_j) * Xj^2`.
  have hT1_bound : ctx.stageDat.nibbleDist.expect T1 ≤ ((p.hstar : ℝ) ^ 2) * (Xj ^ 2) / (ctx.mj : ℝ) := by
    have hT1_rewrite : T1 = fun ω =>
        ∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
          if v ≠ u then (w u.1 * w v.1) *
            FinDist.ind {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
              ctx.stageDat.nibbleColor ω' v = some c} ω
          else 0 := by
      ext ω; dsimp only [T1]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hne : v ≠ u
      · by_cases hex : ∃ c, ctx.stageDat.nibbleColor ω u = some c ∧ ctx.stageDat.nibbleColor ω v = some c
        · simp [hne, hex, FinDist.ind]
        · simp [hne, hex, FinDist.ind]
      · simp [hne]
    rw [hT1_rewrite, FinDist.expect_sum]
    have hinner : ∀ u : ctx.stageDat.V,
        ctx.stageDat.nibbleDist.expect (fun ω => ∑ v : ctx.stageDat.V,
          if v ≠ u then (w u.1 * w v.1) *
            FinDist.ind {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
              ctx.stageDat.nibbleColor ω' v = some c} ω
          else 0) ≤
        w u.1 * (∑ v : ctx.stageDat.V, w v.1) * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) := by
      intro u
      rw [FinDist.expect_sum]
      have hterm : ∀ v : ctx.stageDat.V,
          ctx.stageDat.nibbleDist.expect (fun ω =>
            if v ≠ u then (w u.1 * w v.1) *
              FinDist.ind {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
                ctx.stageDat.nibbleColor ω' v = some c} ω
            else 0) ≤
          (w u.1 * w v.1) * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) := by
        intro v
        by_cases hne : v ≠ u
        · have hfn : (fun ω =>
              if v ≠ u then (w u.1 * w v.1) *
                FinDist.ind {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
                  ctx.stageDat.nibbleColor ω' v = some c} ω
              else 0) = fun ω => (w u.1 * w v.1) *
                FinDist.ind {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
                  ctx.stageDat.nibbleColor ω' v = some c} ω := by
            ext ω; simp [hne]
          rw [hfn, FinDist.expect_const_mul, FinDist.expect_ind]
          have hprob_le : ctx.stageDat.nibbleDist.probOf
              {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧ ctx.stageDat.nibbleColor ω' v = some c} ≤
              ((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ) := by
            have hsub : {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
                ctx.stageDat.nibbleColor ω' v = some c} ⊆
                ⋃ c ∈ ctx.Qj, {ω' | ∀ x ∈ ({u, v} : Finset ctx.stageDat.V),
                  ctx.stageDat.nibbleColor ω' x = some c} := by
              intro ω' ⟨c, hcu, hcv⟩
              have hcQ : c ∈ ctx.Qj :=
                (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u
                  (ctx.stageDat.nibbleColorGen_mem hcu).2)).1).2
              refine Set.mem_biUnion hcQ fun x hx => ?_
              rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact hcu
              · rw [Finset.mem_singleton.1 hx']; exact hcv
            have hcard2 : ({u, v} : Finset ctx.stageDat.V).card = 2 := Finset.card_pair hne.symm
            calc
              ctx.stageDat.nibbleDist.probOf {ω' | ∃ c, ctx.stageDat.nibbleColor ω' u = some c ∧
                  ctx.stageDat.nibbleColor ω' v = some c}
                  ≤ ∑ c ∈ ctx.Qj, ctx.stageDat.nibbleDist.probOf
                      {ω' | ∀ x ∈ ({u, v} : Finset ctx.stageDat.V),
                        ctx.stageDat.nibbleColor ω' x = some c} :=
                (ctx.stageDat.nibbleDist.probOf_mono hsub).trans
                  (ctx.stageDat.nibbleDist.probOf_biUnion_le _ _)
              _ ≤ ∑ _c ∈ ctx.Qj, ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun c _ => ?_
                have hjb := ctx.stageDat.nibble_joint_bound {u, v} (fun _ => c)
                rw [hcard2] at hjb
                exact hjb.trans (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le 2)
              _ = (ctx.mj : ℝ) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
              _ = ((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ) := by field_simp [hm_pos.ne']
          exact mul_le_mul_of_nonneg_left hprob_le (mul_nonneg (hw_nn u.1) (hw_nn v.1))
        · simp only [hne, ite_false, FinDist.expect_const]
          have : 0 ≤ w u.1 * w v.1 := mul_nonneg (hw_nn u.1) (hw_nn v.1)
          positivity
      calc
        ∑ v : ctx.stageDat.V, ctx.stageDat.nibbleDist.expect _
            ≤ ∑ v : ctx.stageDat.V, (w u.1 * w v.1) * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) :=
          Finset.sum_le_sum fun v _ => hterm v
        _ = w u.1 * (∑ v : ctx.stageDat.V, w v.1) * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc
      ∑ u : ctx.stageDat.V, ctx.stageDat.nibbleDist.expect _
          ≤ ∑ u : ctx.stageDat.V, w u.1 * (∑ v : ctx.stageDat.V, w v.1) *
              (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) := Finset.sum_le_sum fun u _ => hinner u
      _ = (∑ u : ctx.stageDat.V, w u.1) ^ 2 * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← sq]
      _ ≤ Xj ^ 2 * (((p.hstar : ℝ) ^ 2) / (ctx.mj : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hVj_nn hVj_le_Xj 2) (by positivity)
      _ = ((p.hstar : ℝ) ^ 2) * (Xj ^ 2) / (ctx.mj : ℝ) := by ring
  -- Bound `E[T2] ≤ (h_* / m_j) * Xj * Pj`.
  have hT2_bound : ctx.stageDat.nibbleDist.expect T2 ≤ (p.hstar : ℝ) * Xj * Pj / (ctx.mj : ℝ) := by
    let Pset := Finset.univ.filter fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
      ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c
    have hT2_rewrite : T2 = fun ω =>
        ∑ u : ctx.stageDat.V, ∑ v ∈ Pset,
          (w u.1 * w v) *
            FinDist.ind {ω' | ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
              ctx.stageDat.nibbleColor ω' u = some c} ω := by
      ext ω; dsimp only [T2]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter, ← Finset.sum_filter]
      have hEq : (Finset.univ.filter fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ ctx.stageDat.nibbleColor ω u = some c) =
          Pset.filter fun v => ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
            ctx.stageDat.nibbleColor ω u = some c := by
        ext v; simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hcQ, hpil, hcol⟩; exact ⟨⟨c, hcQ, hpil⟩, c, hcQ, hpil, hcol⟩
        · exact And.right
      rw [hEq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hex : ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ ctx.stageDat.nibbleColor ω u = some c <;>
        simp [FinDist.ind, hex]
    rw [hT2_rewrite, FinDist.expect_sum]
    have hinner : ∀ u : ctx.stageDat.V,
        ctx.stageDat.nibbleDist.expect (fun ω => ∑ v ∈ Pset,
          (w u.1 * w v) *
            FinDist.ind {ω' | ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
              ctx.stageDat.nibbleColor ω' u = some c} ω) ≤
        w u.1 * Pj * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := by
      intro u
      rw [FinDist.expect_sum]
      have hterm : ∀ v ∈ Pset,
          ctx.stageDat.nibbleDist.expect (fun ω =>
            (w u.1 * w v) *
              FinDist.ind {ω' | ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
                ctx.stageDat.nibbleColor ω' u = some c} ω) ≤
          (w u.1 * w v) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := by
        intro v hv
        rw [FinDist.expect_const_mul, FinDist.expect_ind]
        obtain ⟨c₀, _, hpil₀⟩ := (Finset.mem_filter.1 hv).2
        have hsub : {ω' | ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧
            ctx.stageDat.nibbleColor ω' u = some c} ⊆
            {ω' | ∀ x ∈ ({u} : Finset ctx.stageDat.V), ctx.stageDat.nibbleColor ω' x = some c₀} := by
          intro ω' ⟨c, _, hpil, hcol⟩ x hx
          rw [Finset.mem_singleton.1 hx]
          have hceq : c = c₀ := Option.some.inj (hpil.symm.trans hpil₀)
          rwa [hceq] at hcol
        have hjb := ctx.stageDat.nibble_joint_bound {u} (fun _ => c₀)
        rw [Finset.card_singleton, pow_one] at hjb
        exact mul_le_mul_of_nonneg_left
          ((ctx.stageDat.nibbleDist.probOf_mono hsub).trans (hjb.trans ctx.log_two_div_α_div_Lj_le))
          (mul_nonneg (hw_nn u.1) (hw_nn v))
      calc
        ∑ v ∈ Pset, ctx.stageDat.nibbleDist.expect _
            ≤ ∑ v ∈ Pset, (w u.1 * w v) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := Finset.sum_le_sum hterm
        _ = w u.1 * Pj * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hPj_nn : 0 ≤ Pj := Finset.sum_nonneg fun v _ => hw_nn v
    calc
      ∑ u : ctx.stageDat.V, ctx.stageDat.nibbleDist.expect _
          ≤ ∑ u : ctx.stageDat.V, w u.1 * Pj * ((p.hstar : ℝ) / (ctx.mj : ℝ)) :=
        Finset.sum_le_sum fun u _ => hinner u
      _ = (∑ u : ctx.stageDat.V, w u.1) * Pj * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Xj * Pj * ((p.hstar : ℝ) / (ctx.mj : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hVj_le_Xj hPj_nn
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (p.hstar : ℝ) * Xj * Pj / (ctx.mj : ℝ) := by ring
  rw [hsplit]
  have : 2 * ((p.hstar : ℝ) * Xj * Pj / (ctx.mj : ℝ)) = 2 * (p.hstar : ℝ) * Xj * Pj / (ctx.mj : ℝ) := by ring
  linarith

open Classical in
/-- Deterministic closure of `hlarge_prod` for Stage `j + 1` given concentration of `prodInc i`. -/
lemma next_large_prod_of_conc (z : ctx.StageSample) (i : Fin ctx.s.numBlocks)
    (hi : TCC4Params.κ ≤ ctx.s.cutRatio i)
    (hconc : ctx.prodInc i (ctx.nibOf z) ≤
      ctx.stageDat.nibbleDist.expect (ctx.prodInc i) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) :
    let X : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = k),
        ctx.s.blockWeight i (.inl u)
    let P : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ∃ c ∈ colorBin p ctx.s.q k, ctx.st.f_pilot u = some c),
        ctx.s.blockWeight i (.inl u)
    (∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S},
      ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          v ≠ u ∧ ∃ c, ctx.nextF_ord z u = some c ∧ ctx.nextF_ord z v = some c),
        ctx.s.blockWeight i (.inl u) * ctx.s.blockWeight i (.inl v)) ≤
      ((ctx.s.cutRatio i) ^ 2) * (ctx.s.q : ℝ) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j + 1),
        (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p ctx.s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p ctx.s.q k : ℝ))) +
      ((ctx.j + 1 + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
  intro X P
  have hprev := ctx.st.hlarge_prod i hi
  have hdec := ctx.next_large_prod_le_add_prodInc z i
  have hexp := ctx.expect_prodInc_le i
  have hsum_step :
      (Finset.univ.filter fun k : Fin p.B => k.1 < ctx.j + 1) =
      insert ctx.jFin (Finset.univ.filter fun k : Fin p.B => k.1 < ctx.j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jFin, Fin.ext_iff]
    omega
  have hj_notMem : ctx.jFin ∉ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j) := by
    simp [jFin]
  have hsum_eq :
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j + 1),
        (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p ctx.s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p ctx.s.q k : ℝ))) =
      (((p.hstar : ℝ) ^ 2) * (X ctx.jFin) ^ 2 / (ctx.mj : ℝ) +
        2 * (p.hstar : ℝ) * (X ctx.jFin) * (P ctx.jFin) / (ctx.mj : ℝ)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j),
        (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p ctx.s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p ctx.s.q k : ℝ))) := by
    rw [hsum_step, Finset.sum_insert hj_notMem]
    rfl
  have hcast : ((ctx.j + 1 + 1 : ℕ) : ℝ) = ((ctx.j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hexp' : ctx.stageDat.nibbleDist.expect (ctx.prodInc i) ≤
      ((p.hstar : ℝ) ^ 2) * (X ctx.jFin) ^ 2 / (ctx.mj : ℝ) +
        2 * (p.hstar : ℝ) * (X ctx.jFin) * (P ctx.jFin) / (ctx.mj : ℝ) := hexp
  have hprev' :
      (∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S},
        ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
            v ≠ u ∧ ∃ c, ctx.st.f_ord u = some c ∧ ctx.st.f_ord v = some c),
          ctx.s.blockWeight i (.inl u) * ctx.s.blockWeight i (.inl v)) ≤
      ((ctx.s.cutRatio i) ^ 2) * (ctx.s.q : ℝ) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j),
        (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p ctx.s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p ctx.s.q k : ℝ))) +
      ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := hprev
  rw [hsum_eq, hcast]
  linarith

/-! ### 5. Provisional Cut-Traffic Increment `cutInc` -/

open Classical in
/-- Indicator `k u c ∈ {0, 1}` for whether color `c` sends `u ∈ V_j` into `blockVerts i`. -/
def cutSendInd (i : Fin ctx.s.numBlocks) (u : ctx.stageDat.V) (c : Fin (p.mainN ctx.s.q)) : ℕ :=
  if ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u.1 c = .inl w then 1 else 0

open Classical in
/-- Provisional Stage-`j` incoming sends into block `i` (in exact `ExpJointTailStmt.2` form). -/
def cutInc (i : Fin ctx.s.numBlocks) (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) : ℝ :=
  ∑ u : ctx.stageDat.V, ∑ c ∈ ctx.Qj,
    if ctx.stageDat.nibbleColor ω u = some c then (ctx.cutSendInd i u c : ℝ) else 0

open Classical in
/-- Deterministic bound: new incoming sends into block `i` are at most `cutInc i (nibOf z)`. -/
lemma next_cut_sends_le_add_cutInc (z : ctx.StageSample) (i : Fin ctx.s.numBlocks) :
    ((∑ w ∈ ctx.s.blockVerts i,
      (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
    ((∑ w ∈ ctx.s.blockVerts i,
      (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c, ctx.st.f_ord u = some c ∧ ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) +
    ctx.cutInc i (ctx.nibOf z) := by
  let S := {x : Fin ctx.s.N // x ∈ ctx.s.S}
  have hper_w : ∀ w ∈ ctx.s.blockVerts i,
      (Finset.univ.filter fun u : S =>
        ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card ≤
      (Finset.univ.filter fun u : S =>
        ∃ c, ctx.st.f_ord u = some c ∧ ctx.s.targetHead u c = .inl w).card +
      (Finset.univ.filter fun u : ctx.stageDat.V =>
        ∃ c ∈ ctx.Qj, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
          ctx.s.targetHead u.1 c = .inl w).card := by
    intro w _
    let A := Finset.univ.filter fun u : S =>
      ∃ c, ctx.st.f_ord u = some c ∧ ctx.s.targetHead u c = .inl w
    let B0 := Finset.univ.filter fun u : ctx.stageDat.V =>
      ∃ c ∈ ctx.Qj, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
        ctx.s.targetHead u.1 c = .inl w
    let B := B0.image (fun u : ctx.stageDat.V => u.1)
    have hsub : (Finset.univ.filter fun u : S =>
        ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w) ⊆ A ∪ B := by
      intro u hu
      obtain ⟨c, hfc, htar⟩ := (Finset.mem_filter.1 hu).2
      by_cases huV : u ∈ ctx.Vj
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨u, huV⟩, ?_, rfl⟩)
        have hcQ : c ∈ ctx.Qj := Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ctx.nextF_ord_binOf_of_Vj (u := ⟨u, huV⟩) hfc⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcQ,
          (ctx.nextF_ord_eq_nibble_of_some (u := ⟨u, huV⟩) hfc).1, htar⟩
      · rw [ctx.nextF_ord_of_notMem_Vj z huV] at hfc
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hfc, htar⟩)
    calc
      (Finset.univ.filter fun u : S =>
          ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card
          ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le _ _
      _ ≤ A.card + B0.card := Nat.add_le_add_left Finset.card_image_le _
  have hsum_nat :
      (∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : S =>
          ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card) ≤
      (∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : S =>
          ∃ c, ctx.st.f_ord u = some c ∧ ctx.s.targetHead u c = .inl w).card) +
      (∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.Qj, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
            ctx.s.targetHead u.1 c = .inl w).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_w
  have hsum_real :
      ((∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : S =>
          ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      ((∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : S =>
          ∃ c, ctx.st.f_ord u = some c ∧ ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) +
      ((∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.Qj, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
            ctx.s.targetHead u.1 c = .inl w).card : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  -- Exchange sums over `w ∈ blockVerts i` and `u : stageDat.V`.
  have hcut_eq :
      ((∑ w ∈ ctx.s.blockVerts i,
        (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.Qj, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
            ctx.s.targetHead u.1 c = .inl w).card : ℕ) : ℝ) = ctx.cutInc i (ctx.nibOf z) := by
    rw [Nat.cast_sum]
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    unfold cutInc
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hcol : ctx.stageDat.nibbleColor (ctx.nibOf z) u with
    | none =>
      have hL : (∑ w ∈ ctx.s.blockVerts i,
          ((if ∃ c ∈ ctx.Qj, (none : Option _) = some c ∧ ctx.s.targetHead u.1 c = .inl w then 1 else 0 : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => by simp
      have hR : (∑ c ∈ ctx.Qj, if (none : Option _) = some c then (ctx.cutSendInd i u c : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => by simp
      rw [hL, hR]
    | some c₀ =>
      have hc₀Q : c₀ ∈ ctx.Qj :=
        (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u
          (ctx.stageDat.nibbleColorGen_mem hcol).2)).1).2
      have hR : (∑ c ∈ ctx.Qj, if some c₀ = some c then (ctx.cutSendInd i u c : ℝ) else 0) =
          (ctx.cutSendInd i u c₀ : ℝ) := by
        rw [Finset.sum_eq_single c₀]
        · simp
        · intro c _ hne; simp [hne.symm]
        · intro hnot; exact absurd hc₀Q hnot
      rw [hR]
      unfold cutSendInd
      by_cases hex : ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u.1 c₀ = .inl w
      · rcases hex with ⟨w₀, hw₀, htar₀⟩
        simp only [show ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u.1 c₀ = .inl w from ⟨w₀, hw₀, htar₀⟩,
          ite_true, Nat.cast_one]
        rw [Finset.sum_eq_single w₀]
        · have hcond : ∃ c ∈ ctx.Qj, some c₀ = some c ∧ ctx.s.targetHead u.1 c = .inl w₀ :=
            ⟨c₀, hc₀Q, rfl, htar₀⟩
          simp only [hcond, ite_true, Nat.cast_one]
        · intro w _ hne
          have hnot : ¬ ∃ c ∈ ctx.Qj, some c₀ = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
            rintro ⟨c, _, heq, htar⟩
            injection heq with hceq; subst hceq
            rw [htar₀] at htar
            injection htar with hw; exact hne hw.symm
          simp only [hnot, ite_false, Nat.cast_zero]
        · intro hnot; exact absurd hw₀ hnot
      · simp only [hex, ite_false, Nat.cast_zero]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hnot : ¬ ∃ c ∈ ctx.Qj, some c₀ = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
          rintro ⟨c, _, heq, htar⟩
          injection heq with hceq; subst hceq
          exact hex ⟨w, hw, htar⟩
        simp only [hnot, ite_false, Nat.cast_zero]
  linarith

open Classical in
/-- Sum of cut-send indicators over `V_j × Q_j` is bounded by `E_cut jFin`. -/
lemma sum_cutSendInd_le_E_cut (i : Fin ctx.s.numBlocks) :
    (∑ u : ctx.stageDat.V, ∑ c ∈ ctx.Qj, (ctx.cutSendInd i u c : ℝ)) ≤
      ((∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin),
        (ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) := by
  have hinner : ∀ u : ctx.stageDat.V,
      (∑ c ∈ ctx.Qj, (ctx.cutSendInd i u c : ℝ)) =
      (((ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u.1 c = .inl w).card : ℕ) : ℝ) := by
    intro u
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold cutSendInd
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Nat.cast_sum]
  have hsub : (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1) ⊆
      Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin) := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨u', _, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u'.2).2⟩
  calc
    (∑ u : ctx.stageDat.V,
        (((ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u.1 c = .inl w).card : ℕ) : ℝ))
        = ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1),
            (((ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) :=
      (Finset.sum_image (g := fun u : ctx.stageDat.V => u.1)
        (f := fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          (((ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ))
        (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _

open Classical in
/-- Deterministic closure of `hcut_traffic` for Stage `j + 1` given the MGF tail bound on `cutInc i`. -/
lemma next_cut_traffic_of_bound (z : ctx.StageSample) (i : Fin ctx.s.numBlocks)
    (hbound :
      let E_cut_j : ℕ :=
        ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin),
          (ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card
      ctx.cutInc i (ctx.nibOf z) ≤
        (4 : ℝ) / 3 * ((p.hstar : ℝ) * (E_cut_j : ℝ) / (ctx.mj : ℝ)) +
          p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))) :
    let E_cut : Fin p.B → ℕ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = k),
        ((colorBin p ctx.s.q k).filter fun c =>
          ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card
    ((∑ w ∈ ctx.s.blockVerts i,
      (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c, ctx.nextF_ord z u = some c ∧ ctx.s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (ctx.s.q : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j + 1),
          (p.hstar : ℝ) * ((E_cut k : ℕ) : ℝ) / (binSize p ctx.s.q k : ℝ)) +
      ((ctx.j + 1 + 1 : ℕ) : ℝ) * (p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))) := by
  intro E_cut
  have hprev := ctx.st.hcut_traffic i
  have hdec := ctx.next_cut_sends_le_add_cutInc z i
  have hsum_step :
      (Finset.univ.filter fun k : Fin p.B => k.1 < ctx.j + 1) =
      insert ctx.jFin (Finset.univ.filter fun k : Fin p.B => k.1 < ctx.j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jFin, Fin.ext_iff]
    omega
  have hj_notMem : ctx.jFin ∉ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j) := by
    simp [jFin]
  have hsum_eq :
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j + 1),
        (p.hstar : ℝ) * ((E_cut k : ℕ) : ℝ) / (binSize p ctx.s.q k : ℝ)) =
      (p.hstar : ℝ) * ((E_cut ctx.jFin : ℕ) : ℝ) / (ctx.mj : ℝ) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j),
        (p.hstar : ℝ) * ((E_cut k : ℕ) : ℝ) / (binSize p ctx.s.q k : ℝ)) := by
    rw [hsum_step, Finset.sum_insert hj_notMem]
    rfl
  have hcast : ((ctx.j + 1 + 1 : ℕ) : ℝ) = ((ctx.j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsum_eq, hcast]
  have hbound' : ctx.cutInc i (ctx.nibOf z) ≤
      (4 : ℝ) / 3 * ((p.hstar : ℝ) * ((E_cut ctx.jFin : ℕ) : ℝ) / (ctx.mj : ℝ)) +
        p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)) := hbound
  linarith

end StageCtx

end

end TCC4.M3
