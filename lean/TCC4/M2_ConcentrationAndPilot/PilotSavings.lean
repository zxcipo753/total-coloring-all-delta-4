module

public import TCC4.M2_ConcentrationAndPilot.PilotModel

@[expose] public section

/-!
# Small-Cut Prefix Bounds and Two-Anchor Pilot Savings (Sections 3–4)

Proves:
1. `offerDist_probOf_not_prefixOK_le`: Single-anchor prefix erasure probability
   `Pr(¬ prefixOK s u c) ≤ (1 / b) * (2 ζ²) ^ 28 ≤ 0.0005 η`.
2. `offerDist_probOf_in_pilotBlanks_le`: `Pr(u ∈ pilotBlanksSet) ≤ 0.0005 η`.
3. `offerDist_probOf_two_anchor_prefixFail_le`: Two-anchor prefix failure probability
   `≤ 2 * (1 / b) * (2 ζ²) ^ 27 ≤ exp (-12 γ) - exp (-16 γ)`.
4. `offerDist_probOf_witness_ge`: Two-anchor savings witness probability
   `≥ (γ / n)² * exp (-16 γ)` for every nonedge in `N_{Ho}(v)`.
5. `expect_Lrem_inter_bin_ge`: Unified list-gain expectation bound across all three branches
   of `SiteSetup.hpilot_gain`:
   `E[|L_rem(v) ∩ Q_k|] ≥ (1 - g + σ + 10⁻⁶ ε₀) * m_k`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.SpecGate TCC4.ProbTools

section PrefixBounds

variable {p : TCC4Params} (s : SiteSetup p)

/-- Helper inequality: for `0 < α ≤ (Real.exp 1)⁻¹`, `0 < w ≤ b`, and `m ≥ 1`,
`α ^ (m * b / w) ≤ (w / b) * α ^ m` (using `u = b / w ≥ 1` and `u ≤ exp (u - 1)`). -/
private lemma rpow_prefix_shrink {α w b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ (Real.exp 1)⁻¹)
    (hw0 : 0 < w) (hwb : w ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    α ^ ((m : ℝ) * b / w) ≤ (w / b) * α ^ m := by
  have hb0 : 0 < b := lt_of_lt_of_le hw0 hwb
  set u : ℝ := b / w
  have hu1 : 1 ≤ u := (one_le_div hw0).2 hwb
  have hlog_α : Real.log α ≤ -1 := by
    have h1 := Real.log_le_log hα0 hα1
    rw [Real.log_inv, Real.log_exp] at h1
    exact h1
  have hpow_eq : α ^ ((m : ℝ) * b / w) = Real.exp (((m : ℝ) * u) * Real.log α) := by
    rw [Real.rpow_def_of_pos hα0, mul_comm]
    congr 1; dsimp [u]; ring
  have hRHS_pow : α ^ m = Real.exp ((m : ℝ) * Real.log α) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα0, mul_comm]
  have hu_le_exp : u ≤ Real.exp (u - 1) := by
    linarith [Real.add_one_le_exp (u - 1)]
  have hexp_neg_u : Real.exp (-(u - 1)) ≤ w / b := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (u - 1))⁻¹ ≤ u⁻¹ := inv_anti₀ (by linarith) hu_le_exp
    have hu_inv : u⁻¹ = w / b := by dsimp [u]; rw [inv_div]
    rwa [hu_inv] at hinv
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_le : ((m : ℝ) * u) * Real.log α ≤ (m : ℝ) * Real.log α - (u - 1) := by
    have hsub_nn : 0 ≤ u - 1 := by linarith
    have h1 : (m : ℝ) * (u - 1) * Real.log α ≤ -(u - 1) := by
      have hmul1 : (u - 1) ≤ (m : ℝ) * (u - 1) := by nlinarith
      nlinarith
    linarith
  calc
    α ^ ((m : ℝ) * b / w) = Real.exp (((m : ℝ) * u) * Real.log α) := hpow_eq
    _ ≤ Real.exp ((m : ℝ) * Real.log α - (u - 1)) := Real.exp_le_exp.2 hexp_le
    _ = Real.exp (-(u - 1)) * Real.exp ((m : ℝ) * Real.log α) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (w / b) * α ^ m := by
        rw [← hRHS_pow]
        exact mul_le_mul_of_nonneg_right hexp_neg_u (pow_nonneg hα0.le m)

/-- Core prefix tail for any threshold `t' ≥ m * b` (`m = 27` or `28`) over a subset `S_cand` of
nontiny light predecessors of `u` at block `i`. -/
private lemma prefix_sum_tail_at_block (hd : 20 ≤ s.d)
    (i : Fin s.numBlocks) (u : OrdV s) (c : Fin (p.mainN s.q))
    (S_cand : Finset (OrdV s))
    (hsub : ∀ v ∈ S_cand, 0 ≤ s.blockWeight i (.inl v) ∧ s.blockWeight i (.inl v) ≤ s.blockWeight i (.inl u))
    (hu_pos : 0 < s.blockWeight i (.inl u)) (hu_le_b : s.blockWeight i (.inl u) ≤ TCC4Params.b)
    {m : ℕ} (hm : 27 ≤ m) {t' : ℝ} (ht'_ge : (m : ℝ) * TCC4Params.b ≤ t') :
    (offerDist s hd).probOf
        {ω : OfferSpace s | t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} ≤
      (s.blockWeight i (.inl u) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ m := by
  classical
  have hq : 21 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by omega
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos)
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hβ_pos : 0 < β := div_pos γ_pos hn_pos
  have ht'_pos : 0 < t' := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hb_pos := b_pos
    nlinarith
  set Wsum : ℝ := ∑ v ∈ S_cand, s.blockWeight i (.inl v)
  have hWsum_nn : 0 ≤ Wsum := Finset.sum_nonneg fun v hv => (hsub v hv).1
  rcases eq_or_lt_of_le hWsum_nn with hW0 | hW_pos
  · -- Total weight is 0, so the event is empty!
    have hemp :
        {ω : OfferSpace s | t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hle : (∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0) ≤ Wsum := by
        refine Finset.sum_le_sum fun v hv => ?_
        split_ifs
        · exact le_rfl
        · exact (hsub v hv).1
      linarith
    rw [hemp, FinDist.probOf_empty]
    have hb_pos := b_pos
    have hz_pos := p.hζ_pos
    positivity
  · have hW_le : Wsum ≤ p.K * (s.q : ℝ) := by
      calc
        Wsum ≤ ∑ v : OrdV s, s.blockWeight i (.inl v) :=
          Finset.sum_le_univ_sum_of_nonneg fun v => s.hweight_nonneg i (.inl v)
        _ ≤ ∑ x : s.Site, s.blockWeight i x := by
          rw [Fintype.sum_sum_type]
          linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => s.hweight_nonneg i (.inr e)]
        _ ≤ s.cutRatio i * (s.q : ℝ) := s.hweight_sum_sites i
        _ ≤ p.K * (s.q : ℝ) := mul_le_mul_of_nonneg_right (s.hcut_le i) (Nat.cast_nonneg _)
    set mean : ℝ := β * Wsum
    have hmean_pos : 0 < mean := mul_pos hβ_pos hW_pos
    have hmean_le : mean ≤ TCC4Params.γ * p.Dstar * p.K := by
      dsimp [mean, β]
      calc
        TCC4Params.γ / (p.mainN s.q : ℝ) * Wsum ≤
            TCC4Params.γ / (p.mainN s.q : ℝ) * (p.K * (s.q : ℝ)) :=
          mul_le_mul_of_nonneg_left hW_le hβ_pos.le
        _ = TCC4Params.γ * ((s.q : ℝ) / (p.mainN s.q : ℝ)) * p.K := by ring
        _ ≤ TCC4Params.γ * p.Dstar * p.K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (q_div_mainN_le_Dstar p hq_pos) γ_pos.le) p.K_pos.le
    have hratio_le : Real.exp 1 * mean / t' ≤ 2 * p.ζ ^ 2 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hD : p.Dstar < 2 := Dstar_lt_two p
      have hK : p.K ≤ (50001 : ℝ) / 1000000 * p.ζ ^ 2 := p.K_le_of_ζ
      have hm27 : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ht'_lo : (54 : ℝ) / 10000 ≤ t' := by
        have : (27 : ℝ) * TCC4Params.b = (54 : ℝ) / 10000 := by rw [b_eq]; norm_num
        nlinarith [b_pos]
      rw [div_le_iff₀ ht'_pos]
      have h1 : Real.exp 1 * mean ≤ 2.72 * ((1 : ℝ) / 100 * 2 * ((50001 : ℝ) / 1000000 * p.ζ ^ 2)) := by
        have hmean2 : mean ≤ (1 : ℝ) / 100 * 2 * ((50001 : ℝ) / 1000000 * p.ζ ^ 2) := by
          rw [γ_eq] at hmean_le
          have hKp := p.K_pos
          nlinarith [p.Dstar_pos]
        nlinarith [Real.exp_pos 1, hmean_pos]
      nlinarith [sq_nonneg p.ζ]
    have hmean_lt : mean < t' := by
      have h2z : 2 * p.ζ ^ 2 < 1 := by
        have hz0 := p.hζ_pos; have hz1 := p.hζ_le; nlinarith
      have h1 : Real.exp 1 * mean ≤ 2 * p.ζ ^ 2 * t' := (div_le_iff₀ ht'_pos).1 hratio_le
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    -- Joint probability bound via independent coordinates.
    have hjoint : ∀ T : Finset (OrdV s), T ⊆ S_cand →
        (offerDist s hd).probOf (Set.univ ∩ ⋂ v ∈ T, {ω : OfferSpace s | rawOffer s ω v = some c}) ≤
          β ^ T.card * (if (Set.univ : Set (OfferSpace s)) = Set.univ then 1 else β) := by
      intro T _
      rw [Set.univ_inter]
      simp only [↓reduceIte, mul_one]
      have hdep : ∀ v ∈ T, EventDependsOn {ω : OfferSpace s | rawOffer s ω v = some c} {v} := by
        intro v _ ω₁ ω₂ hEq
        simp [rawOffer, hEq v (Finset.mem_singleton_self v)]
      have hdisj : (T : Set (OrdV s)).PairwiseDisjoint (fun v => ({v} : Finset (OrdV s))) :=
        fun v₁ _ v₂ _ hne => Finset.disjoint_singleton.2 hne
      unfold offerDist
      rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ T _ (fun v => {v}) hdep hdisj]
      have hterm : ∀ v ∈ T, (prodDist (vertexOfferDist s hd)).probOf
          {ω : OfferSpace s | rawOffer s ω v = some c} = β := fun v _ =>
        offerDist_probOf_rawOffer_eq s hd v c
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have htail := exp_joint_prefix_tail (offerDist s hd) S_cand Set.univ
      (fun v => {ω : OfferSpace s | rawOffer s ω v = some c})
      (fun v => s.blockWeight i (.inl v)) β (s.blockWeight i (.inl u)) t'
      hβ_pos hu_pos ht'_pos hsub hjoint hmean_lt hmean_pos
    simp only [Set.univ_inter, ↓reduceIte, one_mul] at htail
    have h2z_pos : 0 < 2 * p.ζ ^ 2 := by positivity [p.hζ_pos]
    have h2z_le_inv_e : 2 * p.ζ ^ 2 ≤ (Real.exp 1)⁻¹ := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hinv : (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he.le
      have hz0 := p.hζ_pos; have hz1 := p.hζ_le
      nlinarith
    have hbase_nn : 0 ≤ Real.exp 1 * mean / t' := by positivity
    have hexp_ge : (m : ℝ) * TCC4Params.b / s.blockWeight i (.inl u) ≤ t' / s.blockWeight i (.inl u) :=
      div_le_div_of_nonneg_right ht'_ge hu_pos.le
    have hev_congr :
        {ω : OfferSpace s | t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} =
        {ω : OfferSpace s | t' < ∑ v ∈ S_cand,
          @ite ℝ (ω ∈ {ω' : OfferSpace s | rawOffer s ω' v = some c})
            (Classical.propDecidable _) (s.blockWeight i (.inl v)) 0} := by
      ext ω
      change (t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0) ↔
        (t' < ∑ v ∈ S_cand, @ite ℝ (ω ∈ {ω' : OfferSpace s | rawOffer s ω' v = some c})
          (Classical.propDecidable _) (s.blockWeight i (.inl v)) 0)
      have hsum_eq :
          (∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0) =
          (∑ v ∈ S_cand, @ite ℝ (ω ∈ {ω' : OfferSpace s | rawOffer s ω' v = some c})
            (Classical.propDecidable _) (s.blockWeight i (.inl v)) 0) :=
        Finset.sum_congr rfl fun v _ => by
          by_cases h : rawOffer s ω v = some c
          · simp [h]
          · simp [h]
      rw [hsum_eq]
    calc
      (offerDist s hd).probOf
          {ω : OfferSpace s | t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} =
        (offerDist s hd).probOf
          {ω : OfferSpace s | t' < ∑ v ∈ S_cand,
            @ite ℝ (ω ∈ {ω' : OfferSpace s | rawOffer s ω' v = some c})
              (Classical.propDecidable _) (s.blockWeight i (.inl v)) 0} := by
        rw [hev_congr]
      _ ≤ (Real.exp 1 * mean / t') ^ (t' / s.blockWeight i (.inl u)) := htail
      _ ≤ (2 * p.ζ ^ 2) ^ (t' / s.blockWeight i (.inl u)) :=
        Real.rpow_le_rpow hbase_nn hratio_le (div_nonneg ht'_pos.le hu_pos.le)
      _ ≤ (2 * p.ζ ^ 2) ^ ((m : ℝ) * TCC4Params.b / s.blockWeight i (.inl u)) :=
        Real.rpow_le_rpow_of_exponent_ge h2z_pos
          (h2z_le_inv_e.trans (inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])))
          hexp_ge
      _ ≤ (s.blockWeight i (.inl u) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ m :=
        rpow_prefix_shrink h2z_pos h2z_le_inv_e hu_pos hu_le_b (by omega)

/-- Single-anchor prefix failure probability:
`Pr(¬ prefixOK s u c) ≤ (1 / b) * (2 ζ²) ^ 28`. -/
lemma offerDist_probOf_not_prefixOK_le (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | ¬ prefixOK s u c ω} ≤
      (1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  let I : Finset (Fin s.numBlocks) :=
    Finset.univ.filter fun i => s.cutRatio i < TCC4Params.κ ∧ isNontinyLight s i u
  have hsub : {ω : OfferSpace s | ¬ prefixOK s u c ω} ⊆
      ⋃ i ∈ I, {ω : OfferSpace s | prefixFailAt s i u c ω} := by
    intro ω hnot
    unfold prefixOK at hnot
    push Not at hnot
    rcases hnot with ⟨i, hcut, hfail⟩
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ i, hcut, hfail.1⟩) hfail
  have hterm : ∀ i ∈ I,
      (offerDist s hd).probOf {ω | prefixFailAt s i u c ω} ≤
        (s.blockWeight i (.inl u) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 := by
    intro i hi
    have hnl : isNontinyLight s i u := (Finset.mem_filter.1 hi).2.2
    have hu_pos : 0 < s.blockWeight i (.inl u) := lt_of_lt_of_le (tinyThresh_pos s hq3) hnl.1
    let S_prec : Finset (OrdV s) :=
      Finset.univ.filter fun v : OrdV s => isNontinyLight s i v ∧ precedes s i v u
    have hsub_w : ∀ v ∈ S_prec,
        0 ≤ s.blockWeight i (.inl v) ∧ s.blockWeight i (.inl v) ≤ s.blockWeight i (.inl u) := by
      intro v hv
      exact ⟨s.hweight_nonneg i (.inl v), weight_le_of_precedes s (Finset.mem_filter.1 hv).2.2⟩
    let t' : ℝ := (6 : ℝ) / 1000 - TCC4Params.b - s.blockWeight i (.inl u)
    have ht'_ge : ((28 : ℕ) : ℝ) * TCC4Params.b ≤ t' := by
      dsimp [t']; rw [b_eq]; have := hnl.2; rw [b_eq] at this; norm_num; linarith
    have hev_sub : {ω : OfferSpace s | prefixFailAt s i u c ω} ⊆
        {ω : OfferSpace s | t' < ∑ v ∈ S_prec, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} := by
      intro ω hfail
      change t' < _
      have hgt := hfail.2
      have hsum_eq :
          (∑ v ∈ (Finset.univ : Finset (OrdV s)).filter (fun v : OrdV s =>
              isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω v = some c),
            s.blockWeight i (.inl v)) =
          ∑ v ∈ S_prec, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [S_prec, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      have hgt' : (6 : ℝ) / 1000 - TCC4Params.b <
          s.blockWeight i (.inl u) +
            ∑ v ∈ S_prec, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0 := by
        refine lt_of_lt_of_eq hgt ?_
        rw [← hsum_eq]
      dsimp [t']
      linarith
    exact ((offerDist s hd).probOf_mono hev_sub).trans
      (prefix_sum_tail_at_block s hd i u c S_prec hsub_w hu_pos hnl.2 (by norm_num) ht'_ge)
  calc
    (offerDist s hd).probOf {ω | ¬ prefixOK s u c ω} ≤
        (offerDist s hd).probOf (⋃ i ∈ I, {ω | prefixFailAt s i u c ω}) :=
      (offerDist s hd).probOf_mono hsub
    _ ≤ ∑ i ∈ I, (offerDist s hd).probOf {ω | prefixFailAt s i u c ω} :=
      (offerDist s hd).probOf_biUnion_le I _
    _ ≤ ∑ i ∈ I, (s.blockWeight i (.inl u) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 :=
      Finset.sum_le_sum hterm
    _ = ((∑ i ∈ I, s.blockWeight i (.inl u)) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ (1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 := by
      have hsum_le : ∑ i ∈ I, s.blockWeight i (.inl u) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i (.inl u)).trans
          (s.hweight_sum_blocks (.inl u))
      have hb_pos := b_pos
      have hpow_nn : 0 ≤ (2 * p.ζ ^ 2) ^ 28 := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_le hb_pos.le) hpow_nn

/-- Numerical bound: `(1 / b) * (2 ζ²) ^ 28 ≤ 0.0005 η`. -/
lemma single_anchor_prefix_le_eta (p : TCC4Params) :
    (1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 28 ≤ (5 : ℝ) / 10000 * p.η := by
  have hz0 := p.hζ_pos
  have hz1 := p.hζ_le
  have h2z2 : 2 * p.ζ ^ 2 ≤ (2 : ℝ) / (10 : ℝ) ^ 8 := by
    have : p.ζ ^ 2 ≤ ((1 : ℝ) / 10000) ^ 2 := by nlinarith
    norm_num at this ⊢; linarith
  have hpow27 : (2 * p.ζ ^ 2) ^ 27 ≤ ((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27 :=
    pow_le_pow_left₀ (by positivity) h2z2 27
  have hsplit : (2 * p.ζ ^ 2) ^ 28 = (2 * p.ζ ^ 2) ^ 27 * (2 * p.ζ ^ 2) := by ring
  rw [hsplit]
  have hη : p.η = p.ζ ^ 2 / (10 : ℝ) ^ 13 := by
    unfold TCC4Params.η TCC4Params.r TCC4Params.ε₀; ring
  rw [hη, b_eq]
  have hnum : (1 / ((2 : ℝ) / 10000)) * (((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27 * 2) ≤
      (5 : ℝ) / 10000 / (10 : ℝ) ^ 13 := by norm_num
  have h1 : (1 / ((2 : ℝ) / 10000)) * ((2 * p.ζ ^ 2) ^ 27 * (2 * p.ζ ^ 2)) ≤
      (1 / ((2 : ℝ) / 10000)) * (((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27 * (2 * p.ζ ^ 2)) := by
    nlinarith [sq_nonneg p.ζ]
  calc
    (1 / ((2 : ℝ) / 10000)) * ((2 * p.ζ ^ 2) ^ 27 * (2 * p.ζ ^ 2)) ≤
        (1 / ((2 : ℝ) / 10000)) * (((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27 * 2) * p.ζ ^ 2 := by linarith
    _ ≤ ((5 : ℝ) / 10000 / (10 : ℝ) ^ 13) * p.ζ ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg p.ζ)
    _ = (5 : ℝ) / 10000 * (p.ζ ^ 2 / (10 : ℝ) ^ 13) := by ring

/-- Probability that an ordinary vertex becomes a pilot blank is at most `0.0005 η`. -/
lemma offerDist_probOf_in_pilotBlanks_le (hd : 20 ≤ s.d) (u : OrdV s) :
    (offerDist s hd).probOf {ω | u ∈ pilotBlanksSet s ω} ≤ (5 : ℝ) / 10000 * p.η := by
  classical
  have hsub : {ω : OfferSpace s | u ∈ pilotBlanksSet s ω} ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin (p.mainN s.q))),
        ({ω : OfferSpace s | ω u = some (c, true)} ∩ {ω | ¬ prefixOK s u c ω}) := by
    intro ω hu
    change u ∈ pilotBlanksSet s ω at hu
    rw [pilotBlanksSet, Finset.mem_filter] at hu
    have hnotV : u ∉ VremSet s ω := hu.2.1
    have hnone : fPilot s ω u = none := hu.2.2
    rw [VremSet, Finset.mem_filter] at hnotV
    have hnotIn : ¬ inVrem s ω u := fun hin => hnotV ⟨Finset.mem_univ u, hin⟩
    unfold inVrem at hnotIn
    push Not at hnotIn
    rcases hnotIn with ⟨c, hpre⟩
    refine Set.mem_biUnion (Finset.mem_univ c) ⟨hpre.1, ?_⟩
    intro hpok
    have hsome : fPilot s ω u = some c := (fPilot_eq_some_iff s ω u c).2 ⟨hpre, hpok⟩
    rw [hnone] at hsome
    exact absurd hsome (by simp)
  have hterm : ∀ c : Fin (p.mainN s.q),
      (offerDist s hd).probOf ({ω : OfferSpace s | ω u = some (c, true)} ∩ {ω | ¬ prefixOK s u c ω}) ≤
        (TCC4Params.γ / (p.mainN s.q : ℝ)) * ((5 : ℝ) / 10000 * p.η) := by
    intro c
    have hdep1 : EventDependsOn {ω : OfferSpace s | ω u = some (c, true)} {u} := by
      intro ω₁ ω₂ h; simp [h u (Finset.mem_singleton_self u)]
    have hdep2 : EventDependsOn {ω : OfferSpace s | ¬ prefixOK s u c ω} (Finset.univ.erase u) :=
      eventDependsOn_compl (prefixOK_eventDependsOn s u c)
    have hdisj : Disjoint ({u} : Finset (OrdV s)) (Finset.univ.erase u) :=
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase u _)
    unfold offerDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep1 hdep2 hdisj]
    change (offerDist s hd).probOf {ω | ω u = some (c, true)} *
        (offerDist s hd).probOf {ω | ¬ prefixOK s u c ω} ≤ _
    rw [offerDist_probOf_some_true s hd u c]
    have hthin_le : thinProb s u c ≤ 1 := (thinProb_bounds s hd u c).2.le
    have hhn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hpref := (offerDist_probOf_not_prefixOK_le s hd u c).trans (single_anchor_prefix_le_eta p)
    have hγn_nn : 0 ≤ TCC4Params.γ / (p.mainN s.q : ℝ) := div_nonneg γ_pos.le hhn_pos.le
    have h1 : (TCC4Params.γ / (p.mainN s.q : ℝ)) * thinProb s u c ≤
        TCC4Params.γ / (p.mainN s.q : ℝ) := by
      nlinarith
    have h2 := (offerDist s hd).probOf_nonneg {ω | ¬ prefixOK s u c ω}
    exact mul_le_mul h1 hpref h2 hγn_nn
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  calc
    (offerDist s hd).probOf {ω | u ∈ pilotBlanksSet s ω} ≤
        ∑ c : Fin (p.mainN s.q),
          (offerDist s hd).probOf ({ω | ω u = some (c, true)} ∩ {ω | ¬ prefixOK s u c ω}) :=
      ((offerDist s hd).probOf_mono hsub).trans ((offerDist s hd).probOf_biUnion_le _ _)
    _ ≤ ∑ _c : Fin (p.mainN s.q),
          (TCC4Params.γ / (p.mainN s.q : ℝ)) * ((5 : ℝ) / 10000 * p.η) :=
      Finset.sum_le_sum fun c _ => hterm c
    _ = TCC4Params.γ * ((5 : ℝ) / 10000 * p.η) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    _ ≤ 1 * ((5 : ℝ) / 10000 * p.η) := by
      have := γ_lt_one; have := p.η_pos; nlinarith
    _ = (5 : ℝ) / 10000 * p.η := one_mul _

end PrefixBounds

section TwoAnchorSavings

variable {p : TCC4Params} (s : SiteSetup p)

open Classical in
/-- Two-anchor prefix failure at anchor `x` when `y` is forced to offer `c` (depends only on
`univ \ {x, y}`). -/
def twoAnchorPrefixFailAt (i : Fin s.numBlocks) (x y : OrdV s) (c : Fin (p.mainN s.q))
    (ω : OfferSpace s) : Prop :=
  isNontinyLight s i x ∧
    (6 : ℝ) / 1000 - TCC4Params.b <
      s.blockWeight i (.inl x) +
      (if isNontinyLight s i y ∧ precedes s i y x then s.blockWeight i (.inl y) else 0) +
      ∑ v ∈ (Finset.univ.filter fun v : OrdV s =>
          v ≠ y ∧ isNontinyLight s i v ∧ precedes s i v x ∧ rawOffer s ω v = some c),
        s.blockWeight i (.inl v)

/-- Two-anchor prefix-OK event on coordinates outside `{x, y}`: implies both `prefixOK s x c`
and `prefixOK s y c` whenever `rawOffer ω x = some c` and `rawOffer ω y = some c`. -/
def twoAnchorPrefixOK (x y : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  (∀ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ → ¬ twoAnchorPrefixFailAt s i x y c ω) ∧
  (∀ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ → ¬ twoAnchorPrefixFailAt s i y x c ω)

lemma twoAnchorPrefixOK_eventDependsOn (x y : OrdV s) (c : Fin (p.mainN s.q)) :
    EventDependsOn {ω : OfferSpace s | twoAnchorPrefixOK s x y c ω}
      ((Finset.univ.erase x).erase y) := by
  classical
  have hsingle : ∀ a b : OrdV s,
      EventDependsOn
        {ω : OfferSpace s | ∀ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ →
          ¬ twoAnchorPrefixFailAt s i a b c ω}
        ((Finset.univ.erase a).erase b) := by
    intro a b ω₁ ω₂ hEq
    simp only [Set.mem_ofPred_eq, twoAnchorPrefixFailAt]
    refine forall₂_congr fun i _ => not_congr (and_congr_right fun _ => ?_)
    have hfilt :
        (Finset.univ.filter fun v : OrdV s =>
          v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω₁ v = some c) =
        (Finset.univ.filter fun v : OrdV s =>
          v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω₂ v = some c) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hvb => and_congr_right fun _ => and_congr_right fun hprec => ?_
      have hva : v ≠ a := fun h => precedes_irrefl s i a (h ▸ hprec)
      have hmem : v ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩
      simp [rawOffer, hEq v hmem]
    rw [hfilt]
  have hswap : ((Finset.univ.erase y).erase x : Finset (OrdV s)) = (Finset.univ.erase x).erase y := by
    ext v; simp [and_comm]
  have h1 := hsingle x y
  have h2 := hsingle y x
  rw [hswap] at h2
  have hinter := eventDependsOn_inter h1 h2
  rw [Finset.union_idempotent] at hinter
  exact hinter

lemma twoAnchorPrefixOK_implies_both {x y : OrdV s} {c : Fin (p.mainN s.q)} {ω : OfferSpace s}
    (h : twoAnchorPrefixOK s x y c ω) :
    prefixOK s x c ω ∧ prefixOK s y c ω := by
  classical
  have hone : ∀ (a b : OrdV s),
      (∀ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ → ¬ twoAnchorPrefixFailAt s i a b c ω) →
      prefixOK s a c ω := by
    intro a b hnot i hcut hfail
    apply hnot i hcut
    refine ⟨hfail.1, ?_⟩
    have hle :
        (∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
            isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω v = some c),
          s.blockWeight i (.inl v)) ≤
        (if isNontinyLight s i b ∧ precedes s i b a then s.blockWeight i (.inl b) else 0) +
        (∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
            v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω v = some c),
          s.blockWeight i (.inl v)) := by
      let A := Finset.univ.filter fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω v = some c
      let A' := Finset.univ.filter fun v : OrdV s =>
        v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω v = some c
      have hA'eq : A' = A.erase b := by
        ext v; simp [A, A']
      change ∑ v ∈ A, s.blockWeight i (.inl v) ≤
        (if isNontinyLight s i b ∧ precedes s i b a then s.blockWeight i (.inl b) else 0) +
        ∑ v ∈ A', s.blockWeight i (.inl v)
      rw [hA'eq]
      by_cases hbA : b ∈ A
      · have hhb : isNontinyLight s i b ∧ precedes s i b a :=
          ⟨(Finset.mem_filter.1 hbA).2.1, (Finset.mem_filter.1 hbA).2.2.1⟩
        simp only [hhb, and_self, ↓reduceIte]
        rw [Finset.add_sum_erase A (fun v => s.blockWeight i (.inl v)) hbA]
      · have hAeq : A.erase b = A := Finset.erase_eq_of_notMem hbA
        rw [hAeq]
        have hnn : 0 ≤ (if isNontinyLight s i b ∧ precedes s i b a then s.blockWeight i (.inl b) else 0) := by
          split_ifs
          · exact s.hweight_nonneg i (.inl b)
          · exact le_rfl
        linarith
    linarith [hfail.2]
  exact ⟨hone x y h.1, hone y x h.2⟩

/-- Probability bound for two-anchor prefix failure:
`Pr(¬ twoAnchorPrefixOK s x y c) ≤ 2 * (1 / b) * (2 ζ²) ^ 27 ≤ exp (-12 γ) - exp (-16 γ)`. -/
lemma offerDist_probOf_not_twoAnchorPrefixOK_le (hd : 20 ≤ s.d)
    (x y : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | ¬ twoAnchorPrefixOK s x y c ω} ≤
      Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hone : ∀ a b : OrdV s,
      (offerDist s hd).probOf
          {ω | ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i a b c ω} ≤
        (1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27 := by
    intro a b
    let I : Finset (Fin s.numBlocks) :=
      Finset.univ.filter fun i => s.cutRatio i < TCC4Params.κ ∧ isNontinyLight s i a
    have hsub :
        {ω | ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i a b c ω} ⊆
        ⋃ i ∈ I, {ω | twoAnchorPrefixFailAt s i a b c ω} := by
      rintro ω ⟨i, hcut, hfail⟩
      exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ i, hcut, hfail.1⟩) hfail
    have hterm : ∀ i ∈ I,
        (offerDist s hd).probOf {ω | twoAnchorPrefixFailAt s i a b c ω} ≤
          (s.blockWeight i (.inl a) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27 := by
      intro i hi
      have hnl : isNontinyLight s i a := (Finset.mem_filter.1 hi).2.2
      have ha_pos : 0 < s.blockWeight i (.inl a) := lt_of_lt_of_le (tinyThresh_pos s hq3) hnl.1
      let S_cand : Finset (OrdV s) :=
        Finset.univ.filter fun v : OrdV s => v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a
      have hsub_w : ∀ v ∈ S_cand,
          0 ≤ s.blockWeight i (.inl v) ∧ s.blockWeight i (.inl v) ≤ s.blockWeight i (.inl a) :=
        fun v hv => ⟨s.hweight_nonneg i (.inl v), weight_le_of_precedes s (Finset.mem_filter.1 hv).2.2.2⟩
      let extra : ℝ := if isNontinyLight s i b ∧ precedes s i b a then s.blockWeight i (.inl b) else 0
      have hextra_le : extra ≤ TCC4Params.b := by
        dsimp [extra]
        split_ifs with h
        · exact h.1.2
        · exact b_pos.le
      let t' : ℝ := (6 : ℝ) / 1000 - TCC4Params.b - s.blockWeight i (.inl a) - extra
      have ht'_ge : ((27 : ℕ) : ℝ) * TCC4Params.b ≤ t' := by
        dsimp [t']; rw [b_eq] at hextra_le ⊢
        have := hnl.2; rw [b_eq] at this; norm_num; linarith
      have hev_sub : {ω : OfferSpace s | twoAnchorPrefixFailAt s i a b c ω} ⊆
          {ω : OfferSpace s | t' < ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0} := by
        intro ω hfail
        change t' < _
        have hsum_eq :
            (∑ v ∈ (Finset.univ : Finset (OrdV s)).filter (fun v : OrdV s =>
                v ≠ b ∧ isNontinyLight s i v ∧ precedes s i v a ∧ rawOffer s ω v = some c),
              s.blockWeight i (.inl v)) =
            ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v
          simp only [S_cand, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
        have hgt' : (6 : ℝ) / 1000 - TCC4Params.b <
            s.blockWeight i (.inl a) + extra +
              ∑ v ∈ S_cand, if rawOffer s ω v = some c then s.blockWeight i (.inl v) else 0 := by
          refine lt_of_lt_of_eq hfail.2 ?_
          rw [← hsum_eq]
        dsimp [t']
        linarith
      exact ((offerDist s hd).probOf_mono hev_sub).trans
        (prefix_sum_tail_at_block s hd i a c S_cand hsub_w ha_pos hnl.2 le_rfl ht'_ge)
    calc
      (offerDist s hd).probOf
          {ω | ∃ i, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i a b c ω} ≤
        ∑ i ∈ I, (s.blockWeight i (.inl a) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27 :=
        ((offerDist s hd).probOf_mono hsub).trans
          (((offerDist s hd).probOf_biUnion_le I _).trans (Finset.sum_le_sum hterm))
      _ = ((∑ i ∈ I, s.blockWeight i (.inl a)) / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ (1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27 := by
        have hsum_le : ∑ i ∈ I, s.blockWeight i (.inl a) ≤ 1 :=
          (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i (.inl a)).trans
            (s.hweight_sum_blocks (.inl a))
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_le b_pos.le) (by positivity)
  have hunion : {ω : OfferSpace s | ¬ twoAnchorPrefixOK s x y c ω} ⊆
      {ω | ∃ i, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i x y c ω} ∪
      {ω | ∃ i, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i y x c ω} := by
    intro ω hnot
    unfold twoAnchorPrefixOK at hnot
    push Not at hnot
    by_cases h1 : ∀ i, s.cutRatio i < TCC4Params.κ → ¬ twoAnchorPrefixFailAt s i x y c ω
    · exact Or.inr (hnot h1)
    · push Not at h1; exact Or.inl h1
  have hprob_le :
      (offerDist s hd).probOf {ω | ¬ twoAnchorPrefixOK s x y c ω} ≤
        2 * ((1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27) := by
    have h1 := (offerDist s hd).probOf_mono hunion
    have h2 := (offerDist s hd).probOf_union_le
      {ω | ∃ i, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i x y c ω}
      {ω | ∃ i, s.cutRatio i < TCC4Params.κ ∧ twoAnchorPrefixFailAt s i y x c ω}
    linarith [hone x y, hone y x]
  -- Numerical comparison: `2 * 5000 * (2e-8)^27 < 1e-100 < exp(-0.12) - exp(-0.16)` (`> 0.03`).
  have hnum : 2 * ((1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27) ≤
      Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ) := by
    have hLHS : 2 * ((1 / TCC4Params.b) * (2 * p.ζ ^ 2) ^ 27) ≤ (1 : ℝ) / 1000 := by
      have hz0 := p.hζ_pos; have hz1 := p.hζ_le
      have h2z2 : 2 * p.ζ ^ 2 ≤ (2 : ℝ) / (10 : ℝ) ^ 8 := by
        have : p.ζ ^ 2 ≤ ((1 : ℝ) / 10000) ^ 2 := by nlinarith
        norm_num at this ⊢; linarith
      have hpow : (2 * p.ζ ^ 2) ^ 27 ≤ ((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27 :=
        pow_le_pow_left₀ (by positivity) h2z2 27
      rw [b_eq]
      have hbound : 2 * ((1 / ((2 : ℝ) / 10000)) * ((2 : ℝ) / (10 : ℝ) ^ 8) ^ 27) ≤ (1 : ℝ) / 1000 := by
        norm_num
      nlinarith
    have hRHS : (1 : ℝ) / 1000 ≤ Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ) := by
      rw [γ_eq]
      -- `exp(-0.12) - exp(-0.16) = exp(-0.16) * (exp(0.04) - 1) ≥ (1 - 0.16) * 0.04 > 0.033`.
      have h1 : (84 : ℝ) / 100 ≤ Real.exp (-16 * ((1 : ℝ) / 100)) := by
        linarith [Real.add_one_le_exp (-16 * ((1 : ℝ) / 100))]
      have h2 : (4 : ℝ) / 100 ≤ Real.exp (4 * ((1 : ℝ) / 100)) - 1 := by
        linarith [Real.add_one_le_exp (4 * ((1 : ℝ) / 100))]
      have hfac : Real.exp (-12 * ((1 : ℝ) / 100)) - Real.exp (-16 * ((1 : ℝ) / 100)) =
          Real.exp (-16 * ((1 : ℝ) / 100)) * (Real.exp (4 * ((1 : ℝ) / 100)) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; norm_num
      rw [hfac]
      nlinarith
    exact hLHS.trans hRHS
  exact hprob_le.trans hnum

/-- Two-anchor savings witness event for a nonedge `(x, y)` in `N_{Ho}(v)` and color `c`. -/
def witnessEvent (v x y : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  retains s x c ω ∧ retains s y c ω ∧
    ∀ z : OrdV s, s.Ho.Adj v z → z ≠ x → z ≠ y → rawOffer s ω z ≠ some c

/-- Lower bound on the two-anchor witness probability:
`Pr(witnessEvent s v x y c) ≥ (γ / n)² * exp (-16 γ)`. -/
lemma offerDist_probOf_witness_ge (hd : 50 ≤ s.d) {v x y : OrdV s}
    (hxy : x ≠ y) (hnonadj : ¬ s.Ho.Adj x y) (c : Fin (p.mainN s.q)) :
    (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ) ≤
      (offerDist s (by omega : 20 ≤ s.d)).probOf {ω | witnessEvent s v x y c ω} := by
  classical
  have hd20 : 20 ≤ s.d := by omega
  let Trest : Finset (OrdV s) := (Finset.univ.erase x).erase y
  let forb2 : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    forbiddenColors s x c z ∪ forbiddenColors s y c z ∪
      (if s.Ho.Adj v z then {c} else ∅)
  let otherEsc : Set (OfferSpace s) :=
    ⋂ z ∈ Trest, {ω : OfferSpace s | ∀ c' ∈ forb2 z, rawOffer s ω z ≠ some c'}
  let otherPref : Set (OfferSpace s) := {ω : OfferSpace s | twoAnchorPrefixOK s x y c ω}
  -- Step 1: Inclusion `{ω x = some (c, true)} ∩ {ω y = some (c, true)} ∩ (otherEsc ∩ otherPref) ⊆ witnessEvent`.
  have hsub :
      ({ω : OfferSpace s | ω x = some (c, true)} ∩
        ({ω : OfferSpace s | ω y = some (c, true)} ∩ (otherEsc ∩ otherPref))) ⊆
      {ω | witnessEvent s v x y c ω} := by
    rintro ω ⟨hx, hy, hesc, hpref⟩
    change ω x = some (c, true) at hx
    change ω y = some (c, true) at hy
    have hx_raw : rawOffer s ω x = some c := by simp [rawOffer, hx]
    have hy_raw : rawOffer s ω y = some c := by simp [rawOffer, hy]
    have hnot_forb_xy : c ∉ forbiddenColors s x c y := by
      simp only [forbiddenColors, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h => hnonadj h.1, ?_⟩
      rintro ⟨w, htx, hty⟩
      exact hxy (targetHead_injective_tail s c (htx.trans hty.symm))
    have hnot_forb_yx : c ∉ forbiddenColors s y c x := by
      simp only [forbiddenColors, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h => hnonadj h.1.symm, ?_⟩
      rintro ⟨w, hty, htx⟩
      exact hxy (targetHead_injective_tail s c (htx.trans hty.symm))
    have hesc_x : escapes s x c ω := by
      intro z hzx c' hc'
      by_cases hzy : z = y
      · subst hzy
        rw [hy_raw]
        intro hEq
        have hcc' : c = c' := Option.some.inj hEq
        exact hnot_forb_xy (hcc' ▸ hc')
      · have hzT : z ∈ Trest := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, Finset.mem_univ z⟩⟩
        have h1 := Set.mem_iInter₂.1 hesc z hzT
        exact h1 c' (Finset.mem_union_left _ (Finset.mem_union_left _ hc'))
    have hesc_y : escapes s y c ω := by
      intro z hzy c' hc'
      by_cases hzx : z = x
      · subst hzx
        rw [hx_raw]
        intro hEq
        have hcc' : c = c' := Option.some.inj hEq
        exact hnot_forb_yx (hcc' ▸ hc')
      · have hzT : z ∈ Trest := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, Finset.mem_univ z⟩⟩
        have h1 := Set.mem_iInter₂.1 hesc z hzT
        exact h1 c' (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
    have hboth_pref := twoAnchorPrefixOK_implies_both s hpref
    refine ⟨⟨⟨hx, hesc_x⟩, hboth_pref.1⟩, ⟨⟨hy, hesc_y⟩, hboth_pref.2⟩, ?_⟩
    intro z hzv hzx hzy
    have hzT : z ∈ Trest := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, Finset.mem_univ z⟩⟩
    have h1 := Set.mem_iInter₂.1 hesc z hzT
    have hcmem : c ∈ forb2 z := Finset.mem_union_right _ (by simp [hzv])
    exact h1 c hcmem
  -- Step 2: Factor the intersection by pairwise disjoint supports `{x}`, `{y}`, `Trest`.
  have hdep_x : EventDependsOn {ω : OfferSpace s | ω x = some (c, true)} {x} := by
    intro ω₁ ω₂ h; simp [h x (Finset.mem_singleton_self x)]
  have hdep_y : EventDependsOn {ω : OfferSpace s | ω y = some (c, true)} {y} := by
    intro ω₁ ω₂ h; simp [h y (Finset.mem_singleton_self y)]
  have hdep_esc : EventDependsOn otherEsc Trest := by
    have h1 : EventDependsOn otherEsc (Trest.biUnion fun z => ({z} : Finset (OrdV s))) :=
      eventDependsOn_biInter Trest _ (fun z => {z}) fun z _ ω₁ ω₂ h => by
        simp [rawOffer, h z (Finset.mem_singleton_self z)]
    have hbi : (Trest.biUnion fun z => ({z} : Finset (OrdV s))) = Trest := by ext z; simp
    rwa [hbi] at h1
  have hdep_rest : EventDependsOn (otherEsc ∩ otherPref) Trest := by
    have h1 := eventDependsOn_inter hdep_esc (twoAnchorPrefixOK_eventDependsOn s x y c)
    change EventDependsOn (otherEsc ∩ otherPref) (Trest ∪ Trest) at h1
    rwa [Finset.union_idempotent] at h1
  have hdisj_y_rest : Disjoint ({y} : Finset (OrdV s)) Trest :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase y _)
  have hdisj_x_yrest : Disjoint ({x} : Finset (OrdV s)) ({y} ∪ Trest) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
    push Not
    exact ⟨hxy, fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl⟩
  have hfactor :
      (offerDist s hd20).probOf
          ({ω : OfferSpace s | ω x = some (c, true)} ∩
            ({ω : OfferSpace s | ω y = some (c, true)} ∩ (otherEsc ∩ otherPref))) =
        (offerDist s hd20).probOf {ω | ω x = some (c, true)} *
        (offerDist s hd20).probOf {ω | ω y = some (c, true)} *
        (offerDist s hd20).probOf (otherEsc ∩ otherPref) := by
    unfold offerDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_x
      (eventDependsOn_inter hdep_y hdep_rest) hdisj_x_yrest]
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_y hdep_rest hdisj_y_rest]
    ring
  -- Step 3: Lower bound `Pr(otherEsc) ≥ exp (-6 γ)`.
  have hesc_ge : Real.exp (-6 * TCC4Params.γ) ≤ (offerDist s hd20).probOf otherEsc := by
    have hdisj_T : (Trest : Set (OrdV s)).PairwiseDisjoint (fun z => ({z} : Finset (OrdV s))) :=
      fun z₁ _ z₂ _ hne => Finset.disjoint_singleton.2 hne
    unfold offerDist
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ Trest _ (fun z => {z})
      (fun z _ ω₁ ω₂ h => by simp [rawOffer, h z (Finset.mem_singleton_self z)]) hdisj_T]
    have hprod_eq :
        (∏ z ∈ Trest, (prodDist (vertexOfferDist s hd20)).probOf
          {ω : OfferSpace s | ∀ c' ∈ forb2 z, rawOffer s ω z ≠ some c'}) =
        ∏ z ∈ Trest, (1 - ((forb2 z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) := by
      refine Finset.prod_congr rfl fun z _ => ?_
      have hc : {ω : OfferSpace s | ∀ c' ∈ forb2 z, rawOffer s ω z ≠ some c'} =
          ({ω : OfferSpace s | ∃ c' ∈ forb2 z, rawOffer s ω z = some c'})ᶜ := by
        ext ω; simp
      rw [hc, FinDist.probOf_compl]
      have hm := offerDist_probOf_rawOffer_mem s hd20 z (forb2 z)
      unfold offerDist at hm
      rw [hm]
    rw [hprod_eq]
    have hq51 : 51 ≤ s.q := by have := s.hq_lo; omega
    have hn_ge25 : (25 : ℝ) ≤ (p.mainN s.q : ℝ) := by
      have h1 := mainN_ge_half_q p s.q
      have h2 : (51 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq51
      linarith
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := by linarith
    have ha0 : ∀ z ∈ Trest, 0 ≤ ((forb2 z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
      fun z _ => by have := γ_pos; positivity
    have hcard_z : ∀ z : OrdV s, (forb2 z).card ≤ 5 := by
      intro z
      dsimp only [forb2]
      have h1 := Finset.card_union_le (forbiddenColors s x c z ∪ forbiddenColors s y c z)
        (if s.Ho.Adj v z then {c} else ∅)
      have h2 := Finset.card_union_le (forbiddenColors s x c z) (forbiddenColors s y c z)
      have h3 := card_forbiddenColors_le_two s x c z
      have h4 := card_forbiddenColors_le_two s y c z
      have h5 : (if s.Ho.Adj v z then ({c} : Finset (Fin (p.mainN s.q))) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      omega
    have ha1 : ∀ z ∈ Trest, ((forb2 z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤ (1 : ℝ) / 10 := by
      intro z _
      have h5 : ((forb2 z).card : ℝ) ≤ 5 := by exact_mod_cast hcard_z z
      rw [γ_eq]
      have hdiv : ((1 : ℝ) / 100) / (p.mainN s.q : ℝ) ≤ (1 : ℝ) / 2500 := by
        rw [div_le_iff₀ hn_pos]; linarith
      nlinarith
    have hsum_card : ∑ z ∈ Trest, (forb2 z).card ≤ 5 * s.d := by
      have hpt : ∀ z ∈ Trest, (forb2 z).card ≤
          (forbiddenColors s x c z).card + (forbiddenColors s y c z).card +
            if s.Ho.Adj v z then 1 else 0 := by
        intro z _
        dsimp only [forb2]
        have h1 := Finset.card_union_le (forbiddenColors s x c z ∪ forbiddenColors s y c z)
          (if s.Ho.Adj v z then {c} else ∅)
        have h2 := Finset.card_union_le (forbiddenColors s x c z) (forbiddenColors s y c z)
        have h3 : (if s.Ho.Adj v z then ({c} : Finset (Fin (p.mainN s.q))) else ∅).card =
            if s.Ho.Adj v z then 1 else 0 := by split_ifs <;> simp
        omega
      have hsub_x : Trest ⊆ Finset.univ.erase x := Finset.erase_subset y _
      have hsub_y : Trest ⊆ Finset.univ.erase y := by
        intro z hz; exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hz).1, Finset.mem_univ z⟩
      have hSx : ∑ z ∈ Trest, (forbiddenColors s x c z).card ≤ 2 * s.d :=
        (Finset.sum_le_sum_of_subset hsub_x).trans (sum_card_forbiddenColors_le s x c)
      have hSy : ∑ z ∈ Trest, (forbiddenColors s y c z).card ≤ 2 * s.d :=
        (Finset.sum_le_sum_of_subset hsub_y).trans (sum_card_forbiddenColors_le s y c)
      have hSv : ∑ z ∈ Trest, (if s.Ho.Adj v z then 1 else 0) ≤ s.d := by
        calc
          ∑ z ∈ Trest, (if s.Ho.Adj v z then 1 else 0) ≤
              ∑ z : OrdV s, (if s.Ho.Adj v z then 1 else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = (Finset.univ.filter fun z : OrdV s => s.Ho.Adj v z).card := by rw [Finset.card_filter]
          _ ≤ s.d := card_Ho_neighbors_le s v
      calc
        ∑ z ∈ Trest, (forb2 z).card ≤
            ∑ z ∈ Trest, ((forbiddenColors s x c z).card + (forbiddenColors s y c z).card +
              if s.Ho.Adj v z then 1 else 0) := Finset.sum_le_sum hpt
        _ = (∑ z ∈ Trest, (forbiddenColors s x c z).card) +
            (∑ z ∈ Trest, (forbiddenColors s y c z).card) +
            (∑ z ∈ Trest, if s.Ho.Adj v z then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 2 * s.d + 2 * s.d + s.d := by omega
        _ = 5 * s.d := by omega
    have hsum_le : ∑ z ∈ Trest, ((forb2 z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
        5 * p.Dstar * TCC4Params.γ := by
      rw [← Finset.sum_mul]
      have hcard_r : (∑ z ∈ Trest, ((forb2 z).card : ℝ)) ≤ 5 * (s.d : ℝ) := by
        exact_mod_cast hsum_card
      have hd_div := d_div_mainN_le_Dstar p s.hq_lo
      calc
        (∑ z ∈ Trest, ((forb2 z).card : ℝ)) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
            (5 * (s.d : ℝ)) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r (div_nonneg γ_pos.le hn_pos.le)
        _ = 5 * ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
        _ ≤ 5 * p.Dstar * TCC4Params.γ := by have := γ_pos; nlinarith
    have hD_le : p.Dstar ≤ (101 : ℝ) / 100 := by
      have h1 := Dstar_le_bound p
      have h2 : p.r ≤ (1 : ℝ) / (10 : ℝ) ^ 18 := by
        unfold TCC4Params.r; have hε := p.ε₀_le; norm_num at hε ⊢; linarith
      linarith
    have hexp_le : Real.exp (-6 * TCC4Params.γ) ≤
        Real.exp (-((10 : ℝ) / 9) * ∑ z ∈ Trest, ((forb2 z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) := by
      rw [Real.exp_le_exp]; have := γ_pos; nlinarith
    exact hexp_le.trans (exp_neg_ten_ninths_sum_le_prod_one_sub Trest ha0 ha1)
  -- Step 4: Subtract two-anchor prefix failure and combine with the two thinning factors.
  have hrest_ge :
      Real.exp (-6 * TCC4Params.γ) - (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ)) ≤
        (offerDist s hd20).probOf (otherEsc ∩ otherPref) := by
    have hdiff : (offerDist s hd20).probOf (otherEsc \ otherPref) ≤
        (offerDist s hd20).probOf otherPrefᶜ :=
      (offerDist s hd20).probOf_mono (fun ω h => h.2)
    have hadd := (offerDist s hd20).probOf_inter_add_sdiff otherEsc otherPref
    have hpref_fail := offerDist_probOf_not_twoAnchorPrefixOK_le s hd20 x y c
    have hc_eq : otherPrefᶜ = {ω : OfferSpace s | ¬ twoAnchorPrefixOK s x y c ω} := rfl
    rw [hc_eq] at hdiff
    linarith
  have hx_ge : (TCC4Params.γ / (p.mainN s.q : ℝ)) * TCC4Params.s ≤
      (offerDist s hd20).probOf {ω | ω x = some (c, true)} := by
    rw [offerDist_probOf_some_true s hd20 x c]
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    exact mul_le_mul_of_nonneg_left (thinProb_bounds s hd20 x c).1 (div_nonneg γ_pos.le hn_pos.le)
  have hy_ge : (TCC4Params.γ / (p.mainN s.q : ℝ)) * TCC4Params.s ≤
      (offerDist s hd20).probOf {ω | ω y = some (c, true)} := by
    rw [offerDist_probOf_some_true s hd20 y c]
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    exact mul_le_mul_of_nonneg_left (thinProb_bounds s hd20 y c).1 (div_nonneg γ_pos.le hn_pos.le)
  have hxy_prod :
      (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-6 * TCC4Params.γ) ≤
        (offerDist s hd20).probOf {ω | ω x = some (c, true)} *
        (offerDist s hd20).probOf {ω | ω y = some (c, true)} := by
    have hs2 : TCC4Params.s * TCC4Params.s = Real.exp (-6 * TCC4Params.γ) := by
      unfold TCC4Params.s; rw [← Real.exp_add]; congr 1; ring
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hnn : 0 ≤ (TCC4Params.γ / (p.mainN s.q : ℝ)) * TCC4Params.s :=
      mul_nonneg (div_nonneg γ_pos.le hn_pos.le) TCC4Params.s_pos.le
    calc
      (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-6 * TCC4Params.γ) =
          ((TCC4Params.γ / (p.mainN s.q : ℝ)) * TCC4Params.s) *
          ((TCC4Params.γ / (p.mainN s.q : ℝ)) * TCC4Params.s) := by rw [← hs2]; ring
      _ ≤ (offerDist s hd20).probOf {ω | ω x = some (c, true)} *
          (offerDist s hd20).probOf {ω | ω y = some (c, true)} :=
        mul_le_mul hx_ge hy_ge hnn ((offerDist s hd20).probOf_nonneg _)
  have hrest_pos : 0 ≤ Real.exp (-6 * TCC4Params.γ) - (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ)) := by
    have h1 : Real.exp (-12 * TCC4Params.γ) ≤ Real.exp (-6 * TCC4Params.γ) :=
      Real.exp_le_exp.2 (by linarith [γ_pos])
    linarith [Real.exp_pos (-16 * TCC4Params.γ)]
  have hcomb :
      Real.exp (-16 * TCC4Params.γ) ≤
        Real.exp (-6 * TCC4Params.γ) *
          (Real.exp (-6 * TCC4Params.γ) - (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ))) := by
    have h12 : Real.exp (-6 * TCC4Params.γ) * Real.exp (-6 * TCC4Params.γ) =
        Real.exp (-12 * TCC4Params.γ) := by rw [← Real.exp_add]; congr 1; ring
    have hle1 : Real.exp (-6 * TCC4Params.γ) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [γ_pos])
    have hdiff_nn : 0 ≤ Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ) := by
      have : Real.exp (-16 * TCC4Params.γ) ≤ Real.exp (-12 * TCC4Params.γ) :=
        Real.exp_le_exp.2 (by linarith [γ_pos])
      linarith
    calc
      Real.exp (-16 * TCC4Params.γ) =
          Real.exp (-12 * TCC4Params.γ) - 1 * (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ)) := by ring
      _ ≤ Real.exp (-12 * TCC4Params.γ) -
            Real.exp (-6 * TCC4Params.γ) * (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ)) := by
        nlinarith
      _ = Real.exp (-6 * TCC4Params.γ) *
            (Real.exp (-6 * TCC4Params.γ) - (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ))) := by
        rw [← h12]; ring
  calc
    (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ) ≤
        ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-6 * TCC4Params.γ)) *
          (Real.exp (-6 * TCC4Params.γ) - (Real.exp (-12 * TCC4Params.γ) - Real.exp (-16 * TCC4Params.γ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
    _ ≤ ((offerDist s hd20).probOf {ω | ω x = some (c, true)} *
          (offerDist s hd20).probOf {ω | ω y = some (c, true)}) *
          (offerDist s hd20).probOf (otherEsc ∩ otherPref) :=
      mul_le_mul hxy_prod hrest_ge hrest_pos
        (mul_nonneg ((offerDist s hd20).probOf_nonneg _) ((offerDist s hd20).probOf_nonneg _))
    _ = (offerDist s hd20).probOf
          ({ω : OfferSpace s | ω x = some (c, true)} ∩
            ({ω : OfferSpace s | ω y = some (c, true)} ∩ (otherEsc ∩ otherPref))) := hfactor.symm
    _ ≤ (offerDist s hd20).probOf {ω | witnessEvent s v x y c ω} := (offerDist s hd20).probOf_mono hsub

/-- Unified list-size expectation lower bound across ALL THREE branches of `SiteSetup.hpilot_gain`:
`E[|L_rem(v) ∩ Q_k|] ≥ (1 - g + σ + 10⁻⁶ ε₀) * binSize p s.q k`. -/
theorem expect_Lrem_inter_bin_ge (hd : 50 ≤ s.d) (v : OrdV s) (k : Fin p.B) :
    (1 - TCC4Params.g + p.σ + (1 : ℝ) / 1000000 * p.ε₀) * (binSize p s.q k : ℝ) ≤
      (offerDist s (by omega : 20 ≤ s.d)).expect
        (fun ω => (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ)) := by
  classical
  have hd20 : 20 ≤ s.d := by omega
  let nonedges : Finset (Sym2 (OrdV s)) :=
    Finset.univ.filter fun e : Sym2 (OrdV s) =>
      ¬ e.IsDiag ∧ e ∉ s.Ho.edgeSet ∧ ∀ u ∈ e, s.Ho.Adj v u
  let degv : ℕ := (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).card
  have hdeg_eq_any : ∀ (hF : Fintype (s.Ho.neighborSet v)),
      degv = @SimpleGraph.degree _ s.Ho v hF := by
    intro hF
    have h1 : degv = (s.Ho.neighborFinset v).card := by
      dsimp only [degv]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, SimpleGraph.card_neighborFinset_eq_degree]
  have hnonedges_eq_any : ∀ (hD : DecidableRel s.Ho.Adj),
      nonedges.card = @neighborhoodNonedgeCount _ _ _ s.Ho hD v := by
    intro hD
    have h1 : nonedges.card = @neighborhoodNonedgeCount _ _ _ s.Ho (Classical.decRel _) v := by
      dsimp only [nonedges]; unfold neighborhoodNonedgeCount
      congr 1
    exact h1.trans (neighborhoodNonedgeCount_subsingleton_eq s.Ho _ hD v)
  -- For each unordered nonedge `e ∈ nonedges`, pick a canonical ordered representative `(x, y)`.
  let pairWit : Sym2 (OrdV s) → Fin (p.mainN s.q) → Set (OfferSpace s) := fun e c =>
    {ω : OfferSpace s | ∃ x y : OrdV s, e = s(x, y) ∧ x ≠ y ∧ witnessEvent s v x y c ω}
  -- Pairwise disjointness across distinct `e₁ ≠ e₂ ∈ nonedges`.
  have hdisj_pair : ∀ (c : Fin (p.mainN s.q)) (e₁ e₂ : Sym2 (OrdV s)),
      e₁ ∈ nonedges → e₂ ∈ nonedges → e₁ ≠ e₂ → Disjoint (pairWit e₁ c) (pairWit e₂ c) := by
    intro c e₁ e₂ he₁ he₂ hne
    rw [Set.disjoint_left]
    rintro ω ⟨x₁, y₁, rfl, hxy₁, hw₁⟩ ⟨x₂, y₂, rfl, hxy₂, hw₂⟩
    have hx1v : s.Ho.Adj v x₁ := (Finset.mem_filter.1 he₁).2.2.2 x₁ (Sym2.mem_mk_left _ _)
    have hy1v : s.Ho.Adj v y₁ := (Finset.mem_filter.1 he₁).2.2.2 y₁ (Sym2.mem_mk_right _ _)
    have hx1_raw : rawOffer s ω x₁ = some c := by simp [rawOffer, hw₁.1.1.1]
    have hy1_raw : rawOffer s ω y₁ = some c := by simp [rawOffer, hw₁.2.1.1.1]
    have hx1_in : x₁ = x₂ ∨ x₁ = y₂ := by
      by_contra hnot; push Not at hnot
      exact hw₂.2.2 x₁ hx1v hnot.1 hnot.2 hx1_raw
    have hy1_in : y₁ = x₂ ∨ y₁ = y₂ := by
      by_contra hnot; push Not at hnot
      exact hw₂.2.2 y₁ hy1v hnot.1 hnot.2 hy1_raw
    rcases hx1_in with rfl | rfl <;> rcases hy1_in with rfl | rfl
    · exact hxy₁ rfl
    · exact hne rfl
    · exact hne Sym2.eq_swap
    · exact hxy₁ rfl
  -- Pointwise lower bound for each color `c ∈ colorBin p s.q k`.
  have hpt_color : ∀ (ω : OfferSpace s) (c : Fin (p.mainN s.q)),
      1 - (∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
            FinDist.ind {ω' | preRetains s u c ω'} ω) +
          (∑ e ∈ nonedges, FinDist.ind (pairWit e c) ω) ≤
        FinDist.ind {ω' | c ∈ LremSet s ω' v} ω := by
    intro ω c
    set Npre : ℝ := ∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
      FinDist.ind {ω' | preRetains s u c ω'} ω
    set Wsum : ℝ := ∑ e ∈ nonedges, FinDist.ind (pairWit e c) ω
    have hW_le_one : Wsum ≤ 1 := by
      by_cases hex : ∃ e₀ ∈ nonedges, ω ∈ pairWit e₀ c
      · rcases hex with ⟨e₀, he₀, hmem₀⟩
        have hsum_eq : Wsum = FinDist.ind (pairWit e₀ c) ω := by
          dsimp [Wsum]
          rw [Finset.sum_eq_single e₀]
          · intro e he hne
            have hnot : ω ∉ pairWit e c := fun hm =>
              Set.disjoint_left.1 (hdisj_pair c e e₀ he he₀ hne) hm hmem₀
            exact FinDist.ind_apply_notMem hnot
          · intro hnot; exact absurd he₀ hnot
        rw [hsum_eq, FinDist.ind_apply_mem hmem₀]
      · push Not at hex
        have hzero : Wsum = 0 := Finset.sum_eq_zero fun e he => FinDist.ind_apply_notMem (hex e he)
        linarith
    have hNpre_nn : 0 ≤ Npre := Finset.sum_nonneg fun _ _ => FinDist.ind_nonneg _ _
    by_cases hcL : c ∈ LremSet s ω v
    · rw [FinDist.ind_apply_mem (A := {ω' : OfferSpace s | c ∈ LremSet s ω' v}) hcL]
      have hW0 : Wsum = 0 := by
        refine Finset.sum_eq_zero fun e he => FinDist.ind_apply_notMem ?_
        rintro ⟨x, y, rfl, _, hw⟩
        have hxv : s.Ho.Adj v x := (Finset.mem_filter.1 he).2.2.2 x (Sym2.mem_mk_left _ _)
        have hfx : fPilot s ω x = some c := (fPilot_eq_some_iff s ω x c).2 hw.1
        have hno := (Finset.mem_filter.1 hcL).2 x hxv
        exact hno hfx
      linarith
    · rw [FinDist.ind_apply_notMem (A := {ω' : OfferSpace s | c ∈ LremSet s ω' v}) hcL]
      by_cases hex : ∃ e₀ ∈ nonedges, ω ∈ pairWit e₀ c
      · rcases hex with ⟨e₀, he₀, x, y, rfl, hxy, hw⟩
        have hxv : x ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ x,
            (Finset.mem_filter.1 he₀).2.2.2 x (Sym2.mem_mk_left _ _)⟩
        have hyv : y ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ y,
            (Finset.mem_filter.1 he₀).2.2.2 y (Sym2.mem_mk_right _ _)⟩
        have hpair_sub : ({x, y} : Finset (OrdV s)) ⊆
            Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u) := by
          intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu'
          · exact hxv
          · rw [Finset.mem_singleton.1 hu']; exact hyv
        have hNpre_ge2 : 2 ≤ Npre := by
          calc
            (2 : ℝ) = FinDist.ind {ω' | preRetains s x c ω'} ω +
                FinDist.ind {ω' | preRetains s y c ω'} ω := by
              rw [FinDist.ind_apply_mem (A := {ω' : OfferSpace s | preRetains s x c ω'}) hw.1.1,
                FinDist.ind_apply_mem (A := {ω' : OfferSpace s | preRetains s y c ω'}) hw.2.1.1]
              norm_num
            _ = ∑ u ∈ ({x, y} : Finset (OrdV s)), FinDist.ind {ω' | preRetains s u c ω'} ω := by
              rw [Finset.sum_pair hxy]
            _ ≤ Npre :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ => FinDist.ind_nonneg _ _
        linarith
      · push Not at hex
        have hW0 : Wsum = 0 := Finset.sum_eq_zero fun e he => FinDist.ind_apply_notMem (hex e he)
        have hnotL := hcL
        simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Classical.not_not] at hnotL
        rcases hnotL with ⟨u, huv, hfu⟩
        have hru := (fPilot_eq_some_iff s ω u c).1 hfu
        have hu_mem : u ∈ Finset.univ.filter (fun u' : OrdV s => s.Ho.Adj v u') :=
          Finset.mem_filter.2 ⟨Finset.mem_univ u, huv⟩
        have hNpre_ge1 : 1 ≤ Npre := by
          calc
            (1 : ℝ) = FinDist.ind {ω' | preRetains s u c ω'} ω :=
              (FinDist.ind_apply_mem (A := {ω' : OfferSpace s | preRetains s u c ω'}) hru.1).symm
            _ ≤ Npre := Finset.single_le_sum
              (f := fun u' => FinDist.ind {ω' : OfferSpace s | preRetains s u' c ω'} ω)
              (fun _ _ => FinDist.ind_nonneg _ _) hu_mem
        linarith
  -- Expectation lower bound per color `c`:
  -- `Pr(c ∈ L_rem v) ≥ 1 - degv * (g / n) + |nonedges| * (γ / n)^2 * exp(-16 γ)`.
  have hprob_color : ∀ c : Fin (p.mainN s.q),
      1 - (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) +
          (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) ≤
        (offerDist s hd20).probOf {ω | c ∈ LremSet s ω v} := by
    intro c
    have hexp_mono := (offerDist s hd20).expect_mono fun ω => hpt_color ω c
    rw [FinDist.expect_ind, FinDist.expect_add, FinDist.expect_sub, FinDist.expect_const,
      FinDist.expect_sum, FinDist.expect_sum] at hexp_mono
    have hsum1 :
        (∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          (offerDist s hd20).expect (FinDist.ind {ω' | preRetains s u c ω'})) =
        (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) := by
      have hterm : ∀ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          (offerDist s hd20).expect (FinDist.ind {ω' | preRetains s u c ω'}) =
            TCC4Params.g / (p.mainN s.q : ℝ) := fun u _ => by
        rw [FinDist.expect_ind, offerDist_probOf_preRetains s hd20 u c]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsum2 :
        (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) ≤
        ∑ e ∈ nonedges, (offerDist s hd20).expect (FinDist.ind (pairWit e c)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he => ?_
      rw [FinDist.expect_ind]
      have hspec := (Finset.mem_filter.1 he).2
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hspec.1
        have hnonadj : ¬ s.Ho.Adj x y := fun hadj => hspec.2.1 (s.Ho.mem_edgeSet.2 hadj)
        have hsub : {ω | witnessEvent s v x y c ω} ⊆ pairWit s(x, y) c :=
          fun ω hw => ⟨x, y, rfl, hxy, hw⟩
        exact (offerDist_probOf_witness_ge s hd hxy hnonadj c).trans
          ((offerDist s hd20).probOf_mono hsub)
    linarith
  -- Sum over `c ∈ colorBin p s.q k`.
  have hsum_bin :
      (1 - (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) +
          (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ))) *
        (binSize p s.q k : ℝ) ≤
      (offerDist s hd20).expect (fun ω => (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ)) := by
    have hcard_eq : ∀ ω : OfferSpace s,
        (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ) =
          ∑ c ∈ colorBin p s.q k, FinDist.ind {ω' | c ∈ LremSet s ω' v} ω := by
      intro ω
      have hfilt : LremSet s ω v ∩ colorBin p s.q k =
          (colorBin p s.q k).filter fun c => c ∈ LremSet s ω v := by
        ext c; simp [and_comm]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ LremSet s ω v <;> simp [hc]
    have hfun : (fun ω => (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ)) =
        fun ω => ∑ c ∈ colorBin p s.q k, FinDist.ind {ω' | c ∈ LremSet s ω' v} ω :=
      funext hcard_eq
    rw [hfun, FinDist.expect_sum]
    calc
      (1 - (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) +
          (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ))) *
          (binSize p s.q k : ℝ) =
        ∑ _c ∈ colorBin p s.q k,
          (1 - (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) +
            (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ))) := by
        unfold binSize; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ colorBin p s.q k, (offerDist s hd20).expect (FinDist.ind {ω' | c ∈ LremSet s ω' v}) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [FinDist.expect_ind]
        exact hprob_color c
  -- Finish by verifying the coefficient exceeds `1 - g + σ + 10⁻⁶ ε₀` in all 3 branches of `s.hpilot_gain`.
  have hcoef :
      1 - TCC4Params.g + p.σ + (1 : ℝ) / 1000000 * p.ε₀ ≤
        1 - (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) +
            (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) := by
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hnon_nn : 0 ≤ (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have hD_sub : p.Dstar - 1 ≤ 2 * p.r := Dstar_sub_one_le p
    have hr_eq : p.r = p.ε₀ / (10 : ℝ) ^ 8 := rfl
    have hσ_eq : p.σ = (22 : ℝ) / 1000000 * p.ε₀ := rfl
    have hε0_pos := p.ε₀_pos
    have hε0_le := p.ε₀_le
    have hg_lo := g_gt_0096
    have hg_hi := g_lt_01
    have hdeg_le_d : (degv : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast card_Ho_neighbors_le s v
    have hgain := s.hpilot_gain v
    rcases hgain with hdeg_branch | hne_branch | hsur_branch
    · -- Branch 1: `deg_{Ho}(v) ≤ (1 - 0.199 ε₀) * d`.
      have hdeg_b : (degv : ℝ) ≤ (1 - (199 : ℝ) / 1000 * p.ε₀) * (s.d : ℝ) := by
        rw [hdeg_eq_any _]; exact hdeg_branch
      have hdeg_term :
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤
          (1 - (199 : ℝ) / 1000 * p.ε₀) * p.Dstar * TCC4Params.g := by
        have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := d_div_mainN_le_Dstar p s.hq_lo
        calc
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤
            ((1 - (199 : ℝ) / 1000 * p.ε₀) * (s.d : ℝ)) * (TCC4Params.g / (p.mainN s.q : ℝ)) :=
            mul_le_mul_of_nonneg_right hdeg_b (div_nonneg TCC4Params.g_pos.le hn_pos.le)
          _ = (1 - (199 : ℝ) / 1000 * p.ε₀) * ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.g := by ring
          _ ≤ (1 - (199 : ℝ) / 1000 * p.ε₀) * p.Dstar * TCC4Params.g := by
            have h1 : 0 ≤ 1 - (199 : ℝ) / 1000 * p.ε₀ := by norm_num at hε0_le; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn h1) TCC4Params.g_pos.le
      have hD_le1 : p.Dstar ≤ 1 + 2 * (p.ε₀ / (10 : ℝ) ^ 8) := by rw [← hr_eq]; exact Dstar_le_bound p
      have hprod_le : (1 - (199 : ℝ) / 1000 * p.ε₀) * p.Dstar ≤ 1 - (198 : ℝ) / 1000 * p.ε₀ := by
        have hD_gt := p.Dstar_gt_one
        norm_num at hε0_le
        nlinarith
      rw [hσ_eq]
      nlinarith
    · -- Branch 2: `0.298 ε₀ * n^2 ≤ neighborhoodNonedgeCount Ho v`.
      have hdeg_term :
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤ p.Dstar * TCC4Params.g := by
        have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := d_div_mainN_le_Dstar p s.hq_lo
        calc
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤
            (s.d : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) :=
            mul_le_mul_of_nonneg_right hdeg_le_d (div_nonneg TCC4Params.g_pos.le hn_pos.le)
          _ = ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.g := by ring
          _ ≤ p.Dstar * TCC4Params.g := mul_le_mul_of_nonneg_right hdn TCC4Params.g_pos.le
      have hne_ge : (298 : ℝ) / 1000 * p.ε₀ * (p.mainN s.q : ℝ) ^ 2 ≤ (nonedges.card : ℝ) := by
        rw [hnonedges_eq_any _]; exact hne_branch
      have hexp_ge : (84 : ℝ) / 100 ≤ Real.exp (-16 * TCC4Params.γ) := by
        rw [γ_eq]
        linarith [Real.add_one_le_exp (-16 * ((1 : ℝ) / 100))]
      have hsave_ge :
          (298 : ℝ) / 1000 * p.ε₀ * TCC4Params.γ ^ 2 * ((84 : ℝ) / 100) ≤
            (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) := by
        have hcancel :
            ((298 : ℝ) / 1000 * p.ε₀ * (p.mainN s.q : ℝ) ^ 2) *
              ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) =
            (298 : ℝ) / 1000 * p.ε₀ * TCC4Params.γ ^ 2 * Real.exp (-16 * TCC4Params.γ) := by
          field_simp [hn_pos.ne']
        calc
          (298 : ℝ) / 1000 * p.ε₀ * TCC4Params.γ ^ 2 * ((84 : ℝ) / 100) ≤
              (298 : ℝ) / 1000 * p.ε₀ * TCC4Params.γ ^ 2 * Real.exp (-16 * TCC4Params.γ) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
          _ = ((298 : ℝ) / 1000 * p.ε₀ * (p.mainN s.q : ℝ) ^ 2) *
              ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) := hcancel.symm
          _ ≤ (nonedges.card : ℝ) * ((TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 * Real.exp (-16 * TCC4Params.γ)) :=
            mul_le_mul_of_nonneg_right hne_ge (by positivity)
      rw [γ_eq] at hsave_ge ⊢
      rw [hσ_eq]
      rw [hr_eq] at hD_sub
      nlinarith
    · -- Branch 3: `2 * p.σ ≤ g * (1 - p.Dstar * d / q)`.
      have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar * ((s.d : ℝ) / (s.q : ℝ)) :=
        d_div_mainN_le_Dstar_mul p (by have := s.hq_lo; omega)
      have hdeg_term :
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤
          p.Dstar * (s.d : ℝ) / (s.q : ℝ) * TCC4Params.g := by
        calc
          (degv : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) ≤
            (s.d : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) :=
            mul_le_mul_of_nonneg_right hdeg_le_d (div_nonneg TCC4Params.g_pos.le hn_pos.le)
          _ = ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.g := by ring
          _ ≤ (p.Dstar * ((s.d : ℝ) / (s.q : ℝ))) * TCC4Params.g :=
            mul_le_mul_of_nonneg_right hdn TCC4Params.g_pos.le
          _ = p.Dstar * (s.d : ℝ) / (s.q : ℝ) * TCC4Params.g := by ring
      have hσ_gt : (1 : ℝ) / 1000000 * p.ε₀ ≤ p.σ := by rw [hσ_eq]; linarith
      nlinarith
  exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hsum_bin

end TwoAnchorSavings

end TCC4.M2
