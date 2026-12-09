module

public import TCC4.M2_ConcentrationAndPilot.PilotConcentration

@[expose] public section

/-!
# Step-1 Raw-Offer Concentration & Exponential Joint-Bound Tails (`Raw-1`..`Raw-5`)

Proves the 5 raw-offer tail bounds (`≤ 1 / q^100` for `d₀ ≤ s.d`) required for Step-1 LLL,
together with the reusable cut-edge injection lemma `sum_card_block_sends_le`:
- `probOf_bad_pilot_bin_mass_le` (`Raw-1`, via `chernoff_upper_rpow_le`)
- `probOf_bad_small_pilot_light_tiny_le` (`Raw-2`, via `exp_joint_prefix_tail`)
- `probOf_raw_col_mass_ge_le` & `probOf_bad_pilot_large_col_mass_le` (`Raw-3`, via `chernoff_upper_rpow_le`)
- `probOf_bad_large_prod_le` (`Raw-4`, via `efron_stein_local_concentration 10` on `Y_raw`)
- `probOf_bad_cut_traffic_le` (`Raw-5`, via `sum_card_block_sends_le` + `exp_joint_cut_traffic_mgf`)
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4 TCC4.ProbTools

section Helpers

/-- Joint probability of independent single-vertex raw offers equals `(γ / n)^|T|`. -/
lemma offerDist_probOf_biInter_rawOffer {p : TCC4Params} (s : SiteSetup p) (hd : 20 ≤ s.d)
    (T : Finset (OrdV s)) (col : OrdV s → Fin (p.mainN s.q)) :
    (offerDist s hd).probOf (⋂ u ∈ T, {ω : OfferSpace s | rawOffer s ω u = some (col u)}) =
      (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ T.card := by
  classical
  have hfac := prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
    (vertexOfferDist s hd) T (fun u => {ω : OfferSpace s | rawOffer s ω u = some (col u)})
    (fun u => {u})
    (fun u _ ω₁ ω₂ hEq => by
      simp only [Set.mem_ofPred_eq, rawOffer, hEq u (Finset.mem_singleton_self u)])
    (fun u₁ _ u₂ _ hne => Finset.disjoint_singleton.2 hne)
  change (prodDist (vertexOfferDist s hd)).probOf _ = _
  rw [hfac]
  calc
    ∏ u ∈ T, (offerDist s hd).probOf {ω : OfferSpace s | rawOffer s ω u = some (col u)} =
        ∏ _u ∈ T, (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
      Finset.prod_congr rfl fun u _ => offerDist_probOf_rawOffer_eq s hd u (col u)
    _ = (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ T.card := Finset.prod_const _

/-- Scaled super-polynomial decay: `(1/2)^(c * (log q)^2)` beats any `A * q^k`. -/
lemma exists_half_rpow_c_log_sq_beats_poly {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (k : ℕ) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      A * (q : ℝ) ^ k * ((1 / 2 : ℝ) ^ (c * (Real.log (q : ℝ)) ^ 2)) ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L0 : ℝ := (max (Real.log A) 0 + (k : ℝ) + 1) / (c * Real.log 2)
  let Q₀ : ℕ := max 3 (Nat.ceil (Real.exp (max L0 1)) + 1)
  refine ⟨Q₀, le_max_left _ _, fun q hq => ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_ge : max L0 1 ≤ Real.log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le hq_pos]
    have h1 : (Nat.ceil (Real.exp (max L0 1)) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (le_trans (by omega : Nat.ceil (Real.exp (max L0 1)) ≤
        Nat.ceil (Real.exp (max L0 1)) + 1) (le_trans (le_max_right _ _) hq))
    exact (Nat.le_ceil _).trans h1
  have hL0_le : L0 ≤ Real.log (q : ℝ) := (le_max_left _ _).trans hlog_ge
  have h1_le : 1 ≤ Real.log (q : ℝ) := (le_max_right _ _).trans hlog_ge
  have hrpow : ((1 / 2 : ℝ) ^ (c * (Real.log (q : ℝ)) ^ 2)) =
      Real.exp (-(c * Real.log 2) * (Real.log (q : ℝ)) ^ 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  rw [hrpow]
  have hAq_pos : 0 < A * (q : ℝ) ^ k := mul_pos hA (pow_pos hq_pos k)
  have hlog_lhs : Real.log (A * (q : ℝ) ^ k) = Real.log A + (k : ℝ) * Real.log (q : ℝ) := by
    rw [Real.log_mul hA.ne' (pow_ne_zero k hq_pos.ne'), Real.log_pow]
  have hmain : Real.log A + (k : ℝ) * Real.log (q : ℝ) ≤
      (c * Real.log 2) * (Real.log (q : ℝ)) ^ 2 := by
    have h1 : Real.log A ≤ max (Real.log A) 0 := le_max_left _ _
    have h2 : max (Real.log A) 0 ≤ max (Real.log A) 0 * Real.log (q : ℝ) := by
      nlinarith [le_max_right (Real.log A) 0, h1_le]
    have h3 : max (Real.log A) 0 + (k : ℝ) + 1 ≤ (c * Real.log 2) * Real.log (q : ℝ) := by
      dsimp [L0] at hL0_le
      have := (div_le_iff₀ (mul_pos hc hlog2_pos)).1 hL0_le
      linarith
    nlinarith
  have hle_exp : A * (q : ℝ) ^ k ≤ Real.exp ((c * Real.log 2) * (Real.log (q : ℝ)) ^ 2) := by
    rw [← Real.exp_log hAq_pos, hlog_lhs]
    exact Real.exp_le_exp.2 hmain
  have hneg : Real.exp (-(c * Real.log 2) * (Real.log (q : ℝ)) ^ 2) =
      (Real.exp ((c * Real.log 2) * (Real.log (q : ℝ)) ^ 2))⁻¹ := by
    rw [← Real.exp_neg, neg_mul]
  rw [hneg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hle_exp

/-- Linear exponential decay: `(1/2)^(c * q)` beats any `A * q^k`. -/
lemma exists_half_rpow_linear_beats_poly {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (k : ℕ) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      A * (q : ℝ) ^ k * ((1 / 2 : ℝ) ^ (c * (q : ℝ))) ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Q₀, hQ₀, hbound⟩ :=
    exists_exp_div_log_sq_beats_poly (c := c * Real.log 2) (A := A) (mul_pos hc hlog2_pos) hA k
  refine ⟨Q₀, hQ₀, fun q hq => ?_⟩
  have hq3 : 3 ≤ q := le_trans hQ₀ hq
  have hlog1 : 1 ≤ Real.log (q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_ge1 : 1 ≤ (Real.log (q : ℝ)) ^ 2 := one_le_pow₀ hlog1
  have hrpow : ((1 / 2 : ℝ) ^ (c * (q : ℝ))) = Real.exp (-(c * Real.log 2) * (q : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  rw [hrpow]
  have hexp_le : Real.exp (-(c * Real.log 2) * (q : ℝ)) ≤
      Real.exp (-(c * Real.log 2) * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have hpos : 0 ≤ (c * Real.log 2) * (q : ℝ) := by positivity
    have hdiv : (c * Real.log 2) * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 ≤ (c * Real.log 2) * (q : ℝ) :=
      div_le_self hpos hlog2_ge1
    have hneg_eq : -(c * Real.log 2) * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 =
        -((c * Real.log 2) * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) := by ring
    rw [hneg_eq]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ A * (q : ℝ) ^ k by positivity)
  exact h1.trans (hbound q hq)

/-- Cut-edge injection: total pairs `(u, c)` sending from an ordinary vertex `u` into `blockVerts i`
is at most `s.cutRatio i * q^2` (reused in both Step-1 cut traffic and Step-2 `hcut_layout_E`). -/
lemma sum_card_block_sends_le {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks) :
    ((∑ u : OrdV s, ((Finset.univ : Finset (Fin (p.mainN s.q))).filter fun c =>
      ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      s.cutRatio i * (s.q : ℝ) ^ 2 := by
  classical
  let P : Finset (OrdV s × Fin (p.mainN s.q)) :=
    Finset.univ.filter fun uc => ∃ w ∈ s.blockVerts i, s.targetHead uc.1 uc.2 = .inl w
  let E_cut : Finset (Sym2 (Fin s.N)) :=
    s.G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ s.blockVerts i) ∧ (∃ v ∈ e, v ∉ s.blockVerts i)
  have hsum_eq : (∑ u : OrdV s, ((Finset.univ : Finset (Fin (p.mainN s.q))).filter fun c =>
      ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card) = P.card := by
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type', ← Finset.card_filter]
  have hhead_adj : ∀ (u : OrdV s) (c : Fin (p.mainN s.q)) (w : Fin s.N),
      s.targetHead u c = .inl w → s.G.Adj u.1 w := by
    intro u c w ht
    have hr : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
      unfold SiteSetup.targetHead at ht
      cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
      | none => simp [hrh] at ht
      | some w' => simp [hrh] at ht; exact congrArg some ht
    exact ((realHead_eq_some_iff s).1 hr).1
  have hinj : P.card ≤ E_cut.card := by
    refine Finset.card_le_card_of_injOn
      (fun uc => if h : ∃ w ∈ s.blockVerts i, s.targetHead uc.1 uc.2 = .inl w
        then s(uc.1.1, Classical.choose h) else s(uc.1.1, uc.1.1)) ?_ ?_
    · intro uc huc
      have hex : ∃ w ∈ s.blockVerts i, s.targetHead uc.1 uc.2 = .inl w :=
        (Finset.mem_filter.1 huc).2
      have hspec := Classical.choose_spec hex
      simp only [Finset.mem_coe, dite_eq_left hex, E_cut, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset]
      refine ⟨s.G.mem_edgeSet.2 (hhead_adj uc.1 uc.2 _ hspec.2),
        ⟨Classical.choose hex, Sym2.mem_mk_right _ _, hspec.1⟩,
        ⟨uc.1.1, Sym2.mem_mk_left _ _, Finset.disjoint_left.1 (s.hS_disj i) uc.1.2⟩⟩
    · intro uc₁ huc₁ uc₂ huc₂ hEq
      have hex₁ : ∃ w ∈ s.blockVerts i, s.targetHead uc₁.1 uc₁.2 = .inl w :=
        (Finset.mem_filter.1 huc₁).2
      have hex₂ : ∃ w ∈ s.blockVerts i, s.targetHead uc₂.1 uc₂.2 = .inl w :=
        (Finset.mem_filter.1 huc₂).2
      simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
      have hw₁ := (Classical.choose_spec hex₁).1
      have hw₂ := (Classical.choose_spec hex₂).1
      have hu₁_not : uc₁.1.1 ∉ s.blockVerts i := Finset.disjoint_left.1 (s.hS_disj i) uc₁.1.2
      rcases Sym2.eq_iff.1 hEq with ⟨hu, hw⟩ | ⟨huw, _⟩
      · have hu_sub : uc₁.1 = uc₂.1 := Subtype.ext hu
        have ht₁ : s.targetHead uc₁.1 uc₁.2 = .inl (Classical.choose hex₁) := (Classical.choose_spec hex₁).2
        have ht₂ : s.targetHead uc₂.1 uc₂.2 = .inl (Classical.choose hex₂) := (Classical.choose_spec hex₂).2
        have ht₃ : s.targetHead uc₁.1 uc₂.2 = s.targetHead uc₂.1 uc₂.2 :=
          congrArg (fun u => s.targetHead u uc₂.2) hu_sub
        have htEq : s.targetHead uc₁.1 uc₁.2 = s.targetHead uc₁.1 uc₂.2 :=
          ht₁.trans ((congrArg Sum.inl hw).trans (ht₂.symm.trans ht₃.symm))
        have hc : uc₁.2 = uc₂.2 := targetHead_injective_color s uc₁.1 htEq
        exact Prod.ext hu_sub hc
      · exact absurd (huw ▸ hw₂) hu₁_not
  have hcast : (P.card : ℝ) ≤ (E_cut.card : ℝ) := by exact_mod_cast hinj
  rw [hsum_eq]
  exact hcast.trans (s.hcut_edges i)

/-- Every ordinary vertex has `s.blockWeight i (.inl u) ≤ 1`. -/
lemma ord_blockWeight_le_one {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks) (u : OrdV s) :
    s.blockWeight i (.inl u) ≤ 1 := by
  have h1 : s.blockWeight i (.inl u) ≤ ∑ j : Fin s.numBlocks, s.blockWeight j (.inl u) :=
    Finset.single_le_sum (fun j _ => s.hweight_nonneg j (.inl u)) (Finset.mem_univ i)
  exact h1.trans (s.hweight_sum_blocks (.inl u))

/-- Total ordinary block weight for block `i` is at most `s.cutRatio i * q`. -/
lemma sum_ord_blockWeight_le {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks) :
    ∑ u : OrdV s, s.blockWeight i (.inl u) ≤ s.cutRatio i * (s.q : ℝ) := by
  have h1 : ∑ u : OrdV s, s.blockWeight i (.inl u) ≤ ∑ x : s.Site, s.blockWeight i x := by
    rw [Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ e : Fin s.numEarly, s.blockWeight i (.inr e) :=
      Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)
    linarith
  exact h1.trans (s.hweight_sum_sites i)

end Helpers

section RawTails

/-- **Raw-1 (`hpilot_bin_mass`)**: Raw-offer block weight in bin `Q_k` exceeds
`1.01 * D_* * M_i * m_k` with probability `≤ 1 / q^100`. -/
theorem probOf_bad_pilot_bin_mass_le (p : TCC4Params) :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (i : Fin s.numBlocks) (k : Fin p.B),
        (offerDist s hd20).probOf
          {ω | (101 : ℝ) / 100 * p.Dstar *
              (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
              (binSize p s.q k : ℝ) <
            ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
              ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c),
              s.blockWeight i (.inl u)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  have hK_pos : 0 < p.K := p.K_pos
  have hκ_pos : 0 < TCC4Params.κ := κ_pos
  have hm_pos : 0 < min TCC4Params.κ p.K := lt_min hκ_pos hK_pos
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  let c₀ : ℝ := min TCC4Params.κ p.K / (4 * (p.B : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨Q₁, hQ₁, hdec⟩ := exists_half_rpow_linear_beats_poly hc₀_pos zero_lt_one 100
  let Q₂ : ℕ := max 20 (max Q₁ (4 * p.B + 4))
  refine ⟨Q₂, le_max_left _ _, ?_⟩
  intro s hd hd20 i k
  have hq_ge1 : Q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq_geB : 4 * p.B + 4 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by have := s.hq_lo; omega
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos)
  let M_i : ℝ := if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K
  have hcut_le_Mi : s.cutRatio i ≤ M_i := by
    dsimp [M_i]; split_ifs
    · exact le_rfl
    · exact s.hcut_le i
  have hMi_ge : min TCC4Params.κ p.K ≤ M_i := by
    dsimp [M_i]; split_ifs with h
    · exact (min_le_left _ _).trans h
    · exact min_le_right _ _
  have hMi_pos : 0 < M_i := lt_of_lt_of_le hm_pos hMi_ge
  have hmk_ge : (s.q : ℝ) / (4 * (p.B : ℝ)) ≤ (binSize p s.q k : ℝ) := by
    have h1 := binSize_ge_real p s.q k
    have h2 := mainN_ge_real p s.q
    have hr := p.r_lt_half
    have hq4B : 4 * (p.B : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 4 * p.B ≤ s.q)
    have hn_ge : (s.q : ℝ) / 2 ≤ (p.mainN s.q : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
    have hdiv : (s.q : ℝ) / (2 * (p.B : ℝ)) ≤ (p.mainN s.q : ℝ) / (p.B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hB_pos]; nlinarith
    have h1_le : (1 : ℝ) ≤ (s.q : ℝ) / (4 * (p.B : ℝ)) := by
      rw [one_le_div (by positivity)]; exact hq4B
    have htwice : (s.q : ℝ) / (2 * (p.B : ℝ)) = 2 * ((s.q : ℝ) / (4 * (p.B : ℝ))) := by ring
    linarith
  have hmk_pos : (0 : ℝ) < (binSize p s.q k : ℝ) :=
    lt_of_lt_of_le (by positivity) hmk_ge
  let S_i : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
  let X : OrdV s → OfferSpace s → ℝ := fun u ω =>
    if ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c then s.blockWeight i (.inl u) else 0
  have hind : MutuallyIndepVars (offerDist s hd20) S_i X :=
    offerDist_mutuallyIndep_coords s hd20 S_i (fun u a =>
      if ∃ c ∈ colorBin p s.q k, Option.map Prod.fst a = some c then s.blockWeight i (.inl u) else 0)
  have hsum_eq : ∀ ω,
      (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c), s.blockWeight i (.inl u)) =
      ∑ u ∈ S_i, X u ω := by
    intro ω
    have h1 : (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c), s.blockWeight i (.inl u)) =
        ∑ u : OrdV s, X u ω := by
      rw [Finset.sum_filter]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ S_i) fun u _ hnot => ?_
    have hle0 : s.blockWeight i (.inl u) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ u, hgt⟩)
    have h0 : s.blockWeight i (.inl u) = 0 := le_antisymm hle0 (s.hweight_nonneg i (.inl u))
    dsimp [X]; simp [h0]
  have hmean : ∑ u ∈ S_i, (offerDist s hd20).expect (X u) ≤
      TCC4Params.γ * p.Dstar * M_i * (binSize p s.q k : ℝ) := by
    have hterm : ∀ u ∈ S_i, (offerDist s hd20).expect (X u) =
        s.blockWeight i (.inl u) * (TCC4Params.γ * (binSize p s.q k : ℝ) / (p.mainN s.q : ℝ)) := by
      intro u _
      have hfun : X u = fun ω => s.blockWeight i (.inl u) *
          FinDist.ind {ω | ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c} ω := by
        funext ω; dsimp [X]
        by_cases h : ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c <;>
          simp [FinDist.ind, h]
      rw [hfun, FinDist.expect_const_mul, FinDist.expect_ind]
      have hprob := offerDist_probOf_rawOffer_mem s hd20 u (colorBin p s.q k)
      rw [hprob]
      unfold binSize
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsw : ∑ u ∈ S_i, s.blockWeight i (.inl u) ≤ M_i * (s.q : ℝ) := by
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := S_i) fun u => s.hweight_nonneg i (.inl u)
      exact (hsub.trans (sum_ord_blockWeight_le s i)).trans
        (mul_le_mul_of_nonneg_right hcut_le_Mi (Nat.cast_nonneg _))
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := q_div_mainN_le_Dstar p hq_pos
    calc
      (∑ u ∈ S_i, s.blockWeight i (.inl u)) *
          (TCC4Params.γ * (binSize p s.q k : ℝ) / (p.mainN s.q : ℝ)) ≤
          (M_i * (s.q : ℝ)) * (TCC4Params.γ * (binSize p s.q k : ℝ) / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hsw (by have := γ_pos; positivity)
      _ = ((s.q : ℝ) / (p.mainN s.q : ℝ)) * (TCC4Params.γ * M_i * (binSize p s.q k : ℝ)) := by ring
      _ ≤ p.Dstar * (TCC4Params.γ * M_i * (binSize p s.q k : ℝ)) :=
        mul_le_mul_of_nonneg_right hqn (by have := γ_pos; positivity)
      _ = TCC4Params.γ * p.Dstar * M_i * (binSize p s.q k : ℝ) := by ring
  let b_thr : ℝ := (101 : ℝ) / 100 * p.Dstar * M_i * (binSize p s.q k : ℝ)
  have hb_pos : 0 < b_thr := by have := p.Dstar_pos; positivity
  have hsub : {ω | b_thr < ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
      ∃ c ∈ colorBin p s.q k, rawOffer s ω u = some c), s.blockWeight i (.inl u)} ⊆
      {ω | b_thr ≤ ∑ u ∈ S_i, X u ω} := by
    intro ω hlt
    change b_thr < _ at hlt
    rw [hsum_eq ω] at hlt
    exact le_of_lt hlt
  have hM_pos : 0 < TCC4Params.γ * p.Dstar * M_i * (binSize p s.q k : ℝ) := by
    have := γ_pos; have := p.Dstar_pos; positivity
  have hch := chernoff_upper_rpow_le (offerDist s hd20) S_i hind
    (fun u _ ω => by dsimp [X]; split_ifs; exact s.hweight_nonneg i (.inl u); exact le_rfl)
    (fun u _ ω => by dsimp [X]; split_ifs; exact ord_blockWeight_le_one s i u; norm_num)
    hmean hM_pos.le (b := b_thr) hb_pos
  have hbase : Real.exp 1 * (TCC4Params.γ * p.Dstar * M_i * (binSize p s.q k : ℝ)) / b_thr ≤
      (1 / 2 : ℝ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [div_le_iff₀ hb_pos]
    dsimp only [b_thr]
    rw [γ_eq]
    have hprod_pos : 0 < p.Dstar * M_i * (binSize p s.q k : ℝ) := by
      have := p.Dstar_pos; positivity
    nlinarith
  have hb_ge : c₀ * (s.q : ℝ) ≤ b_thr := by
    dsimp only [b_thr, c₀]
    have hD1 : 1 ≤ p.Dstar := by
      unfold TCC4Params.Dstar
      exact (one_le_inv₀ (by linarith [p.r_lt_half])).2 (by linarith [p.r_pos])
    have h1 : (min TCC4Params.κ p.K) * ((s.q : ℝ) / (4 * (p.B : ℝ))) ≤
        M_i * (binSize p s.q k : ℝ) :=
      mul_le_mul hMi_ge hmk_ge (by positivity) hMi_pos.le
    have h2 : (1 : ℝ) ≤ (101 : ℝ) / 100 * p.Dstar := by nlinarith
    have h3 : (min TCC4Params.κ p.K) * ((s.q : ℝ) / (4 * (p.B : ℝ))) =
        min TCC4Params.κ p.K / (4 * (p.B : ℝ)) * (s.q : ℝ) := by ring
    nlinarith [mul_nonneg hMi_pos.le hmk_pos.le]
  have h1 : (Real.exp 1 * (TCC4Params.γ * p.Dstar * M_i * (binSize p s.q k : ℝ)) / b_thr) ^ b_thr ≤
      (1 / 2 : ℝ) ^ (c₀ * (s.q : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ b_thr := Real.rpow_le_rpow (by positivity) hbase hb_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (c₀ * (s.q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb_ge
  have h2 : (1 / 2 : ℝ) ^ (c₀ * (s.q : ℝ)) ≤ 1 / (s.q : ℝ) ^ 100 := by
    have hdec' := hdec s.q hq_ge1
    rw [one_mul] at hdec'
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hq_pos) 100), mul_comm]
    exact hdec'
  exact ((offerDist s hd20).probOf_mono hsub).trans (hch.trans (h1.trans h2))

/-- **Raw-2 (`hsmall_pilot_light` tiny part)**: For a small-cut block `α_i < κ`, the raw-offer
sum over tiny vertices (`w_i(u) < tinyThresh s`) on color `c` exceeds `b` with probability
`≤ 1 / q^100`. -/
theorem probOf_bad_small_pilot_light_tiny_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
        ∀ c : Fin (p.mainN s.q),
          (offerDist s hd20).probOf
            {ω | TCC4Params.b <
              ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
                s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c),
                s.blockWeight i (.inl u)} ≤
            1 / (s.q : ℝ) ^ 100 := by
  classical
  have hb_pos : 0 < TCC4Params.b := by rw [b_eq]; norm_num
  obtain ⟨Q₁, hQ₁, hdec⟩ := exists_half_rpow_c_log_sq_beats_poly hb_pos zero_lt_one 100
  refine ⟨max 20 Q₁, le_max_left _ _, ?_⟩
  intro p s hd hd20 i hcut c
  have hq_ge1 : Q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by omega
  have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos)
  let S_tiny : Finset (OrdV s) :=
    Finset.univ.filter fun u : OrdV s => s.blockWeight i (.inl u) < tinyThresh s
  let w : OrdV s → ℝ := fun u => s.blockWeight i (.inl u)
  let E : OrdV s → Set (OfferSpace s) := fun u => {ω | rawOffer s ω u = some c}
  have hsum_eq : ∀ ω,
      (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
        s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c),
        s.blockWeight i (.inl u)) =
      ∑ u ∈ S_tiny, if ω ∈ E u then w u else 0 := by
    intro ω
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [S_tiny, E]
  have hsum_nn : 0 ≤ ∑ u ∈ S_tiny, w u := Finset.sum_nonneg fun u _ => s.hweight_nonneg i (.inl u)
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · have hzero' : ∑ u ∈ S_tiny, w u = 0 := hzero.symm
    have hemp : {ω : OfferSpace s | TCC4Params.b <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
          s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c),
          s.blockWeight i (.inl u)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hsum_eq ω]
      have hle : (∑ u ∈ S_tiny, if ω ∈ E u then w u else 0) ≤ ∑ u ∈ S_tiny, w u :=
        Finset.sum_le_sum fun u _ => by split_ifs; exact le_rfl; exact s.hweight_nonneg i (.inl u)
      linarith
    rw [hemp, FinDist.probOf_empty]
    positivity
  · let β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
    have hβ_pos : 0 < β := div_pos γ_pos hn_pos
    have hmean_pos : 0 < β * ∑ u ∈ S_tiny, w u := mul_pos hβ_pos hpos
    have hmean_le : β * ∑ u ∈ S_tiny, w u ≤ 2 * TCC4Params.γ * TCC4Params.κ := by
      have hsw : ∑ u ∈ S_tiny, w u ≤ TCC4Params.κ * (s.q : ℝ) := by
        have h1 := (Finset.sum_le_univ_sum_of_nonneg (s := S_tiny) fun u => s.hweight_nonneg i (.inl u)).trans
          (sum_ord_blockWeight_le s i)
        have h2 : s.cutRatio i * (s.q : ℝ) ≤ TCC4Params.κ * (s.q : ℝ) :=
          mul_le_mul_of_nonneg_right hcut.le (Nat.cast_nonneg _)
        exact h1.trans h2
      have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
        (q_div_mainN_le_Dstar p hq_pos).trans (Dstar_lt_two p).le
      calc
        β * ∑ u ∈ S_tiny, w u ≤ (TCC4Params.γ / (p.mainN s.q : ℝ)) * (TCC4Params.κ * (s.q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsw hβ_pos.le
        _ = ((s.q : ℝ) / (p.mainN s.q : ℝ)) * (TCC4Params.γ * TCC4Params.κ) := by ring
        _ ≤ 2 * (TCC4Params.γ * TCC4Params.κ) :=
          mul_le_mul_of_nonneg_right hqn (mul_nonneg γ_pos.le κ_pos.le)
        _ = 2 * TCC4Params.γ * TCC4Params.κ := by ring
    have hmean_lt : β * ∑ u ∈ S_tiny, w u < TCC4Params.b := by
      have hnum : 2 * TCC4Params.γ * TCC4Params.κ < TCC4Params.b := by
        unfold TCC4Params.κ; rw [γ_eq, b_eq]; norm_num
      exact lt_of_le_of_lt hmean_le hnum
    have hjoint : ∀ T : Finset (OrdV s), T ⊆ S_tiny →
        (offerDist s hd20).probOf (Set.univ ∩ ⋂ u ∈ T, E u) ≤
          β ^ T.card * (if (Set.univ : Set (OfferSpace s)) = Set.univ then 1 else β) := by
      intro T _
      simp only [Set.univ_inter, ↓reduceIte, mul_one]
      exact le_of_eq (offerDist_probOf_biInter_rawOffer s hd20 T (fun _ => c))
    have hexp := exp_joint_prefix_tail (offerDist s hd20) S_tiny Set.univ E w β (tinyThresh s)
      TCC4Params.b hβ_pos htin hb_pos
      (fun u hu => ⟨s.hweight_nonneg i (.inl u), le_of_lt (Finset.mem_filter.1 hu).2⟩)
      hjoint hmean_lt hmean_pos
    simp only [Set.univ_inter, ↓reduceIte, one_mul] at hexp
    have hev : {ω : OfferSpace s | TCC4Params.b <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
          s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c),
          s.blockWeight i (.inl u)} =
        {ω : OfferSpace s | TCC4Params.b < ∑ u ∈ S_tiny,
          @ite ℝ (ω ∈ E u) (Classical.propDecidable _) (w u) 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hsum_eq ω]
      refine iff_of_eq (congrArg (TCC4Params.b < ·) (Finset.sum_congr rfl fun u _ => ?_))
      by_cases h : ω ∈ E u <;> simp only [h, ↓reduceIte]
    rw [hev]
    have hbase : Real.exp 1 * (β * ∑ u ∈ S_tiny, w u) / TCC4Params.b ≤ (1 / 2 : ℝ) := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [div_le_iff₀ hb_pos]
      have h1 : Real.exp 1 * (β * ∑ u ∈ S_tiny, w u) ≤ 3 * (2 * TCC4Params.γ * TCC4Params.κ) :=
        mul_le_mul he3.le hmean_le hmean_pos.le (by norm_num)
      have h2 : 3 * (2 * TCC4Params.γ * TCC4Params.κ) ≤ (1 / 2 : ℝ) * TCC4Params.b := by
        unfold TCC4Params.κ; rw [γ_eq, b_eq]; norm_num
      exact h1.trans h2
    have hexp_eq : TCC4Params.b / tinyThresh s = TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2 := by
      unfold tinyThresh; rw [div_inv_eq_mul]
    have h1 : (Real.exp 1 * (β * ∑ u ∈ S_tiny, w u) / TCC4Params.b) ^ (TCC4Params.b / tinyThresh s) ≤
        (1 / 2 : ℝ) ^ (TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2) := by
      rw [hexp_eq]
      exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have h2 : (1 / 2 : ℝ) ^ (TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2) ≤ 1 / (s.q : ℝ) ^ 100 := by
      have hdec' := hdec s.q hq_ge1
      rw [one_mul] at hdec'
      rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hq_pos) 100), mul_comm]
      exact hdec'
    exact hexp.trans (h1.trans h2)

/-- Deterministic combination of `nontiny_pilot_light_sum_le` and Raw-2 gives `hsmall_pilot_light`. -/
lemma small_pilot_light_of_tiny {p : TCC4Params} (s : SiteSetup p) (ω : OfferSpace s)
    (i : Fin s.numBlocks) (hcut : s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN s.q))
    (htiny : (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
      s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c),
      s.blockWeight i (.inl u)) ≤ TCC4Params.b) :
    (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
      fPilot s ω u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
      s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000 := by
  classical
  let A := Finset.univ.filter fun u : OrdV s =>
    fPilot s ω u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b
  let A_nt := Finset.univ.filter fun u : OrdV s =>
    fPilot s ω u = some c ∧ isNontinyLight s i u
  let A_t := Finset.univ.filter fun u : OrdV s =>
    s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s ω u = some c
  have hsub : A ⊆ A_nt ∪ A_t := by
    intro u hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨hf, hleb⟩
    by_cases ht : tinyThresh s ≤ s.blockWeight i (.inl u)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ u, hf, ht, hleb⟩)
    · push Not at ht
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ u, ht, fPilot_implies_rawOffer s hf⟩)
  have h1 : (∑ u ∈ A, s.blockWeight i (.inl u)) ≤
      (∑ u ∈ A_nt, s.blockWeight i (.inl u)) + ∑ u ∈ A_t, s.blockWeight i (.inl u) := by
    calc
      ∑ u ∈ A, s.blockWeight i (.inl u) ≤ ∑ u ∈ A_nt ∪ A_t, s.blockWeight i (.inl u) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => s.hweight_nonneg i (.inl u)
      _ ≤ (∑ u ∈ A_nt, s.blockWeight i (.inl u)) + ∑ u ∈ A_t, s.blockWeight i (.inl u) := by
        have hnn : 0 ≤ ∑ u ∈ A_nt ∩ A_t, s.blockWeight i (.inl u) :=
          Finset.sum_nonneg fun u _ => s.hweight_nonneg i (.inl u)
        linarith [Finset.sum_union_inter (s₁ := A_nt) (s₂ := A_t) (f := fun u => s.blockWeight i (.inl u))]
  have hnt := nontiny_pilot_light_sum_le s ω hcut c
  change (∑ u ∈ A, s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000
  linarith

/-- **Raw-3 (`hpilot_large_col_mass`, sharp `(1/2)^((log q)^2)` version)**:
For ANY block `i` and main color `c`, raw-offer column mass exceeds `(log q)^10` with
probability `≤ (1/2)^((log q)^2)`. Reused inside Raw-4! -/
lemma probOf_raw_col_mass_ge_le {p : TCC4Params} (s : SiteSetup p) (hd : 20 ≤ s.d)
    (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf
      {ω | (Real.log (s.q : ℝ)) ^ 10 ≤
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
          s.blockWeight i (.inl u)} ≤
      (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog10_ge2 : (Real.log (s.q : ℝ)) ^ 2 ≤ (Real.log (s.q : ℝ)) ^ 10 :=
    pow_le_pow_right₀ hlog1 (by omega : 2 ≤ 10)
  have hlog10_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 10 := one_le_pow₀ hlog1
  let S_i : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
  let X : OrdV s → OfferSpace s → ℝ := fun u ω =>
    if rawOffer s ω u = some c then s.blockWeight i (.inl u) else 0
  have hind : MutuallyIndepVars (offerDist s hd) S_i X :=
    offerDist_mutuallyIndep_coords s hd S_i (fun u a =>
      if Option.map Prod.fst a = some c then s.blockWeight i (.inl u) else 0)
  have hsum_eq : ∀ ω,
      (∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
        s.blockWeight i (.inl u)) = ∑ u ∈ S_i, X u ω := by
    intro ω
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_subset (Finset.subset_univ S_i) fun u _ hnot => ?_
    have hle0 : s.blockWeight i (.inl u) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ u, hgt⟩)
    have h0 : s.blockWeight i (.inl u) = 0 := le_antisymm hle0 (s.hweight_nonneg i (.inl u))
    dsimp [X]; simp [h0]
  have hmean : ∑ u ∈ S_i, (offerDist s hd).expect (X u) ≤ (1 : ℝ) / 50 := by
    have hterm : ∀ u ∈ S_i, (offerDist s hd).expect (X u) =
        s.blockWeight i (.inl u) * (TCC4Params.γ / (p.mainN s.q : ℝ)) := by
      intro u _
      have hfun : X u = fun ω => s.blockWeight i (.inl u) *
          FinDist.ind {ω | rawOffer s ω u = some c} ω := by
        funext ω; dsimp [X]; by_cases h : rawOffer s ω u = some c <;> simp [FinDist.ind, h]
      rw [hfun, FinDist.expect_const_mul, FinDist.expect_ind, offerDist_probOf_rawOffer_eq s hd u c]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsw : ∑ u ∈ S_i, s.blockWeight i (.inl u) ≤ (s.q : ℝ) := by
      have h1 := (Finset.sum_le_univ_sum_of_nonneg (s := S_i) fun u => s.hweight_nonneg i (.inl u)).trans
        (sum_ord_blockWeight_le s i)
      have hcut1 : s.cutRatio i ≤ 1 := (s.hcut_le i).trans (K_lt_one p).le
      nlinarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (q_div_mainN_le_Dstar p hq_pos).trans (Dstar_lt_two p).le
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos)
    calc
      (∑ u ∈ S_i, s.blockWeight i (.inl u)) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
          (s.q : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hsw (div_nonneg γ_pos.le hn_pos.le)
      _ = ((s.q : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
      _ ≤ 2 * TCC4Params.γ := mul_le_mul_of_nonneg_right hqn γ_pos.le
      _ = (1 : ℝ) / 50 := by rw [γ_eq]; norm_num
  have hev : {ω | (Real.log (s.q : ℝ)) ^ 10 ≤
      ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
        s.blockWeight i (.inl u)} =
      {ω | (Real.log (s.q : ℝ)) ^ 10 ≤ ∑ u ∈ S_i, X u ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [hsum_eq ω]
  rw [hev]
  have hch := chernoff_upper_rpow_le (offerDist s hd) S_i hind
    (fun u _ ω => by dsimp [X]; split_ifs; exact s.hweight_nonneg i (.inl u); exact le_rfl)
    (fun u _ ω => by dsimp [X]; split_ifs; exact ord_blockWeight_le_one s i u; norm_num)
    hmean (by norm_num) (b := (Real.log (s.q : ℝ)) ^ 10) (by positivity)
  have hbase : Real.exp 1 * ((1 : ℝ) / 50) / (Real.log (s.q : ℝ)) ^ 10 ≤ (1 / 2 : ℝ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc
    (offerDist s hd).probOf {ω | (Real.log (s.q : ℝ)) ^ 10 ≤ ∑ u ∈ S_i, X u ω} ≤
        (Real.exp 1 * ((1 : ℝ) / 50) / (Real.log (s.q : ℝ)) ^ 10) ^ ((Real.log (s.q : ℝ)) ^ 10) := hch
    _ ≤ (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 10) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlog10_ge2

/-- **Raw-3 (`hpilot_large_col_mass`)**: Polynomial tail `≤ 1 / q^100`. -/
theorem probOf_bad_pilot_large_col_mass_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)),
        (offerDist s hd20).probOf
          {ω | (Real.log (s.q : ℝ)) ^ 10 <
            ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
              s.blockWeight i (.inl u)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  obtain ⟨Q₁, _, hdec⟩ := exists_half_rpow_log_sq_beats_poly zero_lt_one 100
  refine ⟨max 20 Q₁, le_max_left _ _, ?_⟩
  intro p s hd hd20 i c
  have hq_ge1 : Q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by have := s.hq_lo; omega
  have hsub : {ω | (Real.log (s.q : ℝ)) ^ 10 <
      ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
        s.blockWeight i (.inl u)} ⊆
      {ω | (Real.log (s.q : ℝ)) ^ 10 ≤
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c),
          s.blockWeight i (.inl u)} := fun _ h => le_of_lt (by simpa using h)
  have h2 : (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) ≤ 1 / (s.q : ℝ) ^ 100 := by
    have hdec' := hdec s.q hq_ge1
    rw [one_mul] at hdec'
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hq_pos) 100), mul_comm]
    exact hdec'
  exact ((offerDist s hd20).probOf_mono hsub).trans ((probOf_raw_col_mass_ge_le s hd20 i c).trans h2)

open Classical in
/-- Raw off-diagonal collision product `Y_raw` for block `i`. -/
noncomputable def rawLargeProd {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks)
    (ω : OfferSpace s) : ℝ :=
  ∑ u : OrdV s,
    ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
      v ≠ u ∧ ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ rawOffer s ω v = some c),
      s.blockWeight i (.inl u) * s.blockWeight i (.inl v)

/-- **Raw-4 (`hlarge_prod` at `j = 0`)**: Raw collision product exceeds `α_i^2 * q + q / log q`
with probability `≤ 1 / q^100`, proved via `efron_stein_local_concentration 10` on `offerDist`. -/
theorem probOf_bad_large_prod_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (i : Fin s.numBlocks),
        (offerDist s hd20).probOf
          {ω | (s.cutRatio i) ^ 2 * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
            rawLargeProd s i ω} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨Cp, hCp_pos, hCp⟩ := efron_stein_local_concentration 10
  let K4 : ℝ := (4 : ℝ) ^ 1024
  let C1 : ℝ := 2 * Cp * K4
  have hC1_pos : 0 < C1 := by positivity
  obtain ⟨q₁, _, hq₁⟩ := exists_const_mul_log_pow_le_pow C1 22528
  obtain ⟨q₂, _, hq₂⟩ := exists_half_rpow_log_sq_beats_poly hC1_pos 3173
  refine ⟨max 20 (max q₁ q₂), le_max_left _ _, ?_⟩
  intro p s hd hd20 i
  have hq_ge1 : q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq_ge2 : q₂ ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_ge1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hlog_le_q : Real.log (s.q : ℝ) ≤ (s.q : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (s.q : ℝ))
    rw [Real.exp_log hq_pos] at h; linarith
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p (by omega))
  let Y : OfferSpace s → ℝ := rawLargeProd s i
  let S_i : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
  -- Step 1: Mean bound `E[Y] ≤ (cutRatio i)^2 * q`.
  have hEY : (offerDist s hd20).expect Y ≤ (s.cutRatio i) ^ 2 * (s.q : ℝ) := by
    have hrew : ∀ ω, Y ω = ∑ u : OrdV s, ∑ v : OrdV s,
        if v ≠ u then (s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) *
          ∑ c : Fin (p.mainN s.q),
            FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω
        else 0 := by
      intro ω
      dsimp only [Y, rawLargeProd]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvu : v = u
      · simp only [hvu, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      · simp only [ne_eq, hvu, not_false_eq_true, true_and, ↓reduceIte]
        by_cases hex : ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ rawOffer s ω v = some c
        · rcases hex with ⟨c₀, h1, h2⟩
          simp only [show ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c from ⟨c₀, h1, h2⟩,
            ↓reduceIte]
          have hsum_c : (∑ c : Fin (p.mainN s.q),
              FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω) = 1 := by
            rw [Finset.sum_eq_single c₀]
            · exact FinDist.ind_apply_mem ⟨h1, h2⟩
            · intro c _ hne
              refine FinDist.ind_apply_notMem fun ⟨h1', _⟩ => hne (Option.some.inj (h1'.symm.trans h1))
            · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
          rw [hsum_c, mul_one]
        · simp only [hex, ↓reduceIte]
          have hsum_c : (∑ c : Fin (p.mainN s.q),
              FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω) = 0 :=
            Finset.sum_eq_zero fun c _ => FinDist.ind_apply_notMem fun ⟨h1, h2⟩ => hex ⟨c, h1, h2⟩
          rw [hsum_c, mul_zero]
    have hfun : Y = fun ω => ∑ u : OrdV s, ∑ v : OrdV s,
        if v ≠ u then (s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) *
          ∑ c : Fin (p.mainN s.q),
            FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω
        else 0 := funext hrew
    rw [hfun, FinDist.expect_sum]
    have hinner : ∀ u : OrdV s,
        (offerDist s hd20).expect (fun ω => ∑ v : OrdV s,
          if v ≠ u then (s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) *
            ∑ c : Fin (p.mainN s.q),
              FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω
          else 0) ≤
        (TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ)) * s.blockWeight i (.inl u) *
          ∑ v : OrdV s, s.blockWeight i (.inl v) := by
      intro u
      rw [FinDist.expect_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hvu : v = u
      · simp only [hvu, ne_eq, not_true_eq_false, ↓reduceIte, FinDist.expect_const]
        have hwu := s.hweight_nonneg i (.inl u)
        have := γ_pos
        positivity
      · simp only [ne_eq, hvu, not_false_eq_true, ↓reduceIte]
        rw [FinDist.expect_const_mul, FinDist.expect_sum]
        have hprob_c : ∀ c : Fin (p.mainN s.q),
            (offerDist s hd20).expect (FinDist.ind
              ({ω : OfferSpace s | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c})) =
            (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 := by
          intro c
          rw [FinDist.expect_ind]
          have hprod := prodDist_probOf_inter_eq_mul_of_disjoint (vertexOfferDist s hd20)
            (A := {ω : OfferSpace s | rawOffer s ω u = some c})
            (B := {ω : OfferSpace s | rawOffer s ω v = some c})
            (S := {u}) (T := {v})
            (fun ω₁ ω₂ hEq => by simp only [Set.mem_ofPred_eq, rawOffer, hEq u (Finset.mem_singleton_self u)])
            (fun ω₁ ω₂ hEq => by simp only [Set.mem_ofPred_eq, rawOffer, hEq v (Finset.mem_singleton_self v)])
            (Finset.disjoint_singleton.2 (Ne.symm hvu))
          change (prodDist (vertexOfferDist s hd20)).probOf _ = _
          rw [hprod]
          change (offerDist s hd20).probOf _ * (offerDist s hd20).probOf _ = _
          rw [offerDist_probOf_rawOffer_eq s hd20 u c, offerDist_probOf_rawOffer_eq s hd20 v c, sq]
        rw [Finset.sum_congr rfl fun c _ => hprob_c c, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hsimp : (p.mainN s.q : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 2 =
            TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ) := by
          field_simp [hn_pos.ne']
        rw [hsimp]
        exact le_of_eq (by ring)
    have h1 : ∑ u : OrdV s, (offerDist s hd20).expect (fun ω => ∑ v : OrdV s,
          if v ≠ u then (s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) *
            ∑ c : Fin (p.mainN s.q),
              FinDist.ind ({ω | rawOffer s ω u = some c} ∩ {ω | rawOffer s ω v = some c}) ω
          else 0) ≤
        (TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ)) * (∑ u : OrdV s, s.blockWeight i (.inl u)) ^ 2 := by
      calc
        _ ≤ ∑ u : OrdV s, (TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ)) * s.blockWeight i (.inl u) *
              ∑ v : OrdV s, s.blockWeight i (.inl v) := Finset.sum_le_sum fun u _ => hinner u
        _ = (TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ)) * (∑ u : OrdV s, s.blockWeight i (.inl u)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hsw := sum_ord_blockWeight_le s i
    have hsw_nn : 0 ≤ ∑ u : OrdV s, s.blockWeight i (.inl u) :=
      Finset.sum_nonneg fun u _ => s.hweight_nonneg i (.inl u)
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (q_div_mainN_le_Dstar p (by omega)).trans (Dstar_lt_two p).le
    calc
      _ ≤ (TCC4Params.γ ^ 2 / (p.mainN s.q : ℝ)) * (s.cutRatio i * (s.q : ℝ)) ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsw_nn hsw 2) (by have := γ_pos; positivity))
      _ = (TCC4Params.γ ^ 2 * ((s.q : ℝ) / (p.mainN s.q : ℝ))) * ((s.cutRatio i) ^ 2 * (s.q : ℝ)) := by ring
      _ ≤ 1 * ((s.cutRatio i) ^ 2 * (s.q : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) hq_pos.le)
        have hγ2 : TCC4Params.γ ^ 2 = (1 : ℝ) / 10000 := by rw [γ_eq]; norm_num
        rw [hγ2]; linarith
      _ = (s.cutRatio i) ^ 2 * (s.q : ℝ) := one_mul _
  -- Step 2: Coordinate-deleted surrogates `Ydel x ω = Y (Function.update ω x none)`.
  let Ydel : OrdV s → OfferSpace s → ℝ := fun x ω => Y (Function.update ω x none)
  have hYdel_indep : ∀ x (ω₁ ω₂ : OfferSpace s),
      (∀ j, j ≠ x → ω₁ j = ω₂ j) → Ydel x ω₁ = Ydel x ω₂ := by
    intro x ω₁ ω₂ hEq
    dsimp only [Ydel]
    congr 1
    funext j
    by_cases hjx : j = x
    · subst hjx; simp
    · simp [Function.update_of_ne hjx, hEq j hjx]
  -- Pointwise difference bound: `|Y ω - Ydel x ω| ≤ 2 * w_i(x) * M` where `M` bounds column mass at `rawOffer x`.
  have hdiff_le : ∀ (ω : OfferSpace s) (x : OrdV s) (M : ℝ), 0 ≤ M →
      (∀ c : Fin (p.mainN s.q),
        (∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
          s.blockWeight i (.inl v)) ≤ M) →
      |Y ω - Ydel x ω| ≤ 2 * s.blockWeight i (.inl x) * M := by
    intro ω x M hM hcol
    let ω' := Function.update ω x none
    have hpair_diff : ∀ u v : OrdV s,
        (if v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
          s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0) -
        (if v ≠ u ∧ ∃ c, rawOffer s ω' u = some c ∧ rawOffer s ω' v = some c then
          s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0) =
        if (u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
          s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0 := by
      intro u v
      by_cases hux : u = x
      · subst hux
        have hnone : ¬ ∃ c, rawOffer s ω' u = some c ∧ rawOffer s ω' v = some c := by
          rintro ⟨c, hc, _⟩; simp [ω', rawOffer] at hc
        simp [hnone]
      · by_cases hvx : v = x
        · subst hvx
          have hnone : ¬ ∃ c, rawOffer s ω' u = some c ∧ rawOffer s ω' v = some c := by
            rintro ⟨c, _, hc⟩; simp [ω', rawOffer] at hc
          simp [hnone]
        · have hru : rawOffer s ω' u = rawOffer s ω u := by simp [ω', rawOffer, Function.update_of_ne hux]
          have hrv : rawOffer s ω' v = rawOffer s ω v := by simp [ω', rawOffer, Function.update_of_ne hvx]
          simp [hux, hvx, hru, hrv]
    have hYsub : Y ω - Ydel x ω =
        ∑ u : OrdV s, ∑ v : OrdV s,
          if (u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
            s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0 := by
      dsimp only [Y, Ydel, rawLargeProd]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => hpair_diff u v
    have hYsub_nn : 0 ≤ Y ω - Ydel x ω := by
      rw [hYsub]
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (s.hweight_nonneg i (.inl u)) (s.hweight_nonneg i (.inl v))
      · exact le_rfl
    rw [abs_of_nonneg hYsub_nn, hYsub]
    cases hx : rawOffer s ω x with
    | none =>
      have hzero : ∀ u v : OrdV s,
          (if (u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
            s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0) = 0 := by
        intro u v
        have hnot : ¬ ((u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c) := by
          rintro ⟨rfl | rfl, _, c, h1, h2⟩
          · rw [hx] at h1; simp at h1
          · rw [hx] at h2; simp at h2
        simp only [hnot, ↓reduceIte]
      simp_rw [hzero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (s.hweight_nonneg i (.inl x))) hM
    | some c_x =>
      have hsplit : ∀ u v : OrdV s,
          (if (u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
            s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0) ≤
          (if u = x ∧ rawOffer s ω v = some c_x then s.blockWeight i (.inl x) * s.blockWeight i (.inl v) else 0) +
          (if v = x ∧ rawOffer s ω u = some c_x then s.blockWeight i (.inl u) * s.blockWeight i (.inl x) else 0) := by
        intro u v
        have hnn_xv : 0 ≤ s.blockWeight i (.inl x) * s.blockWeight i (.inl v) :=
          mul_nonneg (s.hweight_nonneg i (.inl x)) (s.hweight_nonneg i (.inl v))
        have hnn_ux : 0 ≤ s.blockWeight i (.inl u) * s.blockWeight i (.inl x) :=
          mul_nonneg (s.hweight_nonneg i (.inl u)) (s.hweight_nonneg i (.inl x))
        split_ifs with h h1 h2 h2
        · rcases h1 with ⟨rfl, _⟩; linarith
        · rcases h1 with ⟨rfl, _⟩; linarith
        · rcases h2 with ⟨rfl, _⟩; linarith
        · exfalso
          rcases h with ⟨rfl | rfl, _, c, hc1, hc2⟩
          · have hceq : c = c_x := Option.some.inj (hc1.symm.trans hx)
            exact h1 ⟨rfl, hceq ▸ hc2⟩
          · have hceq : c = c_x := Option.some.inj (hc2.symm.trans hx)
            exact h2 ⟨rfl, hceq ▸ hc1⟩
        · linarith
        · linarith
        · linarith
        · linarith
      have hsum_le :
          (∑ u : OrdV s, ∑ v : OrdV s,
            if (u = x ∨ v = x) ∧ v ≠ u ∧ ∃ c, rawOffer s ω u = some c ∧ rawOffer s ω v = some c then
              s.blockWeight i (.inl u) * s.blockWeight i (.inl v) else 0) ≤
          2 * s.blockWeight i (.inl x) *
            ∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c_x),
              s.blockWeight i (.inl v) := by
        calc
          _ ≤ ∑ u : OrdV s, ∑ v : OrdV s,
                ((if u = x ∧ rawOffer s ω v = some c_x then s.blockWeight i (.inl x) * s.blockWeight i (.inl v) else 0) +
                 (if v = x ∧ rawOffer s ω u = some c_x then s.blockWeight i (.inl u) * s.blockWeight i (.inl x) else 0)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hsplit u v
          _ = (∑ u : OrdV s, ∑ v : OrdV s,
                if u = x ∧ rawOffer s ω v = some c_x then s.blockWeight i (.inl x) * s.blockWeight i (.inl v) else 0) +
              (∑ u : OrdV s, ∑ v : OrdV s,
                if v = x ∧ rawOffer s ω u = some c_x then s.blockWeight i (.inl u) * s.blockWeight i (.inl x) else 0) := by
            simp_rw [Finset.sum_add_distrib]
          _ = s.blockWeight i (.inl x) *
                (∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c_x),
                  s.blockWeight i (.inl v)) +
              (∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s ω u = some c_x),
                s.blockWeight i (.inl u)) * s.blockWeight i (.inl x) := by
            congr 1
            · rw [Finset.sum_eq_single x]
              · simp_rw [true_and, ← Finset.sum_filter, ← Finset.mul_sum]
              · intro u _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ x) hnot
            · rw [Finset.sum_comm, Finset.sum_eq_single x]
              · simp_rw [true_and, ← Finset.sum_filter, ← Finset.sum_mul]
              · intro v _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ x) hnot
          _ = 2 * s.blockWeight i (.inl x) *
                ∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c_x),
                  s.blockWeight i (.inl v) := by ring
      exact hsum_le.trans (mul_le_mul_of_nonneg_left (hcol c_x)
        (mul_nonneg (by norm_num) (s.hweight_nonneg i (.inl x))))
  -- Step 3: Good event `E_col` and variance bounds.
  let E_col : Set (OfferSpace s) :=
    {ω | ∀ c : Fin (p.mainN s.q),
      (∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
        s.blockWeight i (.inl v)) ≤ (Real.log (s.q : ℝ)) ^ 10}
  have hEc : (offerDist s hd20).probOf E_colᶜ ≤ (s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
    have hsub : E_colᶜ ⊆ ⋃ c ∈ (Finset.univ : Finset (Fin (p.mainN s.q))),
        {ω | (Real.log (s.q : ℝ)) ^ 10 ≤
          ∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
            s.blockWeight i (.inl v)} := by
      intro ω hnot
      change ¬ ∀ c, _ at hnot
      push Not at hnot
      rcases hnot with ⟨c, hgt⟩
      exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_univ c, le_of_lt hgt⟩
    calc
      (offerDist s hd20).probOf E_colᶜ ≤
          ∑ c : Fin (p.mainN s.q),
            (offerDist s hd20).probOf {ω | (Real.log (s.q : ℝ)) ^ 10 ≤
              ∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
                s.blockWeight i (.inl v)} :=
        ((offerDist s hd20).probOf_mono hsub).trans ((offerDist s hd20).probOf_biUnion_le _ _)
      _ ≤ ∑ _c : Fin (p.mainN s.q), (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun c _ => probOf_raw_col_mass_ge_le s hd20 i c
      _ = (p.mainN s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast mainN_le_q p s.q) (by positivity)
  have hV_of_col : ∀ (ω : OfferSpace s) (M : ℝ), 0 ≤ M →
      (∀ c : Fin (p.mainN s.q),
        (∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
          s.blockWeight i (.inl v)) ≤ M) →
      ∑ x : OrdV s, (Y ω - Ydel x ω) ^ 2 ≤ 4 * (s.q : ℝ) * M ^ 2 := by
    intro ω M hM hcol
    have hsw : ∑ x : OrdV s, s.blockWeight i (.inl x) ≤ (s.q : ℝ) := by
      have h1 := sum_ord_blockWeight_le s i
      have hcut1 : s.cutRatio i ≤ 1 := (s.hcut_le i).trans (K_lt_one p).le
      nlinarith
    calc
      ∑ x : OrdV s, (Y ω - Ydel x ω) ^ 2 ≤ ∑ x : OrdV s, (2 * s.blockWeight i (.inl x) * M) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← sq_abs (Y ω - Ydel x ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le ω x M hM hcol) 2
      _ ≤ ∑ x : OrdV s, 4 * M ^ 2 * s.blockWeight i (.inl x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hw0 := s.hweight_nonneg i (.inl x)
        have hw1 := ord_blockWeight_le_one s i x
        have hsq : (s.blockWeight i (.inl x)) ^ 2 ≤ s.blockWeight i (.inl x) := by nlinarith
        have hrew : (2 * s.blockWeight i (.inl x) * M) ^ 2 =
            4 * M ^ 2 * (s.blockWeight i (.inl x)) ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 * M ^ 2 * ∑ x : OrdV s, s.blockWeight i (.inl x) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * M ^ 2 * (s.q : ℝ) := mul_le_mul_of_nonneg_left hsw (by positivity)
      _ = 4 * (s.q : ℝ) * M ^ 2 := by ring
  have hV_good : ∀ ω ∈ E_col, ∑ x : OrdV s, (Y ω - Ydel x ω) ^ 2 ≤
      4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20 := fun ω hω => by
    have h1 := hV_of_col ω ((Real.log (s.q : ℝ)) ^ 10) (by positivity) hω
    rwa [← pow_mul] at h1
  have hV_all : ∀ ω : OfferSpace s, ∑ x : OrdV s, (Y ω - Ydel x ω) ^ 2 ≤ 4 * (s.q : ℝ) ^ 3 := by
    intro ω
    have hcol_q : ∀ c : Fin (p.mainN s.q),
        (∑ v ∈ Finset.univ.filter (fun v : OrdV s => rawOffer s ω v = some c),
          s.blockWeight i (.inl v)) ≤ (s.q : ℝ) := by
      intro c
      have h1 := (Finset.sum_le_univ_sum_of_nonneg
          (s := Finset.univ.filter fun v : OrdV s => rawOffer s ω v = some c)
          fun v => s.hweight_nonneg i (.inl v)).trans
        (sum_ord_blockWeight_le s i)
      have hcut1 : s.cutRatio i ≤ 1 := (s.hcut_le i).trans (K_lt_one p).le
      nlinarith
    have h1 := hV_of_col ω (s.q : ℝ) hq_pos.le hcol_q
    linarith [show 4 * (s.q : ℝ) * (s.q : ℝ) ^ 2 = 4 * (s.q : ℝ) ^ 3 by ring]
  -- Step 4: Apply `efron_stein_local_concentration 10` + `moment_tail_of_fixed_efron_stein`.
  let t : ℝ := (s.q : ℝ) / Real.log (s.q : ℝ)
  have ht_pos : 0 < t := div_pos hq_pos hlog_pos
  have hsub_ev : {ω | (s.cutRatio i) ^ 2 * (s.q : ℝ) + t < Y ω} ⊆
      {ω | t ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (s.cutRatio i) ^ 2 * (s.q : ℝ) + t < Y ω at hlt
    have hge : t ≤ Y ω - (offerDist s hd20).expect Y := by linarith
    exact hge.trans (le_abs_self _)
  have hmom := hCp (vertexOfferDist s hd20) Y Ydel hYdel_indep
  have htail := moment_tail_of_fixed_efron_stein (vertexOfferDist s hd20) Y Ydel E_col 10
    hCp_pos hmom (by positivity) (by positivity) ht_pos hV_good hV_all hEc
  have hpow10 : 2 ^ 10 = 1024 := by norm_num
  have hpow11 : 2 ^ (10 + 1) = 2048 := by norm_num
  rw [hpow10, hpow11] at htail
  have hden_eq : t ^ 2048 = (s.q : ℝ) ^ 2048 / (Real.log (s.q : ℝ)) ^ 2048 := div_pow _ _ _
  have hterm1 :
      Cp * (4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20) ^ 1024 / t ^ 2048 ≤
        (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := by
    have hq_ge1_r : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1 ≤ s.q)
    have hq_le_924 : (s.q : ℝ) ≤ (s.q : ℝ) ^ 924 := by
      simpa using pow_le_pow_right₀ hq_ge1_r (by omega : 1 ≤ 924)
    have h1 := (hq₁ s.q hq_ge1).trans hq_le_924
    have hnum_eq : (4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20) ^ 1024 =
        K4 * (s.q : ℝ) ^ 1024 * (Real.log (s.q : ℝ)) ^ 20480 := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have hsimp :
        Cp * (4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20) ^ 1024 / t ^ 2048 =
        (C1 * (Real.log (s.q : ℝ)) ^ 22528) / (2 * (s.q : ℝ) ^ 1024) := by
      rw [hnum_eq, hden_eq]
      dsimp only [C1]
      have hq2048 : (s.q : ℝ) ^ 2048 = (s.q : ℝ) ^ 1024 * (s.q : ℝ) ^ 1024 := by rw [← pow_add]
      have hl22528 : (Real.log (s.q : ℝ)) ^ 22528 =
          (Real.log (s.q : ℝ)) ^ 20480 * (Real.log (s.q : ℝ)) ^ 2048 := by rw [← pow_add]
      rw [hq2048, hl22528]
      have hq1024_ne : (s.q : ℝ) ^ 1024 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hl2048_ne : (Real.log (s.q : ℝ)) ^ 2048 ≠ 0 := pow_ne_zero _ hlog_pos.ne'
      field_simp [hq1024_ne, hl2048_ne]
    rw [hsimp]
    have hdiv : (C1 * (Real.log (s.q : ℝ)) ^ 22528) / (2 * (s.q : ℝ) ^ 1024) ≤
        (s.q : ℝ) ^ 924 / (2 * (s.q : ℝ) ^ 1024) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    refine hdiv.trans (le_of_eq ?_)
    have hq1024 : (s.q : ℝ) ^ 1024 = (s.q : ℝ) ^ 924 * (s.q : ℝ) ^ 100 := by rw [← pow_add]
    rw [hq1024]
    have hq924_ne : (s.q : ℝ) ^ 924 ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hq100_ne : (s.q : ℝ) ^ 100 ≠ 0 := pow_ne_zero _ hq_pos.ne'
    field_simp [hq924_ne, hq100_ne]
  have hterm2 :
      Cp * ((s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) * (4 * (s.q : ℝ) ^ 3) ^ 1024) /
        t ^ 2048 ≤ (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := by
    have h2 := hq₂ s.q hq_ge2
    have hlog_pow : (Real.log (s.q : ℝ)) ^ 2048 ≤ (s.q : ℝ) ^ 2048 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_q 2048
    have hnum_eq : (4 * (s.q : ℝ) ^ 3) ^ 1024 = K4 * (s.q : ℝ) ^ 3072 := by
      rw [mul_pow, ← pow_mul]
    have hsimp :
        Cp * ((s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) * (4 * (s.q : ℝ) ^ 3) ^ 1024) /
          t ^ 2048 =
        (C1 * (s.q : ℝ) ^ 3173 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2)) *
          ((Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048) * ((1 / 2 : ℝ) / (s.q : ℝ) ^ 100) := by
      rw [hnum_eq, hden_eq]
      dsimp only [C1]
      have hq3173 : (s.q : ℝ) ^ 3173 = (s.q : ℝ) * (s.q : ℝ) ^ 3072 * (s.q : ℝ) ^ 100 := by
        rw [← pow_succ', ← pow_add]
      rw [hq3173]
      have hq2048_ne : (s.q : ℝ) ^ 2048 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hq100_ne : (s.q : ℝ) ^ 100 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hl2048_ne : (Real.log (s.q : ℝ)) ^ 2048 ≠ 0 := pow_ne_zero _ hlog_pos.ne'
      field_simp [hq2048_ne, hq100_ne, hl2048_ne]
    rw [hsimp]
    have hratio : (Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048 ≤ 1 :=
      (div_le_one (pow_pos hq_pos 2048)).2 hlog_pow
    have hprod : (C1 * (s.q : ℝ) ^ 3173 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2)) *
        ((Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048) ≤ 1 := by
      calc
        _ ≤ 1 * 1 := mul_le_mul h2 hratio (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    calc
      _ ≤ 1 * ((1 / 2 : ℝ) / (s.q : ℝ) ^ 100) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := one_mul _
  refine ((offerDist s hd20).probOf_mono hsub_ev).trans (htail.trans ?_)
  have hsplit_div :
      Cp * ((4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20) ^ 1024 +
          (s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) * (4 * (s.q : ℝ) ^ 3) ^ 1024) /
        t ^ 2048 =
      Cp * (4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 20) ^ 1024 / t ^ 2048 +
      Cp * ((s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) * (4 * (s.q : ℝ) ^ 3) ^ 1024) /
        t ^ 2048 := by rw [mul_add, add_div]
  rw [hsplit_div]
  have hhalf : (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 + (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 = 1 / (s.q : ℝ) ^ 100 := by ring
  exact (add_le_add hterm1 hterm2).trans (le_of_eq hhalf)

open Classical in
/-- Raw incoming cut sends into `blockVerts i`. -/
noncomputable def rawCutSends {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks)
    (ω : OfferSpace s) : ℝ :=
  ∑ u : OrdV s, ∑ c : Fin (p.mainN s.q),
    if rawOffer s ω u = some c then
      ((if ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w then (1 : ℕ) else 0 : ℕ) : ℝ)
    else 0

/-- Deterministic dominance: actual `fPilot` sends into `blockVerts i` are `≤ rawCutSends s i ω`. -/
lemma pilot_cut_sends_le_rawCutSends {p : TCC4Params} (s : SiteSetup p) (i : Fin s.numBlocks)
    (ω : OfferSpace s) :
    ((∑ w ∈ s.blockVerts i,
      (Finset.univ.filter fun u : OrdV s =>
        ∃ c : Fin (p.mainN s.q), fPilot s ω u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      rawCutSends s i ω := by
  classical
  have hnat :
      (∑ w ∈ s.blockVerts i,
        (Finset.univ.filter fun u : OrdV s =>
          ∃ c : Fin (p.mainN s.q), fPilot s ω u = some c ∧ s.targetHead u c = .inl w).card) ≤
      ∑ u : OrdV s, ∑ c : Fin (p.mainN s.q),
        if rawOffer s ω u = some c then
          (if ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w then 1 else 0)
        else 0 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    cases hf : fPilot s ω u with
    | none =>
      have h0 : ∀ w ∈ s.blockVerts i,
          (if ∃ c : Fin (p.mainN s.q), none = some c ∧ s.targetHead u c = .inl w then 1 else 0) = 0 := by
        intro w _
        have hnot : ¬ ∃ c : Fin (p.mainN s.q), (none : Option (Fin (p.mainN s.q))) = some c ∧ s.targetHead u c = .inl w := by
          rintro ⟨c, hc, _⟩; simp at hc
        simp only [hnot, ↓reduceIte]
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
    | some c₀ =>
      have hraw : rawOffer s ω u = some c₀ := fPilot_implies_rawOffer s hf
      have hterm_le :
          (∑ w ∈ s.blockVerts i,
            if ∃ c : Fin (p.mainN s.q), some c₀ = some c ∧ s.targetHead u c = .inl w then 1 else 0) ≤
          if ∃ w ∈ s.blockVerts i, s.targetHead u c₀ = .inl w then 1 else 0 := by
        split_ifs with hex
        · rcases hex with ⟨w₀, hw₀, ht₀⟩
          rw [Finset.sum_eq_single w₀]
          · have hy : ∃ c : Fin (p.mainN s.q), some c₀ = some c ∧ s.targetHead u c = .inl w₀ := ⟨c₀, rfl, ht₀⟩
            simp only [hy, ↓reduceIte]
            exact le_rfl
          · intro w _ hne
            have hnot : ¬ ∃ c : Fin (p.mainN s.q), some c₀ = some c ∧ s.targetHead u c = .inl w := by
              rintro ⟨c, hc, ht⟩
              have hceq : c = c₀ := (Option.some.inj hc).symm
              have hwEq : w = w₀ := Sum.inl.inj ((hceq ▸ ht).symm.trans ht₀)
              exact hne hwEq
            simp only [hnot, ↓reduceIte]
          · intro hnot; exact absurd hw₀ hnot
        · have h0 : ∀ w ∈ s.blockVerts i,
              (if ∃ c : Fin (p.mainN s.q), some c₀ = some c ∧ s.targetHead u c = .inl w then 1 else 0) = 0 := by
            intro w hw
            have hnot : ¬ ∃ c : Fin (p.mainN s.q), some c₀ = some c ∧ s.targetHead u c = .inl w := by
              rintro ⟨c, hc, ht⟩
              have hceq : c = c₀ := (Option.some.inj hc).symm
              exact hex ⟨w, hw, hceq ▸ ht⟩
            simp only [hnot, ↓reduceIte]
          rw [Finset.sum_eq_zero h0]
      refine hterm_le.trans ?_
      have hsingle : (if ∃ w ∈ s.blockVerts i, s.targetHead u c₀ = .inl w then 1 else 0) =
          (if rawOffer s ω u = some c₀ then
            (if ∃ w ∈ s.blockVerts i, s.targetHead u c₀ = .inl w then 1 else 0) else 0) := by
        simp only [hraw, ↓reduceIte]
      rw [hsingle]
      exact Finset.single_le_sum
        (f := fun c => if rawOffer s ω u = some c then
          (if ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w then 1 else 0) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀)
  have hcast : ((∑ w ∈ s.blockVerts i,
        (Finset.univ.filter fun u : OrdV s =>
          ∃ c : Fin (p.mainN s.q), fPilot s ω u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      ((∑ u : OrdV s, ∑ c : Fin (p.mainN s.q),
        if rawOffer s ω u = some c then
          (if ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w then 1 else 0)
        else 0 : ℕ) : ℝ) := by exact_mod_cast hnat
  refine hcast.trans (le_of_eq ?_)
  unfold rawCutSends
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- **Raw-5 (`hcut_traffic` at `j = 0`)**: Raw incoming cut sends into `blockVerts i` exceed
`(4/3) * γ * D_* * K * q + ζ * q / (4 * (1 + 2 * B))` with probability `≤ 1 / q^100`, proved via
`sum_card_block_sends_le` + `exp_joint_cut_traffic_mgf` + exponential Markov. -/
theorem probOf_bad_cut_traffic_le (p : TCC4Params) :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d) (i : Fin s.numBlocks),
        (offerDist s hd20).probOf
          {ω | (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) +
              p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)) <
            rawCutSends s i ω} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  let c_dec : ℝ := p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ))
  have hc_pos : 0 < c_dec := by
    have hζ := p.hζ_pos
    have hB : (0 : ℝ) < ((1 + 2 * p.B : ℕ) : ℝ) := by positivity
    positivity
  obtain ⟨Q₁, hQ₁, hdec⟩ := exists_exp_div_log_sq_beats_poly hc_pos zero_lt_one 100
  refine ⟨max 20 Q₁, le_max_left _ _, ?_⟩
  intro s hd hd20 i
  have hq_ge1 : Q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : 0 < s.q := by omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq_pos)
  let choose : OrdV s → Fin (p.mainN s.q) → Set (OfferSpace s) :=
    fun u c => {ω | rawOffer s ω u = some c}
  let k : OrdV s → Fin (p.mainN s.q) → ℕ :=
    fun u c => if ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w then 1 else 0
  let β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hmgf := exp_joint_cut_traffic_mgf (offerDist s hd20) Finset.univ Finset.univ choose k β
    (div_nonneg γ_pos.le hn_pos.le)
    (fun u _ c₁ _ c₂ _ hne => Set.disjoint_left.2 fun ω h1 h2 =>
      hne (Option.some.inj (h1.symm.trans h2)))
    (fun u _ c _ => by dsimp [k]; split_ifs <;> omega)
    (fun T col _ _ => le_of_eq (offerDist_probOf_biInter_rawOffer s hd20 T col))
  have hsum_k : (∑ u : OrdV s, ∑ c : Fin (p.mainN s.q), (k u c : ℝ)) ≤ p.K * (s.q : ℝ) ^ 2 := by
    have hnat : (∑ u : OrdV s, ∑ c : Fin (p.mainN s.q), (k u c : ℝ)) =
        ((∑ u : OrdV s, ((Finset.univ : Finset (Fin (p.mainN s.q))).filter fun c =>
          ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
    rw [hnat]
    exact (sum_card_block_sends_le s i).trans
      (mul_le_mul_of_nonneg_right (s.hcut_le i) (sq_nonneg _))
  have hlam : β * (∑ u : OrdV s, ∑ c : Fin (p.mainN s.q), (k u c : ℝ)) ≤
      TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ) := by
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := q_div_mainN_le_Dstar p hq_pos
    calc
      β * (∑ u : OrdV s, ∑ c : Fin (p.mainN s.q), (k u c : ℝ)) ≤
          (TCC4Params.γ / (p.mainN s.q : ℝ)) * (p.K * (s.q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_k (div_nonneg γ_pos.le hn_pos.le)
      _ = ((s.q : ℝ) / (p.mainN s.q : ℝ)) * (TCC4Params.γ * p.K * (s.q : ℝ)) := by ring
      _ ≤ p.Dstar * (TCC4Params.γ * p.K * (s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hqn (by have := γ_pos; have := p.K_pos; positivity)
      _ = TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ) := by ring
  let T : ℝ := (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) +
      p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))
  have hsub : {ω : OfferSpace s | T < rawCutSends s i ω} ⊆
      {ω : OfferSpace s | Real.exp (T / 4) ≤ Real.exp (rawCutSends s i ω / 4)} := by
    intro ω hlt
    change T < rawCutSends s i ω at hlt
    exact Real.exp_le_exp.2 (by linarith)
  have hmarkov := probOf_ge_le_expect_div (offerDist s hd20)
    (fun ω => Real.exp (rawCutSends s i ω / 4))
    (fun ω => (Real.exp_pos _).le) (Real.exp_pos (T / 4))
  have hmgf' : (offerDist s hd20).expect (fun ω => Real.exp (rawCutSends s i ω / 4)) ≤
      Real.exp ((TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) / 3) := by
    have hfun : (fun ω => Real.exp (rawCutSends s i ω / 4)) =
        fun ω => Real.exp ((∑ u ∈ Finset.univ, ∑ c ∈ Finset.univ,
          @ite ℝ (ω ∈ choose u c) (Classical.propDecidable _) (k u c : ℝ) 0) / 4) := by
      ext ω
      congr 1; congr 1
      unfold rawCutSends
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : rawOffer s ω u = some c <;> simp only [choose, Set.mem_ofPred_eq, h, ↓reduceIte]
      rfl
    rw [hfun]
    exact hmgf.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hlam (by norm_num)))
  have hratio : Real.exp ((TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) / 3) / Real.exp (T / 4) =
      Real.exp (-c_dec * (s.q : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [T, c_dec]
    ring
  have hexp_le : Real.exp (-c_dec * (s.q : ℝ)) ≤
      Real.exp (-c_dec * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have hdiv : c_dec * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 ≤ c_dec * (s.q : ℝ) :=
      div_le_self (by positivity) hlog2_ge1
    have hneg : -c_dec * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2 =
        -(c_dec * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) := by ring
    rw [hneg]; linarith
  have hfinal : Real.exp (-c_dec * (s.q : ℝ) / (Real.log (s.q : ℝ)) ^ 2) ≤ 1 / (s.q : ℝ) ^ 100 := by
    have hdec' := hdec s.q hq_ge1
    rw [one_mul] at hdec'
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 hq_pos) 100), mul_comm]
    exact hdec'
  exact ((offerDist s hd20).probOf_mono hsub).trans
    (hmarkov.trans ((div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le).trans
      ((le_of_eq hratio).trans (hexp_le.trans hfinal))))

end RawTails

end TCC4.M2
