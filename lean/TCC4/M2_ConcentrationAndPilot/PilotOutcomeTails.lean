module

public import TCC4.M2_ConcentrationAndPilot.PilotRawTails

@[expose] public section

/-!
# Step-1 Pilot-Outcome Concentration Tails (`E1`..`E8`)

Derives all 8 pilot-outcome bad-event probability bounds (`≤ 1 / q^100` for `d₀ ≤ s.d`) on
`PilotSpace s` from the Master Step-1 Efron–Stein Theorem `pilot_local_lipschitz_tail`:
- Unified helper `pilot_vertex_sum_tail` for weighted vertex-property sums (`inVrem`, `pilotBlanksSet`)
- `E1`: `probOf_bad_list_credit_le` (`hlist_credit`)
- `E2`: `probOf_bad_deg_credit_pre_le` (pre-stage `hdeg_credit`)
- `E3`: `probOf_bad_aligned_head_pre_le` (pre-stage `haligned_head`)
- `E4`: `probOf_bad_pilot_blank_deg_le` (`hpilot_blank_deg`)
- `E5`: `probOf_bad_pilot_blank_res_head_le` (`hpilot_blank_res_head`)
- `E6`: `probOf_bad_pilot_blank_block_le` (`hpilot_blank_block`)
- `E7`: `probOf_bad_tails_W_pre_le` (pre-cap `htails_W`)
- `E8`: `probOf_bad_tails_U_pre_le` (pre-stage `htails_U`)
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4 TCC4.ProbTools

section VertexHelpers

lemma D_e_le_one (p : TCC4Params) : p.D_e ≤ 1 := by
  unfold TCC4Params.D_e TCC4Params.t_e TCC4Params.c₀ TCC4Params.ν
  rw [TCC4Params.t_eq, TCC4Params.θ_eq]
  have hε_pos := p.ε₀_pos
  have hε_le := p.ε₀_le
  have hsq : (p.ε₀ / ((1 : ℝ) / 10)) ^ 2 ≤ p.ε₀ / ((1 : ℝ) / 10) := by
    have h1 : 0 ≤ p.ε₀ / ((1 : ℝ) / 10) := by positivity
    have h2 : p.ε₀ / ((1 : ℝ) / 10) ≤ 1 := by norm_num at hε_le ⊢; linarith
    nlinarith
  norm_num at hε_le ⊢
  nlinarith

/-- For any site `x : s.Site` (ordinary or early), the number of ordinary `H`-neighbors of `x`
is at most `s.q`. -/
lemma card_H_ord_neighbors_le {p : TCC4Params} (s : SiteSetup p) (x : s.Site) :
    (Finset.univ.filter fun u : OrdV s => s.H.Adj x (.inl u)).card ≤ s.q := by
  classical
  have hdeg_eq : ∀ (hF : Fintype (s.H.neighborSet x)),
      @SimpleGraph.degree _ s.H x hF = (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := by
    intro hF
    have h1 := @SimpleGraph.card_neighborFinset_eq_degree _ s.H x hF
    rw [← h1]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  have hinj : (Finset.univ.filter fun u : OrdV s => s.H.Adj x (.inl u)).card ≤
      (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card :=
    Finset.card_le_card_of_injOn Sum.inl
      (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ (Sum.inl u), (Finset.mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h => Sum.inl.inj h)
  cases x with
  | inl v =>
    have h1 : (Finset.univ.filter fun u : OrdV s => s.H.Adj (.inl v) (.inl u)).card ≤ s.d := by
      rw [← hdeg_eq _] at hinj
      exact hinj.trans (s.hH_deg_ord v)
    have := s.hq_lo; omega
  | inr e =>
    have h1 : ((Finset.univ.filter fun u : OrdV s => s.H.Adj (.inr e) (.inl u)).card : ℝ) ≤
        p.D_e * (s.q : ℝ) := by
      have hle : (Finset.univ.filter fun u : OrdV s => s.H.Adj (.inr e) (.inl u)).card ≤
          @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) := by
        rwa [← hdeg_eq _] at hinj
      exact (Nat.cast_le.2 hle).trans (s.hH_deg_early e)
    have h2 : p.D_e * (s.q : ℝ) ≤ (s.q : ℝ) := by
      have hDe := D_e_le_one p
      nlinarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
    exact_mod_cast (h1.trans h2)

/-- `toOffer s (Function.update z (.inl x) none) = Function.update (toOffer s z) x none`. -/
lemma toOffer_update_inl {p : TCC4Params} (s : SiteSetup p) (z : PilotSpace s) (x : OrdV s) :
    toOffer s (Function.update z (.inl x) none) = Function.update (toOffer s z) x none := by
  funext u
  by_cases hux : u = x
  · subst hux; simp [toOffer]
  · simp [toOffer, Function.update_of_ne hux, Function.update_of_ne (show (.inl u : PilotCoord s) ≠ .inl x by intro h; exact hux (Sum.inl.inj h))]

/-- `toOffer s (Function.update z (.inr h) false) = toOffer s z`. -/
lemma toOffer_update_inr {p : TCC4Params} (s : SiteSetup p) (z : PilotSpace s) (h : s.Head) :
    toOffer s (Function.update z (.inr h) false) = toOffer s z := by
  funext u
  simp [toOffer]

open Classical in
/-- Unified Master Helper for E2, E3, E4, E5, E6: weighted sums of local vertex predicates
(`inVrem` or `· ∈ pilotBlanksSet`) over `A ⊆ OrdV s` (`|A| ≤ 2 q^2`, `0 ≤ w ≤ 1`, `∑_{A} w ≤ 2 q`). -/
theorem pilot_vertex_sum_tail {c_t : ℝ} (hc_t : 0 < c_t) :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (A : Finset (OrdV s)) (w : OrdV s → ℝ) (P : OfferSpace s → OrdV s → Prop) (t : ℝ),
        A.card ≤ 2 * s.q ^ 2 →
        (∀ u ∈ A, 0 ≤ w u ∧ w u ≤ 1) →
        ∑ u ∈ A, w u ≤ 2 * (s.q : ℝ) →
        (∀ u ∈ A, ∀ ω₁ ω₂ : OfferSpace s,
          (∀ z ∈ retNbrs s u, ω₁ z = ω₂ z) → (P ω₁ u ↔ P ω₂ u)) →
        (∀ ω x u, u ∈ A → u ∉ affectedSet s ω x → (P (Function.update ω x none) u ↔ P ω u)) →
        c_t * (s.q : ℝ) / Real.log (s.q : ℝ) ≤ t →
        let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if P ω u then w u else 0
        (offerDist s hd20).probOf {ω | t ≤ |Y ω - (offerDist s hd20).expect Y|} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hmaster⟩ := pilot_local_lipschitz_tail hc_t
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 A w P t hA hw hsum hdepP haffP ht Y
  let Yp : PilotSpace s → ℝ := fun z => Y (toOffer s z)
  let U_ord : Finset (OrdV s) := A.biUnion (retNbrs s)
  let m : OfferSpace s → OrdV s → ℝ := fun _ u => if u ∈ A then w u else 0
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hUord : U_ord.card ≤ 10 * s.q ^ 5 := by
    calc
      U_ord.card ≤ ∑ u ∈ A, (retNbrs s u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
      _ = A.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * s.q ^ 2) * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ hA
      _ = 10 * s.q ^ 5 := by ring
  have hA_sub : A ⊆ U_ord := fun u hu => Finset.mem_biUnion.2 ⟨u, hu, self_mem_retNbrs s u⟩
  have hdep : ProbTools.DependsOn Yp (U_ord.image Sum.inl ∪ (∅ : Finset s.Head).image Sum.inr) := by
    intro z₁ z₂ hEq
    dsimp only [Yp, Y]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hiff := hdepP u hu (toOffer s z₁) (toOffer s z₂) fun v hv => by
      have hvU : v ∈ U_ord := Finset.mem_biUnion.2 ⟨u, hu, hv⟩
      exact hEq (.inl v) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, hvU, rfl⟩))
    by_cases h1 : P (toOffer s z₁) u
    · simp only [h1, hiff.1 h1, ↓reduceIte]
    · simp only [h1, mt hiff.2 h1, ↓reduceIte]
  have hord : ∀ x ∈ U_ord, ∀ z : PilotSpace s,
      |Yp z - Yp (Function.update z (.inl x) none)| ≤
        ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u := by
    intro x _ z
    set ω := toOffer s z
    have hupd : toOffer s (Function.update z (.inl x) none) = Function.update ω x none :=
      toOffer_update_inl s z x
    dsimp only [Yp, Y]
    rw [hupd, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ u ∈ A,
        |(if P ω u then w u else 0) - (if P (Function.update ω x none) u then w u else 0)| ≤
          if u ∈ affectedSet s ω x then w u else 0 := by
      intro u hu
      by_cases haff : u ∈ affectedSet s ω x
      · simp only [haff, ↓reduceIte]
        have hw0 := (hw u hu).1
        split_ifs
        · rw [sub_self, abs_zero]; exact hw0
        · rw [sub_zero, abs_of_nonneg hw0]
        · rw [zero_sub, abs_neg, abs_of_nonneg hw0]
        · rw [sub_self, abs_zero]; exact hw0
      · simp only [haff, ↓reduceIte]
        have hiff := haffP ω x u hu haff
        by_cases h1 : P ω u
        · simp only [h1, hiff.2 h1, sub_self, abs_zero, le_rfl, ↓reduceIte]
        · simp only [h1, mt hiff.1 h1, sub_self, abs_zero, le_rfl, ↓reduceIte]
    calc
      ∑ u ∈ A, |(if P ω u then w u else 0) - (if P (Function.update ω x none) u then w u else 0)| ≤
          ∑ u ∈ A, if u ∈ affectedSet s ω x then w u else 0 := Finset.sum_le_sum hterm
      _ = ∑ u ∈ A ∩ affectedSet s ω x, w u := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp
      _ = ∑ u ∈ affectedSet s ω x, m ω u := by
        dsimp only [m]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [and_comm]
  have hm_bnd : ∀ ω u, 0 ≤ m ω u ∧ m ω u ≤ 2 := fun _ u => by
    dsimp only [m]; split_ifs with hu
    · exact ⟨(hw u hu).1, (hw u hu).2.trans (by norm_num)⟩
    · norm_num
  have hm_zero : ∀ ω u, u ∉ U_ord → m ω u = 0 := fun _ u hnot => by
    have hnotA : u ∉ A := fun hu => hnot (hA_sub hu)
    dsimp only [m]; simp only [hnotA, ↓reduceIte]
  have hm_good : ∀ ω, (∀ w ∈ (∅ : Finset (Fin s.N)), (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) →
      ∑ u ∈ U_ord, m ω u ≤ 4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    intro ω _
    have hsum_eq : ∑ u ∈ U_ord, m ω u = ∑ u ∈ A, w u := by
      dsimp only [m]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu => hA_sub hu
    rw [hsum_eq]
    have hlog2 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
    have hq0 : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htail := hmaster s hd hd20 Yp U_ord ∅ ∅ m t hUord (by simp) (by simp) hdep
    (fun h hh => absurd hh (Finset.notMem_empty h)) hord hm_bnd hm_zero hm_good ht
  have hexp_eq : (pilotDist s hd20).expect Yp = (offerDist s hd20).expect Y :=
    pilotDist_expect_toOffer s hd20 Y
  have hprob_eq : (pilotDist s hd20).probOf {z | t ≤ |Yp z - (pilotDist s hd20).expect Yp|} =
      (offerDist s hd20).probOf {ω | t ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    rw [hexp_eq]
    exact pilotDist_probOf_toOffer s hd20 {ω | t ≤ |Y ω - (offerDist s hd20).expect Y|}
  rwa [hprob_eq] at htail

end VertexHelpers

section OutcomeTails

/-- **E1 (`hlist_credit`)**: `|L_rem(v) ∩ Q_k| < (1 - g + σ) * m_k` has probability `≤ 1 / q^100`. -/
theorem probOf_bad_list_credit_le (p : TCC4Params) :
    ∃ d₀ : ℕ, 50 ≤ d₀ ∧
      ∀ (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (v : OrdV s) (k : Fin p.B),
        (offerDist s hd20).probOf
          {ω | (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ) <
            (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d1, hd1, hmaster⟩ := pilot_local_lipschitz_tail zero_lt_one
  let c_gap : ℝ := (1 : ℝ) / 1000000 * p.ε₀ / (4 * (p.B : ℝ))
  have hcg_pos : 0 < c_gap := by
    have := p.ε₀_pos; have : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos; positivity
  let Q_log : ℕ := max 3 (Nat.ceil (Real.exp (1 / c_gap)) + 1)
  let d₀ : ℕ := max 50 (max d1 (max Q_log (4 * p.B + 4)))
  refine ⟨d₀, le_max_left _ _, ?_⟩
  intro s hd hd20 v k
  have hd50 : 50 ≤ s.d := le_trans (le_max_left _ _) hd
  have hd_m : d1 ≤ s.d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hq_log : Q_log ≤ s.q := by have := s.hq_lo; omega
  have hq_B : 4 * p.B + 4 ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hlog_ge : 1 / c_gap ≤ Real.log (s.q : ℝ) := by
    rw [Real.le_log_iff_exp_le hq_pos]
    have h1 : (Nat.ceil (Real.exp (1 / c_gap)) : ℝ) ≤ (s.q : ℝ) := by
      exact_mod_cast (le_trans (by omega : Nat.ceil (Real.exp (1 / c_gap)) ≤
        Nat.ceil (Real.exp (1 / c_gap)) + 1) (le_trans (le_max_right _ _) hq_log))
    exact (Nat.le_ceil _).trans h1
  have hmk_ge : (s.q : ℝ) / (4 * (p.B : ℝ)) ≤ (binSize p s.q k : ℝ) := by
    have h1 := binSize_ge_real p s.q k
    have h2 := mainN_ge_real p s.q
    have hr := p.r_lt_half
    have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
    have hq4B : 4 * (p.B : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 4 * p.B ≤ s.q)
    have hn_ge : (s.q : ℝ) / 2 ≤ (p.mainN s.q : ℝ) := by nlinarith
    have hdiv : (s.q : ℝ) / (2 * (p.B : ℝ)) ≤ (p.mainN s.q : ℝ) / (p.B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hB_pos]; nlinarith
    have h1_le : (1 : ℝ) ≤ (s.q : ℝ) / (4 * (p.B : ℝ)) := by
      rw [one_le_div (by positivity)]; exact hq4B
    have htwice : (s.q : ℝ) / (2 * (p.B : ℝ)) = 2 * ((s.q : ℝ) / (4 * (p.B : ℝ))) := by ring
    linarith
  have hgap : (s.q : ℝ) / Real.log (s.q : ℝ) ≤
      (1 : ℝ) / 1000000 * p.ε₀ * (binSize p s.q k : ℝ) := by
    have h1 : (s.q : ℝ) / Real.log (s.q : ℝ) ≤ c_gap * (s.q : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have hcg := (div_le_iff₀ hcg_pos).1 hlog_ge
      nlinarith
    have h2 : c_gap * (s.q : ℝ) = (1 : ℝ) / 1000000 * p.ε₀ * ((s.q : ℝ) / (4 * (p.B : ℝ))) := by
      dsimp only [c_gap]; ring
    have h3 := mul_le_mul_of_nonneg_left hmk_ge (show 0 ≤ (1 : ℝ) / 1000000 * p.ε₀ by have := p.ε₀_pos; positivity)
    linarith
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
  let U_ord : Finset (OrdV s) := A.biUnion (retNbrs s)
  let Y : OfferSpace s → ℝ := fun ω => (((LremSet s ω v ∩ colorBin p s.q k).card : ℕ) : ℝ)
  let Yp : PilotSpace s → ℝ := fun z => Y (toOffer s z)
  let m : OfferSpace s → OrdV s → ℝ := fun _ u => if u ∈ A then 2 else 0
  have hA_card : A.card ≤ s.q := (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
  have hUord : U_ord.card ≤ 10 * s.q ^ 5 := by
    have hq1 : 1 ≤ s.q := by omega
    have hq45 : 5 * s.q ^ 4 ≤ 10 * s.q ^ 5 := by
      have : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ hq1 (by omega : 4 ≤ 5)
      omega
    calc
      U_ord.card ≤ ∑ u ∈ A, (retNbrs s u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
      _ = A.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s.q * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ hA_card
      _ = 5 * s.q ^ 4 := by ring
      _ ≤ 10 * s.q ^ 5 := hq45
  have hA_sub : A ⊆ U_ord := fun u hu => Finset.mem_biUnion.2 ⟨u, hu, self_mem_retNbrs s u⟩
  have hdep : ProbTools.DependsOn Yp (U_ord.image Sum.inl ∪ (∅ : Finset s.Head).image Sum.inr) := by
    intro z₁ z₂ hEq
    dsimp only [Yp, Y]
    congr 2
    ext c
    simp only [Finset.mem_inter, LremSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun _ => forall₂_congr fun u hadj => ?_
    have hu : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩
    have hf := fPilot_dependsOn_retNbrs s hd20 u (ω₁ := toOffer s z₁) (ω₂ := toOffer s z₂) fun w hw => by
      have hwU : w ∈ U_ord := Finset.mem_biUnion.2 ⟨u, hu, hw⟩
      exact hEq (.inl w) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hwU, rfl⟩))
    rw [hf]
  have hord : ∀ x ∈ U_ord, ∀ z : PilotSpace s,
      |Yp z - Yp (Function.update z (.inl x) none)| ≤
        ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u := by
    intro x _ z
    set ω := toOffer s z
    set ω' := Function.update ω x none
    have hupd : toOffer s (Function.update z (.inl x) none) = ω' := toOffer_update_inl s z x
    dsimp only [Yp, Y]
    rw [hupd]
    let S₁ := LremSet s ω v ∩ colorBin p s.q k
    let S₂ := LremSet s ω' v ∩ colorBin p s.q k
    have hcard_diff : |((S₁.card : ℕ) : ℝ) - ((S₂.card : ℕ) : ℝ)| ≤
        ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) := by
      have h1 : S₁.card + (S₂ \ S₁).card = (S₁ ∪ S₂).card := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have h2 : S₂.card + (S₁ \ S₂).card = (S₂ ∪ S₁).card := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have h3 : (S₁ ∪ S₂).card = (S₂ ∪ S₁).card := by rw [Finset.union_comm]
      have heq : ((S₁.card : ℕ) : ℝ) - ((S₂.card : ℕ) : ℝ) =
          ((S₁ \ S₂).card : ℝ) - ((S₂ \ S₁).card : ℝ) := by
        have hnat : (S₁.card : ℝ) + ((S₂ \ S₁).card : ℝ) = (S₂.card : ℝ) + ((S₁ \ S₂).card : ℝ) := by
          exact_mod_cast (h1.trans (h3.trans h2.symm))
        linarith
      rw [heq]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
    have hsub1 : S₁ \ S₂ ⊆ (A ∩ affectedSet s ω x).biUnion fun u => (fPilot s ω' u).toFinset := by
      intro c hc
      rcases Finset.mem_sdiff.1 hc with ⟨hc1, hc2⟩
      have hck : c ∈ colorBin p s.q k := (Finset.mem_inter.1 hc1).2
      have hL1 : c ∈ LremSet s ω v := (Finset.mem_inter.1 hc1).1
      have hnotL2 : c ∉ LremSet s ω' v := fun hL2 => hc2 (Finset.mem_inter.2 ⟨hL2, hck⟩)
      simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotL2
      rcases hnotL2 with ⟨u, hadj, hf'⟩
      have hf1 : fPilot s ω u ≠ some c := (Finset.mem_filter.1 hL1).2 u hadj
      have haff : u ∈ affectedSet s ω x := by
        by_contra hna
        exact hf1 ((pilot_unchanged_of_notMem_affected s hna).2.2.1.symm.trans hf')
      exact Finset.mem_biUnion.2 ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, haff⟩,
        by simp [hf']⟩
    have hsub2 : S₂ \ S₁ ⊆ (A ∩ affectedSet s ω x).biUnion fun u => (fPilot s ω u).toFinset := by
      intro c hc
      rcases Finset.mem_sdiff.1 hc with ⟨hc2, hc1⟩
      have hck : c ∈ colorBin p s.q k := (Finset.mem_inter.1 hc2).2
      have hL2 : c ∈ LremSet s ω' v := (Finset.mem_inter.1 hc2).1
      have hnotL1 : c ∉ LremSet s ω v := fun hL1 => hc1 (Finset.mem_inter.2 ⟨hL1, hck⟩)
      simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotL1
      rcases hnotL1 with ⟨u, hadj, hf1⟩
      have hf2 : fPilot s ω' u ≠ some c := (Finset.mem_filter.1 hL2).2 u hadj
      have haff : u ∈ affectedSet s ω x := by
        by_contra hna
        exact hf2 ((pilot_unchanged_of_notMem_affected s hna).2.2.1.trans hf1)
      exact Finset.mem_biUnion.2 ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, haff⟩,
        by simp [hf1]⟩
    have hc1 : (S₁ \ S₂).card ≤ (A ∩ affectedSet s ω x).card := by
      calc
        (S₁ \ S₂).card ≤ ∑ u ∈ A ∩ affectedSet s ω x, ((fPilot s ω' u).toFinset).card :=
          (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A ∩ affectedSet s ω x, 1 := Finset.sum_le_sum fun u _ => by cases fPilot s ω' u <;> simp
        _ = (A ∩ affectedSet s ω x).card := by simp
    have hc2 : (S₂ \ S₁).card ≤ (A ∩ affectedSet s ω x).card := by
      calc
        (S₂ \ S₁).card ≤ ∑ u ∈ A ∩ affectedSet s ω x, ((fPilot s ω u).toFinset).card :=
          (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A ∩ affectedSet s ω x, 1 := Finset.sum_le_sum fun u _ => by cases fPilot s ω u <;> simp
        _ = (A ∩ affectedSet s ω x).card := by simp
    have hsum_m : ∑ u ∈ affectedSet s ω x, m ω u = 2 * ((A ∩ affectedSet s ω x).card : ℝ) := by
      dsimp only [m]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hf : (affectedSet s ω x).filter (· ∈ A) = A ∩ affectedSet s ω x := by
        ext u; simp [and_comm]
      rw [hf]
    have h1r : ((S₁ \ S₂).card : ℝ) ≤ ((A ∩ affectedSet s ω x).card : ℝ) := by exact_mod_cast hc1
    have h2r : ((S₂ \ S₁).card : ℝ) ≤ ((A ∩ affectedSet s ω x).card : ℝ) := by exact_mod_cast hc2
    linarith
  have hm_bnd : ∀ ω u, 0 ≤ m ω u ∧ m ω u ≤ 2 := fun _ u => by dsimp [m]; split_ifs <;> norm_num
  have hm_zero : ∀ ω u, u ∉ U_ord → m ω u = 0 := fun _ u hnot => by
    have hnotA : u ∉ A := fun hu => hnot (hA_sub hu)
    dsimp [m]; simp only [hnotA, ↓reduceIte]
  have hm_good : ∀ ω, (∀ w ∈ (∅ : Finset (Fin s.N)), (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) →
      ∑ u ∈ U_ord, m ω u ≤ 4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    intro ω _
    have hsum_eq : ∑ u ∈ U_ord, m ω u = 2 * (A.card : ℝ) := by
      dsimp only [m]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hf : U_ord.filter (· ∈ A) = A := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu => hA_sub hu
      rw [hf]
    rw [hsum_eq]
    have hAr : (A.card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hA_card
    have hlog2 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
    nlinarith
  have htail := hmaster s hd_m hd20 Yp U_ord ∅ ∅ m ((s.q : ℝ) / Real.log (s.q : ℝ))
    hUord (by simp) (by simp) hdep (fun h hh => absurd hh (Finset.notMem_empty h))
    hord hm_bnd hm_zero hm_good (by rw [one_mul])
  have hexp_eq : (pilotDist s hd20).expect Yp = (offerDist s hd20).expect Y :=
    pilotDist_expect_toOffer s hd20 Y
  have hprob_eq : (pilotDist s hd20).probOf {z | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Yp z - (pilotDist s hd20).expect Yp|} =
      (offerDist s hd20).probOf {ω | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    rw [hexp_eq]
    exact pilotDist_probOf_toOffer s hd20 {ω | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|}
  rw [hprob_eq] at htail
  have hEY := expect_Lrem_inter_bin_ge s hd50 v k
  have hsub : {ω : OfferSpace s | Y ω < (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ)} ⊆
      {ω : OfferSpace s | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change Y ω < (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ) at hlt
    have hge : (s.q : ℝ) / Real.log (s.q : ℝ) ≤ (offerDist s hd20).expect Y - Y ω := by
      have hexp' : (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ) +
          (1 : ℝ) / 1000000 * p.ε₀ * (binSize p s.q k : ℝ) ≤ (offerDist s hd20).expect Y := by
        linarith
      linarith
    have habs : (offerDist s hd20).expect Y - Y ω ≤ |Y ω - (offerDist s hd20).expect Y| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact hge.trans habs
  exact ((offerDist s hd20).probOf_mono hsub).trans htail

open Classical in
/-- **E2 (Pre-stage `hdeg_credit`)**: `|N_{Ho}(v) ∩ V_rem| > (1 - g) d + q / (4 log q)`
has probability `≤ 1 / q^100`. -/
theorem probOf_bad_deg_credit_pre_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d) (v : OrdV s),
        (offerDist s hd20).probOf
          {ω | (1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
            (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s ω u).card : ℕ) : ℝ)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hvs⟩ := pilot_vertex_sum_tail (c_t := (1 : ℝ) / 4) (by norm_num)
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 v
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
  have hA_le_d : A.card ≤ s.d := card_Ho_neighbors_le s v
  have hA_le_q : A.card ≤ s.q := hA_le_d.trans (by have := s.hq_lo; omega)
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hA_le_2q2 : A.card ≤ 2 * s.q ^ 2 := by nlinarith
  have hsum_w : ∑ _u ∈ A, (1 : ℝ) ≤ 2 * (s.q : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (A.card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hA_le_q
    linarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
  have htail := hvs s hd hd20 A (fun _ => (1 : ℝ)) (inVrem s) ((s.q : ℝ) / (4 * Real.log (s.q : ℝ)))
    hA_le_2q2 (fun _ _ => by norm_num) hsum_w
    (fun u _ ω₁ ω₂ hEq => inVrem_eventDependsOn_escNbrs s u ω₁ ω₂ fun z hz => hEq z (Finset.mem_union_left _ hz))
    (fun ω x u _ hna => (pilot_unchanged_of_notMem_affected s hna).2.2.2)
    (by ring_nf; exact le_rfl)
  let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if inVrem s ω u then (1 : ℝ) else 0
  have hY_eq : ∀ ω, (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s ω u).card : ℕ) : ℝ) = Y ω := by
    intro ω
    have hf : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s ω u) =
        A.filter fun u => inVrem s ω u := by ext u; simp [A]
    rw [hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hEY : (offerDist s hd20).expect Y ≤ (1 - TCC4Params.g) * (s.d : ℝ) := by
    dsimp only [Y]
    rw [FinDist.expect_sum]
    have hterm : ∀ u ∈ A, (offerDist s hd20).expect (fun ω => if inVrem s ω u then (1 : ℝ) else 0) =
        1 - TCC4Params.g := by
      intro u _
      have hf : (fun ω => if inVrem s ω u then (1 : ℝ) else 0) = FinDist.ind {ω | inVrem s ω u} := by
        funext ω; by_cases h : inVrem s ω u <;> simp [FinDist.ind, h]
      rw [hf, FinDist.expect_ind, offerDist_probOf_inVrem s hd20 u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h1g : 0 ≤ 1 - TCC4Params.g := by linarith [TCC4Params.g_lt_γ, γ_eq]
    have hAd_r : (A.card : ℝ) ≤ (s.d : ℝ) := Nat.cast_le.2 hA_le_d
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hAd_r h1g
  have hsub : {ω | (1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
      (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s ω u).card : ℕ) : ℝ)} ⊆
      {ω | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (1 - TCC4Params.g) * (s.d : ℝ) + _ < _ at hlt
    rw [hY_eq ω] at hlt
    exact (by linarith : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) ≤ Y ω - (offerDist s hd20).expect Y).trans (le_abs_self _)
  exact ((offerDist s hd20).probOf_mono hsub).trans htail

open Classical in
/-- **E3 (Pre-stage `haligned_head`)**: `|{u ∈ V_rem : ∃ c ∈ Q_k, T_c(u) = .inl w}|` exceeds
`(1 - g) * m_k + q / (4 log q)` with probability `≤ 1 / q^100`. -/
theorem probOf_bad_aligned_head_pre_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (w : Fin s.N) (k : Fin p.B),
        (offerDist s hd20).probOf
          {ω | (1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
            (((Finset.univ.filter fun u : OrdV s =>
              inVrem s ω u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = Sum.inl w).card : ℕ) : ℝ)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hvs⟩ := pilot_vertex_sum_tail (c_t := (1 : ℝ) / 4) (by norm_num)
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 w k
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s =>
    ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w
  have hA_le_mk : A.card ≤ binSize p s.q k := card_ord_sending_to_head_le_bin s w (colorBin p s.q k)
  have hmk_le_q : binSize p s.q k ≤ s.q := by
    have h1 : (colorBin p s.q k).card ≤ p.mainN s.q := (Finset.card_le_univ _).trans (by simp)
    exact h1.trans (mainN_le_q p s.q)
  have hA_le_q : A.card ≤ s.q := hA_le_mk.trans hmk_le_q
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hA_le_2q2 : A.card ≤ 2 * s.q ^ 2 := by nlinarith
  have hsum_w : ∑ _u ∈ A, (1 : ℝ) ≤ 2 * (s.q : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (A.card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hA_le_q
    linarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
  have htail := hvs s hd hd20 A (fun _ => (1 : ℝ)) (inVrem s) ((s.q : ℝ) / (4 * Real.log (s.q : ℝ)))
    hA_le_2q2 (fun _ _ => by norm_num) hsum_w
    (fun u _ ω₁ ω₂ hEq => inVrem_eventDependsOn_escNbrs s u ω₁ ω₂ fun z hz => hEq z (Finset.mem_union_left _ hz))
    (fun ω x u _ hna => (pilot_unchanged_of_notMem_affected s hna).2.2.2)
    (by ring_nf; exact le_rfl)
  let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if inVrem s ω u then (1 : ℝ) else 0
  have hY_eq : ∀ ω, (((Finset.univ.filter fun u : OrdV s =>
      inVrem s ω u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ) = Y ω := by
    intro ω
    have hf : (Finset.univ.filter fun u : OrdV s =>
        inVrem s ω u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w) =
        A.filter fun u => inVrem s ω u := by ext u; simp [A, and_comm]
    rw [hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hEY : (offerDist s hd20).expect Y ≤ (1 - TCC4Params.g) * (binSize p s.q k : ℝ) := by
    dsimp only [Y]
    rw [FinDist.expect_sum]
    have hterm : ∀ u ∈ A, (offerDist s hd20).expect (fun ω => if inVrem s ω u then (1 : ℝ) else 0) =
        1 - TCC4Params.g := by
      intro u _
      have hf : (fun ω => if inVrem s ω u then (1 : ℝ) else 0) = FinDist.ind {ω | inVrem s ω u} := by
        funext ω; by_cases h : inVrem s ω u <;> simp [FinDist.ind, h]
      rw [hf, FinDist.expect_ind, offerDist_probOf_inVrem s hd20 u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h1g : 0 ≤ 1 - TCC4Params.g := by linarith [TCC4Params.g_lt_γ, γ_eq]
    have hAmk_r : (A.card : ℝ) ≤ (binSize p s.q k : ℝ) := Nat.cast_le.2 hA_le_mk
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hAmk_r h1g
  have hsub : {ω | (1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
      (((Finset.univ.filter fun u : OrdV s =>
        inVrem s ω u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ)} ⊆
      {ω | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (1 - TCC4Params.g) * (binSize p s.q k : ℝ) + _ < _ at hlt
    rw [hY_eq ω] at hlt
    exact (by linarith : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) ≤ Y ω - (offerDist s hd20).expect Y).trans (le_abs_self _)
  exact ((offerDist s hd20).probOf_mono hsub).trans htail

/-- Helper: `u ∈ pilotBlanksSet s ω` depends only on `retNbrs s u` and is invariant outside `affectedSet`. -/
lemma pilotBlanks_local {p : TCC4Params} (s : SiteSetup p) (hd : 20 ≤ s.d) :
    (∀ u : OrdV s, ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z ∈ retNbrs s u, ω₁ z = ω₂ z) → (u ∈ pilotBlanksSet s ω₁ ↔ u ∈ pilotBlanksSet s ω₂)) ∧
    (∀ ω x u, u ∉ affectedSet s ω x →
      (u ∈ pilotBlanksSet s (Function.update ω x none) ↔ u ∈ pilotBlanksSet s ω)) := by
  classical
  refine ⟨fun u ω₁ ω₂ hEq => ?_, fun ω x u hna => ?_⟩
  · simp only [pilotBlanksSet, VremSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := inVrem_eventDependsOn_escNbrs s u ω₁ ω₂ fun z hz => hEq z (Finset.mem_union_left _ hz)
    have h2 := fPilot_dependsOn_retNbrs s hd u hEq
    simp only [Set.mem_ofPred_eq] at h1
    rw [h1, h2]
  · simp only [pilotBlanksSet, VremSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := pilot_unchanged_of_notMem_affected s hna
    rw [h.2.2.1, h.2.2.2]

/-- **E4 (`hpilot_blank_deg`)**: `|(pilotBlanksSet ω).filter (H.Adj x ·)| > 0.001 η q + q / log q`
has probability `≤ 1 / q^100`. -/
theorem probOf_bad_pilot_blank_deg_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d) (x : s.Site),
        (offerDist s hd20).probOf
          {ω | (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
            ((((pilotBlanksSet s ω).filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hvs⟩ := pilot_vertex_sum_tail (c_t := 1) zero_lt_one
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 x
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.H.Adj x (.inl u)
  have hA_le_q : A.card ≤ s.q := card_H_ord_neighbors_le s x
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hA_le_2q2 : A.card ≤ 2 * s.q ^ 2 := by nlinarith
  have hsum_w : ∑ _u ∈ A, (1 : ℝ) ≤ 2 * (s.q : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (A.card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hA_le_q
    linarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
  have hloc := pilotBlanks_local s hd20
  have htail := hvs s hd hd20 A (fun _ => (1 : ℝ)) (fun ω u => u ∈ pilotBlanksSet s ω)
    ((s.q : ℝ) / Real.log (s.q : ℝ)) hA_le_2q2 (fun _ _ => by norm_num) hsum_w
    (fun u _ => hloc.1 u) (fun ω x' u _ => hloc.2 ω x' u) (by rw [one_mul])
  let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0
  have hY_eq : ∀ ω, ((((pilotBlanksSet s ω).filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ) = Y ω := by
    intro ω
    have hf : (pilotBlanksSet s ω).filter (fun u => s.H.Adj x (.inl u)) =
        A.filter fun u => u ∈ pilotBlanksSet s ω := by ext u; simp [A, and_comm]
    rw [hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hEY : (offerDist s hd20).expect Y ≤ (1 : ℝ) / 1000 * p.η * (s.q : ℝ) := by
    dsimp only [Y]
    rw [FinDist.expect_sum]
    have hterm : ∀ u ∈ A,
        (offerDist s hd20).expect (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) ≤
          (1 : ℝ) / 1000 * p.η := by
      intro u _
      have hf : (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) =
          FinDist.ind {ω | u ∈ pilotBlanksSet s ω} := by
        funext ω; by_cases h : u ∈ pilotBlanksSet s ω <;> simp [FinDist.ind, h]
      rw [hf, FinDist.expect_ind]
      have h1 := offerDist_probOf_in_pilotBlanks_le s hd20 u
      have := p.η_pos
      linarith
    calc
      ∑ u ∈ A, (offerDist s hd20).expect (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) ≤
          ∑ _u ∈ A, ((1 : ℝ) / 1000 * p.η) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * ((1 : ℝ) / 1000 * p.η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.q : ℝ) * ((1 : ℝ) / 1000 * p.η) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le_q) (by have := p.η_pos; positivity)
      _ = (1 : ℝ) / 1000 * p.η * (s.q : ℝ) := by ring
  have hsub : {ω | (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
      ((((pilotBlanksSet s ω).filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ)} ⊆
      {ω | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + _ < _ at hlt
    rw [hY_eq ω] at hlt
    exact (by linarith : (s.q : ℝ) / Real.log (s.q : ℝ) ≤ Y ω - (offerDist s hd20).expect Y).trans (le_abs_self _)
  dsimp only at htail
  have hY_cl : Y = fun ω => ∑ u ∈ A, @ite ℝ (u ∈ pilotBlanksSet s ω) (Classical.propDecidable _) 1 0 :=
    funext fun ω => Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ pilotBlanksSet s ω <;> simp only [h, ↓reduceIte]
  exact ((offerDist s hd20).probOf_mono hsub).trans (by rwa [hY_cl])

/-- **E5 (`hpilot_blank_res_head`)**: Reserve-head blank count exceeds `0.001 η r_q + q / log q`
with probability `≤ 1 / q^100`. -/
theorem probOf_bad_pilot_blank_res_head_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d) (w : Fin s.N),
        (offerDist s hd20).probOf
          {ω | (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
            ((((pilotBlanksSet s ω).filter fun u =>
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hvs⟩ := pilot_vertex_sum_tail (c_t := 1) zero_lt_one
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 w
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s =>
    ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
  have hA_le_rq : A.card ≤ p.rq s.q := card_ord_reserve_to_head_le s w
  have hrq_le_q : p.rq s.q ≤ s.q := rq_le_q p s.q
  have hA_le_q : A.card ≤ s.q := hA_le_rq.trans hrq_le_q
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hA_le_2q2 : A.card ≤ 2 * s.q ^ 2 := by nlinarith
  have hsum_w : ∑ _u ∈ A, (1 : ℝ) ≤ 2 * (s.q : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (A.card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hA_le_q
    linarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
  have hloc := pilotBlanks_local s hd20
  have htail := hvs s hd hd20 A (fun _ => (1 : ℝ)) (fun ω u => u ∈ pilotBlanksSet s ω)
    ((s.q : ℝ) / Real.log (s.q : ℝ)) hA_le_2q2 (fun _ _ => by norm_num) hsum_w
    (fun u _ => hloc.1 u) (fun ω x' u _ => hloc.2 ω x' u) (by rw [one_mul])
  let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0
  have hY_eq : ∀ ω, ((((pilotBlanksSet s ω).filter fun u =>
      ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ) = Y ω := by
    intro ω
    have hf : (pilotBlanksSet s ω).filter (fun u =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w) =
        A.filter fun u => u ∈ pilotBlanksSet s ω := by ext u; simp [A, and_comm]
    rw [hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have hEY : (offerDist s hd20).expect Y ≤ (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := by
    dsimp only [Y]
    rw [FinDist.expect_sum]
    have hterm : ∀ u ∈ A,
        (offerDist s hd20).expect (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) ≤
          (1 : ℝ) / 1000 * p.η := by
      intro u _
      have hf : (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) =
          FinDist.ind {ω | u ∈ pilotBlanksSet s ω} := by
        funext ω; by_cases h : u ∈ pilotBlanksSet s ω <;> simp [FinDist.ind, h]
      rw [hf, FinDist.expect_ind]
      have h1 := offerDist_probOf_in_pilotBlanks_le s hd20 u
      have := p.η_pos
      linarith
    calc
      ∑ u ∈ A, (offerDist s hd20).expect (fun ω => if u ∈ pilotBlanksSet s ω then (1 : ℝ) else 0) ≤
          ∑ _u ∈ A, ((1 : ℝ) / 1000 * p.η) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * ((1 : ℝ) / 1000 * p.η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.rq s.q : ℝ) * ((1 : ℝ) / 1000 * p.η) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le_rq) (by have := p.η_pos; positivity)
      _ = (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := by ring
  have hsub : {ω | (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
      ((((pilotBlanksSet s ω).filter fun u =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ)} ⊆
      {ω | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + _ < _ at hlt
    rw [hY_eq ω] at hlt
    exact (by linarith : (s.q : ℝ) / Real.log (s.q : ℝ) ≤ Y ω - (offerDist s hd20).expect Y).trans (le_abs_self _)
  dsimp only at htail
  have hY_cl : Y = fun ω => ∑ u ∈ A, @ite ℝ (u ∈ pilotBlanksSet s ω) (Classical.propDecidable _) 1 0 :=
    funext fun ω => Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ pilotBlanksSet s ω <;> simp only [h, ↓reduceIte]
  exact ((offerDist s hd20).probOf_mono hsub).trans (by rwa [hY_cl])

/-- **E6 (`hpilot_blank_block`)**: Block-`i` blank weight exceeds `0.001 η α_i q + q / log q`
with probability `≤ 1 / q^100`. -/
theorem probOf_bad_pilot_blank_block_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (i : Fin s.numBlocks),
        (offerDist s hd20).probOf
          {ω | (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
            ∑ u ∈ pilotBlanksSet s ω, s.blockWeight i (.inl u)} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d₀, hd₀, hvs⟩ := pilot_vertex_sum_tail (c_t := 1) zero_lt_one
  refine ⟨d₀, hd₀, ?_⟩
  intro p s hd hd20 i
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)
  have hA_le : A.card ≤ 2 * s.q ^ 2 := card_ord_pos_blockWeight_le_two_q_sq s i
  have hsum_w : ∑ u ∈ A, s.blockWeight i (.inl u) ≤ 2 * (s.q : ℝ) := by
    have h1 := (Finset.sum_le_univ_sum_of_nonneg (s := A) fun u => s.hweight_nonneg i (.inl u)).trans
      (sum_ord_blockWeight_le s i)
    have hcut1 : s.cutRatio i ≤ 1 := (s.hcut_le i).trans (K_lt_one p).le
    nlinarith [show (0 : ℝ) ≤ (s.q : ℝ) from Nat.cast_nonneg _]
  have hloc := pilotBlanks_local s hd20
  have htail := hvs s hd hd20 A (fun u => s.blockWeight i (.inl u)) (fun ω u => u ∈ pilotBlanksSet s ω)
    ((s.q : ℝ) / Real.log (s.q : ℝ)) hA_le
    (fun u _ => ⟨s.hweight_nonneg i (.inl u), ord_blockWeight_le_one s i u⟩) hsum_w
    (fun u _ => hloc.1 u) (fun ω x' u _ => hloc.2 ω x' u) (by rw [one_mul])
  let Y : OfferSpace s → ℝ := fun ω => ∑ u ∈ A, if u ∈ pilotBlanksSet s ω then s.blockWeight i (.inl u) else 0
  have hY_eq : ∀ ω, (∑ u ∈ pilotBlanksSet s ω, s.blockWeight i (.inl u)) = Y ω := by
    intro ω
    dsimp only [Y]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun u hu => (Finset.mem_filter.1 hu).2) fun u hu hnot => ?_
    have hle0 : s.blockWeight i (.inl u) ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hgt⟩, hu⟩)
    exact le_antisymm hle0 (s.hweight_nonneg i (.inl u))
  have hEY : (offerDist s hd20).expect Y ≤ (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) := by
    dsimp only [Y]
    rw [FinDist.expect_sum]
    have hterm : ∀ u ∈ A,
        (offerDist s hd20).expect (fun ω => if u ∈ pilotBlanksSet s ω then s.blockWeight i (.inl u) else 0) ≤
          ((1 : ℝ) / 1000 * p.η) * s.blockWeight i (.inl u) := by
      intro u _
      have hf : (fun ω => if u ∈ pilotBlanksSet s ω then s.blockWeight i (.inl u) else 0) =
          fun ω => s.blockWeight i (.inl u) * FinDist.ind {ω | u ∈ pilotBlanksSet s ω} ω := by
        funext ω; by_cases h : u ∈ pilotBlanksSet s ω <;> simp [FinDist.ind, h]
      rw [hf, FinDist.expect_const_mul, FinDist.expect_ind]
      have h1 := offerDist_probOf_in_pilotBlanks_le s hd20 u
      have := p.η_pos
      have hwu := s.hweight_nonneg i (.inl u)
      nlinarith
    have hsw : ∑ u ∈ A, s.blockWeight i (.inl u) ≤ s.cutRatio i * (s.q : ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg (s := A) fun u => s.hweight_nonneg i (.inl u)).trans
        (sum_ord_blockWeight_le s i)
    calc
      ∑ u ∈ A, _ ≤ ∑ u ∈ A, ((1 : ℝ) / 1000 * p.η) * s.blockWeight i (.inl u) := Finset.sum_le_sum hterm
      _ = ((1 : ℝ) / 1000 * p.η) * ∑ u ∈ A, s.blockWeight i (.inl u) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 : ℝ) / 1000 * p.η) * (s.cutRatio i * (s.q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsw (by have := p.η_pos; positivity)
      _ = (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) := by ring
  have hsub : {ω | (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
      ∑ u ∈ pilotBlanksSet s ω, s.blockWeight i (.inl u)} ⊆
      {ω | (s.q : ℝ) / Real.log (s.q : ℝ) ≤ |Y ω - (offerDist s hd20).expect Y|} := by
    intro ω hlt
    change (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + _ < _ at hlt
    rw [hY_eq ω] at hlt
    exact (by linarith : (s.q : ℝ) / Real.log (s.q : ℝ) ≤ Y ω - (offerDist s hd20).expect Y).trans (le_abs_self _)
  dsimp only at htail
  have hY_cl : Y = fun ω => ∑ u ∈ A, @ite ℝ (u ∈ pilotBlanksSet s ω) (Classical.propDecidable _) (s.blockWeight i (.inl u)) 0 :=
    funext fun ω => Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ pilotBlanksSet s ω <;> simp only [h, ↓reduceIte]
  exact ((offerDist s hd20).probOf_mono hsub).trans (by rwa [hY_cl])

/-- Helper: `|(if P then (if J then 1 else 0) - γ else 0) - (if P' then (if J' then 1 else 0) - γ else 0)| ≤ 1`. -/
lemma abs_sub_JBit_term_le_one (P P' : Prop) [Decidable P] [Decidable P'] (J J' : Bool) :
    |(if P then (if J then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
     (if P' then (if J' then (1 : ℝ) else 0) - TCC4Params.γ else 0)| ≤ 1 := by
  have hγ : TCC4Params.γ = (1 : ℝ) / 100 := γ_eq
  split_ifs <;> cases J <;> cases J' <;> simp [hγ] <;> norm_num

/-- Helper: count of ordinary vertices sending a raw offer to some `w ∈ W_watch` is at most
`∑ w ∈ W_watch, rawDegHead s ω w`. -/
lemma card_rawSendersToWatch_le {p : TCC4Params} (s : SiteSetup p) (ω : OfferSpace s)
    (W_watch : Finset (Fin s.N)) :
    (Finset.univ.filter fun u : OrdV s =>
      ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧
        ∃ w ∈ W_watch, s.targetHead u c_u = .inl w).card ≤
      ∑ w ∈ W_watch, rawDegHead s ω w := by
  classical
  have hsub : (Finset.univ.filter fun u : OrdV s =>
      ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧
        ∃ w ∈ W_watch, s.targetHead u c_u = .inl w) ⊆
      W_watch.biUnion fun w => Finset.univ.filter fun u : OrdV s =>
        ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w := by
    intro u hu
    rcases (Finset.mem_filter.1 hu).2 with ⟨c_u, hraw, w, hw, ht⟩
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ u, c_u, hraw, ht⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **E7 (Pre-cap `htails_W`)**: `|∑_{c ∈ Q_k} 1_{c ∈ L_rem v} (1_{JBit(T_c(v))} - γ)|`
exceeds `q / (4 log q)` with probability `≤ 1 / q^100`. -/
theorem probOf_bad_tails_W_pre_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (v : OrdV s) (k : Fin p.B),
        (pilotDist s hd20).probOf
          {z | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
            |∑ c ∈ colorBin p s.q k,
              if c ∈ LremSet s (toOffer s z) v then
                (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
              else 0|} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d1, hd1, hmaster⟩ := pilot_local_lipschitz_tail (c_t := (1 : ℝ) / 16) (by norm_num)
  obtain ⟨q_log, _, hq_log⟩ := exists_const_mul_log_pow_le_pow 160 5
  refine ⟨max d1 q_log, le_trans hd1 (le_max_left _ _), ?_⟩
  intro p s hd hd20 v k
  have hd_m : d1 ≤ s.d := le_trans (le_max_left _ _) hd
  have hq_ge : q_log ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
  let Qk : Finset (Fin (p.mainN s.q)) := colorBin p s.q k
  let W_watch : Finset (Fin s.N) := Finset.univ.filter fun w : Fin s.N =>
    ∃ c ∈ Qk, s.targetHead v c = .inl w
  let U_head : Finset s.Head := Qk.image fun c => s.targetHead v c
  let U_ord : Finset (OrdV s) := A.biUnion (retNbrs s) ∪ W_watch.biUnion (hitSupp s)
  have hA_card : A.card ≤ s.q := (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
  have hQk_card : Qk.card ≤ s.q := ((Finset.card_le_univ Qk).trans (by simp)).trans (mainN_le_q p s.q)
  have hW_card : W_watch.card ≤ s.q := by
    have hinj : W_watch.card ≤ Qk.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ c ∈ Qk, s.targetHead v c = .inl w then Classical.choose h else
          ⟨0, mainN_pos_of_pos p (by omega)⟩) ?_ ?_
      · intro w hw
        have hex : ∃ c ∈ Qk, s.targetHead v c = .inl w := (Finset.mem_filter.1 hw).2
        simp only [Finset.mem_coe, dite_eq_left hex]
        exact (Classical.choose_spec hex).1
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hex₁ : ∃ c ∈ Qk, s.targetHead v c = .inl w₁ := (Finset.mem_filter.1 hw₁).2
        have hex₂ : ∃ c ∈ Qk, s.targetHead v c = .inl w₂ := (Finset.mem_filter.1 hw₂).2
        simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
        have ht₁ := (Classical.choose_spec hex₁).2
        have ht₂ := (Classical.choose_spec hex₂).2
        rw [hEq] at ht₁
        exact Sum.inl.inj (ht₁.symm.trans ht₂)
    exact hinj.trans hQk_card
  have hUhead_card : U_head.card ≤ 2 * s.q := by
    have h1 := Finset.card_image_le (f := fun c => s.targetHead v c) (s := Qk)
    dsimp only [U_head]; omega
  have hWwatch_card : W_watch.card ≤ 2 * s.q := by omega
  have hUord_card : U_ord.card ≤ 10 * s.q ^ 5 := by
    have hq1 : 1 ≤ s.q := by omega
    have h1 : (A.biUnion (retNbrs s)).card ≤ 5 * s.q ^ 4 := by
      calc
        _ ≤ ∑ u ∈ A, (retNbrs s u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
        _ = A.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s.q * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ hA_card
        _ = 5 * s.q ^ 4 := by ring
    have h2 : (W_watch.biUnion (hitSupp s)).card ≤ 5 * s.q ^ 5 := by
      calc
        _ ≤ ∑ w ∈ W_watch, (hitSupp s w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ W_watch, 5 * s.q ^ 4 := Finset.sum_le_sum fun w _ => card_hitSupp_le s w
        _ = W_watch.card * (5 * s.q ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s.q * (5 * s.q ^ 4) := Nat.mul_le_mul_right _ hW_card
        _ = 5 * s.q ^ 5 := by ring
    have hq45 : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ hq1 (by omega : 4 ≤ 5)
    have hu := Finset.card_union_le (A.biUnion (retNbrs s)) (W_watch.biUnion (hitSupp s))
    dsimp only [U_ord]; omega
  have hA_sub : A ⊆ U_ord := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, self_mem_retNbrs s u⟩)
  -- Scale by `1/2` so the local influence weight `m ≤ 3/2 ≤ 2`.
  let Yraw : PilotSpace s → ℝ := fun z =>
    ∑ c ∈ Qk, if c ∈ LremSet s (toOffer s z) v then
      (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0
  let Y : PilotSpace s → ℝ := fun z => (1 / 2 : ℝ) * Yraw z
  let isSenderW : OfferSpace s → OrdV s → Prop := fun ω u =>
    ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ ∃ w ∈ W_watch, s.targetHead u c_u = .inl w
  let m : OfferSpace s → OrdV s → ℝ := fun ω u =>
    (if u ∈ A then (1 : ℝ) else 0) + (if u ∈ U_ord ∧ isSenderW ω u then (1 / 2 : ℝ) else 0)
  have hdep : ProbTools.DependsOn Y (U_ord.image Sum.inl ∪ U_head.image Sum.inr) := by
    intro z₁ z₂ hEq
    dsimp only [Y, Yraw]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hL : c ∈ LremSet s (toOffer s z₁) v ↔ c ∈ LremSet s (toOffer s z₂) v := by
      simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall₂_congr fun u hadj => ?_
      have hu : u ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩
      have hf := fPilot_dependsOn_retNbrs s hd20 u (ω₁ := toOffer s z₁) (ω₂ := toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨u', Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hu'⟩), rfl⟩))
      rw [hf]
    have hJ : JBit s z₁ (s.targetHead v c) = JBit s z₂ (s.targetHead v c) := by
      have hh : s.targetHead v c ∈ U_head := Finset.mem_image.2 ⟨c, hc, rfl⟩
      unfold JBit
      cases hth : s.targetHead v c with
      | inr uc =>
        have hgh : z₁ (.inr (.inr uc)) = z₂ (.inr (.inr uc)) :=
          hEq (.inr (.inr uc)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        exact hgh
      | inl w =>
        have hgh : z₁ (.inr (.inl w)) = z₂ (.inr (.inl w)) :=
          hEq (.inr (.inl w)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        have hw : w ∈ W_watch := Finset.mem_filter.2 ⟨Finset.mem_univ w, c, hc, hth⟩
        have hhit := realHit_eventDependsOn_hitSupp s hd20 w (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
          hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u', Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, hu'⟩), rfl⟩))
        simp only [Set.mem_ofPred_eq] at hhit
        simp only [hgh, hhit]
    by_cases h1 : c ∈ LremSet s (toOffer s z₁) v
    · simp only [h1, hL.1 h1, hJ, ↓reduceIte]
    · simp only [h1, mt hL.2 h1, ↓reduceIte]
  have hghost : ∀ h ∈ U_head, ∀ z : PilotSpace s, |Y z - Y (Function.update z (.inr h) false)| ≤ 1 := by
    intro h hh z
    rcases Finset.mem_image.1 hh with ⟨c₀, hc₀, rfl⟩
    let z' := Function.update z (.inr (s.targetHead v c₀)) false
    have hoff : toOffer s z' = toOffer s z := toOffer_update_inr s z (s.targetHead v c₀)
    dsimp only [Y, Yraw]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.sum_sub_distrib]
    have hother : ∀ c ∈ Qk, c ≠ c₀ →
        (if c ∈ LremSet s (toOffer s z) v then
          (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
        (if c ∈ LremSet s (toOffer s z') v then
          (if JBit s z' (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) = 0 := by
      intro c _ hne
      have hth_ne : s.targetHead v c ≠ s.targetHead v c₀ :=
        fun hEq => hne (targetHead_injective_color s v hEq)
      have hJeq : JBit s z' (s.targetHead v c) = JBit s z (s.targetHead v c) := by
        unfold JBit
        cases hth : s.targetHead v c with
        | inl w =>
          have hupd : z' (.inr (.inl w)) = z (.inr (.inl w)) :=
            Function.update_of_ne (fun hEq => hth_ne (hth.trans (Sum.inr.inj hEq))) _ _
          dsimp only; rw [hoff, hupd]
        | inr uc =>
          have hupd : z' (.inr (.inr uc)) = z (.inr (.inr uc)) :=
            Function.update_of_ne (fun hEq => hth_ne (hth.trans (Sum.inr.inj hEq))) _ _
          exact hupd
      rw [hoff, hJeq, sub_self]
    rw [Finset.sum_eq_single c₀ hother (fun hnot => absurd hc₀ hnot)]
    have h1 := abs_sub_JBit_term_le_one (c₀ ∈ LremSet s (toOffer s z) v)
      (c₀ ∈ LremSet s (toOffer s z') v) (JBit s z (s.targetHead v c₀)) (JBit s z' (s.targetHead v c₀))
    linarith
  have hord : ∀ x ∈ U_ord, ∀ z : PilotSpace s,
      |Y z - Y (Function.update z (.inl x) none)| ≤
        ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u := by
    intro x _ z
    let z' := Function.update z (.inl x) none
    set ω := toOffer s z
    have hupd : toOffer s z' = Function.update ω x none := toOffer_update_inl s z x
    dsimp only [Y, Yraw]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    let C_L : Finset (Fin (p.mainN s.q)) :=
      Qk.filter fun c => ¬ (c ∈ LremSet s ω v ↔ c ∈ LremSet s (toOffer s z') v)
    let C_J : Finset (Fin (p.mainN s.q)) :=
      Qk.filter fun c => JBit s z (s.targetHead v c) ≠ JBit s z' (s.targetHead v c)
    have hsum_le :
        (∑ c ∈ Qk,
          |(if c ∈ LremSet s ω v then (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
           (if c ∈ LremSet s (toOffer s z') v then (if JBit s z' (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0)|) ≤
        (C_L.card : ℝ) + (C_J.card : ℝ) := by
      calc
        _ ≤ ∑ c ∈ Qk, ((if c ∈ C_L then (1 : ℝ) else 0) + (if c ∈ C_J then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          by_cases hL : c ∈ LremSet s ω v ↔ c ∈ LremSet s (toOffer s z') v
          · by_cases hJ : JBit s z (s.targetHead v c) = JBit s z' (s.targetHead v c)
            · have h0 : (if c ∈ LremSet s ω v then (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
                  (if c ∈ LremSet s (toOffer s z') v then (if JBit s z' (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) = 0 := by
                by_cases h1 : c ∈ LremSet s ω v
                · simp only [h1, hL.1 h1, hJ, sub_self, ↓reduceIte]
                · simp only [h1, mt hL.2 h1, sub_self, ↓reduceIte]
              rw [h0, abs_zero]
              positivity
            · have hcJ : c ∈ C_J := Finset.mem_filter.2 ⟨hc, hJ⟩
              have h1 := abs_sub_JBit_term_le_one (c ∈ LremSet s ω v) (c ∈ LremSet s (toOffer s z') v)
                (JBit s z (s.targetHead v c)) (JBit s z' (s.targetHead v c))
              simp only [hcJ, ↓reduceIte]
              linarith [show (0 : ℝ) ≤ if c ∈ C_L then 1 else 0 by positivity]
          · have hcL : c ∈ C_L := Finset.mem_filter.2 ⟨hc, hL⟩
            have h1 := abs_sub_JBit_term_le_one (c ∈ LremSet s ω v) (c ∈ LremSet s (toOffer s z') v)
              (JBit s z (s.targetHead v c)) (JBit s z' (s.targetHead v c))
            simp only [hcL, ↓reduceIte]
            linarith [show (0 : ℝ) ≤ if c ∈ C_J then 1 else 0 by positivity]
        _ = (C_L.card : ℝ) + (C_J.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          have h1 : Qk.filter (· ∈ C_L) = C_L := by ext c; simp [C_L]
          have h2 : Qk.filter (· ∈ C_J) = C_J := by ext c; simp [C_J]
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hCL_le : C_L.card ≤ 2 * (A ∩ affectedSet s ω x).card := by
      have hsubL : C_L ⊆ (A ∩ affectedSet s ω x).biUnion
          fun u => (fPilot s ω u).toFinset ∪ (fPilot s (Function.update ω x none) u).toFinset := by
        intro c hc
        have hne : ¬ (c ∈ LremSet s ω v ↔ c ∈ LremSet s (Function.update ω x none) v) := by
          simpa [hupd] using (Finset.mem_filter.1 hc).2
        have hor : (c ∈ LremSet s ω v ∧ c ∉ LremSet s (Function.update ω x none) v) ∨
            (c ∈ LremSet s (Function.update ω x none) v ∧ c ∉ LremSet s ω v) := by tauto
        rcases hor with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h2
          rcases h2 with ⟨u, hadj, hf'⟩
          have hf1 : fPilot s ω u ≠ some c := (Finset.mem_filter.1 h1).2 u hadj
          have haff : u ∈ affectedSet s ω x := by
            by_contra hna
            exact hf1 ((pilot_unchanged_of_notMem_affected s hna).2.2.1.symm.trans hf')
          exact Finset.mem_biUnion.2 ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, haff⟩,
            Finset.mem_union_right _ (by simp [hf'])⟩
        · simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h1
          rcases h1 with ⟨u, hadj, hf1⟩
          have hf2 : fPilot s (Function.update ω x none) u ≠ some c := (Finset.mem_filter.1 h2).2 u hadj
          have haff : u ∈ affectedSet s ω x := by
            by_contra hna
            exact hf2 ((pilot_unchanged_of_notMem_affected s hna).2.2.1.trans hf1)
          exact Finset.mem_biUnion.2 ⟨u, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, haff⟩,
            Finset.mem_union_left _ (by simp [hf1])⟩
      calc
        C_L.card ≤ ∑ u ∈ A ∩ affectedSet s ω x,
            ((fPilot s ω u).toFinset ∪ (fPilot s (Function.update ω x none) u).toFinset).card :=
          (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A ∩ affectedSet s ω x, 2 := Finset.sum_le_sum fun u _ => by
          have hu := Finset.card_union_le (fPilot s ω u).toFinset (fPilot s (Function.update ω x none) u).toFinset
          have h1 : (fPilot s ω u).toFinset.card ≤ 1 := by cases fPilot s ω u <;> simp
          have h2 : (fPilot s (Function.update ω x none) u).toFinset.card ≤ 1 := by
            cases fPilot s (Function.update ω x none) u <;> simp
          omega
        _ = 2 * (A ∩ affectedSet s ω x).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hCJ_le : C_J.card ≤ ((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card := by
      have hex_u : ∀ c ∈ C_J, ∃ u ∈ (affectedSet s ω x).filter (fun u => u ∈ U_ord ∧ isSenderW ω u),
          ∃ w : Fin s.N, s.targetHead v c = .inl w ∧
            ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w := by
        intro c hc
        rcases Finset.mem_filter.1 hc with ⟨hcQ, hJne⟩
        cases hth : s.targetHead v c with
        | inr uc =>
          exfalso; apply hJne
          have hgh : z' (.inr (.inr uc)) = z (.inr (.inr uc)) := Function.update_of_ne (by simp) _ _
          unfold JBit; simp only [hth]; exact hgh.symm
        | inl w =>
          have hgh : z' (.inr (.inl w)) = z (.inr (.inl w)) := Function.update_of_ne (by simp) _ _
          have hhit_ne : realHit s (Function.update ω x none) w ≠ realHit s ω w := by
            intro hEq; apply hJne
            unfold JBit; simp only [hth]; rw [hupd, hgh, hEq]
          rcases exists_affected_raw_sender_of_realHit_change s hhit_ne with ⟨u, haff, c_u, hraw, htuw⟩
          have hwW : w ∈ W_watch := Finset.mem_filter.2 ⟨Finset.mem_univ w, c, hcQ, hth⟩
          have huU : u ∈ U_ord := Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨w, hwW, Finset.mem_biUnion.2
              ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, c_u, htuw⟩, self_mem_retNbrs s u⟩⟩)
          exact ⟨u, Finset.mem_filter.2 ⟨haff, huU, c_u, hraw, w, hwW, htuw⟩, w, rfl, c_u, hraw, htuw⟩
      refine Finset.card_le_card_of_injOn
        (fun c => if h : c ∈ C_J then Classical.choose (hex_u c h) else v) ?_ ?_
      · intro c hc
        have hc' : c ∈ C_J := Finset.mem_coe.1 hc
        simp only [Finset.mem_coe, dite_eq_left hc']
        exact (Classical.choose_spec (hex_u c hc')).1
      · intro c₁ hc₁ c₂ hc₂ hEq
        have hc₁' : c₁ ∈ C_J := Finset.mem_coe.1 hc₁
        have hc₂' : c₂ ∈ C_J := Finset.mem_coe.1 hc₂
        simp only [dite_eq_left hc₁', dite_eq_left hc₂'] at hEq
        rcases (Classical.choose_spec (hex_u c₁ hc₁')).2 with ⟨w₁, hvc₁, cu₁, hraw₁, htu₁⟩
        rcases (Classical.choose_spec (hex_u c₂ hc₂')).2 with ⟨w₂, hvc₂, cu₂, hraw₂, htu₂⟩
        rw [hEq] at hraw₁ htu₁
        have hcu : cu₁ = cu₂ := Option.some.inj (hraw₁.symm.trans hraw₂)
        have hwEq : w₁ = w₂ := Sum.inl.inj ((hcu ▸ htu₁).symm.trans htu₂)
        exact targetHead_injective_color s v (hvc₁.trans ((congrArg Sum.inl hwEq).trans hvc₂.symm))
    have hsum_m : ∑ u ∈ affectedSet s ω x, m ω u =
        ((A ∩ affectedSet s ω x).card : ℝ) +
          (1 / 2 : ℝ) * (((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) := by
      dsimp only [m]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ (1 / 2 : ℝ)]
      have hf : (affectedSet s ω x).filter (· ∈ A) = A ∩ affectedSet s ω x := by
        ext u; simp [and_comm]
      rw [hf]
    have hCLr : (C_L.card : ℝ) ≤ 2 * ((A ∩ affectedSet s ω x).card : ℝ) := by exact_mod_cast hCL_le
    have hCJr : (C_J.card : ℝ) ≤ (((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) := by
      exact_mod_cast hCJ_le
    linarith
  have hm_bnd : ∀ ω u, 0 ≤ m ω u ∧ m ω u ≤ 2 := fun _ _ => by dsimp [m]; split_ifs <;> norm_num
  have hm_zero : ∀ ω u, u ∉ U_ord → m ω u = 0 := fun ω u hnot => by
    have h1 : u ∉ A := fun hu => hnot (hA_sub hu)
    have h2 : ¬ (u ∈ U_ord ∧ isSenderW ω u) := fun h => hnot h.1
    dsimp [m]; simp only [h1, h2, ↓reduceIte, add_zero]
  have hm_good : ∀ ω, (∀ w ∈ W_watch, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) →
      ∑ u ∈ U_ord, m ω u ≤ 4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    intro ω hW
    dsimp only [m]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (U_ord.filter (· ∈ A)).card ≤ s.q :=
      (Finset.card_le_card fun u hu => (Finset.mem_filter.1 hu).2).trans hA_card
    have h2 : ((U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) ≤
        (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      have hsub : (U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u) ⊆
          Finset.univ.filter fun u : OrdV s => isSenderW ω u :=
        fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.2⟩
      have hc : (U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card ≤
          ∑ w ∈ W_watch, rawDegHead s ω w :=
        (Finset.card_le_card hsub).trans (card_rawSendersToWatch_le s ω W_watch)
      calc
        ((U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) ≤
            ∑ w ∈ W_watch, (rawDegHead s ω w : ℝ) := by exact_mod_cast hc
        _ ≤ ∑ _w ∈ W_watch, (Real.log (s.q : ℝ)) ^ 2 := Finset.sum_le_sum hW
        _ = (W_watch.card : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hW_card) (sq_nonneg _)
    have h1r : ((U_ord.filter (· ∈ A)).card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast h1
    have hlog2 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
    have hq0 : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htail := hmaster s hd_m hd20 Y U_ord U_head W_watch m ((s.q : ℝ) / (16 * Real.log (s.q : ℝ)))
    hUord_card hUhead_card hWwatch_card hdep hghost hord hm_bnd hm_zero hm_good (by ring_nf; exact le_rfl)
  have hmean_small : |(pilotDist s hd20).expect Yraw| ≤ (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) := by
    have hdec := expect_JBit_Lrem_bin_dev_le s hd20 v k
    have hq_b := hq_log s.q hq_ge
    refine hdec.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h5 : (Real.log (s.q : ℝ)) ^ 4 * (8 * Real.log (s.q : ℝ)) = 8 * (Real.log (s.q : ℝ)) ^ 5 := by ring
    linarith
  have hsub : {z : PilotSpace s | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) < |Yraw z|} ⊆
      {z : PilotSpace s | (s.q : ℝ) / (16 * Real.log (s.q : ℝ)) ≤ |Y z - (pilotDist s hd20).expect Y|} := by
    intro z hlt
    change (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) < |Yraw z| at hlt
    change (s.q : ℝ) / (16 * Real.log (s.q : ℝ)) ≤ |Y z - (pilotDist s hd20).expect Y|
    have hexpY : (pilotDist s hd20).expect Y = (1 / 2 : ℝ) * (pilotDist s hd20).expect Yraw :=
      FinDist.expect_const_mul _ _ _
    have hdiff : |Y z - (pilotDist s hd20).expect Y| =
        (1 / 2 : ℝ) * |Yraw z - (pilotDist s hd20).expect Yraw| := by
      dsimp only [Y]; rw [hexpY, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hdiff]
    have htri : |Yraw z| - |(pilotDist s hd20).expect Yraw| ≤ |Yraw z - (pilotDist s hd20).expect Yraw| :=
      abs_sub_abs_le_abs_sub _ _
    have h4 : (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) = 4 * ((s.q : ℝ) / (16 * Real.log (s.q : ℝ))) := by ring
    have h8 : (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) = 2 * ((s.q : ℝ) / (16 * Real.log (s.q : ℝ))) := by ring
    linarith
  exact ((pilotDist s hd20).probOf_mono hsub).trans htail

open Classical in
/-- **E8 (Pre-stage `htails_U`)**: `|∑_{u ∈ N_{Ho}(v)} 1_{u ∈ V_rem} (1_{JBit(T_c(u))} - γ)|`
exceeds `q / (8 log q)` with probability `≤ 1 / q^100`. -/
theorem probOf_bad_tails_U_pre_le :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (v : OrdV s) (c : Fin (p.mainN s.q)),
        (pilotDist s hd20).probOf
          {z | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) <
            |∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
              if u ∈ VremSet s (toOffer s z) then
                (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
              else 0|} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  obtain ⟨d1, hd1, hmaster⟩ := pilot_local_lipschitz_tail (c_t := (1 : ℝ) / 16) (by norm_num)
  obtain ⟨q_log, _, hq_log⟩ := exists_const_mul_log_pow_le_pow 640 1
  refine ⟨max d1 q_log, le_trans hd1 (le_max_left _ _), ?_⟩
  intro p s hd hd20 v c
  have hd_m : d1 ≤ s.d := le_trans (le_max_left _ _) hd
  have hq_ge : q_log ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  let A : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
  let W_watch : Finset (Fin s.N) := Finset.univ.filter fun w : Fin s.N =>
    ∃ u ∈ A, s.targetHead u c = .inl w
  let U_head : Finset s.Head := A.image fun u => s.targetHead u c
  let U_ord : Finset (OrdV s) := A.biUnion (retNbrs s) ∪ W_watch.biUnion (hitSupp s)
  have hA_card : A.card ≤ s.q := (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
  have hW_card : W_watch.card ≤ s.q := by
    have hinj : W_watch.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ u ∈ A, s.targetHead u c = .inl w then Classical.choose h else v) ?_ ?_
      · intro w hw
        have hex : ∃ u ∈ A, s.targetHead u c = .inl w := (Finset.mem_filter.1 hw).2
        simp only [Finset.mem_coe, dite_eq_left hex]
        exact (Classical.choose_spec hex).1
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hex₁ : ∃ u ∈ A, s.targetHead u c = .inl w₁ := (Finset.mem_filter.1 hw₁).2
        have hex₂ : ∃ u ∈ A, s.targetHead u c = .inl w₂ := (Finset.mem_filter.1 hw₂).2
        simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
        have ht₁ := (Classical.choose_spec hex₁).2
        have ht₂ := (Classical.choose_spec hex₂).2
        rw [hEq] at ht₁
        exact Sum.inl.inj (ht₁.symm.trans ht₂)
    exact hinj.trans hA_card
  have hUhead_card : U_head.card ≤ 2 * s.q := by
    have h1 : U_head.card ≤ A.card := Finset.card_image_le
    omega
  have hWwatch_card : W_watch.card ≤ 2 * s.q := by omega
  have hUord_card : U_ord.card ≤ 10 * s.q ^ 5 := by
    have hq1 : 1 ≤ s.q := by omega
    have h1 : (A.biUnion (retNbrs s)).card ≤ 5 * s.q ^ 4 := by
      calc
        _ ≤ ∑ u ∈ A, (retNbrs s u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
        _ = A.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s.q * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ hA_card
        _ = 5 * s.q ^ 4 := by ring
    have h2 : (W_watch.biUnion (hitSupp s)).card ≤ 5 * s.q ^ 5 := by
      calc
        _ ≤ ∑ w ∈ W_watch, (hitSupp s w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ W_watch, 5 * s.q ^ 4 := Finset.sum_le_sum fun w _ => card_hitSupp_le s w
        _ = W_watch.card * (5 * s.q ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s.q * (5 * s.q ^ 4) := Nat.mul_le_mul_right _ hW_card
        _ = 5 * s.q ^ 5 := by ring
    have hq45 : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ hq1 (by omega : 4 ≤ 5)
    have hu := Finset.card_union_le (A.biUnion (retNbrs s)) (W_watch.biUnion (hitSupp s))
    dsimp only [U_ord]; omega
  have hA_sub : A ⊆ U_ord := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, self_mem_retNbrs s u⟩)
  let Y : PilotSpace s → ℝ := fun z =>
    ∑ u ∈ A, if u ∈ VremSet s (toOffer s z) then
      (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0
  let isSenderW : OfferSpace s → OrdV s → Prop := fun ω u =>
    ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ ∃ w ∈ W_watch, s.targetHead u c_u = .inl w
  let m : OfferSpace s → OrdV s → ℝ := fun ω u =>
    (if u ∈ A then (1 : ℝ) else 0) + (if u ∈ U_ord ∧ isSenderW ω u then (1 : ℝ) else 0)
  have hdep : ProbTools.DependsOn Y (U_ord.image Sum.inl ∪ U_head.image Sum.inr) := by
    intro z₁ z₂ hEq
    dsimp only [Y]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hV : u ∈ VremSet s (toOffer s z₁) ↔ u ∈ VremSet s (toOffer s z₂) := by
      simp only [VremSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv := inVrem_eventDependsOn_escNbrs s u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
          ⟨u', Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ hu'⟩), rfl⟩))
      simpa [Set.mem_ofPred_eq] using hv
    have hJ : JBit s z₁ (s.targetHead u c) = JBit s z₂ (s.targetHead u c) := by
      have hh : s.targetHead u c ∈ U_head := Finset.mem_image.2 ⟨u, hu, rfl⟩
      unfold JBit
      cases hth : s.targetHead u c with
      | inr uc =>
        have hgh : z₁ (.inr (.inr uc)) = z₂ (.inr (.inr uc)) :=
          hEq (.inr (.inr uc)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        exact hgh
      | inl w =>
        have hgh : z₁ (.inr (.inl w)) = z₂ (.inr (.inl w)) :=
          hEq (.inr (.inl w)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        have hw : w ∈ W_watch := Finset.mem_filter.2 ⟨Finset.mem_univ w, u, hu, hth⟩
        have hhit := realHit_eventDependsOn_hitSupp s hd20 w (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
          hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u', Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, hu'⟩), rfl⟩))
        simp only [Set.mem_ofPred_eq] at hhit
        simp only [hgh, hhit]
    by_cases h1 : u ∈ VremSet s (toOffer s z₁)
    · simp only [h1, hV.1 h1, hJ, ↓reduceIte]
    · simp only [h1, mt hV.2 h1, ↓reduceIte]
  have hghost : ∀ h ∈ U_head, ∀ z : PilotSpace s, |Y z - Y (Function.update z (.inr h) false)| ≤ 1 := by
    intro h hh z
    rcases Finset.mem_image.1 hh with ⟨u₀, hu₀, rfl⟩
    let z' := Function.update z (.inr (s.targetHead u₀ c)) false
    have hoff : toOffer s z' = toOffer s z := toOffer_update_inr s z (s.targetHead u₀ c)
    dsimp only [Y]
    rw [← Finset.sum_sub_distrib]
    have hother : ∀ u ∈ A, u ≠ u₀ →
        (if u ∈ VremSet s (toOffer s z) then
          (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
        (if u ∈ VremSet s (toOffer s z') then
          (if JBit s z' (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) = 0 := by
      intro u _ hne
      have hth_ne : s.targetHead u c ≠ s.targetHead u₀ c :=
        fun hEq => hne (targetHead_injective_tail s c hEq)
      have hJeq : JBit s z' (s.targetHead u c) = JBit s z (s.targetHead u c) := by
        unfold JBit
        cases hth : s.targetHead u c with
        | inl w =>
          have hupd : z' (.inr (.inl w)) = z (.inr (.inl w)) :=
            Function.update_of_ne (fun hEq => hth_ne (hth.trans (Sum.inr.inj hEq))) _ _
          dsimp only; rw [hoff, hupd]
        | inr uc =>
          have hupd : z' (.inr (.inr uc)) = z (.inr (.inr uc)) :=
            Function.update_of_ne (fun hEq => hth_ne (hth.trans (Sum.inr.inj hEq))) _ _
          exact hupd
      rw [hoff, hJeq, sub_self]
    rw [Finset.sum_eq_single u₀ hother (fun hnot => absurd hu₀ hnot)]
    exact abs_sub_JBit_term_le_one (u₀ ∈ VremSet s (toOffer s z))
      (u₀ ∈ VremSet s (toOffer s z')) (JBit s z (s.targetHead u₀ c)) (JBit s z' (s.targetHead u₀ c))
  have hord : ∀ x ∈ U_ord, ∀ z : PilotSpace s,
      |Y z - Y (Function.update z (.inl x) none)| ≤
        ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u := by
    intro x _ z
    let z' := Function.update z (.inl x) none
    set ω := toOffer s z
    have hupd : toOffer s z' = Function.update ω x none := toOffer_update_inl s z x
    dsimp only [Y]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let U_V : Finset (OrdV s) := A.filter fun u => ¬ (u ∈ VremSet s ω ↔ u ∈ VremSet s (toOffer s z'))
    let U_J : Finset (OrdV s) := A.filter fun u => JBit s z (s.targetHead u c) ≠ JBit s z' (s.targetHead u c)
    have hsum_le :
        (∑ u ∈ A,
          |(if u ∈ VremSet s ω then (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
           (if u ∈ VremSet s (toOffer s z') then (if JBit s z' (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0)|) ≤
        (U_V.card : ℝ) + (U_J.card : ℝ) := by
      calc
        _ ≤ ∑ u ∈ A, ((if u ∈ U_V then (1 : ℝ) else 0) + (if u ∈ U_J then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          by_cases hV : u ∈ VremSet s ω ↔ u ∈ VremSet s (toOffer s z')
          · by_cases hJ : JBit s z (s.targetHead u c) = JBit s z' (s.targetHead u c)
            · have h0 : (if u ∈ VremSet s ω then (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) -
                  (if u ∈ VremSet s (toOffer s z') then (if JBit s z' (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) = 0 := by
                by_cases h1 : u ∈ VremSet s ω
                · simp only [h1, hV.1 h1, hJ, sub_self, ↓reduceIte]
                · simp only [h1, mt hV.2 h1, sub_self, ↓reduceIte]
              rw [h0, abs_zero]; positivity
            · have huJ : u ∈ U_J := Finset.mem_filter.2 ⟨hu, hJ⟩
              have h1 := abs_sub_JBit_term_le_one (u ∈ VremSet s ω) (u ∈ VremSet s (toOffer s z'))
                (JBit s z (s.targetHead u c)) (JBit s z' (s.targetHead u c))
              simp only [huJ, ↓reduceIte]
              linarith [show (0 : ℝ) ≤ if u ∈ U_V then 1 else 0 by positivity]
          · have huV : u ∈ U_V := Finset.mem_filter.2 ⟨hu, hV⟩
            have h1 := abs_sub_JBit_term_le_one (u ∈ VremSet s ω) (u ∈ VremSet s (toOffer s z'))
              (JBit s z (s.targetHead u c)) (JBit s z' (s.targetHead u c))
            simp only [huV, ↓reduceIte]
            linarith [show (0 : ℝ) ≤ if u ∈ U_J then 1 else 0 by positivity]
        _ = (U_V.card : ℝ) + (U_J.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          have h1 : A.filter (· ∈ U_V) = U_V := by ext u; simp [U_V]
          have h2 : A.filter (· ∈ U_J) = U_J := by ext u; simp [U_J]
          rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hUV_le : U_V.card ≤ (A ∩ affectedSet s ω x).card := by
      refine Finset.card_le_card fun u hu => ?_
      rcases Finset.mem_filter.1 hu with ⟨huA, hne⟩
      have haff : u ∈ affectedSet s ω x := by
        by_contra hna
        have hinv := (pilot_unchanged_of_notMem_affected s hna).2.2.2
        apply hne
        simp only [hupd, VremSet, Finset.mem_filter, Finset.mem_univ, true_and, hinv]
      exact Finset.mem_inter.2 ⟨huA, haff⟩
    have hUJ_le : U_J.card ≤ ((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card := by
      have hex_u : ∀ u ∈ U_J, ∃ u' ∈ (affectedSet s ω x).filter (fun u' => u' ∈ U_ord ∧ isSenderW ω u'),
          ∃ w : Fin s.N, s.targetHead u c = .inl w ∧
            ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u' = some c_u ∧ s.targetHead u' c_u = .inl w := by
        intro u hu
        rcases Finset.mem_filter.1 hu with ⟨huA, hJne⟩
        cases hth : s.targetHead u c with
        | inr uc =>
          exfalso; apply hJne
          have hgh : z' (.inr (.inr uc)) = z (.inr (.inr uc)) := Function.update_of_ne (by simp) _ _
          unfold JBit; simp only [hth]; exact hgh.symm
        | inl w =>
          have hgh : z' (.inr (.inl w)) = z (.inr (.inl w)) := Function.update_of_ne (by simp) _ _
          have hhit_ne : realHit s (Function.update ω x none) w ≠ realHit s ω w := by
            intro hEq; apply hJne
            unfold JBit; simp only [hth]; rw [hupd, hgh, hEq]
          rcases exists_affected_raw_sender_of_realHit_change s hhit_ne with ⟨u', haff, c_u, hraw, htuw⟩
          have hwW : w ∈ W_watch := Finset.mem_filter.2 ⟨Finset.mem_univ w, u, huA, hth⟩
          have hu'U : u' ∈ U_ord := Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨w, hwW, Finset.mem_biUnion.2
              ⟨u', Finset.mem_filter.2 ⟨Finset.mem_univ u', c_u, htuw⟩, self_mem_retNbrs s u'⟩⟩)
          exact ⟨u', Finset.mem_filter.2 ⟨haff, hu'U, c_u, hraw, w, hwW, htuw⟩, w, rfl, c_u, hraw, htuw⟩
      refine Finset.card_le_card_of_injOn
        (fun u => if h : u ∈ U_J then Classical.choose (hex_u u h) else v) ?_ ?_
      · intro u hu
        have hu' : u ∈ U_J := Finset.mem_coe.1 hu
        simp only [Finset.mem_coe, dite_eq_left hu']
        exact (Classical.choose_spec (hex_u u hu')).1
      · intro u₁ hu₁ u₂ hu₂ hEq
        have hu₁' : u₁ ∈ U_J := Finset.mem_coe.1 hu₁
        have hu₂' : u₂ ∈ U_J := Finset.mem_coe.1 hu₂
        simp only [dite_eq_left hu₁', dite_eq_left hu₂'] at hEq
        rcases (Classical.choose_spec (hex_u u₁ hu₁')).2 with ⟨w₁, ht₁, cu₁, hraw₁, htu₁⟩
        rcases (Classical.choose_spec (hex_u u₂ hu₂')).2 with ⟨w₂, ht₂, cu₂, hraw₂, htu₂⟩
        rw [hEq] at hraw₁ htu₁
        have hcu : cu₁ = cu₂ := Option.some.inj (hraw₁.symm.trans hraw₂)
        have hwEq : w₁ = w₂ := Sum.inl.inj ((hcu ▸ htu₁).symm.trans htu₂)
        exact targetHead_injective_tail s c (ht₁.trans ((congrArg Sum.inl hwEq).trans ht₂.symm))
    have hsum_m : ∑ u ∈ affectedSet s ω x, m ω u =
        ((A ∩ affectedSet s ω x).card : ℝ) +
          (((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) := by
      dsimp only [m]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      have hf : (affectedSet s ω x).filter (· ∈ A) = A ∩ affectedSet s ω x := by
        ext u; simp [and_comm]
      rw [hf]
    have hUVr : (U_V.card : ℝ) ≤ ((A ∩ affectedSet s ω x).card : ℝ) := by exact_mod_cast hUV_le
    have hUJr : (U_J.card : ℝ) ≤ (((affectedSet s ω x).filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) := by
      exact_mod_cast hUJ_le
    linarith
  have hm_bnd : ∀ ω u, 0 ≤ m ω u ∧ m ω u ≤ 2 := fun _ _ => by dsimp [m]; split_ifs <;> norm_num
  have hm_zero : ∀ ω u, u ∉ U_ord → m ω u = 0 := fun ω u hnot => by
    have h1 : u ∉ A := fun hu => hnot (hA_sub hu)
    have h2 : ¬ (u ∈ U_ord ∧ isSenderW ω u) := fun h => hnot h.1
    dsimp [m]; simp only [h1, h2, ↓reduceIte, add_zero]
  have hm_good : ∀ ω, (∀ w ∈ W_watch, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) →
      ∑ u ∈ U_ord, m ω u ≤ 4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    intro ω hW
    dsimp only [m]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have h1 : (U_ord.filter (· ∈ A)).card ≤ s.q :=
      (Finset.card_le_card fun u hu => (Finset.mem_filter.1 hu).2).trans hA_card
    have h2 : ((U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) ≤
        (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      have hsub : (U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u) ⊆
          Finset.univ.filter fun u : OrdV s => isSenderW ω u :=
        fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.2⟩
      have hc : (U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card ≤
          ∑ w ∈ W_watch, rawDegHead s ω w :=
        (Finset.card_le_card hsub).trans (card_rawSendersToWatch_le s ω W_watch)
      calc
        ((U_ord.filter fun u => u ∈ U_ord ∧ isSenderW ω u).card : ℝ) ≤
            ∑ w ∈ W_watch, (rawDegHead s ω w : ℝ) := by exact_mod_cast hc
        _ ≤ ∑ _w ∈ W_watch, (Real.log (s.q : ℝ)) ^ 2 := Finset.sum_le_sum hW
        _ = (W_watch.card : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hW_card) (sq_nonneg _)
    have h1r : ((U_ord.filter (· ∈ A)).card : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast h1
    have hlog2 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
    have hq0 : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htail := hmaster s hd_m hd20 Y U_ord U_head W_watch m ((s.q : ℝ) / (16 * Real.log (s.q : ℝ)))
    hUord_card hUhead_card hWwatch_card hdep hghost hord hm_bnd hm_zero hm_good (by ring_nf; exact le_rfl)
  have hmean_small : |(pilotDist s hd20).expect Y| ≤ (s.q : ℝ) / (16 * Real.log (s.q : ℝ)) := by
    have hdec := expect_JBit_Vrem_Ho_dev_le s hd20 v c
    have hq_b := hq_log s.q hq_ge
    rw [pow_one] at hq_b
    refine hdec.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsub : {z : PilotSpace s | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) < |Y z|} ⊆
      {z : PilotSpace s | (s.q : ℝ) / (16 * Real.log (s.q : ℝ)) ≤ |Y z - (pilotDist s hd20).expect Y|} := by
    intro z hlt
    change (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) < |Y z| at hlt
    change (s.q : ℝ) / (16 * Real.log (s.q : ℝ)) ≤ |Y z - (pilotDist s hd20).expect Y|
    have htri : |Y z| - |(pilotDist s hd20).expect Y| ≤ |Y z - (pilotDist s hd20).expect Y| :=
      abs_sub_abs_le_abs_sub _ _
    have h8 : (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) = 2 * ((s.q : ℝ) / (16 * Real.log (s.q : ℝ))) := by ring
    linarith
  exact ((pilotDist s hd20).probOf_mono hsub).trans htail

end OutcomeTails

end TCC4.M2
