module

public import TCC4.M6_DensePalette.Bernstein

@[expose] public section

/-!
# Section 7.2: Self-Contained Discard-Collisions Rödl Nibble (`RodlNibble`)

Proves `rodl_nibble_from_weights` completely in-house without external black boxes:
1. Chernoff subsampling (`subsample_hypergraph`) turns fractional weights `w ≤ C₀ / m` on a
   3-uniform linear hypergraph into a near-regular subhypergraph `H₀` with all degrees in
   `M * (1 ± m^(-1/4))`.
2. Each nibble round (`nibble_one_round`) samples edges independently with probability `p_t = ε / D_t`,
   keeps isolated edges in the matching `M_t`, discards all vertices hit by the sample (placing
   colliding vertices into the wasted set `W_t`), and uses our Bernstein–Lipschitz inequality,
   Poisson-binomial degree cap, and Fubini conditioning (`prodDist_probOf_fubini`) to maintain
   degrees, surviving star sizes, and per-round star waste.
3. Iterating `R = ⌈(1/100) m^(1/20) log m⌉` rounds leaves at most `10 * m^(99/100)` uncovered
   vertices in every star.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4.ProbTools

/-! ### 1. Chernoff Subsampling of Fractional Weights (`subsample_hypergraph`) -/

private lemma subsample_hypergraph (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ m₁ : ℕ,
      ∀ (m : ℕ), m₁ ≤ m →
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (verts : E → Finset V) (w : E → ℝ),
        Fintype.card V ≤ 4 * m ^ 2 →
        (∀ e : E, 0 ≤ w e) →
        (∀ e : E, w e ≤ C₀ / (m : ℝ)) →
        (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ verts e), w e = 1) →
        let M : ℕ := ⌊(m : ℝ) / (2 * C₀)⌋₊
        ∃ H₀ : Finset E,
          ∀ v : V,
            |((H₀.filter fun e => v ∈ verts e).card : ℝ) - (M : ℝ)| ≤
              (m : ℝ) ^ (-(1 : ℝ) / 4) * (M : ℝ) := by
  classical
  -- Choose `m₁` large enough so `m ≥ 4 * C₀` (giving `M ≥ m / (4 C₀)`) and union bound `< 1`.
  obtain ⟨m_exp, hm_exp⟩ := exists_nat_poly_mul_exp_neg_rpow_le (16 : ℝ) 2
    (c := 1 / (12 * C₀)) (ε := (1 : ℝ) / 2) (by positivity) (by norm_num)
  refine ⟨max (max 4 ⌈4 * C₀⌉₊) m_exp, fun m hm => ?_⟩
  intro V E _ _ _ _ verts w hV hw0 hw_le hw_sum
  have hm4 : 4 ≤ m := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge_4C : 4 * C₀ ≤ (m : ℝ) := by
    have h1 : ⌈4 * C₀⌉₊ ≤ m := le_trans (le_trans (le_max_right 4 _) (le_max_left _ _)) hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let M : ℕ := ⌊(m : ℝ) / (2 * C₀)⌋₊
  have hM_le : (M : ℝ) ≤ (m : ℝ) / (2 * C₀) := Nat.floor_le (by positivity)
  have hM_ge : (m : ℝ) / (4 * C₀) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / (2 * C₀))
    have hge1 : (1 : ℝ) ≤ (m : ℝ) / (4 * C₀) := by
      rw [one_le_div (by positivity)]; exact hm_ge_4C
    have hhalf : (m : ℝ) / (2 * C₀) - (m : ℝ) / (4 * C₀) = (m : ℝ) / (4 * C₀) := by ring
    linarith
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  let p : E → ℝ := fun e => (M : ℝ) * w e
  have hp0 : ∀ e, 0 ≤ p e := fun e => mul_nonneg hM_nn (hw0 e)
  have hp1 : ∀ e, p e ≤ 1 := fun e => by
    calc p e = (M : ℝ) * w e := rfl
      _ ≤ ((m : ℝ) / (2 * C₀)) * (C₀ / (m : ℝ)) :=
          mul_le_mul hM_le (hw_le e) (hw0 e) (by positivity)
      _ = 1 / 2 := by field_simp [hm_pos.ne', (show (0 : ℝ) < C₀ by linarith).ne']
      _ ≤ 1 := by norm_num
  let μ := bernoulliProd p hp0 hp1
  let δ : ℝ := (m : ℝ) ^ (-(1 : ℝ) / 4)
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hm_pos.le _
  have hδ1 : δ ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    simpa [δ] using Real.rpow_le_rpow_of_exponent_le hm1 (show -(1 : ℝ) / 4 ≤ 0 by norm_num)
  have hδ2M : (m : ℝ) ^ ((1 : ℝ) / 2) / (4 * C₀) ≤ δ ^ 2 * (M : ℝ) := by
    have hδsq : δ ^ 2 = (m : ℝ) ^ (-(1 : ℝ) / 2) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hm_pos.le]
      norm_num
    rw [hδsq]
    have hmul : (m : ℝ) ^ (-(1 : ℝ) / 2) * ((m : ℝ) / (4 * C₀)) =
        (m : ℝ) ^ ((1 : ℝ) / 2) / (4 * C₀) := by
      have h1 : (m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos]
        norm_num
      calc (m : ℝ) ^ (-(1 : ℝ) / 2) * ((m : ℝ) / (4 * C₀))
          = ((m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ)) / (4 * C₀) := by ring
        _ = (m : ℝ) ^ ((1 : ℝ) / 2) / (4 * C₀) := by rw [h1]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hM_ge (Real.rpow_nonneg hm_pos.le _)
  -- Bad event at vertex `v`
  let E_v : V → Finset E := fun v => Finset.univ.filter fun e => v ∈ verts e
  let X : E → (E → Bool) → ℝ := fun e z => cond (z e) (1 : ℝ) 0
  let Bad : V → Set (E → Bool) := fun v =>
    {z | δ * (M : ℝ) < |∑ e ∈ E_v v, X e z - (M : ℝ)|}
  have hBad_prob : ∀ v : V, μ.probOf (Bad v) ≤ 2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
    intro v
    have hind : MutuallyIndepVars μ (E_v v) X := by
      dsimp only [μ, bernoulliProd, X]
      exact MutuallyIndepVars.of_coords _ (E_v v) (fun _ b => cond b (1 : ℝ) 0)
    have h0 : ∀ e ∈ E_v v, ∀ z, 0 ≤ X e z := fun e _ z => by dsimp [X]; cases z e <;> norm_num
    have h1 : ∀ e ∈ E_v v, ∀ z, X e z ≤ 1 := fun e _ z => by dsimp [X]; cases z e <;> norm_num
    have hmean : ∑ e ∈ E_v v, μ.expect (X e) = (M : ℝ) := by
      have hterm : ∀ e ∈ E_v v, μ.expect (X e) = (M : ℝ) * w e := fun e _ =>
        expect_boolIndicator_bernoulliProd p hp0 hp1 e
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hw_sum v, mul_one]
    have hsub : Bad v ⊆
        {z | (1 + δ) * (M : ℝ) ≤ ∑ e ∈ E_v v, X e z} ∪
        {z | ∑ e ∈ E_v v, X e z ≤ (1 - δ) * (M : ℝ)} := by
      intro z hz
      simp only [Bad, Set.mem_ofPred_eq, lt_abs] at hz
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases hz with hhi | hlo
      · left; linarith
      · right; linarith
    have hhi := chernoff_upper_le_one μ (E_v v) hind h0 h1 hmean.le hM_nn hδ0 hδ1
    have hlo := chernoff_lower_le μ (E_v v) hind h0 h1 hmean.ge hM_nn hδ0 hδ1
    have hexp1 : Real.exp (-δ ^ 2 * (M : ℝ) / 3) ≤
        Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
      refine Real.exp_le_exp.2 ?_
      have : -(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2) = -(((m : ℝ) ^ ((1 : ℝ) / 2) / (4 * C₀)) / 3) := by
        ring
      rw [this]; linarith
    have hexp2 : Real.exp (-δ ^ 2 * (M : ℝ) / 2) ≤
        Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
      refine Real.exp_le_exp.2 ?_
      have : -(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2) = -(((m : ℝ) ^ ((1 : ℝ) / 2) / (4 * C₀)) / 3) := by
        ring
      rw [this]
      have hnn : 0 ≤ δ ^ 2 * (M : ℝ) := mul_nonneg (sq_nonneg δ) hM_nn
      linarith
    calc μ.probOf (Bad v)
        ≤ μ.probOf ({z | (1 + δ) * (M : ℝ) ≤ ∑ e ∈ E_v v, X e z} ∪
            {z | ∑ e ∈ E_v v, X e z ≤ (1 - δ) * (M : ℝ)}) := μ.probOf_mono hsub
      _ ≤ μ.probOf {z | (1 + δ) * (M : ℝ) ≤ ∑ e ∈ E_v v, X e z} +
          μ.probOf {z | ∑ e ∈ E_v v, X e z ≤ (1 - δ) * (M : ℝ)} := μ.probOf_union_le _ _
      _ ≤ 2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by linarith
  have hsum_bad : ∑ v : V, μ.probOf (Bad v) < 1 := by
    have hle : ∑ v : V, μ.probOf (Bad v) ≤
        (Fintype.card V : ℝ) * (2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) := by
      calc ∑ v : V, μ.probOf (Bad v)
          ≤ ∑ _v : V, (2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) :=
            Finset.sum_le_sum fun v _ => hBad_prob v
        _ = (Fintype.card V : ℝ) * (2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hVcast : (Fintype.card V : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast hV
    have hbound := hm_exp m (le_trans (le_max_right _ m_exp) hm)
    have hhalf : (Fintype.card V : ℝ) * (2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) ≤ 1 / 2 := by
      calc _ ≤ (4 * (m : ℝ) ^ 2) * (2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right hVcast (by positivity)
        _ = (1 / 2) * (16 * (m : ℝ) ^ 2 * Real.exp (-(1 / (12 * C₀)) * (m : ℝ) ^ ((1 : ℝ) / 2))) := by
            ring
        _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = 1 / 2 := mul_one _
    linarith
  have hpos : 0 < μ.probOf (⋂ v ∈ (Finset.univ : Finset V), (Bad v)ᶜ) := by
    have := μ.one_sub_sum_le_probOf_biInter_compl Finset.univ Bad
    linarith
  obtain ⟨z, hz⟩ := μ.exists_of_probOf_pos hpos
  let H₀ : Finset E := Finset.univ.filter fun e => z e = true
  refine ⟨H₀, fun v => ?_⟩
  have hnv : z ∉ Bad v := Set.mem_iInter₂.1 hz v (Finset.mem_univ v)
  simp only [Bad, Set.mem_ofPred_eq, not_lt] at hnv
  have hcard_eq : ((H₀.filter fun e => v ∈ verts e).card : ℝ) = ∑ e ∈ E_v v, X e z := by
    have hflt : (H₀.filter fun e => v ∈ verts e) = (E_v v).filter fun e => z e = true := by
      ext e; simp [H₀, E_v, and_comm]
    rw [hflt, ← boolCount_eq_card]
    rfl
  rw [hcard_eq]
  exact hnv

/-! ### 2. Hypergraph Probability, Linearity, and Deterministic Waste Helpers -/

section HypergraphHelpers

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Under `constBernoulliProd p`, the probability that all coordinates in `A` are `false`
equals `(1 - p) ^ A.card`. -/
private lemma probOf_all_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset ι) :
    (constBernoulliProd p hp0 hp1).probOf {z : ι → Bool | ∀ i ∈ A, z i = false} =
      (1 - p) ^ A.card := by
  have hEq : {z : ι → Bool | ∀ i ∈ A, z i = false} = ⋂ i ∈ A, {z : ι → Bool | z i = false} := by
    ext z; simp
  rw [hEq]
  unfold constBernoulliProd
  rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ A (fun i => {z | z i = false})
    (fun i => {i})
    (fun i _ z₁ z₂ h => by simp [h i (Finset.mem_singleton_self i)])
    (fun i _ j _ hij => Finset.disjoint_singleton.2 hij)]
  have hterm : ∀ i ∈ A, (prodDist (fun _ : ι => FinDist.bernoulli p hp0 hp1)).probOf
      {z : ι → Bool | z i = false} = 1 - p := fun i _ => by
    have h1 : {z : ι → Bool | z i = false} = {z : ι → Bool | z i ∈ ({false} : Set Bool)} := rfl
    rw [h1, prodDist_probOf_coord]
    exact FinDist.bernoulli_probOf_false p hp0 hp1
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- Under `constBernoulliProd p`, `Pr[2 ≤ |{i ∈ A | z i = true}|] ≤ (A.card * p) ^ 2`. -/
private lemma probOf_card_ge_two_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset ι) :
    (constBernoulliProd p hp0 hp1).probOf
      {z : ι → Bool | 2 ≤ (A.filter fun i => z i = true).card} ≤
      ((A.card : ℝ) * p) ^ 2 := by
  classical
  let μ := constBernoulliProd (ι := ι) p hp0 hp1
  have hsub : {z : ι → Bool | 2 ≤ (A.filter fun i => z i = true).card} ⊆
      {z : ι → Bool | (2 : ℝ) ≤ ((countPred A (fun i z => z i = true) z).descFactorial 2 : ℝ)} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hc : countPred A (fun i z => z i = true) z = (A.filter fun i => z i = true).card := by
      unfold countPred; congr 1; ext i; simp
    rw [hc]
    have hnat : 2 ≤ (A.filter fun i => z i = true).card.descFactorial 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hge : 2 ≤ (A.filter fun i => z i = true).card := hz
      have : 1 ≤ (A.filter fun i => z i = true).card - 1 := by omega
      nlinarith
    exact_mod_cast hnat
  have hjoint : ∀ f : Fin 2 ↪ {i // i ∈ A},
      μ.probOf {z : ι → Bool | ∀ j : Fin 2, z (f j).1 = true} ≤ p ^ 2 := by
    intro f
    have hne : (f 0).1 ≠ (f 1).1 := fun h => by
      have hsub' : f 0 = f 1 := Subtype.ext h
      have h01 := f.injective hsub'
      exact absurd h01 (by decide)
    have hEq : {z : ι → Bool | ∀ j : Fin 2, z (f j).1 = true} =
        {z : ι → Bool | z (f 0).1 = true} ∩ {z : ι → Bool | z (f 1).1 = true} := by
      ext z; simp [Fin.forall_fin_two]
    rw [hEq]
    dsimp only [μ, constBernoulliProd]
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _
      (S := {(f 0).1}) (T := {(f 1).1})
      (fun z₁ z₂ h => by simp [h _ (Finset.mem_singleton_self _)])
      (fun z₁ z₂ h => by simp [h _ (Finset.mem_singleton_self _)])
      (Finset.disjoint_singleton.2 hne)]
    have hp_i : ∀ i : ι, (prodDist (fun _ : ι => FinDist.bernoulli p hp0 hp1)).probOf
        {z : ι → Bool | z i = true} = p := fun i => by
      change (prodDist (fun _ : ι => FinDist.bernoulli p hp0 hp1)).probOf
        {z : ι → Bool | z i ∈ ({true} : Set Bool)} = p
      rw [prodDist_probOf_coord]
      exact FinDist.bernoulli_probOf_true p hp0 hp1
    rw [hp_i, hp_i, sq]
  have hexp := expect_descFactorial_card_filter_le μ A (fun i z => z i = true) 2 hp0 hjoint
  have hmarkov := probOf_ge_le_expect_div μ
    (fun z => ((countPred A (fun i z => z i = true) z).descFactorial 2 : ℝ))
    (fun _ => Nat.cast_nonneg _) (show (0 : ℝ) < 2 by norm_num)
  have h1 : μ.probOf {z : ι → Bool | 2 ≤ (A.filter fun i => z i = true).card} ≤
      ((A.card : ℝ) * p) ^ 2 / 2 :=
    (μ.probOf_mono hsub).trans (hmarkov.trans (div_le_div_of_nonneg_right hexp (by norm_num)))
  have hnn : 0 ≤ ((A.card : ℝ) * p) ^ 2 := sq_nonneg _
  linarith

omit [Fintype V] [Fintype E] in
/-- Linearity counting lemma: in a 3-uniform linear hypergraph `H`, for any `e ∈ H` and `v ∈ verts e`,
the other two vertices `u₁, u₂` of `e` are distinct and the number of edges in `H` intersecting
`(verts e).erase v` is `deg_H(u₁) + deg_H(u₂) - 1`. -/
private lemma lin_edge_touch_card (verts : E → Finset V) (H : Finset E)
    (hcard3 : ∀ e : E, (verts e).card = 3)
    (hlin : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (verts e₁ ∩ verts e₂).card ≤ 1)
    {e : E} (he : e ∈ H) {v : V} (hv : v ∈ verts e) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ (verts e).erase v = {u₁, u₂} ∧
      (H.filter fun f => ¬ Disjoint (verts f) ((verts e).erase v)).card + 1 =
        (H.filter fun f => u₁ ∈ verts f).card + (H.filter fun f => u₂ ∈ verts f).card := by
  have hc2 : ((verts e).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv, hcard3 e]
  rcases Finset.card_eq_two.1 hc2 with ⟨u₁, u₂, hne, hpair⟩
  refine ⟨u₁, u₂, hne, hpair, ?_⟩
  let S₁ := H.filter fun f => u₁ ∈ verts f
  let S₂ := H.filter fun f => u₂ ∈ verts f
  have hunion : (H.filter fun f => ¬ Disjoint (verts f) ((verts e).erase v)) = S₁ ∪ S₂ := by
    ext f
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union, hpair, Finset.not_disjoint_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hfH, w, hwf, rfl | rfl⟩
      · left; exact ⟨hfH, hwf⟩
      · right; exact ⟨hfH, hwf⟩
    · rintro (⟨hfH, h1⟩ | ⟨hfH, h2⟩)
      · exact ⟨hfH, u₁, h1, Or.inl rfl⟩
      · exact ⟨hfH, u₂, h2, Or.inr rfl⟩
  have hinter : S₁ ∩ S₂ = {e} := by
    ext f
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      by_contra hfe
      have hsub : {u₁, u₂} ⊆ verts f ∩ verts e := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hw_e : w ∈ (verts e).erase v := hpair ▸ (by simp [hw])
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.2 ⟨h1, Finset.mem_of_mem_erase hw_e⟩
        · exact Finset.mem_inter.2 ⟨h2, Finset.mem_of_mem_erase hw_e⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      have := hlin f e hfe
      omega
    · intro hfe
      rw [hfe]
      have h1 : u₁ ∈ verts e := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_self u₁ {u₂})
      have h2 : u₂ ∈ verts e := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
      exact ⟨⟨he, h1⟩, ⟨he, h2⟩⟩
  rw [hunion]
  have hadd := Finset.card_union_add_card_inter S₁ S₂
  rw [hinter, Finset.card_singleton] at hadd
  exact hadd

omit [Fintype E] in
/-- Linearity Lipschitz helper: in a 3-uniform linear hypergraph `H`, for a fixed vertex `v` and
any single edge `f`, at most `3` edges `e ∈ H` containing `v` intersect `verts f` outside `v`. -/
private lemma lin_edges_at_v_meeting_f_le_three (verts : E → Finset V) (H : Finset E)
    (hcard3 : ∀ e : E, (verts e).card = 3)
    (hlin : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (verts e₁ ∩ verts e₂).card ≤ 1)
    (v : V) (f : E) :
    (H.filter fun e => v ∈ verts e ∧ ¬ Disjoint ((verts e).erase v) (verts f)).card ≤ 3 := by
  classical
  let A := H.filter fun e => v ∈ verts e ∧ ¬ Disjoint ((verts e).erase v) (verts f)
  have hex : ∀ e ∈ A, ∃ u ∈ verts f, u ≠ v ∧ u ∈ verts e := by
    intro e he
    simp only [A, Finset.mem_filter, Finset.not_disjoint_iff, Finset.mem_erase] at he
    rcases he.2.2 with ⟨u, ⟨huv, hue⟩, huf⟩
    exact ⟨u, huf, huv, hue⟩
  let g : E → V := fun e => if h : e ∈ A then Classical.choose (hex e h) else v
  have hle : A.card ≤ (verts f).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro e he
      have heA : e ∈ A := Finset.mem_coe.1 he
      dsimp only [g]; rw [dite_eq_left heA]
      exact (Classical.choose_spec (hex e heA)).1
    · intro e₁ h1 e₂ h2 heq
      have he₁ : e₁ ∈ A := Finset.mem_coe.1 h1
      have he₂ : e₂ ∈ A := Finset.mem_coe.1 h2
      dsimp only [g] at heq
      rw [dite_eq_left he₁, dite_eq_left he₂] at heq
      set u := Classical.choose (hex e₁ he₁)
      have hu1 := Classical.choose_spec (hex e₁ he₁)
      have hu2 := Classical.choose_spec (hex e₂ he₂)
      rw [← heq] at hu2
      by_contra hne
      have hv1 : v ∈ verts e₁ := (Finset.mem_filter.1 he₁).2.1
      have hv2 : v ∈ verts e₂ := (Finset.mem_filter.1 he₂).2.1
      have hsub : {u, v} ⊆ verts e₁ ∩ verts e₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hu1.2.2, hu2.2.2⟩
        · exact Finset.mem_inter.2 ⟨hv1, hv2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hu1.2.1] at hc
      have := hlin e₁ e₂ hne
      omega
  exact hle.trans (le_of_eq (hcard3 f))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Double-counting edge incidences in a 3-uniform hypergraph:
`∑ u ∈ F.biUnion verts, (F.filter (u ∈ verts ·)).card = 3 * F.card`. -/
private lemma sum_deg_eq_three_mul_card (verts : E → Finset V) (F : Finset E)
    (hcard3 : ∀ e : E, (verts e).card = 3) :
    ∑ u ∈ F.biUnion verts, (F.filter fun e => u ∈ verts e).card = 3 * F.card := by
  calc ∑ u ∈ F.biUnion verts, (F.filter fun e => u ∈ verts e).card
      = ∑ e ∈ F, ((F.biUnion verts).filter fun u => u ∈ verts e).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ e ∈ F, (verts e).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
        intro hu; exact ⟨e, he, hu⟩
    _ = ∑ _e ∈ F, 3 := Finset.sum_congr rfl fun e _ => hcard3 e
    _ = 3 * F.card := by simp [Nat.mul_comm]

omit [Fintype V] in
/-- Deterministic waste bound on the degree-capped event (`∀ u, deg_B(u) ≤ 80`):
every wasted vertex in `star ∩ W_step` is accounted for by either an internal collision vertex
in `N_x` (`≤ 240` vertices each) or a cross edge `e' ∈ B₂ ∩ E₂(B₁)` (`≤ 720` vertices each). -/
private lemma waste_deterministic_bound (verts : E → Finset V)
    (hcard3 : ∀ e : E, (verts e).card = 3)
    (S_x : Finset V) (B E_x : Finset E)
    (hEx_def : ∀ e ∈ B, e ∈ E_x ↔ ¬ Disjoint (verts e) S_x)
    (hdeg_cap : ∀ u : V, (B.filter fun e => u ∈ verts e).card ≤ 80) :
    let M := B.filter fun e => ∀ e' ∈ B, e' ≠ e → Disjoint (verts e) (verts e')
    let W := B.biUnion verts \ M.biUnion verts
    let B₁ := B ∩ E_x
    let N_x := E_x.biUnion verts
    let U_in := (N_x.filter fun u => 2 ≤ (B₁.filter fun e => u ∈ verts e).card).card
    let K_cross := ((B \ E_x).filter fun e' => ¬ Disjoint (verts e') (B₁.biUnion verts)).card
    (S_x ∩ W).card ≤ 240 * U_in + 720 * K_cross := by
  classical
  intro M W B₁ N_x U_in K_cross
  let U_set := N_x.filter fun u => 2 ≤ (B₁.filter fun e => u ∈ verts e).card
  let K_set := (B \ E_x).filter fun e' => ¬ Disjoint (verts e') (B₁.biUnion verts)
  let C₁ : Finset V := U_set.biUnion fun u => (B₁.filter fun e => u ∈ verts e).biUnion verts
  let C₂ : Finset V := K_set.biUnion fun e' =>
    (verts e').biUnion fun u => (B₁.filter fun e => u ∈ verts e).biUnion verts
  have hsub : S_x ∩ W ⊆ C₁ ∪ C₂ := by
    intro v hv
    simp only [Finset.mem_inter, W, Finset.mem_sdiff, Finset.mem_biUnion] at hv
    rcases hv with ⟨hvS, ⟨e, heB, hve⟩, hvM⟩
    have heEx : e ∈ E_x := (hEx_def e heB).2 (Finset.not_disjoint_iff.2 ⟨v, hve, hvS⟩)
    have heB₁ : e ∈ B₁ := Finset.mem_inter.2 ⟨heB, heEx⟩
    have henotM : e ∉ M := fun heM => hvM ⟨e, heM, hve⟩
    simp only [M, Finset.mem_filter, heB, true_and, not_forall] at henotM
    rcases henotM with ⟨e', he'B, hne, hndisj⟩
    rcases Finset.not_disjoint_iff.1 hndisj with ⟨u, hue, hue'⟩
    by_cases he'Ex : e' ∈ E_x
    · refine Finset.mem_union_left C₂ (Finset.mem_biUnion.2 ⟨u, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨e, heEx, hue⟩, ?_⟩
        have hpair : {e, e'} ⊆ B₁.filter fun f => u ∈ verts f := by
          intro f hf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.2 ⟨heB₁, hue⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨he'B, he'Ex⟩, hue'⟩
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair (Ne.symm hne)] at hc
      · exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨heB₁, hue⟩, hve⟩
    · refine Finset.mem_union_right C₁ (Finset.mem_biUnion.2 ⟨e', ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨he'B, he'Ex⟩, ?_⟩
        exact Finset.not_disjoint_iff.2 ⟨u, hue', Finset.mem_biUnion.2 ⟨e, heB₁, hue⟩⟩
      · exact Finset.mem_biUnion.2 ⟨u, hue',
          Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨heB₁, hue⟩, hve⟩⟩
  have hper_u : ∀ u : V, ((B₁.filter fun e => u ∈ verts e).biUnion verts).card ≤ 240 := by
    intro u
    calc ((B₁.filter fun e => u ∈ verts e).biUnion verts).card
        ≤ ∑ e ∈ B₁.filter (fun e => u ∈ verts e), (verts e).card := Finset.card_biUnion_le
      _ = (B₁.filter fun e => u ∈ verts e).card * 3 := by
          rw [Finset.sum_congr rfl fun e _ => hcard3 e, Finset.sum_const, smul_eq_mul]
      _ ≤ (B.filter fun e => u ∈ verts e).card * 3 :=
          Nat.mul_le_mul_right 3 (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left))
      _ ≤ 80 * 3 := Nat.mul_le_mul_right 3 (hdeg_cap u)
      _ = 240 := by norm_num
  have hC₁ : C₁.card ≤ 240 * U_in := by
    calc C₁.card
        ≤ ∑ u ∈ U_set, ((B₁.filter fun e => u ∈ verts e).biUnion verts).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U_set, 240 := Finset.sum_le_sum fun u _ => hper_u u
      _ = 240 * U_in := by simp [U_in, U_set, Nat.mul_comm]
  have hC₂ : C₂.card ≤ 720 * K_cross := by
    calc C₂.card
        ≤ ∑ e' ∈ K_set, ((verts e').biUnion fun u =>
            (B₁.filter fun e => u ∈ verts e).biUnion verts).card := Finset.card_biUnion_le
      _ ≤ ∑ e' ∈ K_set, 720 := Finset.sum_le_sum fun e' _ => by
          calc ((verts e').biUnion fun u => (B₁.filter fun e => u ∈ verts e).biUnion verts).card
              ≤ ∑ u ∈ verts e', ((B₁.filter fun e => u ∈ verts e).biUnion verts).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ verts e', 240 := Finset.sum_le_sum fun u _ => hper_u u
            _ = (verts e').card * 240 := by simp
            _ = 720 := by rw [hcard3 e']
      _ = 720 * K_cross := by simp [K_cross, K_set, Nat.mul_comm]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le C₁ C₂).trans (Nat.add_le_add hC₁ hC₂))

end HypergraphHelpers

/-! ### 3. Single Nibble Round (`nibble_one_round`) -/

/-- Bundles all numeric side-conditions required for a single round of the Rödl nibble. -/
private structure RoundConds (m : ℕ) (D_t δ_t ε p_t exp_t : ℝ) : Prop where
  hm_pos : 0 < m
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 100
  hδ_pos : 0 < δ_t
  hδ_le : δ_t ≤ 1 / 100
  hD_pos : 0 < D_t
  hp_eq : p_t = ε / D_t
  hp_le : p_t ≤ 1 / 100
  hp_le_εδ : p_t ≤ ε * δ_t
  hexp_t_pos : 0 < exp_t
  hexp_t_le : exp_t ≤ 1
  -- Union-bound error budgets (all 7 terms sum to `< 1`)
  hbad_deg : (4 * (m : ℝ) ^ 2) * (Real.exp 1 * (2 * ε) / 80) ^ 80 ≤ 1 / 10
  hbad_Y : (8 * (m : ℝ) ^ 2) * Real.exp (- min
      ((ε * δ_t * (D_t * Real.exp (-2 * ε))) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
      (ε * δ_t * (D_t * Real.exp (-2 * ε)) / 6)) ≤ 1 / 10
  hbad_Z : (4 * (m : ℝ)) * Real.exp (- min
      ((4 * (m : ℝ) * (exp_t * Real.exp (-ε)) * (ε * δ_t)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
      (4 * (m : ℝ) * (exp_t * Real.exp (-ε)) * (ε * δ_t) / 6)) ≤ 1 / 10
  hbad_Uin : (4 * (m : ℝ)) * Real.exp (- min
      ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
      (100 * ε ^ 2 * (m : ℝ) / 6)) ≤ 1 / 10
  hbad_B1 : (4 * (m : ℝ)) * Real.exp (- (16 * ε * (m : ℝ)) / 3) ≤ 1 / 10
  hbad_cross : (4 * (m : ℝ)) * Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) ≤ 1 / 10

set_option maxHeartbeats 800000 in
/-- **One round of the discard-collisions Rödl nibble**: given `(V_t, H_t)` satisfying degree and
star-size invariants at round `t`, finds a matching `M_step ⊆ H_t` and remaining `(V_next, H_next)`
satisfying the next-round invariants and the per-star waste bound `336000 * ε^2 * m`. -/
private theorem nibble_one_round {V E ι_star : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype ι_star] [DecidableEq ι_star]
    (verts : E → Finset V) (star : ι_star → Finset V)
    (m : ℕ) (D_t δ_t ε p_t exp_t : ℝ) (rc : RoundConds m D_t δ_t ε p_t exp_t)
    (hV_card : Fintype.card V ≤ 4 * m ^ 2)
    (hstar_num : Fintype.card ι_star ≤ 4 * m)
    (hcard3 : ∀ e : E, (verts e).card = 3)
    (hlin : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (verts e₁ ∩ verts e₂).card ≤ 1)
    (V_t : Finset V) (H_t : Finset E)
    (hH_sub : ∀ e ∈ H_t, verts e ⊆ V_t)
    (hdeg_t : ∀ v ∈ V_t, |((H_t.filter fun e => v ∈ verts e).card : ℝ) - D_t| ≤ δ_t * D_t)
    (hstar_t : ∀ x : ι_star, ((star x ∩ V_t).card : ℝ) ≤ 4 * (m : ℝ) * exp_t * (1 + δ_t)) :
    ∃ (M_step : Finset E) (V_next : Finset V) (H_next : Finset E),
      M_step ⊆ H_t ∧
      (M_step : Set E).PairwiseDisjoint verts ∧
      V_next ⊆ V_t ∧
      Disjoint (M_step.biUnion verts) V_next ∧
      H_next ⊆ H_t ∧
      (∀ e ∈ H_next, verts e ⊆ V_next) ∧
      (∀ v ∈ V_next,
        |((H_next.filter fun e => v ∈ verts e).card : ℝ) - D_t * Real.exp (-2 * ε)| ≤
          (δ_t * Real.exp (10 * ε)) * (D_t * Real.exp (-2 * ε))) ∧
      (∀ x : ι_star,
        ((star x ∩ V_next).card : ℝ) ≤
          4 * (m : ℝ) * (exp_t * Real.exp (-ε)) * (1 + δ_t * Real.exp (10 * ε))) ∧
      (∀ x : ι_star,
        ((star x ∩ (V_t \ (M_step.biUnion verts ∪ V_next))).card : ℝ) ≤
          336000 * ε ^ 2 * (m : ℝ)) := by
  classical
  have hε_pos : 0 < ε := rc.hε_pos
  have hε_le : ε ≤ 1 / 100 := rc.hε_le
  have hδ_pos : 0 < δ_t := rc.hδ_pos
  have hδ_le : δ_t ≤ 1 / 100 := rc.hδ_le
  have hD_pos : 0 < D_t := rc.hD_pos
  have hexp_t_pos : 0 < exp_t := rc.hexp_t_pos
  have hexp_t_le : exp_t ≤ 1 := rc.hexp_t_le
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 rc.hm_pos
  have hp_pos : 0 < p_t := by rw [rc.hp_eq]; exact div_pos hε_pos hD_pos
  have hp0 : 0 ≤ p_t := hp_pos.le
  have hp1 : p_t ≤ 1 := rc.hp_le.trans (by norm_num)
  have hD_next_pos : 0 < D_t * Real.exp (-2 * ε) := mul_pos hD_pos (Real.exp_pos _)
  let D_next : ℝ := D_t * Real.exp (-2 * ε)
  let δ_next : ℝ := δ_t * Real.exp (10 * ε)
  let exp_next : ℝ := exp_t * Real.exp (-ε)
  have hexp_next_pos : 0 < exp_next := mul_pos hexp_t_pos (Real.exp_pos _)
  -- Elementary inequality: `δ_t * (1 + 10 * ε) ≤ δ_next`
  have hδ_next_ge : δ_t * (1 + 10 * ε) ≤ δ_next := by
    have h1 : 10 * ε + 1 ≤ Real.exp (10 * ε) := Real.add_one_le_exp (10 * ε)
    have h2 : 1 + 10 * ε ≤ Real.exp (10 * ε) := by linarith
    exact mul_le_mul_of_nonneg_left h2 rc.hδ_pos.le
  -- Degree bounds on `H_t`: `d_t(v) ≤ 2 * D_t`
  have hdeg_hi : ∀ v ∈ V_t, ((H_t.filter fun e => v ∈ verts e).card : ℝ) ≤ (1 + δ_t) * D_t := by
    intro v hv; have h := (abs_le.1 (hdeg_t v hv)).2; linarith
  have hdeg_lo : ∀ v ∈ V_t, (1 - δ_t) * D_t ≤ ((H_t.filter fun e => v ∈ verts e).card : ℝ) := by
    intro v hv; have h := (abs_le.1 (hdeg_t v hv)).1; linarith
  have hdeg_2D : ∀ v : V, ((H_t.filter fun e => v ∈ verts e).card : ℝ) ≤ 2 * D_t := by
    intro v
    by_cases hv : v ∈ V_t
    · have := hdeg_hi v hv; nlinarith [rc.hδ_le, rc.hD_pos]
    · have hemp : H_t.filter (fun e => v ∈ verts e) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he hv'; exact hv (hH_sub e he hv')
      rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith [rc.hD_pos]
  -- Sample `z : {e : E // e ∈ H_t} → Bool`
  let ι := {e : E // e ∈ H_t}
  let μ : FinDist (ι → Bool) := constBernoulliProd p_t hp0 hp1
  let B : (ι → Bool) → Finset E := fun z =>
    H_t.filter fun e => if h : e ∈ H_t then z ⟨e, h⟩ = true else false
  let M_of : (ι → Bool) → Finset E := fun z =>
    (B z).filter fun e => ∀ e' ∈ B z, e' ≠ e → Disjoint (verts e) (verts e')
  let V_next_of : (ι → Bool) → Finset V := fun z => V_t \ (B z).biUnion verts
  let H_next_of : (ι → Bool) → Finset E := fun z => H_t.filter fun e => verts e ⊆ V_next_of z
  have hB_sub : ∀ z, B z ⊆ H_t := fun z => Finset.filter_subset _ _
  have hmem_B : ∀ z (e : ι), e.1 ∈ B z ↔ z e = true := fun z e => by
    simp [B, e.2]
  -- Helper: survival of a subset `A ⊆ V_t` in `V_next_of z`
  let touchEdges : Finset V → Finset ι := fun A =>
    Finset.univ.filter fun e : ι => ¬ Disjoint (verts e.1) A
  have hsub_Vnext_iff : ∀ z (A : Finset V), A ⊆ V_t →
      (A ⊆ V_next_of z ↔ ∀ e ∈ touchEdges A, z e = false) := by
    intro z A hAV
    constructor
    · intro hsub e he
      simp only [touchEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at he
      rcases he with ⟨u, hue, huA⟩
      have huVn := hsub huA
      simp only [V_next_of, Finset.mem_sdiff, Finset.mem_biUnion] at huVn
      by_contra hnt
      have htrue : z e = true := Bool.eq_true_of_not_eq_false hnt
      exact huVn.2 ⟨e.1, (hmem_B z e).2 htrue, hue⟩
    · intro hall u huA
      refine Finset.mem_sdiff.2 ⟨hAV huA, ?_⟩
      simp only [Finset.mem_biUnion, not_exists, not_and]
      intro e heB hue
      have heH : e ∈ H_t := hB_sub z heB
      have heT : ⟨e, heH⟩ ∈ touchEdges A :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.not_disjoint_iff.2 ⟨u, hue, huA⟩⟩
      have hfalse := hall ⟨e, heH⟩ heT
      have htrue := (hmem_B z ⟨e, heH⟩).1 heB
      rw [hfalse] at htrue; cases htrue
  have htouch_card_eq : ∀ A : Finset V,
      (touchEdges A).card = (H_t.filter fun e => ¬ Disjoint (verts e) A).card := by
    intro A
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [touchEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_filter.2 ⟨e.2, he⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_filter] at he
      exact ⟨⟨e, he.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩
  -- **Event 1: `Bad_deg`** (`∃ v ∈ V_t, 80 ≤ deg_{B z}(v)`)
  let Bad_deg_v : V → Set (ι → Bool) := fun v =>
    {z | (80 : ℝ) ≤ (((B z).filter fun e => v ∈ verts e).card : ℝ)}
  let Bad_deg : Set (ι → Bool) := ⋃ v ∈ V_t, Bad_deg_v v
  have hBad_deg_le : μ.probOf Bad_deg ≤ 1 / 10 := by
    have hv_le : ∀ v ∈ V_t, μ.probOf (Bad_deg_v v) ≤ (Real.exp 1 * (2 * ε) / 80) ^ 80 := by
      intro v hv
      let s_v : Finset ι := Finset.univ.filter fun e : ι => v ∈ verts e.1
      let X : ι → (ι → Bool) → ℝ := fun e z => cond (z e) (1 : ℝ) 0
      have hind : MutuallyIndepVars μ s_v X :=
        MutuallyIndepVars.of_coords _ s_v (fun _ b => cond b (1 : ℝ) 0)
      have hcard_sv : s_v.card = (H_t.filter fun e => v ∈ verts e).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he; exact Finset.mem_filter.2 ⟨e.2, (Finset.mem_filter.1 he).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.1 he).1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2⟩, rfl⟩
      have hmean : ∑ e ∈ s_v, μ.expect (X e) ≤ 2 * ε := by
        have hterm : ∀ e ∈ s_v, μ.expect (X e) = p_t := fun e _ => by
          simpa [μ, constBernoulliProd, bernoulliProd, X] using
            expect_boolIndicator_bernoulliProd (fun _ : ι => p_t) (fun _ => hp0) (fun _ => hp1) e
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_sv]
        calc ((H_t.filter fun e => v ∈ verts e).card : ℝ) * p_t
            ≤ (2 * D_t) * p_t := mul_le_mul_of_nonneg_right (hdeg_2D v) hp0
          _ = 2 * ε := by rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']
      have hEq : Bad_deg_v v = {z | ((80 : ℕ) : ℝ) ≤ ∑ e ∈ s_v, X e z} := by
        ext z
        simp only [Bad_deg_v, Set.mem_ofPred_eq, Nat.cast_ofNat]
        have hsum_eq : ∑ e ∈ s_v, X e z = (((B z).filter fun e => v ∈ verts e).card : ℝ) := by
          have h1 : ∑ e ∈ s_v, X e z = ((s_v.filter fun e => z e = true).card : ℝ) := by
            rw [← boolCount_eq_card]; rfl
          rw [h1]; congr 1
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, s_v, Finset.mem_univ, true_and] at he
            exact Finset.mem_filter.2 ⟨(hmem_B z e).2 he.2, he.1⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he
            simp only [Finset.mem_filter] at he
            have heH : e ∈ H_t := hB_sub z he.1
            exact ⟨⟨e, heH⟩, Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, (hmem_B z ⟨e, heH⟩).1 he.1⟩, rfl⟩
        rw [hsum_eq]
      rw [hEq]
      exact chernoff_upper_pow_le μ s_v hind
        (fun e _ z => by dsimp [X]; cases z e <;> norm_num)
        (fun e _ z => by dsimp [X]; cases z e <;> norm_num)
        hmean (by positivity) (by norm_num)
    calc μ.probOf Bad_deg
        ≤ ∑ v ∈ V_t, μ.probOf (Bad_deg_v v) := μ.probOf_biUnion_le V_t Bad_deg_v
      _ ≤ ∑ _v ∈ V_t, (Real.exp 1 * (2 * ε) / 80) ^ 80 := Finset.sum_le_sum hv_le
      _ = (V_t.card : ℝ) * (Real.exp 1 * (2 * ε) / 80) ^ 80 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ) ^ 2) * (Real.exp 1 * (2 * ε) / 80) ^ 80 := by
          have hVt : (V_t.card : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_le_univ V_t).trans hV_card
          exact mul_le_mul_of_nonneg_right hVt (by positivity)
      _ ≤ 1 / 10 := rc.hbad_deg
  -- **Event 2: `Bad_Y`** (`∃ v ∈ V_t, |Y_v z - D_next| > δ_next * D_next`)
  let Y_of : V → (ι → Bool) → ℝ := fun v z =>
    ((H_t.filter fun e => v ∈ verts e ∧ (verts e).erase v ⊆ V_next_of z).card : ℝ)
  let Bad_Y_v : V → Set (ι → Bool) := fun v =>
    {z | δ_next * D_next < |Y_of v z - D_next|}
  let Bad_Y : Set (ι → Bool) := ⋃ v ∈ V_t, Bad_Y_v v
  have hBad_Y_le : μ.probOf Bad_Y ≤ 1 / 10 := by
    have hv_le : ∀ v ∈ V_t, μ.probOf (Bad_Y_v v) ≤
        2 * Real.exp (- min
          ((ε * δ_t * D_next) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
          (ε * δ_t * D_next / 6)) := by
      intro v hv
      -- Compute expectation `μ.expect (Y_of v)`
      let E_v := H_t.filter fun e => v ∈ verts e
      have hEY : μ.expect (Y_of v) =
          ∑ e ∈ E_v, (1 - p_t) ^ (touchEdges ((verts e).erase v)).card := by
        have hY_sum : Y_of v = fun z =>
            ∑ e ∈ E_v, FinDist.ind {z' : ι → Bool | (verts e).erase v ⊆ V_next_of z'} z := by
          ext z
          dsimp only [Y_of]
          have hflt : (H_t.filter fun e => v ∈ verts e ∧ (verts e).erase v ⊆ V_next_of z) =
              E_v.filter fun e => (verts e).erase v ⊆ V_next_of z := by
            ext e; simp [E_v, and_assoc]
          rw [hflt, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : (verts e).erase v ⊆ V_next_of z <;> simp [h]
        rw [hY_sum, μ.expect_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [μ.expect_ind]
        have hsubV : (verts e).erase v ⊆ V_t :=
          (Finset.erase_subset v (verts e)).trans (hH_sub e (Finset.mem_filter.1 he).1)
        have hEq : {z' : ι → Bool | (verts e).erase v ⊆ V_next_of z'} =
            {z' : ι → Bool | ∀ f ∈ touchEdges ((verts e).erase v), z' f = false} := by
          ext z'; exact hsub_Vnext_iff z' _ hsubV
        rw [hEq]
        exact probOf_all_false hp0 hp1 _
      -- Tight two-sided bound on `(1 - p_t)^(touchEdges (verts e \ {v})).card`
      have hsurv_bounds : ∀ e ∈ E_v,
          Real.exp (-2 * ε) * (1 - 6 * ε * δ_t) ≤ (1 - p_t) ^ (touchEdges ((verts e).erase v)).card ∧
          (1 - p_t) ^ (touchEdges ((verts e).erase v)).card ≤ Real.exp (-2 * ε) * (1 + 6 * ε * δ_t) := by
        intro e he
        have heH : e ∈ H_t := (Finset.mem_filter.1 he).1
        have hve : v ∈ verts e := (Finset.mem_filter.1 he).2
        obtain ⟨u₁, u₂, _, hpair, hcard_touch⟩ := lin_edge_touch_card verts H_t hcard3 hlin heH hve
        have hu₁V : u₁ ∈ V_t := hH_sub e heH (Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_self u₁ {u₂}))
        have hu₂V : u₂ ∈ V_t := hH_sub e heH (Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
        let k : ℕ := (touchEdges ((verts e).erase v)).card
        have hk_eq : (k : ℝ) + 1 = ((H_t.filter fun f => u₁ ∈ verts f).card : ℝ) +
            ((H_t.filter fun f => u₂ ∈ verts f).card : ℝ) := by
          have : k + 1 = (H_t.filter fun f => u₁ ∈ verts f).card + (H_t.filter fun f => u₂ ∈ verts f).card := by
            dsimp only [k]; rw [htouch_card_eq]; exact hcard_touch
          exact_mod_cast this
        have hk_hi : (k : ℝ) ≤ 2 * (1 + δ_t) * D_t := by
          linarith [hdeg_hi u₁ hu₁V, hdeg_hi u₂ hu₂V]
        have hk_lo : 2 * (1 - δ_t) * D_t - 1 ≤ (k : ℝ) := by
          linarith [hdeg_lo u₁ hu₁V, hdeg_lo u₂ hu₂V]
        have h1p_nn : 0 ≤ 1 - p_t := by linarith
        constructor
        · -- Lower bound via `exp (-p_t - p_t^2) ≤ 1 - p_t`
          have hbase : Real.exp (-p_t - p_t ^ 2) ≤ 1 - p_t :=
            exp_neg_sub_sq_le_one_sub hp0 (rc.hp_le.trans (by norm_num))
          have hpow : Real.exp ((k : ℝ) * (-p_t - p_t ^ 2)) ≤ (1 - p_t) ^ k := by
            rw [Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos _).le hbase k
          have hexp_arg : -2 * ε - 6 * ε * δ_t ≤ (k : ℝ) * (-p_t - p_t ^ 2) := by
            have hkp : (k : ℝ) * p_t ≤ 2 * (1 + δ_t) * ε := by
              calc (k : ℝ) * p_t ≤ (2 * (1 + δ_t) * D_t) * p_t := mul_le_mul_of_nonneg_right hk_hi hp0
                _ = 2 * (1 + δ_t) * ε := by rw [rc.hp_eq]; field_simp [hD_pos.ne']
            have hkp2 : (k : ℝ) * p_t ^ 2 ≤ 3 * ε * δ_t := by
              have h2ε : 2 * (1 + δ_t) * ε ≤ 3 := by nlinarith
              have h3 : (2 * (1 + δ_t) * ε) * (ε * δ_t) ≤ 3 * (ε * δ_t) :=
                mul_le_mul_of_nonneg_right h2ε (by positivity)
              calc (k : ℝ) * p_t ^ 2 = ((k : ℝ) * p_t) * p_t := by ring
                _ ≤ (2 * (1 + δ_t) * ε) * (ε * δ_t) :=
                    mul_le_mul hkp rc.hp_le_εδ hp0 (by positivity)
                _ ≤ 3 * ε * δ_t := by linarith
            have hdist : (k : ℝ) * (-p_t - p_t ^ 2) = -((k : ℝ) * p_t) - (k : ℝ) * p_t ^ 2 := by ring
            have hkp' : (k : ℝ) * p_t ≤ 2 * ε + 2 * ε * δ_t := by
              linarith [show 2 * (1 + δ_t) * ε = 2 * ε + 2 * ε * δ_t by ring]
            have hεδ_nn : 0 ≤ ε * δ_t := by positivity
            linarith
          calc Real.exp (-2 * ε) * (1 - 6 * ε * δ_t)
              ≤ Real.exp (-2 * ε) * Real.exp (-6 * ε * δ_t) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-6 * ε * δ_t)]) (Real.exp_pos _).le
            _ = Real.exp (-2 * ε - 6 * ε * δ_t) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp ((k : ℝ) * (-p_t - p_t ^ 2)) := Real.exp_le_exp.2 hexp_arg
            _ ≤ (1 - p_t) ^ k := hpow
        · -- Upper bound via `1 - p_t ≤ exp (-p_t)`
          have hpow : (1 - p_t) ^ k ≤ Real.exp (-(k : ℝ) * p_t) := by
            calc (1 - p_t) ^ k ≤ (Real.exp (-p_t)) ^ k := pow_le_pow_left₀ h1p_nn (one_sub_le_exp_neg p_t) k
              _ = Real.exp (-(k : ℝ) * p_t) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp_arg : -(k : ℝ) * p_t ≤ -2 * ε + 3 * ε * δ_t := by
            have hkp : 2 * (1 - δ_t) * ε - p_t ≤ (k : ℝ) * p_t := by
              calc 2 * (1 - δ_t) * ε - p_t = (2 * (1 - δ_t) * D_t - 1) * p_t := by
                    rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']
                _ ≤ (k : ℝ) * p_t := mul_le_mul_of_nonneg_right hk_lo hp0
            linarith [rc.hp_le_εδ]
          have hquad : Real.exp (3 * ε * δ_t) ≤ 1 + 6 * ε * δ_t := by
            have hle1 : 3 * ε * δ_t ≤ 1 := by nlinarith
            have habs : |3 * ε * δ_t| ≤ 1 := by
              rw [abs_of_nonneg (by positivity)]; exact hle1
            have h1 := exp_le_one_add_add_sq habs
            have hsq : (3 * ε * δ_t) ^ 2 ≤ 3 * ε * δ_t := by nlinarith [show 0 ≤ 3 * ε * δ_t by positivity]
            linarith
          calc (1 - p_t) ^ k
              ≤ Real.exp (-(k : ℝ) * p_t) := hpow
            _ ≤ Real.exp (-2 * ε + 3 * ε * δ_t) := Real.exp_le_exp.2 hexp_arg
            _ = Real.exp (-2 * ε) * Real.exp (3 * ε * δ_t) := Real.exp_add _ _
            _ ≤ Real.exp (-2 * ε) * (1 + 6 * ε * δ_t) :=
                mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
      -- Expectation window: `|μ.expect (Y_of v) - D_next| ≤ (δ_t + 8 * ε * δ_t) * D_next`
      have hEY_window : |μ.expect (Y_of v) - D_next| ≤ (δ_t + 8 * ε * δ_t) * D_next := by
        rw [hEY, abs_le]
        have hEv_lo : (1 - δ_t) * D_t ≤ (E_v.card : ℝ) := hdeg_lo v hv
        have hEv_hi : (E_v.card : ℝ) ≤ (1 + δ_t) * D_t := hdeg_hi v hv
        have hsum_lo : (E_v.card : ℝ) * (Real.exp (-2 * ε) * (1 - 6 * ε * δ_t)) ≤
            ∑ e ∈ E_v, (1 - p_t) ^ (touchEdges ((verts e).erase v)).card := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun e he => (hsurv_bounds e he).1
        have hsum_hi : ∑ e ∈ E_v, (1 - p_t) ^ (touchEdges ((verts e).erase v)).card ≤
            (E_v.card : ℝ) * (Real.exp (-2 * ε) * (1 + 6 * ε * δ_t)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun e he => (hsurv_bounds e he).2
        have h1 : (1 - δ_t) * (1 - 6 * ε * δ_t) * D_next ≤
            (E_v.card : ℝ) * (Real.exp (-2 * ε) * (1 - 6 * ε * δ_t)) := by
          have hpos_f : 0 ≤ Real.exp (-2 * ε) * (1 - 6 * ε * δ_t) := by
            have : 0 ≤ 1 - 6 * ε * δ_t := by nlinarith
            exact mul_nonneg (Real.exp_pos _).le this
          have := mul_le_mul_of_nonneg_right hEv_lo hpos_f
          dsimp only [D_next]; linarith
        have h2 : (E_v.card : ℝ) * (Real.exp (-2 * ε) * (1 + 6 * ε * δ_t)) ≤
            (1 + δ_t) * (1 + 6 * ε * δ_t) * D_next := by
          have hpos_f : 0 ≤ Real.exp (-2 * ε) * (1 + 6 * ε * δ_t) := by positivity
          have := mul_le_mul_of_nonneg_right hEv_hi hpos_f
          dsimp only [D_next]; linarith
        have hεδ_nn : 0 ≤ ε * δ_t := by positivity
        constructor
        · have : 1 - (δ_t + 8 * ε * δ_t) ≤ (1 - δ_t) * (1 - 6 * ε * δ_t) := by
            nlinarith [hεδ_nn]
          nlinarith [hD_next_pos]
        · have : (1 + δ_t) * (1 + 6 * ε * δ_t) ≤ 1 + (δ_t + 8 * ε * δ_t) := by
            nlinarith [hεδ_nn]
          nlinarith [hD_next_pos]
      -- Support `S_v` of `Y_of v` and `3`-Lipschitz bound
      let N_v : Finset V := (E_v.biUnion verts).erase v
      let S_v : Finset ι := touchEdges N_v
      have hSv_card : (S_v.card : ℝ) ≤ 6 * D_t ^ 2 := by
        have hNv_card : N_v.card ≤ 2 * E_v.card := by
          have hsub_N : N_v ⊆ E_v.biUnion fun e => (verts e).erase v := by
            intro u hu
            simp only [N_v, Finset.mem_erase, Finset.mem_biUnion] at hu ⊢
            rcases hu with ⟨huv, e, he, hue⟩
            exact ⟨e, he, huv, hue⟩
          calc N_v.card
              ≤ (E_v.biUnion fun e => (verts e).erase v).card := Finset.card_le_card hsub_N
            _ ≤ ∑ e ∈ E_v, ((verts e).erase v).card := Finset.card_biUnion_le
            _ = ∑ _e ∈ E_v, 2 := Finset.sum_congr rfl fun e he => by
                rw [Finset.card_erase_of_mem (Finset.mem_filter.1 he).2, hcard3 e]
            _ = 2 * E_v.card := by simp [Nat.mul_comm]
        have hSv_nat : S_v.card ≤ ∑ u ∈ N_v, (H_t.filter fun e => u ∈ verts e).card := by
          dsimp only [S_v]; rw [htouch_card_eq]
          have hsub_E : (H_t.filter fun e => ¬ Disjoint (verts e) N_v) ⊆
              N_v.biUnion fun u => H_t.filter fun e => u ∈ verts e := by
            intro e he
            simp only [Finset.mem_filter, Finset.not_disjoint_iff, Finset.mem_biUnion] at he ⊢
            rcases he with ⟨heH, u, hue, huN⟩
            exact ⟨u, huN, heH, hue⟩
          exact (Finset.card_le_card hsub_E).trans Finset.card_biUnion_le
        calc (S_v.card : ℝ)
            ≤ ∑ u ∈ N_v, ((H_t.filter fun e => u ∈ verts e).card : ℝ) := by exact_mod_cast hSv_nat
          _ ≤ ∑ _u ∈ N_v, (2 * D_t) := Finset.sum_le_sum fun u _ => hdeg_2D u
          _ = (N_v.card : ℝ) * (2 * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (E_v.card : ℝ)) * (2 * D_t) := by
              have hcast : (N_v.card : ℝ) ≤ 2 * (E_v.card : ℝ) := by exact_mod_cast hNv_card
              exact mul_le_mul_of_nonneg_right hcast (by positivity)
          _ ≤ (2 * ((1 + δ_t) * D_t)) * (2 * D_t) := by
              have := hdeg_hi v hv
              have h1 : 2 * (E_v.card : ℝ) ≤ 2 * ((1 + δ_t) * D_t) := by linarith
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ 6 * D_t ^ 2 := by nlinarith [rc.hδ_le, rc.hD_pos]
      have hY_dep : ProbTools.DependsOn (Y_of v) S_v := by
        intro z₁ z₂ hz
        dsimp only [Y_of]; congr 2; ext e
        simp only [Finset.mem_filter]
        refine and_congr_right fun heH => and_congr_right fun hve => ?_
        have hsubV : (verts e).erase v ⊆ V_t := (Finset.erase_subset v _).trans (hH_sub e heH)
        rw [hsub_Vnext_iff z₁ _ hsubV, hsub_Vnext_iff z₂ _ hsubV]
        refine forall₂_congr fun f hf => ?_
        have hfS : f ∈ S_v := by
          simp only [S_v, touchEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_disjoint_iff] at hf ⊢
          rcases hf with ⟨u, huf, hue⟩
          refine ⟨u, huf, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hue).1,
            Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨heH, hve⟩, Finset.mem_of_mem_erase hue⟩⟩⟩
        rw [hz f hfS]
      have hY_lip : ∀ f ∈ S_v, ∀ z : ι → Bool,
          |Y_of v (Function.update z f true) - Y_of v (Function.update z f false)| ≤ 3 := by
        intro f _ z
        let zT := Function.update z f true
        let zF := Function.update z f false
        let A_T := E_v.filter fun e => (verts e).erase v ⊆ V_next_of zT
        let A_F := E_v.filter fun e => (verts e).erase v ⊆ V_next_of zF
        have hAT_sub : A_T ⊆ A_F := by
          intro e he
          simp only [A_T, A_F, Finset.mem_filter] at he ⊢
          refine ⟨he.1, fun u hu => ?_⟩
          have huT := he.2 hu
          simp only [V_next_of, Finset.mem_sdiff, Finset.mem_biUnion] at huT ⊢
          refine ⟨huT.1, fun ⟨e', he'B, hue'⟩ => huT.2 ⟨e', ?_, hue'⟩⟩
          have he'H : e' ∈ H_t := hB_sub zF he'B
          have hzt : zF ⟨e', he'H⟩ = true := (hmem_B zF ⟨e', he'H⟩).1 he'B
          have hne : (⟨e', he'H⟩ : ι) ≠ f := fun h => by
            rw [h] at hzt; simp [zF] at hzt
          exact (hmem_B zT ⟨e', he'H⟩).2 (by simpa [zT, zF, hne] using hzt)
        have hdiff_sub : A_F \ A_T ⊆
            H_t.filter fun e => v ∈ verts e ∧ ¬ Disjoint ((verts e).erase v) (verts f.1) := by
          intro e he
          simp only [Finset.mem_sdiff, A_F, A_T, Finset.mem_filter, E_v] at he ⊢
          refine ⟨he.1.1.1, he.1.1.2, ?_⟩
          have hnot : ¬ (verts e).erase v ⊆ V_next_of zT := fun h => he.2 ⟨he.1.1, h⟩
          rw [Finset.not_subset] at hnot
          rcases hnot with ⟨u, hue, hu_nT⟩
          have hu_F := he.1.2 hue
          simp only [V_next_of, Finset.mem_sdiff, Finset.mem_biUnion, not_and, Classical.not_not] at hu_F hu_nT
          rcases hu_nT hu_F.1 with ⟨e', he'B, hue'⟩
          have he'H : e' ∈ H_t := hB_sub zT he'B
          have hzt : zT ⟨e', he'H⟩ = true := (hmem_B zT ⟨e', he'H⟩).1 he'B
          have heq_f : (⟨e', he'H⟩ : ι) = f := by
            by_contra hne
            have hzF' : zF ⟨e', he'H⟩ = true := by simpa [zT, zF, hne] using hzt
            exact hu_F.2 ⟨e', (hmem_B zF ⟨e', he'H⟩).2 hzF', hue'⟩
          have he'eq : e' = f.1 := congrArg Subtype.val heq_f
          exact Finset.not_disjoint_iff.2 ⟨u, hue, he'eq ▸ hue'⟩
        have hYT : Y_of v zT = (A_T.card : ℝ) := by
          dsimp only [Y_of]; congr 2; ext e; simp [A_T, E_v, and_assoc]
        have hYF : Y_of v zF = (A_F.card : ℝ) := by
          dsimp only [Y_of]; congr 2; ext e; simp [A_F, E_v, and_assoc]
        rw [hYT, hYF]
        have hle_c : A_T.card ≤ A_F.card := Finset.card_le_card hAT_sub
        have hdiff_c : A_F.card - A_T.card ≤ 3 := by
          rw [← Finset.card_sdiff_of_subset hAT_sub]
          exact (Finset.card_le_card hdiff_sub).trans
            (lin_edges_at_v_meeting_f_le_three verts H_t hcard3 hlin v f.1)
        have hreal_sub : (A_F.card : ℝ) - (A_T.card : ℝ) ≤ 3 := by
          rw [← Nat.cast_sub hle_c]; exact_mod_cast hdiff_c
        have hnonpos : (A_T.card : ℝ) - (A_F.card : ℝ) ≤ 0 := by
          have : (A_T.card : ℝ) ≤ (A_F.card : ℝ) := Nat.cast_le.2 hle_c
          linarith
        rw [abs_of_nonpos hnonpos]; linarith
      -- Apply Bernstein–Lipschitz upper & lower tails with `lam = ε * δ_t * D_next`
      let lam : ℝ := ε * δ_t * D_next
      have hlam_nn : 0 ≤ lam := by positivity
      have hNp : 0 < (6 * D_t ^ 2) * p_t := by positivity
      have hsub_Y : Bad_Y_v v ⊆
          {z | lam ≤ Y_of v z - μ.expect (Y_of v)} ∪
          {z | lam ≤ μ.expect (Y_of v) - Y_of v z} := by
        intro z hz
        simp only [Bad_Y_v, Set.mem_ofPred_eq, lt_abs] at hz
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        have hw := abs_le.1 hEY_window
        have hgap : (δ_t + 8 * ε * δ_t) * D_next + lam ≤ δ_next * D_next := by
          have h1 : (δ_t + 8 * ε * δ_t) * D_next + lam = (δ_t * (1 + 9 * ε)) * D_next := by
            dsimp only [lam]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [hδ_next_ge, rc.hε_pos, rc.hδ_pos]) hD_next_pos.le
        rcases hz with hhi | hlo
        · left; linarith
        · right; linarith
      have hup := bernstein_lipschitz_upper hp0 hp1 S_v hSv_card (Y_of v)
        (c := 3) (lam := lam) (by norm_num) hlam_nn hNp hY_dep hY_lip
      have hlo := bernstein_lipschitz_lower hp0 hp1 S_v hSv_card (Y_of v)
        (c := 3) (lam := lam) (by norm_num) hlam_nn hNp hY_dep hY_lip
      have hnorm : (3 : ℝ) ^ 2 = 9 := by norm_num
      have hnorm2 : 2 * (3 : ℝ) = 6 := by norm_num
      rw [hnorm, hnorm2] at hup hlo
      calc μ.probOf (Bad_Y_v v)
          ≤ μ.probOf ({z | lam ≤ Y_of v z - μ.expect (Y_of v)} ∪
              {z | lam ≤ μ.expect (Y_of v) - Y_of v z}) := μ.probOf_mono hsub_Y
        _ ≤ μ.probOf {z | lam ≤ Y_of v z - μ.expect (Y_of v)} +
            μ.probOf {z | lam ≤ μ.expect (Y_of v) - Y_of v z} := μ.probOf_union_le _ _
        _ ≤ 2 * Real.exp (- min
              (lam ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9)) (lam / 6)) := by linarith
    calc μ.probOf Bad_Y
        ≤ ∑ v ∈ V_t, μ.probOf (Bad_Y_v v) := μ.probOf_biUnion_le V_t Bad_Y_v
      _ ≤ ∑ _v ∈ V_t, (2 * Real.exp (- min
            ((ε * δ_t * D_next) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
            (ε * δ_t * D_next / 6))) := Finset.sum_le_sum hv_le
      _ = (V_t.card : ℝ) * (2 * Real.exp (- min
            ((ε * δ_t * D_next) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
            (ε * δ_t * D_next / 6))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ) ^ 2) * (2 * Real.exp (- min
            ((ε * δ_t * D_next) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
            (ε * δ_t * D_next / 6))) := by
          have hVt : (V_t.card : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_le_univ V_t).trans hV_card
          exact mul_le_mul_of_nonneg_right hVt (by positivity)
      _ = (8 * (m : ℝ) ^ 2) * Real.exp (- min
            ((ε * δ_t * D_next) ^ 2 / (4 * (6 * D_t ^ 2) * p_t * 9))
            (ε * δ_t * D_next / 6)) := by ring
      _ ≤ 1 / 10 := rc.hbad_Y
  -- Shared star-touching edge sets `E_x : ι_star → Finset ι` and card bound `≤ 16 * m * D_t`
  let Sx : ι_star → Finset V := fun x => star x ∩ V_t
  let Ex : ι_star → Finset ι := fun x => touchEdges (Sx x)
  have hEx_card : ∀ x : ι_star, ((Ex x).card : ℝ) ≤ 16 * (m : ℝ) * D_t := by
    intro x
    have hnat : (Ex x).card ≤ ∑ v ∈ Sx x, (H_t.filter fun e => v ∈ verts e).card := by
      dsimp only [Ex]; rw [htouch_card_eq]
      have hsub_E : (H_t.filter fun e => ¬ Disjoint (verts e) (Sx x)) ⊆
          (Sx x).biUnion fun v => H_t.filter fun e => v ∈ verts e := by
        intro e he
        simp only [Finset.mem_filter, Finset.not_disjoint_iff, Finset.mem_biUnion] at he ⊢
        rcases he with ⟨heH, v, hve, hvS⟩
        exact ⟨v, hvS, heH, hve⟩
      exact (Finset.card_le_card hsub_E).trans Finset.card_biUnion_le
    calc ((Ex x).card : ℝ)
        ≤ ∑ v ∈ Sx x, ((H_t.filter fun e => v ∈ verts e).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _v ∈ Sx x, (2 * D_t) := Finset.sum_le_sum fun v _ => hdeg_2D v
      _ = ((Sx x).card : ℝ) * (2 * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ) * exp_t * (1 + δ_t)) * (2 * D_t) :=
          mul_le_mul_of_nonneg_right (hstar_t x) (by positivity)
      _ ≤ 16 * (m : ℝ) * D_t := by
          have h1 : exp_t * (1 + δ_t) ≤ 2 := by nlinarith [rc.hexp_t_le, rc.hexp_t_pos, rc.hδ_le]
          have h2 : 0 ≤ 4 * (m : ℝ) * (2 * D_t) := by positivity
          nlinarith
  -- **Event 3: `Bad_Z`** (`∃ x, 4 * m * exp_next * (1 + δ_next) < |star x ∩ V_next z|`)
  let Z_of : ι_star → (ι → Bool) → ℝ := fun x z => ((star x ∩ V_next_of z).card : ℝ)
  let Bad_Z_x : ι_star → Set (ι → Bool) := fun x =>
    {z | 4 * (m : ℝ) * exp_next * (1 + δ_next) < Z_of x z}
  let Bad_Z : Set (ι → Bool) := ⋃ x ∈ (Finset.univ : Finset ι_star), Bad_Z_x x
  have hBad_Z_le : μ.probOf Bad_Z ≤ 1 / 10 := by
    have hx_le : ∀ x : ι_star, μ.probOf (Bad_Z_x x) ≤
        Real.exp (- min
          ((4 * (m : ℝ) * exp_next * (ε * δ_t)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
          (4 * (m : ℝ) * exp_next * (ε * δ_t) / 6)) := by
      intro x
      have hEZ_le : μ.expect (Z_of x) ≤ 4 * (m : ℝ) * exp_next * (1 + δ_t + 3 * ε * δ_t) := by
        have hZ_sum : Z_of x = fun z =>
            ∑ v ∈ Sx x, FinDist.ind {z' : ι → Bool | {v} ⊆ V_next_of z'} z := by
          ext z
          dsimp only [Z_of]
          have hflt : star x ∩ V_next_of z = (Sx x).filter fun v => {v} ⊆ V_next_of z := by
            ext v
            simp only [Sx, Finset.mem_inter, Finset.mem_filter, Finset.singleton_subset_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.sdiff_subset h2⟩, h2⟩
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          rw [hflt, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun v _ => by
            by_cases h : v ∈ V_next_of z <;> simp [Finset.singleton_subset_iff, h]
        rw [hZ_sum, μ.expect_sum]
        have hterm : ∀ v ∈ Sx x, μ.expect (FinDist.ind {z' : ι → Bool | {v} ⊆ V_next_of z'}) ≤
            Real.exp (-ε) * (1 + 2 * ε * δ_t) := by
          intro v hv
          have hvV : v ∈ V_t := (Finset.mem_inter.1 hv).2
          rw [μ.expect_ind]
          have hEq : {z' : ι → Bool | {v} ⊆ V_next_of z'} =
              {z' : ι → Bool | ∀ e ∈ touchEdges {v}, z' e = false} := by
            ext z'; exact hsub_Vnext_iff z' {v} (Finset.singleton_subset_iff.2 hvV)
          rw [hEq, probOf_all_false hp0 hp1]
          have hc_eq : (touchEdges {v}).card = (H_t.filter fun e => v ∈ verts e).card := by
            rw [htouch_card_eq]; congr 1; ext e; simp
          rw [hc_eq]
          have h1p_nn : 0 ≤ 1 - p_t := by linarith
          have hkp : (1 - δ_t) * ε ≤ ((H_t.filter fun e => v ∈ verts e).card : ℝ) * p_t := by
            calc (1 - δ_t) * ε = ((1 - δ_t) * D_t) * p_t := by rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']
              _ ≤ ((H_t.filter fun e => v ∈ verts e).card : ℝ) * p_t :=
                  mul_le_mul_of_nonneg_right (hdeg_lo v hvV) hp0
          have hquad : Real.exp (ε * δ_t) ≤ 1 + 2 * ε * δ_t := by
            have hle1 : ε * δ_t ≤ 1 := by nlinarith
            have habs : |ε * δ_t| ≤ 1 := by
              rw [abs_of_nonneg (by positivity)]; exact hle1
            have h1 := exp_le_one_add_add_sq habs
            have hsq : (ε * δ_t) ^ 2 ≤ ε * δ_t := by nlinarith [show 0 ≤ ε * δ_t by positivity]
            linarith
          calc (1 - p_t) ^ (H_t.filter fun e => v ∈ verts e).card
              ≤ (Real.exp (-p_t)) ^ (H_t.filter fun e => v ∈ verts e).card :=
                pow_le_pow_left₀ h1p_nn (one_sub_le_exp_neg p_t) _
            _ = Real.exp (-(((H_t.filter fun e => v ∈ verts e).card : ℝ) * p_t)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(1 - δ_t) * ε) := Real.exp_le_exp.2 (by linarith)
            _ = Real.exp (-ε) * Real.exp (ε * δ_t) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-ε) * (1 + 2 * ε * δ_t) :=
                mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
        calc ∑ v ∈ Sx x, μ.expect (FinDist.ind {z' : ι → Bool | {v} ⊆ V_next_of z'})
            ≤ ∑ _v ∈ Sx x, (Real.exp (-ε) * (1 + 2 * ε * δ_t)) := Finset.sum_le_sum hterm
          _ = ((Sx x).card : ℝ) * (Real.exp (-ε) * (1 + 2 * ε * δ_t)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (m : ℝ) * exp_t * (1 + δ_t)) * (Real.exp (-ε) * (1 + 2 * ε * δ_t)) :=
              mul_le_mul_of_nonneg_right (hstar_t x) (by positivity)
          _ = 4 * (m : ℝ) * exp_next * ((1 + δ_t) * (1 + 2 * ε * δ_t)) := by dsimp [exp_next]; ring
          _ ≤ 4 * (m : ℝ) * exp_next * (1 + δ_t + 3 * ε * δ_t) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hεδ_nn : 0 ≤ ε * δ_t := by positivity
              nlinarith [hεδ_nn]
      have hZ_dep : ProbTools.DependsOn (Z_of x) (Ex x) := by
        intro z₁ z₂ hz
        dsimp only [Z_of]; congr 2; ext v
        simp only [Finset.mem_inter]
        refine and_congr_right fun hvS => ?_
        by_cases hvV : v ∈ V_t
        · have hvSx : v ∈ Sx x := Finset.mem_inter.2 ⟨hvS, hvV⟩
          have h1 : v ∈ V_next_of z₁ ↔ {v} ⊆ V_next_of z₁ := Finset.singleton_subset_iff.symm
          have h2 : v ∈ V_next_of z₂ ↔ {v} ⊆ V_next_of z₂ := Finset.singleton_subset_iff.symm
          rw [h1, h2, hsub_Vnext_iff z₁ {v} (Finset.singleton_subset_iff.2 hvV),
            hsub_Vnext_iff z₂ {v} (Finset.singleton_subset_iff.2 hvV)]
          refine forall₂_congr fun f hf => ?_
          have hfE : f ∈ Ex x := by
            simp only [Ex, touchEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.not_disjoint_iff, Finset.mem_singleton] at hf ⊢
            rcases hf with ⟨u, huf, rfl⟩
            exact ⟨u, huf, hvSx⟩
          rw [hz f hfE]
        · have h1 : v ∉ V_next_of z₁ := fun h => hvV (Finset.sdiff_subset h)
          have h2 : v ∉ V_next_of z₂ := fun h => hvV (Finset.sdiff_subset h)
          simp [h1, h2]
      have hZ_lip : ∀ f ∈ Ex x, ∀ z : ι → Bool,
          |Z_of x (Function.update z f true) - Z_of x (Function.update z f false)| ≤ 3 := by
        intro f _ z
        let zT := Function.update z f true
        let zF := Function.update z f false
        let AT := star x ∩ V_next_of zT
        let AF := star x ∩ V_next_of zF
        have hAT_sub : AT ⊆ AF := by
          intro v hv
          simp only [AT, AF, Finset.mem_inter, V_next_of, Finset.mem_sdiff, Finset.mem_biUnion] at hv ⊢
          refine ⟨hv.1, hv.2.1, fun ⟨e', he'B, hve'⟩ => hv.2.2 ⟨e', ?_, hve'⟩⟩
          have he'H : e' ∈ H_t := hB_sub zF he'B
          have hzt : zF ⟨e', he'H⟩ = true := (hmem_B zF ⟨e', he'H⟩).1 he'B
          have hne : (⟨e', he'H⟩ : ι) ≠ f := fun h => by rw [h] at hzt; simp [zF] at hzt
          exact (hmem_B zT ⟨e', he'H⟩).2 (by simpa [zT, zF, hne] using hzt)
        have hdiff_sub : AF \ AT ⊆ verts f.1 := by
          intro v hv
          simp only [Finset.mem_sdiff, AF, AT, Finset.mem_inter, V_next_of, Finset.mem_sdiff,
            Finset.mem_biUnion, not_and, Classical.not_not] at hv
          rcases hv with ⟨⟨hvS, hvV, hnoF⟩, hnotT⟩
          rcases hnotT hvS hvV with ⟨e', he'B, hve'⟩
          have he'H : e' ∈ H_t := hB_sub zT he'B
          have hzt : zT ⟨e', he'H⟩ = true := (hmem_B zT ⟨e', he'H⟩).1 he'B
          have heq_f : (⟨e', he'H⟩ : ι) = f := by
            by_contra hne
            exact hnoF ⟨e', (hmem_B zF ⟨e', he'H⟩).2 (by simpa [zT, zF, hne] using hzt), hve'⟩
          exact (congrArg Subtype.val heq_f) ▸ hve'
        have hle_c : AT.card ≤ AF.card := Finset.card_le_card hAT_sub
        have hdiff_c : AF.card - AT.card ≤ 3 := by
          rw [← Finset.card_sdiff_of_subset hAT_sub]
          exact (Finset.card_le_card hdiff_sub).trans (le_of_eq (hcard3 f.1))
        dsimp only [Z_of]
        have hnonpos : (AT.card : ℝ) - (AF.card : ℝ) ≤ 0 := by
          have : (AT.card : ℝ) ≤ (AF.card : ℝ) := Nat.cast_le.2 hle_c; linarith
        rw [abs_of_nonpos hnonpos]
        have : (AF.card : ℝ) - (AT.card : ℝ) ≤ 3 := by
          rw [← Nat.cast_sub hle_c]; exact_mod_cast hdiff_c
        linarith
      let lamZ : ℝ := 4 * (m : ℝ) * exp_next * (ε * δ_t)
      have hsub_Z : Bad_Z_x x ⊆ {z | lamZ ≤ Z_of x z - μ.expect (Z_of x)} := by
        intro z hz
        simp only [Bad_Z_x, Set.mem_ofPred_eq] at hz ⊢
        have hgap : 4 * (m : ℝ) * exp_next * (1 + δ_t + 3 * ε * δ_t) + lamZ ≤
            4 * (m : ℝ) * exp_next * (1 + δ_next) := by
          have h1 : 4 * (m : ℝ) * exp_next * (1 + δ_t + 3 * ε * δ_t) + lamZ =
              4 * (m : ℝ) * exp_next * (1 + δ_t + 4 * ε * δ_t) := by dsimp [lamZ]; ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hδ_next_ge, mul_pos rc.hε_pos rc.hδ_pos]
        linarith
      have hup := bernstein_lipschitz_upper hp0 hp1 (Ex x) (hEx_card x) (Z_of x)
        (c := 3) (lam := lamZ) (by norm_num) (by positivity) (by positivity) hZ_dep hZ_lip
      have hnorm : (3 : ℝ) ^ 2 = 9 := by norm_num
      have hnorm2 : 2 * (3 : ℝ) = 6 := by norm_num
      rw [hnorm, hnorm2] at hup
      exact (μ.probOf_mono hsub_Z).trans hup
    calc μ.probOf Bad_Z
        ≤ ∑ x ∈ (Finset.univ : Finset ι_star), μ.probOf (Bad_Z_x x) := μ.probOf_biUnion_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset ι_star), Real.exp (- min
            ((4 * (m : ℝ) * exp_next * (ε * δ_t)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (4 * (m : ℝ) * exp_next * (ε * δ_t) / 6)) := Finset.sum_le_sum fun x _ => hx_le x
      _ = (Fintype.card ι_star : ℝ) * Real.exp (- min
            ((4 * (m : ℝ) * exp_next * (ε * δ_t)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (4 * (m : ℝ) * exp_next * (ε * δ_t) / 6)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ)) * Real.exp (- min
            ((4 * (m : ℝ) * exp_next * (ε * δ_t)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (4 * (m : ℝ) * exp_next * (ε * δ_t) / 6)) := by
          have hsn : (Fintype.card ι_star : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hstar_num
          exact mul_le_mul_of_nonneg_right hsn (Real.exp_pos _).le
      _ ≤ 1 / 10 := rc.hbad_Z
  -- **Event 4: `Bad_Uin`** (`∃ x, 200 * ε^2 * m < U_{x,in}(z)`)
  let ExE : ι_star → Finset E := fun x => H_t.filter fun e => ¬ Disjoint (verts e) (Sx x)
  let Nx : ι_star → Finset V := fun x => (ExE x).biUnion verts
  let Uin_of : ι_star → (ι → Bool) → ℝ := fun x z =>
    (((Nx x).filter fun u => 2 ≤ ((B z ∩ ExE x).filter fun e => u ∈ verts e).card).card : ℝ)
  let Bad_Uin_x : ι_star → Set (ι → Bool) := fun x => {z | 200 * ε ^ 2 * (m : ℝ) < Uin_of x z}
  let Bad_Uin : Set (ι → Bool) := ⋃ x ∈ (Finset.univ : Finset ι_star), Bad_Uin_x x
  have hBad_Uin_le : μ.probOf Bad_Uin ≤ 1 / 10 := by
    have hx_le : ∀ x : ι_star, μ.probOf (Bad_Uin_x x) ≤
        Real.exp (- min
          ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
          (100 * ε ^ 2 * (m : ℝ) / 6)) := by
      intro x
      -- Expectation `E[Uin_of x] ≤ 96 * ε^2 * m`
      have hEU_le : μ.expect (Uin_of x) ≤ 96 * ε ^ 2 * (m : ℝ) := by
        have hU_sum : Uin_of x = fun z =>
            ∑ u ∈ Nx x, FinDist.ind {z' : ι → Bool | 2 ≤ ((B z' ∩ ExE x).filter fun e => u ∈ verts e).card} z := by
          ext z
          dsimp only [Uin_of]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases h : 2 ≤ ((B z ∩ ExE x).filter fun e => u ∈ verts e).card <;> simp [h]
        rw [hU_sum, μ.expect_sum]
        have hterm : ∀ u ∈ Nx x,
            μ.expect (FinDist.ind {z' : ι → Bool | 2 ≤ ((B z' ∩ ExE x).filter fun e => u ∈ verts e).card}) ≤
            2 * ε * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ) := by
          intro u _
          rw [μ.expect_ind]
          let A_u : Finset ι := (Ex x).filter fun e => u ∈ verts e.1
          have hAu_card : A_u.card = ((ExE x).filter fun e => u ∈ verts e).card := by
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [A_u, Ex, touchEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨e.2, he.1⟩, he.2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              simp only [ExE, Finset.mem_filter] at he
              exact ⟨⟨e, he.1.1⟩, Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he.1.2⟩, he.2⟩, rfl⟩
          have hEq : {z' : ι → Bool | 2 ≤ ((B z' ∩ ExE x).filter fun e => u ∈ verts e).card} =
              {z' : ι → Bool | 2 ≤ (A_u.filter fun e => z' e = true).card} := by
            ext z'
            simp only [Set.mem_ofPred_eq]
            have hbij : ((B z' ∩ ExE x).filter fun e => u ∈ verts e).card =
                (A_u.filter fun e => z' e = true).card := by
              refine (Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_).symm
              · intro e he
                simp only [A_u, Ex, touchEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
                exact Finset.mem_filter.2
                  ⟨Finset.mem_inter.2 ⟨(hmem_B z' e).2 he.2, Finset.mem_filter.2 ⟨e.2, he.1.1⟩⟩, he.1.2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro e he
                simp only [ExE, Finset.mem_filter, Finset.mem_inter] at he
                have heH : e ∈ H_t := he.1.2.1
                exact ⟨⟨e, heH⟩, Finset.mem_filter.2
                  ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he.1.2.2⟩, he.2⟩,
                    (hmem_B z' ⟨e, heH⟩).1 he.1.1⟩, rfl⟩
            rw [hbij]
          rw [hEq]
          have h1 := probOf_card_ge_two_le hp0 hp1 A_u
          rw [hAu_card] at h1
          have hdeg_le : (((ExE x).filter fun e => u ∈ verts e).card : ℝ) ≤ 2 * D_t := by
            have hsub : (ExE x).filter (fun e => u ∈ verts e) ⊆ H_t.filter (fun e => u ∈ verts e) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hdeg_2D u)
          calc μ.probOf {z' : ι → Bool | 2 ≤ (A_u.filter fun e => z' e = true).card}
              ≤ ((((ExE x).filter fun e => u ∈ verts e).card : ℝ) * p_t) ^ 2 := h1
            _ = (((ExE x).filter fun e => u ∈ verts e).card : ℝ) * p_t * p_t *
                  (((ExE x).filter fun e => u ∈ verts e).card : ℝ) := by ring
            _ ≤ (2 * D_t) * p_t * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ) := by
                have hnn : 0 ≤ p_t * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ) := by positivity
                calc _ = (((ExE x).filter fun e => u ∈ verts e).card : ℝ) *
                          (p_t * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ)) := by ring
                  _ ≤ (2 * D_t) * (p_t * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ)) :=
                      mul_le_mul_of_nonneg_right hdeg_le hnn
                  _ = _ := by ring
            _ = 2 * ε * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ) := by
                rw [rc.hp_eq]; field_simp [hD_pos.ne']
        calc ∑ u ∈ Nx x, μ.expect (FinDist.ind {z' : ι → Bool | 2 ≤ ((B z' ∩ ExE x).filter fun e => u ∈ verts e).card})
            ≤ ∑ u ∈ Nx x, (2 * ε * p_t * (((ExE x).filter fun e => u ∈ verts e).card : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = 2 * ε * p_t * ∑ u ∈ Nx x, (((ExE x).filter fun e => u ∈ verts e).card : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ = 2 * ε * p_t * (3 * ((ExE x).card : ℝ)) := by
              congr 1
              have hdc := sum_deg_eq_three_mul_card verts (ExE x) hcard3
              exact_mod_cast hdc
          _ = 2 * ε * p_t * (3 * ((Ex x).card : ℝ)) := by
              congr 2; exact_mod_cast (htouch_card_eq (Sx x)).symm
          _ ≤ 2 * ε * p_t * (3 * (16 * (m : ℝ) * D_t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEx_card x) (by norm_num)) (by positivity)
          _ = 96 * ε ^ 2 * (m : ℝ) := by rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']; ring
      have hU_dep : ProbTools.DependsOn (Uin_of x) (Ex x) := by
        intro z₁ z₂ hz
        have hB1_eq : B z₁ ∩ ExE x = B z₂ ∩ ExE x := by
          ext e
          simp only [Finset.mem_inter, ExE, Finset.mem_filter]
          refine and_congr_left fun ⟨heH, hnd⟩ => ?_
          have heEx : ⟨e, heH⟩ ∈ Ex x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnd⟩
          rw [hmem_B z₁ ⟨e, heH⟩, hmem_B z₂ ⟨e, heH⟩, hz ⟨e, heH⟩ heEx]
        dsimp only [Uin_of]; rw [hB1_eq]
      have hU_lip : ∀ f ∈ Ex x, ∀ z : ι → Bool,
          |Uin_of x (Function.update z f true) - Uin_of x (Function.update z f false)| ≤ 3 := by
        intro f _ z
        let zT := Function.update z f true
        let zF := Function.update z f false
        let UT := (Nx x).filter fun u => 2 ≤ ((B zT ∩ ExE x).filter fun e => u ∈ verts e).card
        let UF := (Nx x).filter fun u => 2 ≤ ((B zF ∩ ExE x).filter fun e => u ∈ verts e).card
        have hBF_sub : B zF ∩ ExE x ⊆ B zT ∩ ExE x := by
          intro e he
          simp only [Finset.mem_inter] at he ⊢
          refine ⟨?_, he.2⟩
          have heH : e ∈ H_t := hB_sub zF he.1
          have hzt := (hmem_B zF ⟨e, heH⟩).1 he.1
          have hne : (⟨e, heH⟩ : ι) ≠ f := fun h => by rw [h] at hzt; simp [zF] at hzt
          exact (hmem_B zT ⟨e, heH⟩).2 (by simpa [zT, zF, hne] using hzt)
        have hUF_sub : UF ⊆ UT := fun u hu => by
          simp only [UF, UT, Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, hu.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hBF_sub))⟩
        have hdiff_sub : UT \ UF ⊆ verts f.1 := by
          intro u hu
          simp only [Finset.mem_sdiff, UT, UF, Finset.mem_filter, not_and] at hu
          by_contra huf
          have heq_f : (B zT ∩ ExE x).filter (fun e => u ∈ verts e) =
              (B zF ∩ ExE x).filter (fun e => u ∈ verts e) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_inter]
            refine and_congr_left fun hue => and_congr_left fun heEx => ?_
            have heH : e ∈ H_t := (Finset.mem_filter.1 heEx).1
            have hne : (⟨e, heH⟩ : ι) ≠ f := fun h => huf ((congrArg Subtype.val h) ▸ hue)
            rw [hmem_B zT ⟨e, heH⟩, hmem_B zF ⟨e, heH⟩]
            simp [zT, zF, hne]
          exact hu.2 hu.1.1 (heq_f ▸ hu.1.2)
        have hle_c : UF.card ≤ UT.card := Finset.card_le_card hUF_sub
        have hdiff_c : UT.card - UF.card ≤ 3 := by
          rw [← Finset.card_sdiff_of_subset hUF_sub]
          exact (Finset.card_le_card hdiff_sub).trans (le_of_eq (hcard3 f.1))
        dsimp only [Uin_of]
        have hnn : 0 ≤ (UT.card : ℝ) - (UF.card : ℝ) := by
          have : (UF.card : ℝ) ≤ (UT.card : ℝ) := Nat.cast_le.2 hle_c; linarith
        rw [abs_of_nonneg hnn, ← Nat.cast_sub hle_c]
        exact_mod_cast hdiff_c
      let lamU : ℝ := 100 * ε ^ 2 * (m : ℝ)
      have hsub_U : Bad_Uin_x x ⊆ {z | lamU ≤ Uin_of x z - μ.expect (Uin_of x)} := by
        intro z hz
        simp only [Bad_Uin_x, Set.mem_ofPred_eq] at hz ⊢
        have hnn : 0 ≤ ε ^ 2 * (m : ℝ) := by positivity
        dsimp only [lamU]; linarith
      have hup := bernstein_lipschitz_upper hp0 hp1 (Ex x) (hEx_card x) (Uin_of x)
        (c := 3) (lam := lamU) (by norm_num) (by positivity) (by positivity) hU_dep hU_lip
      have hnorm : (3 : ℝ) ^ 2 = 9 := by norm_num
      have hnorm2 : 2 * (3 : ℝ) = 6 := by norm_num
      rw [hnorm, hnorm2] at hup
      exact (μ.probOf_mono hsub_U).trans hup
    calc μ.probOf Bad_Uin
        ≤ ∑ x ∈ (Finset.univ : Finset ι_star), μ.probOf (Bad_Uin_x x) := μ.probOf_biUnion_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset ι_star), Real.exp (- min
            ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (100 * ε ^ 2 * (m : ℝ) / 6)) := Finset.sum_le_sum fun x _ => hx_le x
      _ = (Fintype.card ι_star : ℝ) * Real.exp (- min
            ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (100 * ε ^ 2 * (m : ℝ) / 6)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ)) * Real.exp (- min
            ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * D_t) * p_t * 9))
            (100 * ε ^ 2 * (m : ℝ) / 6)) := by
          have hsn : (Fintype.card ι_star : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hstar_num
          exact mul_le_mul_of_nonneg_right hsn (Real.exp_pos _).le
      _ ≤ 1 / 10 := rc.hbad_Uin
  -- **Event 5: `Bad_B1`** (`∃ x, 32 * ε * m < |B z ∩ ExE x|`)
  let Bad_B1_x : ι_star → Set (ι → Bool) := fun x =>
    {z | 32 * ε * (m : ℝ) < ((B z ∩ ExE x).card : ℝ)}
  let Bad_B1 : Set (ι → Bool) := ⋃ x ∈ (Finset.univ : Finset ι_star), Bad_B1_x x
  have hBad_B1_le : μ.probOf Bad_B1 ≤ 1 / 10 := by
    have hx_le : ∀ x : ι_star, μ.probOf (Bad_B1_x x) ≤ Real.exp (- (16 * ε * (m : ℝ)) / 3) := by
      intro x
      let X : ι → (ι → Bool) → ℝ := fun e z => cond (z e) (1 : ℝ) 0
      have hind : MutuallyIndepVars μ (Ex x) X :=
        MutuallyIndepVars.of_coords _ (Ex x) (fun _ b => cond b (1 : ℝ) 0)
      have hmean : ∑ e ∈ Ex x, μ.expect (X e) ≤ 16 * ε * (m : ℝ) := by
        have hterm : ∀ e ∈ Ex x, μ.expect (X e) = p_t := fun e _ => by
          simpa [μ, constBernoulliProd, bernoulliProd, X] using
            expect_boolIndicator_bernoulliProd (fun _ : ι => p_t) (fun _ => hp0) (fun _ => hp1) e
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        calc ((Ex x).card : ℝ) * p_t
            ≤ (16 * (m : ℝ) * D_t) * p_t := mul_le_mul_of_nonneg_right (hEx_card x) hp0
          _ = 16 * ε * (m : ℝ) := by rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']
      have hsub : Bad_B1_x x ⊆ {z | (1 + 1) * (16 * ε * (m : ℝ)) ≤ ∑ e ∈ Ex x, X e z} := by
        intro z hz
        simp only [Bad_B1_x, Set.mem_ofPred_eq] at hz ⊢
        have hEq : ∑ e ∈ Ex x, X e z = ((B z ∩ ExE x).card : ℝ) := by
          have h1 : ∑ e ∈ Ex x, X e z = (((Ex x).filter fun e => z e = true).card : ℝ) := by
            rw [← boolCount_eq_card]; rfl
          rw [h1]; congr 1
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he
            simp only [Ex, touchEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact Finset.mem_inter.2 ⟨(hmem_B z e).2 he.2, Finset.mem_filter.2 ⟨e.2, he.1⟩⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he
            simp only [ExE, Finset.mem_inter, Finset.mem_filter] at he
            exact ⟨⟨e, he.2.1⟩, Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2.2⟩, (hmem_B z ⟨e, he.2.1⟩).1 he.1⟩, rfl⟩
        rw [hEq]; linarith
      have hch := chernoff_upper_le_one μ (Ex x) hind
        (fun e _ z => by dsimp [X]; cases z e <;> norm_num)
        (fun e _ z => by dsimp [X]; cases z e <;> norm_num)
        hmean (by positivity) (δ := 1) (by norm_num) (by norm_num)
      simpa using (μ.probOf_mono hsub).trans hch
    calc μ.probOf Bad_B1
        ≤ ∑ x ∈ (Finset.univ : Finset ι_star), μ.probOf (Bad_B1_x x) := μ.probOf_biUnion_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset ι_star), Real.exp (- (16 * ε * (m : ℝ)) / 3) :=
          Finset.sum_le_sum fun x _ => hx_le x
      _ = (Fintype.card ι_star : ℝ) * Real.exp (- (16 * ε * (m : ℝ)) / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ)) * Real.exp (- (16 * ε * (m : ℝ)) / 3) := by
          have hsn : (Fintype.card ι_star : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hstar_num
          exact mul_le_mul_of_nonneg_right hsn (Real.exp_pos _).le
      _ ≤ 1 / 10 := rc.hbad_B1
  -- **Event 6: `Bad_cross`** (conditioned on `Ex x` via `prodDist_probOf_fubini`)
  let Kcross_of : ι_star → (ι → Bool) → ℝ := fun x z =>
    (((B z \ ExE x).filter fun e' => ¬ Disjoint (verts e') ((B z ∩ ExE x).biUnion verts)).card : ℝ)
  let Bad_cross_x : ι_star → Set (ι → Bool) := fun x =>
    {z | ((B z ∩ ExE x).card : ℝ) ≤ 32 * ε * (m : ℝ) ∧ 400 * ε ^ 2 * (m : ℝ) < Kcross_of x z}
  let Bad_cross : Set (ι → Bool) := ⋃ x ∈ (Finset.univ : Finset ι_star), Bad_cross_x x
  have hBad_cross_le : μ.probOf Bad_cross ≤ 1 / 10 := by
    have hx_le : ∀ x : ι_star, μ.probOf (Bad_cross_x x) ≤ Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := by
      intro x
      dsimp only [μ, constBernoulliProd]
      rw [prodDist_probOf_fubini (S := Ex x)]
      let μ₁ := prodDist (fun _ : {e : ι // e ∈ Ex x} => FinDist.bernoulli p_t hp0 hp1)
      let μ₂ := prodDist (fun _ : {e : ι // e ∉ Ex x} => FinDist.bernoulli p_t hp0 hp1)
      have hslice : ∀ x₁ : {e : ι // e ∈ Ex x} → Bool,
          μ₂.probOf {y | combine (Ex x) x₁ y ∈ Bad_cross_x x} ≤
            Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := by
        intro x₁
        let B₁_x₁ : Finset E := (ExE x).filter fun e =>
          ∃ (hH : e ∈ H_t) (hE : ⟨e, hH⟩ ∈ Ex x), x₁ ⟨⟨e, hH⟩, hE⟩ = true
        have hB1_eq : ∀ y : {e : ι // e ∉ Ex x} → Bool,
            B (combine (Ex x) x₁ y) ∩ ExE x = B₁_x₁ := by
          intro y; ext e
          simp only [Finset.mem_inter, B₁_x₁, Finset.mem_filter]
          constructor
          · rintro ⟨heB, heEx⟩
            have heH : e ∈ H_t := (Finset.mem_filter.1 heEx).1
            have heIn : ⟨e, heH⟩ ∈ Ex x := Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 heEx).2⟩
            have hzt := (hmem_B (combine (Ex x) x₁ y) ⟨e, heH⟩).1 heB
            simp only [combine, heIn, ↓reduceDIte] at hzt
            exact ⟨heEx, heH, heIn, hzt⟩
          · rintro ⟨heEx, heH, heIn, hx1⟩
            refine ⟨(hmem_B (combine (Ex x) x₁ y) ⟨e, heH⟩).2 ?_, heEx⟩
            simp [combine, heIn, hx1]
        by_cases hcap : (B₁_x₁.card : ℝ) ≤ 32 * ε * (m : ℝ)
        · let A₁ : Finset V := B₁_x₁.biUnion verts
          let E₂ : Finset {e : ι // e ∉ Ex x} :=
            Finset.univ.filter fun e => ¬ Disjoint (verts e.1.1) A₁
          have hE₂_card : (E₂.card : ℝ) ≤ 192 * ε * (m : ℝ) * D_t := by
            have hA₁ : (A₁.card : ℝ) ≤ 96 * ε * (m : ℝ) := by
              have h1 : A₁.card ≤ ∑ e ∈ B₁_x₁, (verts e).card := Finset.card_biUnion_le
              have h2 : A₁.card ≤ 3 * B₁_x₁.card := by
                rw [Finset.sum_congr rfl fun e _ => hcard3 e, Finset.sum_const, smul_eq_mul,
                  Nat.mul_comm] at h1
                exact h1
              have hcast : (A₁.card : ℝ) ≤ 3 * (B₁_x₁.card : ℝ) := by exact_mod_cast h2
              linarith
            have hnat : E₂.card ≤ ∑ u ∈ A₁, (H_t.filter fun e => u ∈ verts e).card := by
              have hsub_inj : E₂.card ≤ (A₁.biUnion fun u => H_t.filter fun e => u ∈ verts e).card := by
                refine Finset.card_le_card_of_injOn (fun e => e.1.1) ?_ ?_
                · intro e he
                  simp only [E₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.not_disjoint_iff, Finset.mem_biUnion] at he ⊢
                  rcases he with ⟨u, hue, huA⟩
                  exact ⟨u, huA, e.1.2, hue⟩
                · intro e₁ _ e₂ _ h; exact Subtype.ext (Subtype.ext h)
              exact hsub_inj.trans Finset.card_biUnion_le
            calc (E₂.card : ℝ)
                ≤ ∑ u ∈ A₁, ((H_t.filter fun e => u ∈ verts e).card : ℝ) := by exact_mod_cast hnat
              _ ≤ ∑ _u ∈ A₁, (2 * D_t) := Finset.sum_le_sum fun u _ => hdeg_2D u
              _ = (A₁.card : ℝ) * (2 * D_t) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (96 * ε * (m : ℝ)) * (2 * D_t) := mul_le_mul_of_nonneg_right hA₁ (by positivity)
              _ = 192 * ε * (m : ℝ) * D_t := by ring
          let X₂ : {e : ι // e ∉ Ex x} → ({e : ι // e ∉ Ex x} → Bool) → ℝ :=
            fun e y => cond (y e) (1 : ℝ) 0
          have hind₂ : MutuallyIndepVars μ₂ E₂ X₂ :=
            MutuallyIndepVars.of_coords _ E₂ (fun _ b => cond b (1 : ℝ) 0)
          have hmean₂ : ∑ e ∈ E₂, μ₂.expect (X₂ e) ≤ 200 * ε ^ 2 * (m : ℝ) := by
            have hterm : ∀ e ∈ E₂, μ₂.expect (X₂ e) = p_t := fun e _ => by
              simpa [μ₂, bernoulliProd, X₂] using
                expect_boolIndicator_bernoulliProd (fun _ : {e : ι // e ∉ Ex x} => p_t)
                  (fun _ => hp0) (fun _ => hp1) e
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            calc (E₂.card : ℝ) * p_t
                ≤ (192 * ε * (m : ℝ) * D_t) * p_t := mul_le_mul_of_nonneg_right hE₂_card hp0
              _ = 192 * ε ^ 2 * (m : ℝ) := by rw [rc.hp_eq]; field_simp [rc.hD_pos.ne']
              _ ≤ 200 * ε ^ 2 * (m : ℝ) := by nlinarith [sq_nonneg ε, hm_rpos]
          have hsub₂ : {y | combine (Ex x) x₁ y ∈ Bad_cross_x x} ⊆
              {y | (1 + 1) * (200 * ε ^ 2 * (m : ℝ)) ≤ ∑ e ∈ E₂, X₂ e y} := by
            intro y hy
            simp only [Bad_cross_x, Kcross_of, Set.mem_ofPred_eq, hB1_eq y] at hy ⊢
            have hEq : ∑ e ∈ E₂, X₂ e y =
                (((B (combine (Ex x) x₁ y) \ ExE x).filter fun e' => ¬ Disjoint (verts e') A₁).card : ℝ) := by
              have h1 : ∑ e ∈ E₂, X₂ e y = ((E₂.filter fun e => y e = true).card : ℝ) := by
                rw [← boolCount_eq_card]; rfl
              rw [h1]; congr 1
              refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
              · intro e he
                simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
                refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨?_, ?_⟩, he.1⟩
                · exact (hmem_B (combine (Ex x) x₁ y) e.1).2 (by simp [combine, e.2, he.2])
                · intro hExE
                  exact e.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hExE).2⟩)
              · intro e₁ _ e₂ _ h; exact Subtype.ext (Subtype.ext h)
              · intro e' he'
                simp only [Finset.mem_filter, Finset.mem_sdiff] at he'
                have heH : e' ∈ H_t := hB_sub _ he'.1.1
                have hnotEx : ⟨e', heH⟩ ∉ Ex x := fun h => he'.1.2
                  (Finset.mem_filter.2 ⟨heH, (Finset.mem_filter.1 h).2⟩)
                have hy' : y ⟨⟨e', heH⟩, hnotEx⟩ = true := by
                  have hzt := (hmem_B (combine (Ex x) x₁ y) ⟨e', heH⟩).1 he'.1.1
                  simpa [combine, hnotEx] using hzt
                exact ⟨⟨⟨e', heH⟩, hnotEx⟩, Finset.mem_filter.2
                  ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he'.2⟩, hy'⟩, rfl⟩
            rw [hEq]; linarith [hy.2]
          have hch := chernoff_upper_le_one μ₂ E₂ hind₂
            (fun e _ y => by dsimp [X₂]; cases y e <;> norm_num)
            (fun e _ y => by dsimp [X₂]; cases y e <;> norm_num)
            hmean₂ (by positivity) (δ := 1) (by norm_num) (by norm_num)
          simpa using (μ₂.probOf_mono hsub₂).trans hch
        · have hemp : {y | combine (Ex x) x₁ y ∈ Bad_cross_x x} = ∅ := by
            ext y; simp only [Bad_cross_x, Set.mem_ofPred_eq, hB1_eq y, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h; exact absurd h hcap
          rw [hemp, μ₂.probOf_empty]
          exact (Real.exp_pos _).le
      calc ∑ x₁ : {e : ι // e ∈ Ex x} → Bool,
            μ₁.prob x₁ * μ₂.probOf {y | combine (Ex x) x₁ y ∈ Bad_cross_x x}
          ≤ ∑ x₁ : {e : ι // e ∈ Ex x} → Bool,
              μ₁.prob x₁ * Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) :=
            Finset.sum_le_sum fun x₁ _ => mul_le_mul_of_nonneg_left (hslice x₁) (μ₁.nonneg x₁)
        _ = (∑ x₁, μ₁.prob x₁) * Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := (Finset.sum_mul _ _ _).symm
        _ = Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := by rw [μ₁.sum_eq_one, one_mul]
    calc μ.probOf Bad_cross
        ≤ ∑ x ∈ (Finset.univ : Finset ι_star), μ.probOf (Bad_cross_x x) := μ.probOf_biUnion_le _ _
      _ ≤ ∑ _x ∈ (Finset.univ : Finset ι_star), Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) :=
          Finset.sum_le_sum fun x _ => hx_le x
      _ = (Fintype.card ι_star : ℝ) * Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ)) * Real.exp (- (200 * ε ^ 2 * (m : ℝ)) / 3) := by
          have hsn : (Fintype.card ι_star : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hstar_num
          exact mul_le_mul_of_nonneg_right hsn (Real.exp_pos _).le
      _ ≤ 1 / 10 := rc.hbad_cross
  -- **Combine all 6 bad events** (`total prob ≤ 6 / 10 < 1`)
  let Bad_all : Set (ι → Bool) := Bad_deg ∪ Bad_Y ∪ Bad_Z ∪ Bad_Uin ∪ Bad_B1 ∪ Bad_cross
  have hBad_all_lt : μ.probOf Bad_all < 1 := by
    have h1 := μ.probOf_union_le (Bad_deg ∪ Bad_Y ∪ Bad_Z ∪ Bad_Uin ∪ Bad_B1) Bad_cross
    have h2 := μ.probOf_union_le (Bad_deg ∪ Bad_Y ∪ Bad_Z ∪ Bad_Uin) Bad_B1
    have h3 := μ.probOf_union_le (Bad_deg ∪ Bad_Y ∪ Bad_Z) Bad_Uin
    have h4 := μ.probOf_union_le (Bad_deg ∪ Bad_Y) Bad_Z
    have h5 := μ.probOf_union_le Bad_deg Bad_Y
    linarith
  have hGood_pos : 0 < μ.probOf Bad_allᶜ := by
    rw [μ.probOf_compl]; linarith
  obtain ⟨z, hz⟩ := μ.exists_of_probOf_pos hGood_pos
  simp only [Bad_all, Set.mem_compl_iff, Set.mem_union, not_or] at hz
  rcases hz with ⟨⟨⟨⟨⟨hn_deg, hn_Y⟩, hn_Z⟩, hn_Uin⟩, hn_B1⟩, hn_cross⟩
  refine ⟨M_of z, V_next_of z, H_next_of z,
    (Finset.filter_subset _ _).trans (hB_sub z), ?_, Finset.sdiff_subset, ?_,
    Finset.filter_subset _ _, fun e he => (Finset.mem_filter.1 he).2, ?_, ?_, ?_⟩
  · -- `M_of z` is pairwise disjoint
    intro e₁ h1 e₂ h2 hne
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2 e₂ (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).1 hne.symm
  · -- `Disjoint ((M_of z).biUnion verts) (V_next_of z)`
    rw [Finset.disjoint_left]
    intro v hvM hvVn
    rcases Finset.mem_biUnion.1 hvM with ⟨e, heM, hve⟩
    exact (Finset.mem_sdiff.1 hvVn).2 (Finset.mem_biUnion.2 ⟨e, (Finset.mem_filter.1 heM).1, hve⟩)
  · -- Degree invariant at every `v ∈ V_next_of z`
    intro v hv
    have hvV : v ∈ V_t := Finset.sdiff_subset hv
    have hnv : z ∉ Bad_Y_v v := fun h => hn_Y (Set.mem_biUnion hvV h)
    simp only [Bad_Y_v, Set.mem_ofPred_eq, not_lt] at hnv
    have hdeg_eq : ((H_next_of z).filter fun e => v ∈ verts e) =
        H_t.filter fun e => v ∈ verts e ∧ (verts e).erase v ⊆ V_next_of z := by
      ext e
      simp only [H_next_of, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heH, hsub⟩, hve⟩; exact ⟨heH, hve, (Finset.erase_subset v _).trans hsub⟩
      · rintro ⟨heH, hve, herase⟩
        refine ⟨⟨heH, fun u hu => ?_⟩, hve⟩
        by_cases huv : u = v
        · exact huv ▸ hv
        · exact herase (Finset.mem_erase.2 ⟨huv, hu⟩)
    rw [hdeg_eq]; exact hnv
  · -- Surviving star bound
    intro x
    have hnx : z ∉ Bad_Z_x x := fun h => hn_Z (Set.mem_biUnion (Finset.mem_univ x) h)
    simp only [Bad_Z_x, Set.mem_ofPred_eq, not_lt] at hnx
    exact hnx
  · -- Wasted star bound
    intro x
    have hdeg_cap : ∀ u : V, ((B z).filter fun e => u ∈ verts e).card ≤ 80 := by
      intro u
      by_cases huV : u ∈ V_t
      · have hnu : z ∉ Bad_deg_v u := fun h => hn_deg (Set.mem_biUnion huV h)
        simp only [Bad_deg_v, Set.mem_ofPred_eq, not_le] at hnu
        exact_mod_cast hnu.le
      · have hemp : (B z).filter (fun e => u ∈ verts e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro heB hue; exact huV (hH_sub e (hB_sub z heB) hue)
        rw [hemp]; simp
    have hEx_def : ∀ e ∈ B z, e ∈ ExE x ↔ ¬ Disjoint (verts e) (Sx x) := fun e heB => by
      simp [ExE, hB_sub z heB]
    have hwaste_nat := waste_deterministic_bound verts hcard3 (Sx x) (B z) (ExE x) hEx_def hdeg_cap
    have hsub_W : star x ∩ (V_t \ ((M_of z).biUnion verts ∪ V_next_of z)) ⊆
        Sx x ∩ ((B z).biUnion verts \ (M_of z).biUnion verts) := by
      intro v hv
      simp only [Sx, V_next_of, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      rcases hv with ⟨hvS, hvV, hvM, hvVn⟩
      have hvB : v ∈ (B z).biUnion verts := by
        by_contra hnb; exact hvVn ⟨hvV, hnb⟩
      exact ⟨⟨hvS, hvV⟩, hvB, hvM⟩
    have hle_nat := (Finset.card_le_card hsub_W).trans hwaste_nat
    have hUin_le : Uin_of x z ≤ 200 * ε ^ 2 * (m : ℝ) := by
      have hnx : z ∉ Bad_Uin_x x := fun h => hn_Uin (Set.mem_biUnion (Finset.mem_univ x) h)
      simp only [Bad_Uin_x, Set.mem_ofPred_eq, not_lt] at hnx; exact hnx
    have hB1_le : ((B z ∩ ExE x).card : ℝ) ≤ 32 * ε * (m : ℝ) := by
      have hnx : z ∉ Bad_B1_x x := fun h => hn_B1 (Set.mem_biUnion (Finset.mem_univ x) h)
      simp only [Bad_B1_x, Set.mem_ofPred_eq, not_lt] at hnx; exact hnx
    have hK_le : Kcross_of x z ≤ 400 * ε ^ 2 * (m : ℝ) := by
      have hnx : z ∉ Bad_cross_x x := fun h => hn_cross (Set.mem_biUnion (Finset.mem_univ x) h)
      simp only [Bad_cross_x, Set.mem_ofPred_eq, not_and, not_lt] at hnx
      exact hnx hB1_le
    have hcast : ((star x ∩ (V_t \ ((M_of z).biUnion verts ∪ V_next_of z))).card : ℝ) ≤
        240 * Uin_of x z + 720 * Kcross_of x z := by
      dsimp only [Uin_of, Kcross_of]; exact_mod_cast hle_nat
    linarith

/-! ### 4. Main Self-Contained Rödl Nibble Theorem (`rodl_nibble_from_weights`) -/

set_option maxHeartbeats 800000 in
/-- **Self-contained Rödl nibble theorem for 3-uniform linear hypergraphs with fractional weights**:
returns a matching `M` leaving at most `10 * m^(99/100)` uncovered vertices in every star. -/
theorem rodl_nibble_from_weights (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ m₀ : ℕ,
      ∀ (m : ℕ), m₀ ≤ m →
      ∀ {V E ι_star : Type} [Fintype V] [DecidableEq V]
        [Fintype E] [DecidableEq E] [Fintype ι_star] [DecidableEq ι_star]
        (verts : E → Finset V) (w : E → ℝ) (star : ι_star → Finset V),
        Fintype.card V ≤ 4 * m ^ 2 →
        Fintype.card ι_star ≤ 4 * m →
        (∀ e : E, (verts e).card = 3) →
        (∀ e₁ e₂ : E, e₁ ≠ e₂ → (verts e₁ ∩ verts e₂).card ≤ 1) →
        (∀ e : E, 0 ≤ w e) →
        (∀ e : E, w e ≤ C₀ / (m : ℝ)) →
        (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ verts e), w e = 1) →
        (∀ x : ι_star, (star x).card ≤ 4 * m) →
        ∃ M : Finset E,
          (M : Set E).PairwiseDisjoint verts ∧
          ∀ x : ι_star, ((star x \ M.biUnion verts).card : ℝ) ≤ 10 * (m : ℝ) ^ ((99 : ℝ) / 100) := by
  classical
  -- Gather finite list of asymptotic thresholds depending ONLY on `C₀`
  obtain ⟨m₁, hm₁⟩ := subsample_hypergraph C₀ hC₀
  obtain ⟨m_ε, hm_ε⟩ := exists_nat_le_rpow (100 : ℝ) (ε := (1 : ℝ) / 20) (by norm_num)
  obtain ⟨m_δ, hm_δ⟩ := exists_nat_le_rpow (300 : ℝ) (ε := (3 : ℝ) / 20) (by norm_num)
  obtain ⟨m_p1, hm_p1⟩ := exists_nat_le_rpow (1600 * C₀) (ε := (103 : ℝ) / 100) (by norm_num)
  obtain ⟨m_p2, hm_p2⟩ := exists_nat_le_rpow (16 * C₀) (ε := (73 : ℝ) / 100) (by norm_num)
  obtain ⟨m_deg, hm_deg⟩ := exists_nat_le_rpow (40 : ℝ) (ε := (2 : ℝ)) (by norm_num)
  obtain ⟨m_Y1, hm_Y1⟩ := exists_nat_poly_mul_exp_neg_rpow_le (80 : ℝ) 2
    (c := 1 / (40000 * C₀)) (ε := (43 : ℝ) / 100) (by positivity) (by norm_num)
  obtain ⟨m_Y2, hm_Y2⟩ := exists_nat_poly_mul_exp_neg_rpow_le (80 : ℝ) 2
    (c := 1 / (200 * C₀)) (ε := (68 : ℝ) / 100) (by positivity) (by norm_num)
  obtain ⟨m_Z1, hm_Z1⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := 1 / 500) (ε := (43 : ℝ) / 100) (by norm_num) (by norm_num)
  obtain ⟨m_Z2, hm_Z2⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := 1 / 10) (ε := (69 : ℝ) / 100) (by norm_num) (by norm_num)
  obtain ⟨m_U1, hm_U1⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := (10 : ℝ)) (ε := (17 : ℝ) / 20) (by norm_num) (by norm_num)
  obtain ⟨m_U2, hm_U2⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := (10 : ℝ)) (ε := (9 : ℝ) / 10) (by norm_num) (by norm_num)
  obtain ⟨m_B1, hm_B1⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := (5 : ℝ)) (ε := (19 : ℝ) / 20) (by norm_num) (by norm_num)
  obtain ⟨m_cr, hm_cr⟩ := exists_nat_poly_mul_exp_neg_rpow_le (40 : ℝ) 1
    (c := (60 : ℝ)) (ε := (9 : ℝ) / 10) (by norm_num) (by norm_num)
  obtain ⟨m_w, hm_w⟩ := exists_nat_le_rpow (500000 : ℝ) (ε := (3 : ℝ) / 100) (by norm_num)
  let m₀ : ℕ := max (max (max (max m₁ (max 10 ⌈4 * C₀⌉₊)) (max m_ε m_δ))
    (max (max m_p1 m_p2) (max m_deg (max m_Y1 m_Y2))))
    (max (max (max m_Z1 m_Z2) (max m_U1 m_U2)) (max (max m_B1 m_cr) m_w))
  refine ⟨m₀, fun m hm => ?_⟩
  intro V E ι_star _ _ _ _ _ _ verts w star hV hstar_num hcard3 hlin hw0 hw_le hw_sum hstar_card
  simp only [m₀, max_le_iff] at hm
  rcases hm with
    ⟨⟨⟨⟨hm_m1, hm_10, hm_4C⟩, hm_ε', hm_δ'⟩, ⟨hm_p1', hm_p2'⟩, hm_deg', hm_Y1', hm_Y2'⟩,
     ⟨⟨hm_Z1', hm_Z2'⟩, hm_U1', hm_U2'⟩, ⟨hm_B1', hm_cr'⟩, hm_w'⟩
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  -- Step 1: Chernoff subsample
  let M : ℕ := ⌊(m : ℝ) / (2 * C₀)⌋₊
  obtain ⟨H₀, hH₀⟩ := hm₁ m hm_m1 verts w hV hw0 hw_le hw_sum
  have hM_ge : (m : ℝ) / (4 * C₀) ≤ (M : ℝ) := by
    have hge4C : 4 * C₀ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_4C)
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / (2 * C₀))
    have hge1 : (1 : ℝ) ≤ (m : ℝ) / (4 * C₀) := by rw [one_le_div (by positivity)]; exact hge4C
    have hhalf : (m : ℝ) / (2 * C₀) - (m : ℝ) / (4 * C₀) = (m : ℝ) / (4 * C₀) := by ring
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  -- Step 2: Nibble parameters
  let ε : ℝ := (m : ℝ) ^ (-(1 : ℝ) / 20)
  let R : ℕ := ⌈(1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ)⌉₊
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hm_rpos _
  have hε_le : ε ≤ 1 / 100 := by
    have h1 := hm_ε m hm_ε'
    dsimp only [ε]
    rw [neg_div, Real.rpow_neg hm_rpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hm_rpos _) (by norm_num)]
    linarith
  have hεR_lo : (1 : ℝ) / 100 * Real.log (m : ℝ) ≤ ε * (R : ℝ) := by
    have hceil : (1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
    have hcancel : ε * (m : ℝ) ^ ((1 : ℝ) / 20) = 1 := by
      dsimp only [ε]; rw [← Real.rpow_add hm_rpos]; norm_num
    calc (1 : ℝ) / 100 * Real.log (m : ℝ)
        = ε * ((1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ)) := by
          calc _ = (1 : ℝ) / 100 * 1 * Real.log (m : ℝ) := by ring
            _ = (1 : ℝ) / 100 * (ε * (m : ℝ) ^ ((1 : ℝ) / 20)) * Real.log (m : ℝ) := by rw [hcancel]
            _ = _ := by ring
      _ ≤ ε * (R : ℝ) := mul_le_mul_of_nonneg_left hceil hε_pos.le
  have hεR_hi : ε * (R : ℝ) ≤ (1 : ℝ) / 100 * Real.log (m : ℝ) + ε := by
    have hlt : (R : ℝ) < (1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcancel : ε * (m : ℝ) ^ ((1 : ℝ) / 20) = 1 := by
      dsimp only [ε]; rw [← Real.rpow_add hm_rpos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hlt.le hε_pos.le
    calc ε * (R : ℝ)
        ≤ ε * ((1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ) + 1) := hmul
      _ = (1 : ℝ) / 100 * (ε * (m : ℝ) ^ ((1 : ℝ) / 20)) * Real.log (m : ℝ) + ε := by ring
      _ = (1 : ℝ) / 100 * Real.log (m : ℝ) + ε := by rw [hcancel, mul_one]
  -- Useful exponential bounds for any `t ≤ R`
  have hexp_10_hi : ∀ t : ℕ, t ≤ R → Real.exp (10 * ε * (t : ℝ)) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 10) := by
    intro t ht
    have htR : (t : ℝ) ≤ (R : ℝ) := Nat.cast_le.2 ht
    have h1 : 10 * ε * (t : ℝ) ≤ (1 : ℝ) / 10 * Real.log (m : ℝ) + 10 * ε := by
      have : ε * (t : ℝ) ≤ ε * (R : ℝ) := mul_le_mul_of_nonneg_left htR hε_pos.le
      linarith
    have h2 : Real.exp (10 * ε) ≤ 2 := by
      have h10 : |10 * ε| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
      have := exp_le_one_add_add_sq h10; nlinarith
    calc Real.exp (10 * ε * (t : ℝ))
        ≤ Real.exp ((1 : ℝ) / 10 * Real.log (m : ℝ) + 10 * ε) := Real.exp_le_exp.2 h1
      _ = Real.exp ((1 : ℝ) / 10 * Real.log (m : ℝ)) * Real.exp (10 * ε) := Real.exp_add _ _
      _ = (m : ℝ) ^ ((1 : ℝ) / 10) * Real.exp (10 * ε) := by
          congr 1; rw [mul_comm, ← Real.rpow_def_of_pos hm_rpos]
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 10) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (m : ℝ) ^ ((1 : ℝ) / 10) := by ring
  have hexp_neg1_lo : ∀ t : ℕ, t ≤ R → (1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 100) ≤ Real.exp (-ε * (t : ℝ)) := by
    intro t ht
    have htR : (t : ℝ) ≤ (R : ℝ) := Nat.cast_le.2 ht
    have h1 : -((1 : ℝ) / 100 * Real.log (m : ℝ) + ε) ≤ -ε * (t : ℝ) := by
      have : ε * (t : ℝ) ≤ ε * (R : ℝ) := mul_le_mul_of_nonneg_left htR hε_pos.le
      linarith
    have h2 : (1 : ℝ) / 2 ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    calc (1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 100)
        ≤ Real.exp (-ε) * (m : ℝ) ^ (-(1 : ℝ) / 100) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.exp (-ε) * Real.exp (-(1 : ℝ) / 100 * Real.log (m : ℝ)) := by
          congr 1; rw [mul_comm, ← Real.rpow_def_of_pos hm_rpos]
      _ = Real.exp (-((1 : ℝ) / 100 * Real.log (m : ℝ) + ε)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-ε * (t : ℝ)) := Real.exp_le_exp.2 h1
  have hexp_neg2_lo : ∀ t : ℕ, t ≤ R → (1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 50) ≤ Real.exp (-2 * ε * (t : ℝ)) := by
    intro t ht
    have htR : (t : ℝ) ≤ (R : ℝ) := Nat.cast_le.2 ht
    have h1 : -((1 : ℝ) / 50 * Real.log (m : ℝ) + 2 * ε) ≤ -2 * ε * (t : ℝ) := by
      have : ε * (t : ℝ) ≤ ε * (R : ℝ) := mul_le_mul_of_nonneg_left htR hε_pos.le
      linarith
    have h2 : (1 : ℝ) / 2 ≤ Real.exp (-2 * ε) := by linarith [Real.add_one_le_exp (-2 * ε)]
    calc (1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 50)
        ≤ Real.exp (-2 * ε) * (m : ℝ) ^ (-(1 : ℝ) / 50) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.exp (-2 * ε) * Real.exp (-(1 : ℝ) / 50 * Real.log (m : ℝ)) := by
          congr 1; rw [mul_comm, ← Real.rpow_def_of_pos hm_rpos]
      _ = Real.exp (-((1 : ℝ) / 50 * Real.log (m : ℝ) + 2 * ε)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * ε * (t : ℝ)) := Real.exp_le_exp.2 h1
  -- Verify `RoundConds` for every `t < R`
  let Dt : ℕ → ℝ := fun t => (M : ℝ) * Real.exp (-2 * ε * (t : ℝ))
  let δt : ℕ → ℝ := fun t => (m : ℝ) ^ (-(1 : ℝ) / 4) * Real.exp (10 * ε * (t : ℝ))
  let pt : ℕ → ℝ := fun t => ε / Dt t
  let expt : ℕ → ℝ := fun t => Real.exp (-ε * (t : ℝ))
  have hrc : ∀ t : ℕ, t < R → RoundConds m (Dt t) (δt t) ε (pt t) (expt t) := by
    intro t ht
    have htle : t ≤ R := ht.le
    have hDt_ge : (m : ℝ) ^ ((49 : ℝ) / 50) / (8 * C₀) ≤ Dt t := by
      calc (m : ℝ) ^ ((49 : ℝ) / 50) / (8 * C₀)
          = ((m : ℝ) / (4 * C₀)) * ((1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 50)) := by
            have hpow : (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 50) = (m : ℝ) ^ ((49 : ℝ) / 50) := by
              conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
              rw [← Real.rpow_add hm_rpos]; norm_num
            calc _ = ((m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 50)) / (8 * C₀) := by rw [hpow]
              _ = _ := by ring
        _ ≤ (M : ℝ) * Real.exp (-2 * ε * (t : ℝ)) :=
            mul_le_mul hM_ge (hexp_neg2_lo t htle) (by positivity) (by positivity)
    have hDt_pos : 0 < Dt t := lt_of_lt_of_le (by positivity) hDt_ge
    have hδt_ge : (m : ℝ) ^ (-(1 : ℝ) / 4) ≤ δt t := by
      have h1 : (1 : ℝ) ≤ Real.exp (10 * ε * (t : ℝ)) := Real.one_le_exp (by positivity)
      simpa [δt] using mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm_rpos.le _)
    have hδt_pos : 0 < δt t := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_rpos _) hδt_ge
    have hδt_le : δt t ≤ 1 / 100 := by
      have h1 : δt t ≤ 2 * (m : ℝ) ^ (-(3 : ℝ) / 20) := by
        calc δt t ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) * (2 * (m : ℝ) ^ ((1 : ℝ) / 10)) :=
              mul_le_mul_of_nonneg_left (hexp_10_hi t htle) (by positivity)
          _ = 2 * ((m : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 10)) := by ring
          _ = 2 * (m : ℝ) ^ (-(3 : ℝ) / 20) := by rw [← Real.rpow_add hm_rpos]; norm_num
      have h2 := hm_δ m hm_δ'
      have h3 : (m : ℝ) ^ (-(3 : ℝ) / 20) ≤ 1 / 300 := by
        rw [neg_div, Real.rpow_neg hm_rpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hm_rpos _) (by norm_num)]
        linarith
      linarith
    have hpt_le_rpow : pt t ≤ 8 * C₀ * (m : ℝ) ^ (-(103 : ℝ) / 100) := by
      dsimp only [pt]
      calc ε / Dt t ≤ ε / ((m : ℝ) ^ ((49 : ℝ) / 50) / (8 * C₀)) :=
            div_le_div_of_nonneg_left hε_pos.le (by positivity) hDt_ge
        _ = 8 * C₀ * ((m : ℝ) ^ (-(1 : ℝ) / 20) * ((m : ℝ) ^ ((49 : ℝ) / 50))⁻¹) := by
            dsimp only [ε]; field_simp
        _ = 8 * C₀ * (m : ℝ) ^ (-(103 : ℝ) / 100) := by
            rw [← Real.rpow_neg hm_rpos.le, ← Real.rpow_add hm_rpos]; norm_num
    have hpt_le : pt t ≤ 1 / 100 := by
      have h1 := hm_p1 m hm_p1'
      have h2 : 8 * C₀ * (m : ℝ) ^ (-(103 : ℝ) / 100) ≤ 1 / 200 := by
        rw [neg_div, Real.rpow_neg hm_rpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hm_rpos _)]
        linarith
      linarith
    have hpt_le_εδ : pt t ≤ ε * δt t := by
      have h1 := hm_p2 m hm_p2'
      have hεδ_ge : (m : ℝ) ^ (-(3 : ℝ) / 10) ≤ ε * δt t := by
        calc (m : ℝ) ^ (-(3 : ℝ) / 10)
            = (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [← Real.rpow_add hm_rpos]; norm_num
          _ ≤ ε * δt t := mul_le_mul_of_nonneg_left hδt_ge hε_pos.le
      have h2 : 8 * C₀ * (m : ℝ) ^ (-(103 : ℝ) / 100) ≤ (m : ℝ) ^ (-(3 : ℝ) / 10) := by
        have hsplit : (m : ℝ) ^ (-(103 : ℝ) / 100) =
            (m : ℝ) ^ (-(73 : ℝ) / 100) * (m : ℝ) ^ (-(3 : ℝ) / 10) := by
          rw [← Real.rpow_add hm_rpos]; norm_num
        rw [hsplit, ← mul_assoc]
        have hfac : 8 * C₀ * (m : ℝ) ^ (-(73 : ℝ) / 100) ≤ 1 := by
          rw [neg_div, Real.rpow_neg hm_rpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hm_rpos _), one_mul]
          linarith
        nlinarith [Real.rpow_pos_of_pos hm_rpos (-(3 : ℝ) / 10)]
      exact hpt_le_rpow.trans (h2.trans hεδ_ge)
    have hexpt_pos : 0 < expt t := Real.exp_pos _
    have hexpt_le : expt t ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hε_pos])
    have hexp_n2ε : (1 : ℝ) / 2 ≤ Real.exp (-2 * ε) := by linarith [Real.add_one_le_exp (-2 * ε)]
    have hexp_n1ε : (1 : ℝ) / 2 ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    refine ⟨hm_pos, hε_pos, hε_le, hδt_pos, hδt_le, hDt_pos, rfl, hpt_le, hpt_le_εδ,
      hexpt_pos, hexpt_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `hbad_deg`
      have hbase : Real.exp 1 * (2 * ε) / 80 ≤ (m : ℝ) ^ (-(1 : ℝ) / 20) := by
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        dsimp only [ε]; nlinarith [Real.rpow_pos_of_pos hm_rpos (-(1 : ℝ) / 20)]
      have hpow : (Real.exp 1 * (2 * ε) / 80) ^ 80 ≤ ((m : ℝ) ^ (-(1 : ℝ) / 20)) ^ 80 :=
        pow_le_pow_left₀ (by positivity) hbase 80
      have hpow_eq : ((m : ℝ) ^ (-(1 : ℝ) / 20)) ^ 80 = ((m : ℝ) ^ 4)⁻¹ := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 20)) 80, ← Real.rpow_mul hm_rpos.le,
          show (-(1 : ℝ) / 20) * (80 : ℕ) = -(4 : ℝ) by norm_num, Real.rpow_neg hm_rpos.le,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h40 := hm_deg m hm_deg'
      have h40' : (40 : ℝ) ≤ (m : ℝ) ^ 2 := by
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h40
      calc (4 * (m : ℝ) ^ 2) * (Real.exp 1 * (2 * ε) / 80) ^ 80
          ≤ (4 * (m : ℝ) ^ 2) * ((m : ℝ) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left (hpow.trans (le_of_eq hpow_eq)) (by positivity)
        _ = 4 / (m : ℝ) ^ 2 := by field_simp [hm_rpos.ne']
        _ ≤ 4 / 40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h40'
        _ = 1 / 10 := by norm_num
    · -- `hbad_Y`
      have hterm1 : (m : ℝ) ^ ((43 : ℝ) / 100) / (40000 * C₀) ≤
          (ε * δt t * (Dt t * Real.exp (-2 * ε))) ^ 2 / (4 * (6 * (Dt t) ^ 2) * pt t * 9) := by
        have hsimp : (ε * δt t * (Dt t * Real.exp (-2 * ε))) ^ 2 / (4 * (6 * (Dt t) ^ 2) * pt t * 9) =
            ε * (δt t) ^ 2 * Dt t * (Real.exp (-2 * ε)) ^ 2 / 216 := by
          dsimp only [pt]; field_simp [hDt_pos.ne', hε_pos.ne']; ring
        rw [hsimp]
        have hδ2 : (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ (δt t) ^ 2 := by
          have := pow_le_pow_left₀ (Real.rpow_nonneg hm_rpos.le _) hδt_ge 2
          rwa [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hm_rpos.le,
            show (-(1 : ℝ) / 4) * (2 : ℕ) = -(1 : ℝ) / 2 by norm_num] at this
        have hexp2 : (1 : ℝ) / 4 ≤ (Real.exp (-2 * ε)) ^ 2 := by nlinarith
        have hprod : (m : ℝ) ^ ((43 : ℝ) / 100) / (8 * C₀) ≤ ε * (δt t) ^ 2 * Dt t := by
          have hpow : (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ ((49 : ℝ) / 50) =
              (m : ℝ) ^ ((43 : ℝ) / 100) := by
            rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; norm_num
          calc (m : ℝ) ^ ((43 : ℝ) / 100) / (8 * C₀)
              = (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 2) * ((m : ℝ) ^ ((49 : ℝ) / 50) / (8 * C₀)) := by
                rw [← hpow]; ring
            _ ≤ ε * (δt t) ^ 2 * Dt t := by
                have h1 : ε * (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ ε * (δt t) ^ 2 :=
                  mul_le_mul_of_nonneg_left hδ2 hε_pos.le
                exact mul_le_mul h1 hDt_ge (by positivity) (by positivity)
        calc (m : ℝ) ^ ((43 : ℝ) / 100) / (40000 * C₀)
            ≤ ((m : ℝ) ^ ((43 : ℝ) / 100) / (8 * C₀)) * (1 / 4) / 216 := by
              have : (0 : ℝ) < (m : ℝ) ^ ((43 : ℝ) / 100) / C₀ := by positivity
              have h8 : (1 : ℝ) / 40000 ≤ 1 / (8 * 4 * 216) := by norm_num
              calc (m : ℝ) ^ ((43 : ℝ) / 100) / (40000 * C₀)
                  = ((m : ℝ) ^ ((43 : ℝ) / 100) / C₀) * (1 / 40000) := by ring
                _ ≤ ((m : ℝ) ^ ((43 : ℝ) / 100) / C₀) * (1 / (8 * 4 * 216)) :=
                    mul_le_mul_of_nonneg_left h8 this.le
                _ = _ := by ring
          _ ≤ (ε * (δt t) ^ 2 * Dt t) * (Real.exp (-2 * ε)) ^ 2 / 216 :=
              div_le_div_of_nonneg_right (mul_le_mul hprod hexp2 (by norm_num) (by positivity)) (by norm_num)
      have hterm2 : (m : ℝ) ^ ((68 : ℝ) / 100) / (200 * C₀) ≤
          ε * δt t * (Dt t * Real.exp (-2 * ε)) / 6 := by
        have hpow : (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((49 : ℝ) / 50) =
            (m : ℝ) ^ ((68 : ℝ) / 100) := by
          rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; norm_num
        have hprod : (m : ℝ) ^ ((68 : ℝ) / 100) / (8 * C₀) ≤ ε * δt t * Dt t := by
          calc (m : ℝ) ^ ((68 : ℝ) / 100) / (8 * C₀)
              = (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 4) * ((m : ℝ) ^ ((49 : ℝ) / 50) / (8 * C₀)) := by
                rw [← hpow]; ring
            _ ≤ ε * δt t * Dt t :=
                mul_le_mul (mul_le_mul_of_nonneg_left hδt_ge hε_pos.le) hDt_ge (by positivity) (by positivity)
        calc (m : ℝ) ^ ((68 : ℝ) / 100) / (200 * C₀)
            ≤ ((m : ℝ) ^ ((68 : ℝ) / 100) / (8 * C₀)) * (1 / 2) / 6 := by
              have : (0 : ℝ) < (m : ℝ) ^ ((68 : ℝ) / 100) / C₀ := by positivity
              have h8 : (1 : ℝ) / 200 ≤ 1 / (8 * 2 * 6) := by norm_num
              calc _ = ((m : ℝ) ^ ((68 : ℝ) / 100) / C₀) * (1 / 200) := by ring
                _ ≤ ((m : ℝ) ^ ((68 : ℝ) / 100) / C₀) * (1 / (8 * 2 * 6)) :=
                    mul_le_mul_of_nonneg_left h8 this.le
                _ = _ := by ring
          _ ≤ (ε * δt t * Dt t) * Real.exp (-2 * ε) / 6 :=
              div_le_div_of_nonneg_right (mul_le_mul hprod hexp_n2ε (by norm_num) (by positivity)) (by norm_num)
          _ = ε * δt t * (Dt t * Real.exp (-2 * ε)) / 6 := by ring
      rcases le_total
          ((ε * δt t * (Dt t * Real.exp (-2 * ε))) ^ 2 / (4 * (6 * (Dt t) ^ 2) * pt t * 9))
          (ε * δt t * (Dt t * Real.exp (-2 * ε)) / 6) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 := hm_Y1 m hm_Y1'
        have hexp : Real.exp (-((ε * δt t * (Dt t * Real.exp (-2 * ε))) ^ 2 /
            (4 * (6 * (Dt t) ^ 2) * pt t * 9))) ≤
            Real.exp (-(1 / (40000 * C₀)) * (m : ℝ) ^ ((43 : ℝ) / 100)) :=
          Real.exp_le_exp.2 (by linarith [show -(1 / (40000 * C₀)) * (m : ℝ) ^ ((43 : ℝ) / 100) =
            -((m : ℝ) ^ ((43 : ℝ) / 100) / (40000 * C₀)) by ring])
        calc (8 * (m : ℝ) ^ 2) * _ ≤ (8 * (m : ℝ) ^ 2) * Real.exp (-(1 / (40000 * C₀)) * (m : ℝ) ^ ((43 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (80 * (m : ℝ) ^ 2 * Real.exp (-(1 / (40000 * C₀)) * (m : ℝ) ^ ((43 : ℝ) / 100))) := by ring
          _ ≤ 1 / 10 := by linarith
      · rw [min_eq_right hmin]
        have h1 := hm_Y2 m hm_Y2'
        have hexp : Real.exp (-(ε * δt t * (Dt t * Real.exp (-2 * ε)) / 6)) ≤
            Real.exp (-(1 / (200 * C₀)) * (m : ℝ) ^ ((68 : ℝ) / 100)) :=
          Real.exp_le_exp.2 (by linarith [show -(1 / (200 * C₀)) * (m : ℝ) ^ ((68 : ℝ) / 100) =
            -((m : ℝ) ^ ((68 : ℝ) / 100) / (200 * C₀)) by ring])
        calc (8 * (m : ℝ) ^ 2) * _ ≤ (8 * (m : ℝ) ^ 2) * Real.exp (-(1 / (200 * C₀)) * (m : ℝ) ^ ((68 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (80 * (m : ℝ) ^ 2 * Real.exp (-(1 / (200 * C₀)) * (m : ℝ) ^ ((68 : ℝ) / 100))) := by ring
          _ ≤ 1 / 10 := by linarith
    · -- `hbad_Z`
      have hexp_next_lo : (1 : ℝ) / 4 * (m : ℝ) ^ (-(1 : ℝ) / 100) ≤ expt t * Real.exp (-ε) := by
        calc (1 : ℝ) / 4 * (m : ℝ) ^ (-(1 : ℝ) / 100)
            = ((1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 100)) * (1 / 2) := by ring
          _ ≤ expt t * Real.exp (-ε) := mul_le_mul (hexp_neg1_lo t htle) hexp_n1ε (by norm_num) (by positivity)
      have hterm1 : (1 : ℝ) / 500 * (m : ℝ) ^ ((43 : ℝ) / 100) ≤
          (4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t)) ^ 2 / (4 * (16 * (m : ℝ) * Dt t) * pt t * 9) := by
        have hsimp : (4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t)) ^ 2 /
            (4 * (16 * (m : ℝ) * Dt t) * pt t * 9) =
            (m : ℝ) * (expt t * Real.exp (-ε)) ^ 2 * ε * (δt t) ^ 2 / 36 := by
          dsimp only [pt]; field_simp [hDt_pos.ne', hε_pos.ne', hm_rpos.ne']; ring
        rw [hsimp]
        have hδ2 : (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ (δt t) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hδt_ge 2
          rwa [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul hm_rpos.le,
            show (-(1 : ℝ) / 4) * (2 : ℕ) = -(1 : ℝ) / 2 by norm_num] at this
        have hpow : (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 50) * (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 2) =
            (m : ℝ) ^ ((43 : ℝ) / 100) := by
          conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; norm_num
        have hexp_n1ε' : (9 : ℝ) / 10 ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
        have hexp_next_lo' : (9 : ℝ) / 20 * (m : ℝ) ^ (-(1 : ℝ) / 100) ≤ expt t * Real.exp (-ε) := by
          calc (9 : ℝ) / 20 * (m : ℝ) ^ (-(1 : ℝ) / 100)
              = ((1 : ℝ) / 2 * (m : ℝ) ^ (-(1 : ℝ) / 100)) * (9 / 10) := by ring
            _ ≤ expt t * Real.exp (-ε) := mul_le_mul (hexp_neg1_lo t htle) hexp_n1ε' (by norm_num) (by positivity)
        have he2' : (81 : ℝ) / 400 * (m : ℝ) ^ (-(1 : ℝ) / 50) ≤ (expt t * Real.exp (-ε)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hexp_next_lo' 2
          rwa [mul_pow, show ((9 : ℝ) / 20) ^ 2 = 81 / 400 by norm_num,
            ← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 100)) 2, ← Real.rpow_mul hm_rpos.le,
            show (-(1 : ℝ) / 100) * (2 : ℕ) = -(1 : ℝ) / 50 by norm_num] at this
        have hprod' : (81 : ℝ) / 400 * (m : ℝ) ^ ((43 : ℝ) / 100) ≤
            (m : ℝ) * (expt t * Real.exp (-ε)) ^ 2 * ε * (δt t) ^ 2 := by
          calc (81 : ℝ) / 400 * (m : ℝ) ^ ((43 : ℝ) / 100)
              = (m : ℝ) * ((81 : ℝ) / 400 * (m : ℝ) ^ (-(1 : ℝ) / 50)) * ε * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
                dsimp only [ε]; rw [← hpow]; ring
            _ ≤ (m : ℝ) * (expt t * Real.exp (-ε)) ^ 2 * ε * (δt t) ^ 2 := by
                have h1 : (m : ℝ) * ((81 : ℝ) / 400 * (m : ℝ) ^ (-(1 : ℝ) / 50)) * ε ≤
                    (m : ℝ) * (expt t * Real.exp (-ε)) ^ 2 * ε :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2' hm_rpos.le) hε_pos.le
                exact mul_le_mul h1 hδ2 (by positivity) (by positivity)
        have h500 : (1 : ℝ) / 500 ≤ (81 / 400) / 36 := by norm_num
        calc (1 : ℝ) / 500 * (m : ℝ) ^ ((43 : ℝ) / 100)
            ≤ ((81 : ℝ) / 400 * (m : ℝ) ^ ((43 : ℝ) / 100)) / 36 := by
              have hnn : 0 ≤ (m : ℝ) ^ ((43 : ℝ) / 100) := by positivity
              calc _ ≤ ((81 / 400) / 36) * (m : ℝ) ^ ((43 : ℝ) / 100) :=
                    mul_le_mul_of_nonneg_right h500 hnn
                _ = _ := by ring
          _ ≤ (m : ℝ) * (expt t * Real.exp (-ε)) ^ 2 * ε * (δt t) ^ 2 / 36 :=
              div_le_div_of_nonneg_right hprod' (by norm_num)
      have hterm2 : (1 : ℝ) / 10 * (m : ℝ) ^ ((69 : ℝ) / 100) ≤
          4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t) / 6 := by
        have hpow : (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 100) * (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 4) =
            (m : ℝ) ^ ((69 : ℝ) / 100) := by
          conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; norm_num
        have hprod : (m : ℝ) ^ ((69 : ℝ) / 100) ≤
            4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t) := by
          calc (m : ℝ) ^ ((69 : ℝ) / 100)
              = 4 * (m : ℝ) * ((1 : ℝ) / 4 * (m : ℝ) ^ (-(1 : ℝ) / 100)) *
                  ((m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ (-(1 : ℝ) / 4)) := by
                rw [← hpow]; ring
            _ ≤ 4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_next_lo (by positivity))
                  (mul_le_mul_of_nonneg_left hδt_ge hε_pos.le) (by positivity) (by positivity)
        have h16 : (1 : ℝ) / 10 ≤ 1 / 6 := by norm_num
        calc (1 : ℝ) / 10 * (m : ℝ) ^ ((69 : ℝ) / 100)
            ≤ (1 / 6) * (m : ℝ) ^ ((69 : ℝ) / 100) := mul_le_mul_of_nonneg_right h16 (by positivity)
          _ ≤ (1 / 6) * (4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t)) :=
              mul_le_mul_of_nonneg_left hprod (by norm_num)
          _ = _ := by ring
      rcases le_total
          ((4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t)) ^ 2 / (4 * (16 * (m : ℝ) * Dt t) * pt t * 9))
          (4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t) / 6) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 := hm_Z1 m hm_Z1'
        have hexp : Real.exp (-((4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t)) ^ 2 /
            (4 * (16 * (m : ℝ) * Dt t) * pt t * 9))) ≤
            Real.exp (-(1 / 500) * (m : ℝ) ^ ((43 : ℝ) / 100)) :=
          Real.exp_le_exp.2 (by linarith)
        calc (4 * (m : ℝ)) * _ ≤ (4 * (m : ℝ)) * Real.exp (-(1 / 500) * (m : ℝ) ^ ((43 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-(1 / 500) * (m : ℝ) ^ ((43 : ℝ) / 100))) := by ring
          _ ≤ 1 / 10 := by linarith
      · rw [min_eq_right hmin]
        have h1 := hm_Z2 m hm_Z2'
        have hexp : Real.exp (-(4 * (m : ℝ) * (expt t * Real.exp (-ε)) * (ε * δt t) / 6)) ≤
            Real.exp (-(1 / 10) * (m : ℝ) ^ ((69 : ℝ) / 100)) :=
          Real.exp_le_exp.2 (by linarith)
        calc (4 * (m : ℝ)) * _ ≤ (4 * (m : ℝ)) * Real.exp (-(1 / 10) * (m : ℝ) ^ ((69 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-(1 / 10) * (m : ℝ) ^ ((69 : ℝ) / 100))) := by ring
          _ ≤ 1 / 10 := by linarith
    · -- `hbad_Uin`
      have hterm1 : (10 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) ≤
          (100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * Dt t) * pt t * 9) := by
        have hsimp : (100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * Dt t) * pt t * 9) =
            (10000 / 576) * (ε ^ 3 * (m : ℝ)) := by
          dsimp only [pt]; field_simp [hDt_pos.ne', hε_pos.ne', hm_rpos.ne']; ring
        have hpow : ε ^ 3 * (m : ℝ) = (m : ℝ) ^ ((17 : ℝ) / 20) := by
          dsimp only [ε]
          rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 20)) 3, ← Real.rpow_mul hm_rpos.le]
          conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_rpos]; norm_num
        rw [hsimp, hpow]
        have : (10 : ℝ) ≤ 10000 / 576 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hterm2 : (10 : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ 100 * ε ^ 2 * (m : ℝ) / 6 := by
        have hpow : ε ^ 2 * (m : ℝ) = (m : ℝ) ^ ((9 : ℝ) / 10) := by
          dsimp only [ε]
          rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 20)) 2, ← Real.rpow_mul hm_rpos.le]
          conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm_rpos]; norm_num
        have heq : 100 * ε ^ 2 * (m : ℝ) / 6 = (100 / 6) * (ε ^ 2 * (m : ℝ)) := by ring
        rw [heq, hpow]
        have : (10 : ℝ) ≤ 100 / 6 := by norm_num
        exact mul_le_mul_of_nonneg_right this (by positivity)
      rcases le_total
          ((100 * ε ^ 2 * (m : ℝ)) ^ 2 / (4 * (16 * (m : ℝ) * Dt t) * pt t * 9))
          (100 * ε ^ 2 * (m : ℝ) / 6) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 := hm_U1 m hm_U1'
        have hexp := Real.exp_le_exp.2 (show -((100 * ε ^ 2 * (m : ℝ)) ^ 2 /
            (4 * (16 * (m : ℝ) * Dt t) * pt t * 9)) ≤ -10 * (m : ℝ) ^ ((17 : ℝ) / 20) by linarith)
        calc (4 * (m : ℝ)) * _ ≤ (4 * (m : ℝ)) * Real.exp (-10 * (m : ℝ) ^ ((17 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-10 * (m : ℝ) ^ ((17 : ℝ) / 20))) := by ring
          _ ≤ 1 / 10 := by linarith
      · rw [min_eq_right hmin]
        have h1 := hm_U2 m hm_U2'
        have hexp := Real.exp_le_exp.2 (show -(100 * ε ^ 2 * (m : ℝ) / 6) ≤
            -10 * (m : ℝ) ^ ((9 : ℝ) / 10) by linarith)
        calc (4 * (m : ℝ)) * _ ≤ (4 * (m : ℝ)) * Real.exp (-10 * (m : ℝ) ^ ((9 : ℝ) / 10)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-10 * (m : ℝ) ^ ((9 : ℝ) / 10))) := by ring
          _ ≤ 1 / 10 := by linarith
    · -- `hbad_B1`
      have hpow : ε * (m : ℝ) = (m : ℝ) ^ ((19 : ℝ) / 20) := by
        dsimp only [ε]; conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_rpos]; norm_num
      have h1 := hm_B1 m hm_B1'
      have hexp : Real.exp (-(16 * ε * (m : ℝ)) / 3) ≤ Real.exp (-5 * (m : ℝ) ^ ((19 : ℝ) / 20)) := by
        refine Real.exp_le_exp.2 ?_
        have : 16 * ε * (m : ℝ) / 3 = (16 / 3) * (ε * (m : ℝ)) := by ring
        rw [neg_div, this, hpow]
        have : (0 : ℝ) ≤ (m : ℝ) ^ ((19 : ℝ) / 20) := by positivity
        linarith
      calc (4 * (m : ℝ)) * Real.exp (-(16 * ε * (m : ℝ)) / 3)
          ≤ (4 * (m : ℝ)) * Real.exp (-5 * (m : ℝ) ^ ((19 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-5 * (m : ℝ) ^ ((19 : ℝ) / 20))) := by ring
        _ ≤ 1 / 10 := by linarith
    · -- `hbad_cross`
      have hpow : ε ^ 2 * (m : ℝ) = (m : ℝ) ^ ((9 : ℝ) / 10) := by
        dsimp only [ε]
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 20)) 2, ← Real.rpow_mul hm_rpos.le]
        conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_rpos]; norm_num
      have h1 := hm_cr m hm_cr'
      have hexp : Real.exp (-(200 * ε ^ 2 * (m : ℝ)) / 3) ≤ Real.exp (-60 * (m : ℝ) ^ ((9 : ℝ) / 10)) := by
        refine Real.exp_le_exp.2 ?_
        have : 200 * ε ^ 2 * (m : ℝ) / 3 = (200 / 3) * (ε ^ 2 * (m : ℝ)) := by ring
        rw [neg_div, this, hpow]
        have : (0 : ℝ) ≤ (m : ℝ) ^ ((9 : ℝ) / 10) := by positivity
        linarith
      calc (4 * (m : ℝ)) * Real.exp (-(200 * ε ^ 2 * (m : ℝ)) / 3)
          ≤ (4 * (m : ℝ)) * Real.exp (-60 * (m : ℝ) ^ ((9 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (1 / 10) * (40 * (m : ℝ) ^ 1 * Real.exp (-60 * (m : ℝ) ^ ((9 : ℝ) / 10))) := by ring
        _ ≤ 1 / 10 := by linarith
  -- Step 3: Induct over `t = 0, ..., R`
  have hind : ∀ t : ℕ, t ≤ R →
      ∃ (M_acc : Finset E) (V_t : Finset V) (H_t : Finset E),
        (M_acc : Set E).PairwiseDisjoint verts ∧
        Disjoint (M_acc.biUnion verts) V_t ∧
        (∀ e ∈ H_t, verts e ⊆ V_t) ∧
        (∀ v ∈ V_t, |((H_t.filter fun e => v ∈ verts e).card : ℝ) - Dt t| ≤ δt t * Dt t) ∧
        (∀ x : ι_star, ((star x ∩ V_t).card : ℝ) ≤ 4 * (m : ℝ) * expt t * (1 + δt t)) ∧
        (∀ x : ι_star, ((star x \ (M_acc.biUnion verts ∪ V_t)).card : ℝ) ≤
          (t : ℝ) * (336000 * ε ^ 2 * (m : ℝ))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, Finset.univ, H₀, by simp, by simp, fun _ _ => Finset.subset_univ _, ?_, ?_, ?_⟩
      · intro v _; simpa [Dt, δt] using hH₀ v
      · intro x
        have h1 : ((star x ∩ Finset.univ).card : ℝ) ≤ 4 * (m : ℝ) := by
          simpa using (Nat.cast_le (α := ℝ)).2 (hstar_card x)
        have hδ0 : 0 ≤ δt 0 := by dsimp [δt]; positivity
        simpa [expt] using h1.trans (by nlinarith)
      · intro x; simp
    | succ t ih =>
      intro hts
      obtain ⟨M_acc, V_t, H_t, hM_disj, hMV_disj, hH_sub, hdeg_t, hstar_t, hwaste_t⟩ :=
        ih (Nat.le_of_succ_le hts)
      obtain ⟨M_step, V_next, H_next, hMs_sub, hMs_disj, hVn_sub, hMsVn_disj,
          _, hHn_sub, hdeg_n, hstar_n, hwaste_step⟩ :=
        nibble_one_round verts star m (Dt t) (δt t) ε (pt t) (expt t) (hrc t hts)
          hV hstar_num hcard3 hlin V_t H_t hH_sub hdeg_t hstar_t
      have hDt_succ : Dt t * Real.exp (-2 * ε) = Dt (t + 1) := by
        dsimp only [Dt]; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      have hδt_succ : δt t * Real.exp (10 * ε) = δt (t + 1) := by
        dsimp only [δt]; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      have hexpt_succ : expt t * Real.exp (-ε) = expt (t + 1) := by
        dsimp only [expt]; rw [← Real.exp_add]; congr 1; push_cast; ring
      have hMs_V : M_step.biUnion verts ⊆ V_t := by
        intro v hv; rcases Finset.mem_biUnion.1 hv with ⟨e, he, hve⟩
        exact hH_sub e (hMs_sub he) hve
      refine ⟨M_acc ∪ M_step, V_next, H_next, ?_, ?_, hHn_sub, ?_, ?_, ?_⟩
      · -- Pairwise disjointness of `M_acc ∪ M_step`
        intro e₁ h1 e₂ h2 hne
        rcases Finset.mem_union.1 (Finset.mem_coe.1 h1) with ha1 | hb1 <;>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 h2) with ha2 | hb2
        · exact hM_disj (Finset.mem_coe.2 ha1) (Finset.mem_coe.2 ha2) hne
        · exact hMV_disj.mono (Finset.subset_biUnion_of_mem verts ha1)
            (hH_sub e₂ (hMs_sub hb2))
        · exact hMV_disj.symm.mono (hH_sub e₁ (hMs_sub hb1))
            (Finset.subset_biUnion_of_mem verts ha2)
        · exact hMs_disj (Finset.mem_coe.2 hb1) (Finset.mem_coe.2 hb2) hne
      · -- Disjointness of `(M_acc ∪ M_step).biUnion verts` and `V_next`
        rw [Finset.union_biUnion, Finset.disjoint_union_left]
        exact ⟨hMV_disj.mono_right hVn_sub, hMsVn_disj⟩
      · intro v hv; rw [← hDt_succ, ← hδt_succ]; exact hdeg_n v hv
      · intro x; rw [← hexpt_succ, ← hδt_succ]; exact hstar_n x
      · intro x
        have hsub : star x \ ((M_acc ∪ M_step).biUnion verts ∪ V_next) ⊆
            (star x \ (M_acc.biUnion verts ∪ V_t)) ∪
            (star x ∩ (V_t \ (M_step.biUnion verts ∪ V_next))) := by
          intro v hv
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.union_biUnion, Finset.mem_inter,
            not_or] at hv ⊢
          rcases hv with ⟨hvS, ⟨hvMa, hvMs⟩, hvVn⟩
          by_cases hvV : v ∈ V_t
          · right; exact ⟨hvS, hvV, hvMs, hvVn⟩
          · left; exact ⟨hvS, hvMa, hvV⟩
        have hcard_le : (star x \ ((M_acc ∪ M_step).biUnion verts ∪ V_next)).card ≤
            (star x \ (M_acc.biUnion verts ∪ V_t)).card +
            (star x ∩ (V_t \ (M_step.biUnion verts ∪ V_next))).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcast : ((star x \ ((M_acc ∪ M_step).biUnion verts ∪ V_next)).card : ℝ) ≤
            ((star x \ (M_acc.biUnion verts ∪ V_t)).card : ℝ) +
            ((star x ∩ (V_t \ (M_step.biUnion verts ∪ V_next))).card : ℝ) := by
          exact_mod_cast hcard_le
        have hstep1 := hwaste_t x
        have hstep2 := hwaste_step x
        push_cast
        linarith
  -- Step 4: Conclude at `t = R`
  obtain ⟨M_final, V_R, _, hM_disj, _, _, _, hstar_R, hwaste_R⟩ := hind R le_rfl
  refine ⟨M_final, hM_disj, fun x => ?_⟩
  have hsub : star x \ M_final.biUnion verts ⊆
      (star x ∩ V_R) ∪ (star x \ (M_final.biUnion verts ∪ V_R)) := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_or] at hv ⊢
    by_cases hvR : v ∈ V_R
    · left; exact ⟨hv.1, hvR⟩
    · right; exact ⟨hv.1, hv.2, hvR⟩
  have hcard_le : (star x \ M_final.biUnion verts).card ≤
      (star x ∩ V_R).card + (star x \ (M_final.biUnion verts ∪ V_R)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcast : ((star x \ M_final.biUnion verts).card : ℝ) ≤
      ((star x ∩ V_R).card : ℝ) + ((star x \ (M_final.biUnion verts ∪ V_R)).card : ℝ) := by
    exact_mod_cast hcard_le
  -- Bound `star x ∩ V_R ≤ 8 * m^(99/100)`
  have hterm1 : ((star x ∩ V_R).card : ℝ) ≤ 8 * (m : ℝ) ^ ((99 : ℝ) / 100) := by
    have hexpR : expt R ≤ (m : ℝ) ^ (-(1 : ℝ) / 100) := by
      dsimp only [expt]
      calc Real.exp (-ε * (R : ℝ))
          ≤ Real.exp (-(1 : ℝ) / 100 * Real.log (m : ℝ)) := Real.exp_le_exp.2 (by linarith)
        _ = (m : ℝ) ^ (-(1 : ℝ) / 100) := by rw [mul_comm, ← Real.rpow_def_of_pos hm_rpos]
    have hδR : δt R ≤ 1 := by
      have h1 : δt R ≤ 2 * (m : ℝ) ^ (-(3 : ℝ) / 20) := by
        calc δt R ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) * (2 * (m : ℝ) ^ ((1 : ℝ) / 10)) :=
              mul_le_mul_of_nonneg_left (hexp_10_hi R le_rfl) (by positivity)
          _ = 2 * ((m : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 10)) := by ring
          _ = 2 * (m : ℝ) ^ (-(3 : ℝ) / 20) := by rw [← Real.rpow_add hm_rpos]; norm_num
      have h2 := hm_δ m hm_δ'
      have h3 : (m : ℝ) ^ (-(3 : ℝ) / 20) ≤ 1 / 300 := by
        rw [neg_div, Real.rpow_neg hm_rpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hm_rpos _) (by norm_num)]
        linarith
      linarith
    have hpow : (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 100) = (m : ℝ) ^ ((99 : ℝ) / 100) := by
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_rpos]; norm_num
    calc ((star x ∩ V_R).card : ℝ)
        ≤ 4 * (m : ℝ) * expt R * (1 + δt R) := hstar_R x
      _ ≤ 4 * (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 100) * (1 + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexpR (by positivity)) (by linarith)
            (by dsimp [δt]; positivity) (by positivity)
      _ = 8 * (m : ℝ) ^ ((99 : ℝ) / 100) := by rw [← hpow]; ring
  -- Bound `(R : ℝ) * (336000 * ε^2 * m) ≤ 2 * m^(99/100)`
  have hterm2 : (R : ℝ) * (336000 * ε ^ 2 * (m : ℝ)) ≤ 2 * (m : ℝ) ^ ((99 : ℝ) / 100) := by
    have hlog : Real.log (m : ℝ) ≤ 100 * (m : ℝ) ^ ((1 : ℝ) / 100) := by
      have := log_le_rpow_div hm_rpos (show (0 : ℝ) < 1 / 100 by norm_num)
      linarith [show (m : ℝ) ^ ((1 : ℝ) / 100) / (1 / 100) = 100 * (m : ℝ) ^ ((1 : ℝ) / 100) by ring]
    have hR_le : (R : ℝ) ≤ 2 * (m : ℝ) ^ ((6 : ℝ) / 100) := by
      have hlt : (R : ℝ) < (1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * Real.log (m : ℝ) ≤ (m : ℝ) ^ ((6 : ℝ) / 100) := by
        calc _ ≤ (1 : ℝ) / 100 * (m : ℝ) ^ ((1 : ℝ) / 20) * (100 * (m : ℝ) ^ ((1 : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (m : ℝ) ^ ((1 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 100) := by ring
          _ = (m : ℝ) ^ ((6 : ℝ) / 100) := by rw [← Real.rpow_add hm_rpos]; norm_num
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ ((6 : ℝ) / 100) := Real.one_le_rpow hm_ge1 (by norm_num)
      linarith
    have hpow : (m : ℝ) ^ ((6 : ℝ) / 100) * (ε ^ 2 * (m : ℝ)) = (m : ℝ) ^ ((96 : ℝ) / 100) := by
      dsimp only [ε]
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 20)) 2, ← Real.rpow_mul hm_rpos.le]
      conv_lhs => rhs; rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; norm_num
    have hgap : (500000 : ℝ) * (m : ℝ) ^ ((96 : ℝ) / 100) ≤ (m : ℝ) ^ ((99 : ℝ) / 100) := by
      have h1 := hm_w m hm_w'
      have hmul : (m : ℝ) ^ ((3 : ℝ) / 100) * (m : ℝ) ^ ((96 : ℝ) / 100) = (m : ℝ) ^ ((99 : ℝ) / 100) := by
        rw [← Real.rpow_add hm_rpos]; norm_num
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (R : ℝ) * (336000 * ε ^ 2 * (m : ℝ))
        ≤ (2 * (m : ℝ) ^ ((6 : ℝ) / 100)) * (336000 * ε ^ 2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = 672000 * ((m : ℝ) ^ ((6 : ℝ) / 100) * (ε ^ 2 * (m : ℝ))) := by ring
      _ = 672000 * (m : ℝ) ^ ((96 : ℝ) / 100) := by rw [hpow]
      _ ≤ 2 * (500000 * (m : ℝ) ^ ((96 : ℝ) / 100)) := by nlinarith [Real.rpow_pos_of_pos hm_rpos ((96 : ℝ) / 100)]
      _ ≤ 2 * (m : ℝ) ^ ((99 : ℝ) / 100) := mul_le_mul_of_nonneg_left hgap (by norm_num)
  linarith [hwaste_R x]

end TCC4.M6
