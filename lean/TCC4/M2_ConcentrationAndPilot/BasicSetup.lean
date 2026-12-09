module

public import TCC4.Contracts
public import TCC4.M2_ConcentrationAndPilot.EfronStein
public import TCC4.M2_ConcentrationAndPilot.ExpJointTail

@[expose] public section

/-!
# Deterministic `SiteSetup` and `TCC4Params` Helpers for `M2`

Collects reusable deterministic combinatorial and numerical lemmas shared across the
pilot model, Lemma 4.1 decorrelation, Step-1 concentration, and Steps 2–4 layout:
- Basic `TCC4Params` bounds (`Ustar < 1`, `g`, `s`, `Dstar`, `K`, `η`, `σ`, `B`).
- Exact palette & bin bounds (`mainN`, `rq`, `binSize`, `q / mainN ≤ Dstar`).
- Injectivity and cardinality bounds for `realHead`, `targetHead`, `G`-neighborhoods,
  and `blockWeight` support via `SiteSetup.hweight_support`, `hcut_edges`, `hblocks_disj`.
- Asymptotic growth helpers comparing powers of `q`, powers of `log q`, and `exp`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.SpecGate TCC4.ProbTools

section ParamBounds

lemma γ_eq : TCC4Params.γ = (1 : ℝ) / 100 := rfl

lemma γ_pos : 0 < TCC4Params.γ := by rw [γ_eq]; norm_num

lemma γ_lt_one : TCC4Params.γ < 1 := by rw [γ_eq]; norm_num

lemma s_gt_96 : (96 : ℝ) / 100 < TCC4Params.s := by
  unfold TCC4Params.s TCC4Params.γ
  have h := Real.add_one_le_exp (-3 * ((1 : ℝ) / 100))
  linarith

lemma s_le_one : TCC4Params.s ≤ 1 := by
  unfold TCC4Params.s TCC4Params.γ
  rw [Real.exp_le_one_iff]
  norm_num

lemma g_gt_0096 : (96 : ℝ) / 10000 < TCC4Params.g := by
  unfold TCC4Params.g
  have hs := s_gt_96
  rw [γ_eq]
  linarith

lemma g_lt_01 : TCC4Params.g < (1 : ℝ) / 100 := TCC4Params.g_lt_γ

lemma Dstar_le_bound (p : TCC4Params) : p.Dstar ≤ 1 + 2 * p.r := by
  unfold TCC4Params.Dstar
  have hr0 := p.r_pos
  have hr1 := p.r_lt_half
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma Dstar_lt_two (p : TCC4Params) : p.Dstar < 2 := by
  have h1 := Dstar_le_bound p
  have h2 := p.r_lt_half
  linarith

lemma Dstar_sub_one_le (p : TCC4Params) : p.Dstar - 1 ≤ 2 * p.r := by
  linarith [Dstar_le_bound p]

lemma Ustar_lt_one (p : TCC4Params) : p.Ustar < 1 := by
  unfold TCC4Params.Ustar TCC4Params.t_e TCC4Params.c₀ TCC4Params.t TCC4Params.a
  have hε0 := p.ε₀_pos
  have hε1 := p.ε₀_le
  apply max_lt
  · norm_num at hε1 ⊢; linarith
  · norm_num at hε1 ⊢; nlinarith

lemma D_e_lt_one (p : TCC4Params) : p.D_e < 1 := by
  unfold TCC4Params.D_e TCC4Params.t_e TCC4Params.c₀ TCC4Params.t TCC4Params.a
    TCC4Params.ν TCC4Params.θ TCC4Params.κ TCC4Params.b
  have hε0 := p.ε₀_pos
  have hε1 := p.ε₀_le
  norm_num at hε1 ⊢
  nlinarith

lemma K_lt_one (p : TCC4Params) : p.K < 1 := by
  have h := p.K_le_of_ζ
  have hz0 := p.hζ_pos
  have hz1 := p.hζ_le
  nlinarith

lemma κ_pos : (0 : ℝ) < TCC4Params.κ := by unfold TCC4Params.κ; positivity

lemma b_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num

lemma b_eq : TCC4Params.b = (2 : ℝ) / 10000 := rfl

lemma π₁_pos : (0 : ℝ) < TCC4Params.π₁ := by unfold TCC4Params.π₁; norm_num

lemma π₂_pos : (0 : ℝ) < TCC4Params.π₂ := by unfold TCC4Params.π₂; norm_num

lemma π₁_le_one : TCC4Params.π₁ ≤ 1 := by unfold TCC4Params.π₁; norm_num

lemma π₂_le_one : TCC4Params.π₂ ≤ 1 := by unfold TCC4Params.π₂; norm_num

lemma π₁_add_π₂ : TCC4Params.π₁ + TCC4Params.π₂ = 1 := by
  unfold TCC4Params.π₁ TCC4Params.π₂; norm_num

end ParamBounds

section PaletteAndBins

lemma rq_le_real (p : TCC4Params) (q : ℕ) : (p.rq q : ℝ) ≤ p.r * (q : ℝ) := by
  unfold TCC4Params.rq
  exact Nat.floor_le (mul_nonneg p.r_pos.le (Nat.cast_nonneg q))

lemma rq_gt_real_sub_one (p : TCC4Params) (q : ℕ) : p.r * (q : ℝ) - 1 < (p.rq q : ℝ) := by
  unfold TCC4Params.rq
  linarith [Nat.lt_floor_add_one (p.r * (q : ℝ))]

lemma rq_le_q (p : TCC4Params) (q : ℕ) : p.rq q ≤ q := by
  have h1 : (p.rq q : ℝ) ≤ (q : ℝ) := by
    have hr := rq_le_real p q
    have hr1 := p.r_lt_half
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  exact_mod_cast h1

lemma mainN_ge_real (p : TCC4Params) (q : ℕ) : (1 - p.r) * (q : ℝ) ≤ (p.mainN q : ℝ) := by
  unfold TCC4Params.mainN
  rw [Nat.cast_sub (rq_le_q p q)]
  linarith [rq_le_real p q]

lemma mainN_le_q (p : TCC4Params) (q : ℕ) : p.mainN q ≤ q :=
  Nat.sub_le q (p.rq q)

lemma mainN_ge_half_q (p : TCC4Params) (q : ℕ) : (q : ℝ) / 2 ≤ (p.mainN q : ℝ) := by
  have h1 := mainN_ge_real p q
  have hr := p.r_lt_half
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

lemma mainN_pos_of_pos (p : TCC4Params) {q : ℕ} (hq : 0 < q) : 0 < p.mainN q := by
  have h := mainN_ge_half_q p q
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hn : (0 : ℝ) < (p.mainN q : ℝ) := by linarith
  exact_mod_cast hn

lemma q_div_mainN_le_Dstar (p : TCC4Params) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) / (p.mainN q : ℝ) ≤ p.Dstar := by
  have hn_pos : (0 : ℝ) < (p.mainN q : ℝ) := Nat.cast_pos.2 (mainN_pos_of_pos p hq)
  unfold TCC4Params.Dstar
  rw [div_le_iff₀ hn_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by linarith [p.r_lt_half])]
  have h := mainN_ge_real p q
  linarith

lemma d_div_mainN_le_Dstar_mul (p : TCC4Params) {d q : ℕ} (hq : 0 < q) :
    (d : ℝ) / (p.mainN q : ℝ) ≤ p.Dstar * ((d : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have h1 := q_div_mainN_le_Dstar p hq
  have hmul : (d : ℝ) / (p.mainN q : ℝ) = ((q : ℝ) / (p.mainN q : ℝ)) * ((d : ℝ) / (q : ℝ)) := by
    field_simp [hq_pos.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma d_div_mainN_le_Dstar (p : TCC4Params) {d q : ℕ} (hq : d + 1 ≤ q) :
    (d : ℝ) / (p.mainN q : ℝ) ≤ p.Dstar := by
  have hq_pos : 0 < q := by omega
  have h1 := d_div_mainN_le_Dstar_mul p (d := d) hq_pos
  have hdq : (d : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hq_pos)]
    exact_mod_cast (by omega : d ≤ q)
  calc
    (d : ℝ) / (p.mainN q : ℝ) ≤ p.Dstar * ((d : ℝ) / (q : ℝ)) := h1
    _ ≤ p.Dstar * 1 := mul_le_mul_of_nonneg_left hdq p.Dstar_pos.le
    _ = p.Dstar := mul_one _

/-- Exact arithmetic bounds on `binSize p q k = |{c : Fin n | c % B = k}|`:
`n / B ≤ m_k ≤ n / B + 1`. -/
lemma binSize_bounds (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    p.mainN q / p.B ≤ binSize p q k ∧ binSize p q k ≤ p.mainN q / p.B + 1 := by
  have hB : 0 < p.B := p.B_pos
  let q0 := p.mainN q / p.B
  let r0 := p.mainN q % p.B
  have hdiv : p.mainN q = p.B * q0 + r0 := (Nat.div_add_mod (p.mainN q) p.B).symm
  have hr0 : r0 < p.B := Nat.mod_lt (p.mainN q) hB
  let cnt : ℕ := if k.1 < r0 then q0 + 1 else q0
  have hcard : binSize p q k = cnt := by
    unfold binSize colorBin binOf
    have hbij :
        (Finset.univ.filter fun c : Fin (p.mainN q) =>
          (⟨c.1 % p.B, Nat.mod_lt c.1 hB⟩ : Fin p.B) = k).card =
          (Finset.range cnt).card := by
      refine Finset.card_bij (fun (c : Fin (p.mainN q)) _ => c.1 / p.B) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hmod : c.1 % p.B = k.1 := congrArg Fin.val hc
        have hc_eq : c.1 = p.B * (c.1 / p.B) + k.1 := by
          have := Nat.div_add_mod c.1 p.B
          omega
        have hc_lt : p.B * (c.1 / p.B) + k.1 < p.B * q0 + r0 := by
          have := c.2; omega
        rw [Finset.mem_range]
        dsimp [cnt]
        split_ifs with hkr
        · by_contra hge
          push Not at hge
          have hmul : p.B * (q0 + 1) ≤ p.B * (c.1 / p.B) := Nat.mul_le_mul_left p.B hge
          rw [Nat.mul_succ] at hmul
          omega
        · by_contra hge
          push Not at hge
          have hmul : p.B * q0 ≤ p.B * (c.1 / p.B) := Nat.mul_le_mul_left p.B hge
          omega
      · intro c₁ hc₁ c₂ hc₂ hdiv_eq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        have hm₁ : c₁.1 % p.B = k.1 := congrArg Fin.val hc₁
        have hm₂ : c₂.1 % p.B = k.1 := congrArg Fin.val hc₂
        have h1 := Nat.div_add_mod c₁.1 p.B
        have h2 := Nat.div_add_mod c₂.1 p.B
        have hmul_eq : p.B * (c₁.1 / p.B) = p.B * (c₂.1 / p.B) := congrArg (p.B * ·) hdiv_eq
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        have hlt : p.B * t + k.1 < p.mainN q := by
          dsimp [cnt] at ht
          split_ifs at ht with hkr
          · have hle : t ≤ q0 := by omega
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
            · omega
            · have hmul : p.B * (t + 1) ≤ p.B * q0 := Nat.mul_le_mul_left p.B (by omega)
              rw [Nat.mul_succ] at hmul
              have hkB : k.1 < p.B := k.2
              omega
          · have hmul : p.B * (t + 1) ≤ p.B * q0 := Nat.mul_le_mul_left p.B (by omega)
            rw [Nat.mul_succ] at hmul
            have hkB : k.1 < p.B := k.2
            omega
        refine ⟨⟨p.B * t + k.1, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Fin.ext
          change (p.B * t + k.1) % p.B = k.1
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
        · dsimp only
          rw [Nat.mul_add_div hB, Nat.div_eq_of_lt k.2, add_zero]
    simpa using hbij
  rw [hcard]
  dsimp [cnt, q0]
  split_ifs <;> omega

lemma binSize_ge_real (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    (p.mainN q : ℝ) / (p.B : ℝ) - 1 ≤ (binSize p q k : ℝ) := by
  have hlo := (binSize_bounds p q k).1
  have hB : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hdiv : p.mainN q < p.B * (p.mainN q / p.B + 1) := by
    rw [Nat.mul_succ]
    have h1 := Nat.div_add_mod (p.mainN q) p.B
    have h2 := Nat.mod_lt (p.mainN q) p.B_pos
    omega
  have hdiv_r : (p.mainN q : ℝ) ≤ (p.B : ℝ) * ((p.mainN q / p.B : ℕ) + 1) := by
    exact_mod_cast hdiv.le
  have hlo_r : ((p.mainN q / p.B : ℕ) : ℝ) ≤ (binSize p q k : ℝ) := by exact_mod_cast hlo
  rw [sub_le_iff_le_add, div_le_iff₀ hB]
  nlinarith

lemma binSize_le_real (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    (binSize p q k : ℝ) ≤ (p.mainN q : ℝ) / (p.B : ℝ) + 1 := by
  have hhi := (binSize_bounds p q k).2
  have hB : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hmul : p.B * (p.mainN q / p.B) ≤ p.mainN q := Nat.mul_div_le _ _
  have hmul_r : (p.B : ℝ) * ((p.mainN q / p.B : ℕ) : ℝ) ≤ (p.mainN q : ℝ) := by exact_mod_cast hmul
  have hhi_r : (binSize p q k : ℝ) ≤ ((p.mainN q / p.B : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have hdiv_le : ((p.mainN q / p.B : ℕ) : ℝ) ≤ (p.mainN q : ℝ) / (p.B : ℝ) :=
    (le_div_iff₀ hB).2 (by linarith)
  linarith

lemma binSize_le_mainN (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    binSize p q k ≤ p.mainN q := by
  unfold binSize colorBin
  calc
    (Finset.univ.filter fun c : Fin (p.mainN q) => binOf p q c = k).card ≤
        (Finset.univ : Finset (Fin (p.mainN q))).card := Finset.card_filter_le _ _
    _ = p.mainN q := by simp

lemma binSize_le_q (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    binSize p q k ≤ q :=
  (binSize_le_mainN p q k).trans (mainN_le_q p q)

end PaletteAndBins

section SiteSetupCombinatorics

variable {p : TCC4Params} (s : SiteSetup p)

lemma realHead_spec {u w : Fin s.N} {c : Fin s.q} (h : s.realHead u c = some w) :
    ∃ hadj : s.G.Adj u w, s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c := by
  classical
  unfold SiteSetup.realHead at h
  split_ifs at h with hex
  · have hw : Classical.choose hex = w := Option.some.inj h
    subst hw
    exact Classical.choose_spec hex

lemma realHead_eq_some_iff {u w : Fin s.N} {c : Fin s.q} :
    s.realHead u c = some w ↔
      ∃ hadj : s.G.Adj u w, s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c := by
  constructor
  · exact realHead_spec s
  · rintro ⟨hadj, hφ⟩
    classical
    unfold SiteSetup.realHead
    have hex : ∃ w' : Fin s.N, ∃ h' : s.G.Adj u w',
        s.φ_ext ⟨s(u, w'), s.G.mem_edgeSet.2 h'⟩ = some c := ⟨w, hadj, hφ⟩
    rw [dite_eq_left hex]
    congr 1
    set w' := Classical.choose hex
    rcases Classical.choose_spec hex with ⟨hadj', hφ'⟩
    by_contra hne
    have hedge_ne :
        (⟨s(u, w'), s.G.mem_edgeSet.2 hadj'⟩ : s.G.edgeSet) ≠
          ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ := by
      intro hEq
      have hsym : s(u, w') = s(u, w) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hww⟩ | ⟨huw, _⟩
      · exact hne hww
      · exact s.G.loopless.irrefl u (huw ▸ hadj)
    exact s.hφ_ext _ _ hedge_ne ⟨u, Sym2.mem_mk_left u w', Sym2.mem_mk_left u w⟩ c hφ' hφ

lemma realHead_injective_color {u w : Fin s.N} {c₁ c₂ : Fin s.q}
    (h₁ : s.realHead u c₁ = some w) (h₂ : s.realHead u c₂ = some w) : c₁ = c₂ := by
  rcases realHead_spec s h₁ with ⟨hadj₁, hφ₁⟩
  rcases realHead_spec s h₂ with ⟨hadj₂, hφ₂⟩
  have hEq : some c₁ = some c₂ := hφ₁.symm.trans hφ₂
  exact Option.some.inj hEq

lemma realHead_injective_tail {u₁ u₂ w : Fin s.N} {c : Fin s.q}
    (h₁ : s.realHead u₁ c = some w) (h₂ : s.realHead u₂ c = some w) : u₁ = u₂ := by
  rcases realHead_spec s h₁ with ⟨hadj₁, hφ₁⟩
  rcases realHead_spec s h₂ with ⟨hadj₂, hφ₂⟩
  by_contra hne
  have hedge_ne :
      (⟨s(u₁, w), s.G.mem_edgeSet.2 hadj₁⟩ : s.G.edgeSet) ≠
        ⟨s(u₂, w), s.G.mem_edgeSet.2 hadj₂⟩ := by
    intro hEq
    have hsym : s(u₁, w) = s(u₂, w) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨huu, _⟩ | ⟨huw, _⟩
    · exact hne huu
    · exact s.G.loopless.irrefl w (huw ▸ hadj₁)
  exact s.hφ_ext _ _ hedge_ne ⟨w, Sym2.mem_mk_right u₁ w, Sym2.mem_mk_right u₂ w⟩ c hφ₁ hφ₂

lemma targetHead_injective_color (u : {v : Fin s.N // v ∈ s.S}) :
    Function.Injective (fun c : Fin (p.mainN s.q) => s.targetHead u c) := by
  intro c₁ c₂ hEq
  dsimp only at hEq
  unfold SiteSetup.targetHead at hEq
  cases h₁ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₁) with
  | none =>
    cases h₂ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₂) with
    | none =>
      simp only [h₁, h₂, Sum.inr.injEq, Prod.mk.injEq, true_and] at hEq
      exact hEq
    | some w₂ =>
      simp [h₁, h₂] at hEq
  | some w₁ =>
    cases h₂ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₂) with
    | none =>
      simp [h₁, h₂] at hEq
    | some w₂ =>
      simp only [h₁, h₂, Sum.inl.injEq] at hEq
      subst hEq
      exact Fin.castLE_injective (Nat.sub_le s.q _) (realHead_injective_color s h₁ h₂)

lemma targetHead_injective_tail (c : Fin (p.mainN s.q)) :
    Function.Injective (fun u : {v : Fin s.N // v ∈ s.S} => s.targetHead u c) := by
  intro u₁ u₂ hEq
  dsimp only at hEq
  unfold SiteSetup.targetHead at hEq
  cases h₁ : s.realHead u₁.1 (Fin.castLE (Nat.sub_le s.q _) c) with
  | none =>
    cases h₂ : s.realHead u₂.1 (Fin.castLE (Nat.sub_le s.q _) c) with
    | none =>
      simp only [h₁, h₂, Sum.inr.injEq, Prod.mk.injEq, and_true] at hEq
      exact hEq
    | some w₂ =>
      simp [h₁, h₂] at hEq
  | some w₁ =>
    cases h₂ : s.realHead u₂.1 (Fin.castLE (Nat.sub_le s.q _) c) with
    | none =>
      simp [h₁, h₂] at hEq
    | some w₂ =>
      simp only [h₁, h₂, Sum.inl.injEq] at hEq
      subst hEq
      exact Subtype.ext (realHead_injective_tail s h₁ h₂)

lemma targetHead_eq_inl_iff (u : {v : Fin s.N // v ∈ s.S}) (c : Fin (p.mainN s.q)) (w : Fin s.N) :
    s.targetHead u c = .inl w ↔
      s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
  unfold SiteSetup.targetHead
  cases h : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) <;> simp

open Classical in
/-- Degree of an ordinary vertex in `H_o` is at most `s.d`. -/
lemma card_Ho_neighbors_le (v : {x : Fin s.N // x ∈ s.S}) :
    (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} => s.Ho.Adj v u).card ≤ s.d := by
  have h1 :
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} => s.Ho.Adj v u).card ≤
        (Finset.univ.filter fun x : s.Site => s.H.Adj (.inl v) x).card := by
    refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ h; exact Sum.inl.inj h
  have h2 :
      (Finset.univ.filter fun x : s.Site => s.H.Adj (.inl v) x).card =
        @SimpleGraph.degree _ s.H (.inl v) (by classical infer_instance) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  exact h1.trans (h2 ▸ s.hH_deg_ord v)

/-- Degree of a vertex in `G` equals `s.d`. -/
lemma card_G_neighbors_eq (v : Fin s.N) :
    (Finset.univ.filter fun w : Fin s.N => s.G.Adj v w).card = s.d := by
  classical
  have h : (Finset.univ.filter fun w : Fin s.N => s.G.Adj v w).card =
      @SimpleGraph.degree _ s.G v (by classical infer_instance) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  exact h.trans (s.hreg v)

open Classical in
/-- Number of ordinary vertices `u` sending to real head `w` via a color in a set `C` is `≤ |C|`. -/
lemma card_ord_sending_to_head_le_bin (w : Fin s.N) (C : Finset (Fin (p.mainN s.q))) :
    (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      ∃ c ∈ C, s.targetHead u c = .inl w).card ≤ C.card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, _⟩
  · simp
  · refine Finset.card_le_card_of_injOn
      (fun u => if h : ∃ c ∈ C, s.targetHead u c = .inl w then Classical.choose h else c₀) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [dite_eq_left hu, Finset.mem_coe]
      exact (Classical.choose_spec hu).1
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      simp only [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
      have h1 := (Classical.choose_spec hu₁).2
      have h2 := (Classical.choose_spec hu₂).2
      rw [hEq] at h1
      exact targetHead_injective_tail s _ (h1.trans h2.symm)

open Classical in
/-- Number of ordinary vertices `u` with a reserve-color real send to `w` is at most `p.rq s.q`. -/
lemma card_ord_reserve_to_head_le (w : Fin s.N) :
    (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card ≤ p.rq s.q := by
  let R : Finset (Fin s.q) := Finset.univ.filter fun c : Fin s.q => p.mainN s.q ≤ c.1
  have hR_card : R.card = p.rq s.q := by
    have hsub : p.rq s.q ≤ s.q := rq_le_q p s.q
    have hbij : R.card = (Finset.range (p.rq s.q)).card := by
      refine Finset.card_bij (fun (c : Fin s.q) _ => c.1 - p.mainN s.q) ?_ ?_ ?_
      · intro c hc
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [Finset.mem_range]
        unfold TCC4Params.mainN at hc ⊢
        omega
      · intro c₁ hc₁ c₂ hc₂ hEq
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        have hlt : p.mainN s.q + t < s.q := by unfold TCC4Params.mainN; omega
        refine ⟨⟨p.mainN s.q + t, hlt⟩, ?_, by dsimp only; omega⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    simpa [Finset.card_range] using hbij
  rw [← hR_card]
  have hq_pos : 0 < s.q := by have := s.hd_pos; have := s.hq_lo; omega
  refine Finset.card_le_card_of_injOn
    (fun u => if h : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
      then Classical.choose h else ⟨0, hq_pos⟩) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [dite_eq_left hu, Finset.mem_coe, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Classical.choose_spec hu).1
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    simp only [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
    have h1 := (Classical.choose_spec hu₁).2
    have h2 := (Classical.choose_spec hu₂).2
    rw [hEq] at h1
    exact Subtype.ext (realHead_injective_tail s h1 h2)

/-- Number of ordinary vertices adjacent to `blockVerts i` is at most `s.cutRatio i * s.q ^ 2`
(and hence at most `s.q ^ 2`). -/
lemma card_ord_adj_block_le (i : Fin s.numBlocks) :
    ((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card : ℝ) ≤ s.cutRatio i * (s.q : ℝ) ^ 2 := by
  classical
  have hle :
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
        ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card ≤
      (s.G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ s.blockVerts i) ∧ (∃ v ∈ e, v ∉ s.blockVerts i)).card := by
    refine Finset.card_le_card_of_injOn
      (fun u => if h : ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w
        then s(u.1, Classical.choose h) else s(u.1, u.1)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [dite_eq_left hu, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      have hspec := Classical.choose_spec hu
      have hu_not : u.1 ∉ s.blockVerts i := Finset.disjoint_left.1 (s.hS_disj i) u.2
      exact ⟨s.G.mem_edgeSet.2 hspec.2,
        ⟨Classical.choose hu, Sym2.mem_mk_right _ _, hspec.1⟩,
        ⟨u.1, Sym2.mem_mk_left _ _, hu_not⟩⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      simp only [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
      have hu₁_not : u₁.1 ∉ s.blockVerts i := Finset.disjoint_left.1 (s.hS_disj i) u₁.2
      have hu₂_not : u₂.1 ∉ s.blockVerts i := Finset.disjoint_left.1 (s.hS_disj i) u₂.2
      have hw₁_in : Classical.choose hu₁ ∈ s.blockVerts i := (Classical.choose_spec hu₁).1
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exact absurd (h2 ▸ hw₁_in) hu₂_not
  exact (Nat.cast_le.2 hle).trans (s.hcut_edges i)

/-- Number of ordinary vertices with positive `blockWeight i` is at most `s.q ^ 2`. -/
lemma card_ord_pos_blockWeight_le (i : Fin s.numBlocks) :
    (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      0 < s.blockWeight i (.inl u)).card ≤ s.q ^ 2 := by
  classical
  have hsub :
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} => 0 < s.blockWeight i (.inl u)) ⊆
      (Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases s.hweight_support i (.inl u) hu with ⟨u', hu', w, hw, hadj⟩
    have hu'eq : u' = u.1 := Finset.mem_singleton.1 hu'
    exact ⟨w, hw, hu'eq ▸ hadj⟩
  have h1 : ((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      0 < s.blockWeight i (.inl u)).card : ℝ) ≤ (s.q : ℝ) ^ 2 := by
    calc
      ((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
          0 < s.blockWeight i (.inl u)).card : ℝ) ≤
        ((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
          ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ s.cutRatio i * (s.q : ℝ) ^ 2 := card_ord_adj_block_le s i
      _ ≤ 1 * (s.q : ℝ) ^ 2 := by
        have hle := (s.hcut_le i).trans (K_lt_one p).le
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (s.q : ℝ) ^ 2 := one_mul _
  exact_mod_cast h1

/-- Number of blocks `i` adjacent to an ordinary vertex `u` is at most `s.d` (by disjointness of
blocks and `d`-regularity of `G`). -/
lemma card_blocks_adj_ord_le (u : {x : Fin s.N // x ∈ s.S}) :
    (Finset.univ.filter fun i : Fin s.numBlocks =>
      ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card ≤ s.d := by
  classical
  rw [← card_G_neighbors_eq s u.1]
  refine Finset.card_le_card_of_injOn
    (fun i => if h : ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w then Classical.choose h else u.1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [dite_eq_left hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Classical.choose_spec hi).2
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    simp only [dite_eq_left hi₁, dite_eq_left hi₂] at hEq
    by_contra hne
    have hdisj := s.hblocks_disj hne
    have h1 : Classical.choose hi₁ ∈ s.blockVerts i₁ := (Classical.choose_spec hi₁).1
    have h2 : Classical.choose hi₁ ∈ s.blockVerts i₂ := hEq ▸ (Classical.choose_spec hi₂).1
    exact Finset.disjoint_left.1 hdisj h1 h2

/-- Number of blocks `i` where `0 < s.blockWeight i (.inl u)` is at most `s.d`. -/
lemma card_blocks_pos_blockWeight_le (u : {x : Fin s.N // x ∈ s.S}) :
    (Finset.univ.filter fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u)).card ≤ s.d := by
  classical
  have hsub :
      (Finset.univ.filter fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u)) ⊆
      (Finset.univ.filter fun i : Fin s.numBlocks => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases s.hweight_support i (.inl u) hi with ⟨u', hu', w, hw, hadj⟩
    have hu'eq : u' = u.1 := Finset.mem_singleton.1 hu'
    exact ⟨w, hw, hu'eq ▸ hadj⟩
  exact (Finset.card_le_card hsub).trans (card_blocks_adj_ord_le s u)

/-- Number of ordinary vertices `u` with `w_{i, u} ≥ t` (`t > 0`) is at most `C_i * q / t`. -/
lemma card_ord_weight_ge_le (i : Fin s.numBlocks) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} =>
      t ≤ s.blockWeight i (.inl u)).card : ℝ) ≤ s.cutRatio i * (s.q : ℝ) / t := by
  classical
  let A := Finset.univ.filter fun u : {x : Fin s.N // x ∈ s.S} => t ≤ s.blockWeight i (.inl u)
  have h1 : (A.card : ℝ) * t ≤ ∑ u ∈ A, s.blockWeight i (.inl u) := by
    calc
      (A.card : ℝ) * t = ∑ _u ∈ A, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ A, s.blockWeight i (.inl u) :=
        Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2
  have h2 : ∑ u ∈ A, s.blockWeight i (.inl u) ≤ s.cutRatio i * (s.q : ℝ) := by
    calc
      ∑ u ∈ A, s.blockWeight i (.inl u) ≤ ∑ u : {x : Fin s.N // x ∈ s.S}, s.blockWeight i (.inl u) :=
        Finset.sum_le_univ_sum_of_nonneg fun u => s.hweight_nonneg i (.inl u)
      _ ≤ ∑ x : s.Site, s.blockWeight i x := by
        rw [Fintype.sum_sum_type]
        have hnn : 0 ≤ ∑ e : Fin s.numEarly, s.blockWeight i (.inr e) :=
          Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)
        linarith
      _ ≤ s.cutRatio i * (s.q : ℝ) := s.hweight_sum_sites i
  exact (le_div_iff₀ ht).2 (h1.trans h2)

/-- Number of blocks `i` with `w_{i, u} ≥ t` (`t > 0`) is at most `1 / t`. -/
lemma card_blocks_weight_ge_le (u : {x : Fin s.N // x ∈ s.S}) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun i : Fin s.numBlocks =>
      t ≤ s.blockWeight i (.inl u)).card : ℝ) ≤ 1 / t := by
  classical
  let A := Finset.univ.filter fun i : Fin s.numBlocks => t ≤ s.blockWeight i (.inl u)
  have h1 : (A.card : ℝ) * t ≤ ∑ i ∈ A, s.blockWeight i (.inl u) := by
    calc
      (A.card : ℝ) * t = ∑ _i ∈ A, t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, s.blockWeight i (.inl u) :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ A, s.blockWeight i (.inl u) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i (.inl u)).trans
      (s.hweight_sum_blocks (.inl u))
  exact (le_div_iff₀ ht).2 (h1.trans h2)

end SiteSetupCombinatorics

section AsymptoticBounds

/-- Elementary bound `Real.log x ≤ x ^ (1 / k)`-style: `Real.log x ≤ n * x^(1/n)` is avoided by
using `y ^ k ≤ k ! * exp y` for `y ≥ 0`! Specifically, `(Real.log x) ^ k ≤ k! * x` for `x ≥ 1`. -/
lemma log_pow_le_factorial_mul {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (Real.log x) ^ k ≤ (k.factorial : ℝ) * x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsum := Real.sum_le_exp_of_nonneg hlog_nn (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have hterm : (Real.log x) ^ k / (k.factorial : ℝ) ≤ Real.exp (Real.log x) := by
    calc
      (Real.log x) ^ k / (k.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (k + 1), (Real.log x) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => (Real.log x) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
      _ ≤ Real.exp (Real.log x) := hsum
  rw [Real.exp_log (by linarith)] at hterm
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac_pos).1 hterm |>.trans (by rw [mul_comm])

/-- For any `C > 0`, `a : ℕ`, `b : ℕ` with `b ≥ 1`, there exists `Q₀ : ℕ` such that for all `q ≥ Q₀`,
`C * (Real.log q) ^ a ≤ (q : ℝ) ^ b` (in fact `C * (Real.log q) ^ a ≤ (q : ℝ)` for `b = 1`). -/
lemma exists_const_mul_log_pow_le_pow (C : ℝ) (a : ℕ) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → C * (Real.log (q : ℝ)) ^ a ≤ (q : ℝ) := by
  -- Use `(log (q^(1/2)))^a ≤ a! * q^(1/2)`, i.e. `(log q)^a ≤ 2^a * a! * sqrt q`!
  let M : ℝ := max C 1 * (2 : ℝ) ^ a * (a.factorial : ℝ)
  have hM_pos : 0 < M := by positivity
  let Q₀ : ℕ := max 3 (Nat.ceil (M ^ 2) + 1)
  refine ⟨Q₀, le_max_left _ _, fun q hq => ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hq)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (q : ℝ) := by
    rw [Real.one_le_sqrt]; linarith
  have hlog_eq : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by linarith
    calc
      Real.log (q : ℝ) = Real.log ((Real.sqrt (q : ℝ)) ^ 2) := by rw [Real.sq_sqrt hq_nn]
      _ = 2 * Real.log (Real.sqrt (q : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlog_pow : (Real.log (q : ℝ)) ^ a ≤ (2 : ℝ) ^ a * (a.factorial : ℝ) * Real.sqrt (q : ℝ) := by
    rw [hlog_eq, mul_pow]
    have h1 := log_pow_le_factorial_mul hsqrt_ge1 a
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ a := by positivity
    nlinarith
  have hM_le_sqrt : M ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt hM_pos.le (by linarith)]
    have hqM : (Nat.ceil (M ^ 2) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (le_trans (by omega : Nat.ceil (M ^ 2) ≤ Nat.ceil (M ^ 2) + 1)
        (le_trans (le_max_right _ _) hq))
    exact (Nat.le_ceil (M ^ 2)).trans hqM
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hlog_nn : 0 ≤ (Real.log (q : ℝ)) ^ a := pow_nonneg (Real.log_nonneg (by linarith)) a
  calc
    C * (Real.log (q : ℝ)) ^ a ≤ max C 1 * (Real.log (q : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_right hC_le hlog_nn
    _ ≤ max C 1 * ((2 : ℝ) ^ a * (a.factorial : ℝ) * Real.sqrt (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    _ = M * Real.sqrt (q : ℝ) := by dsimp [M]; ring
    _ ≤ Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
      mul_le_mul_of_nonneg_right hM_le_sqrt (Real.sqrt_nonneg _)
    _ = (q : ℝ) := Real.mul_self_sqrt (by linarith)

/-- Exponential vs polynomial: for any `c > 0`, `A > 0`, `k : ℕ`, there exists `Q₀ ≥ 3` such that
for all `q ≥ Q₀`, `A * (q : ℝ) ^ k * Real.exp (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) ≤ 1`. -/
lemma exists_exp_div_log_sq_beats_poly {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (k : ℕ) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      A * (q : ℝ) ^ k * Real.exp (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) ≤ 1 := by
  -- Suffices `(A * q^k) ≤ exp(c * q / (log q)^2)`, i.e. `log A + k * log q ≤ c * q / (log q)^2`,
  -- i.e. `(max (log A) 0 + k) * (log q)^3 / c ≤ q` (for `log q ≥ 1`).
  let C : ℝ := (max (Real.log A) 0 + (k : ℝ) + 1) / c
  obtain ⟨Q₁, hQ₁, hlog⟩ := exists_const_mul_log_pow_le_pow C 3
  let Q₀ : ℕ := max Q₁ 3
  refine ⟨Q₀, le_max_right _ _, fun q hq => ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hq)
  have hlog_gt1 : 1 < Real.log (q : ℝ) := by
    have he : Real.exp 1 < (q : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith)).2 he
  have hlog_pos : 0 < Real.log (q : ℝ) := by linarith
  have hbound := hlog q (le_trans (le_max_left _ _) hq)
  have hmain : Real.log A + (k : ℝ) * Real.log (q : ℝ) ≤ c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlog_pos 2)]
    have h1 : Real.log A ≤ max (Real.log A) 0 := le_max_left _ _
    have h2 : max (Real.log A) 0 ≤ max (Real.log A) 0 * Real.log (q : ℝ) := by
      nlinarith [le_max_right (Real.log A) 0, hlog_gt1]
    have h3 : (Real.log A + (k : ℝ) * Real.log (q : ℝ)) * (Real.log (q : ℝ)) ^ 2 ≤
        (max (Real.log A) 0 + (k : ℝ) + 1) * (Real.log (q : ℝ)) ^ 3 := by
      have hsq : 0 ≤ (Real.log (q : ℝ)) ^ 2 := sq_nonneg _
      have hlin : Real.log A + (k : ℝ) * Real.log (q : ℝ) ≤
          (max (Real.log A) 0 + (k : ℝ) + 1) * Real.log (q : ℝ) := by nlinarith
      calc
        (Real.log A + (k : ℝ) * Real.log (q : ℝ)) * (Real.log (q : ℝ)) ^ 2 ≤
            ((max (Real.log A) 0 + (k : ℝ) + 1) * Real.log (q : ℝ)) * (Real.log (q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hlin hsq
        _ = (max (Real.log A) 0 + (k : ℝ) + 1) * (Real.log (q : ℝ)) ^ 3 := by ring
    have h4 : (max (Real.log A) 0 + (k : ℝ) + 1) * (Real.log (q : ℝ)) ^ 3 ≤ c * (q : ℝ) := by
      dsimp [C] at hbound
      have := mul_le_mul_of_nonneg_left hbound hc.le
      have hcancel : c * ((max (Real.log A) 0 + (k : ℝ) + 1) / c * (Real.log (q : ℝ)) ^ 3) =
          (max (Real.log A) 0 + (k : ℝ) + 1) * (Real.log (q : ℝ)) ^ 3 := by
        field_simp [hc.ne']
      linarith
    exact h3.trans h4
  have hAq_pos : 0 < A * (q : ℝ) ^ k := mul_pos hA (pow_pos (by linarith) k)
  have hlog_lhs : Real.log (A * (q : ℝ) ^ k) = Real.log A + (k : ℝ) * Real.log (q : ℝ) := by
    rw [Real.log_mul hA.ne' (pow_ne_zero k (by linarith)), Real.log_pow]
  have hle_exp : A * (q : ℝ) ^ k ≤ Real.exp (c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) := by
    rw [← Real.exp_log hAq_pos, hlog_lhs]
    exact Real.exp_le_exp.2 hmain
  have hneg : Real.exp (-c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2) =
      (Real.exp (c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  rw [hneg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hle_exp

/-- Super-polynomial decay `(1 / 2) ^ ((Real.log q) ^ 2)` beats any `A * q ^ k`. -/
lemma exists_half_rpow_log_sq_beats_poly {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q →
      A * (q : ℝ) ^ k * ((1 / 2 : ℝ) ^ ((Real.log (q : ℝ)) ^ 2)) ≤ 1 := by
  let L0 : ℝ := (max (Real.log A) 0 + (k : ℝ) + 1) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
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
  have hrpow : ((1 / 2 : ℝ) ^ ((Real.log (q : ℝ)) ^ 2)) =
      Real.exp (-Real.log 2 * (Real.log (q : ℝ)) ^ 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
  rw [hrpow]
  have hAq_pos : 0 < A * (q : ℝ) ^ k := mul_pos hA (pow_pos hq_pos k)
  have hlog_lhs : Real.log (A * (q : ℝ) ^ k) = Real.log A + (k : ℝ) * Real.log (q : ℝ) := by
    rw [Real.log_mul hA.ne' (pow_ne_zero k hq_pos.ne'), Real.log_pow]
  have hmain : Real.log A + (k : ℝ) * Real.log (q : ℝ) ≤ Real.log 2 * (Real.log (q : ℝ)) ^ 2 := by
    have h1 : Real.log A ≤ max (Real.log A) 0 := le_max_left _ _
    have h2 : max (Real.log A) 0 ≤ max (Real.log A) 0 * Real.log (q : ℝ) := by
      nlinarith [le_max_right (Real.log A) 0, h1_le]
    have h3 : max (Real.log A) 0 + (k : ℝ) + 1 ≤ Real.log 2 * Real.log (q : ℝ) := by
      dsimp [L0] at hL0_le
      have := (div_le_iff₀ hlog2_pos).1 hL0_le
      linarith
    nlinarith
  have hle_exp : A * (q : ℝ) ^ k ≤ Real.exp (Real.log 2 * (Real.log (q : ℝ)) ^ 2) := by
    rw [← Real.exp_log hAq_pos, hlog_lhs]
    exact Real.exp_le_exp.2 hmain
  have hneg : Real.exp (-Real.log 2 * (Real.log (q : ℝ)) ^ 2) =
      (Real.exp (Real.log 2 * (Real.log (q : ℝ)) ^ 2))⁻¹ := by
    rw [← Real.exp_neg, neg_mul]
  rw [hneg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hle_exp

end AsymptoticBounds

end TCC4.M2
