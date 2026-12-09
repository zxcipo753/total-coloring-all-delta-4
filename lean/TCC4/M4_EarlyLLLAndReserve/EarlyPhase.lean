module

public import TCC4.Contracts
public import TCC4.ProbTools.LLL
public import TCC4.M4_EarlyLLLAndReserve.ParamBounds
public import TCC4.M4_EarlyLLLAndReserve.ProbHelpers
public import TCC4.M4_EarlyLLLAndReserve.EarlyDefs
public import TCC4.M4_EarlyLLLAndReserve.EarlyTails

@[expose] public section

/-!
# Early-Phase Symmetric LLL and Deterministic Assembly (`EarlyPhase`)

Assembles all 13 bad-event families on `EarlySpace s`, verifies their coordinate supports,
polynomial dependency degree `D_dep = 500 * B * (q + 1)^(2R + 9)`, and uniform tail probability
bounds `e * p_fail * (D_dep + 1) ≤ 1` for `d ≥ d₀(p)`. Applying `prodDist_symmetric_lll_exp`
yields a deterministic configuration `ω : EarlySpace s` producing `EarlyOutput s st`.
-/

namespace TCC4.M4

open scoped BigOperators Classical
open TCC4 TCC4.ProbTools

/-! ### 1. Deterministic Helpers for Assembly -/

section Helpers

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)

lemma earlyAssign_eq_some_implies {hh : p.hstar ≤ p.mainN s.q} {ω : EarlySpace s}
    {e : Fin s.numEarly} {c : Fin (p.mainN s.q)}
    (h : earlyAssign s st hh ω e = some c) :
    ¬ earlyCollided s st ω e ∧
      earlyRaw s st ω e = c ∧
      c ∈ earlyMenu s hh ω e ∧
      (∀ t : ℕ, (st.earlyStage e).1 < t → earlyTent s st t ω e = some c) := by
  classical
  unfold earlyAssign at h
  by_cases hm : earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e
  · simp only [hm, ↓reduceIte] at h; cases h
  · simp only [hm, ↓reduceIte] at h
    push Not at hm
    have htB := earlyTent_eq_of_ge s st ω e p.B (st.earlyStage e).2
    rw [htB] at h
    by_cases hc : earlyCollided s st ω e
    · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hc, ↓reduceIte] at h
      have hraw : earlyRaw s st ω e = c := Option.some.inj h
      have hmem : c ∈ earlyMenu s hh ω e := by
        have hfm := hm.1
        unfold earlyFailMenu at hfm
        rw [hraw] at hfm
        exact Classical.not_not.1 hfm
      refine ⟨hc, hraw, hmem, fun t ht => ?_⟩
      rw [earlyTent_eq_of_ge s st ω e t ht]
      simp only [hc, ↓reduceIte, hraw]

lemma realHead_eq_some_iff (u w : Fin s.N) (c : Fin s.q) :
    s.realHead u c = some w ↔
      ∃ hadj : s.G.Adj u w, s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c := by
  classical
  unfold SiteSetup.realHead
  constructor
  · intro h
    by_cases hex : ∃ w' : Fin s.N, ∃ hadj : s.G.Adj u w',
        s.φ_ext ⟨s(u, w'), s.G.mem_edgeSet.2 hadj⟩ = some c
    · simp only [hex, ↓reduceDIte] at h
      have hw : Classical.choose hex = w := Option.some.inj h
      rw [← hw]
      exact Classical.choose_spec hex
    · simp only [hex, ↓reduceDIte] at h; cases h
  · rintro ⟨hadj, hφ⟩
    have hex : ∃ w' : Fin s.N, ∃ hadj' : s.G.Adj u w',
        s.φ_ext ⟨s(u, w'), s.G.mem_edgeSet.2 hadj'⟩ = some c := ⟨w, hadj, hφ⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    rcases Classical.choose_spec hex with ⟨hadj', hφ'⟩
    by_contra hne
    have he_ne : (⟨s(u, Classical.choose hex), s.G.mem_edgeSet.2 hadj'⟩ : s.G.edgeSet) ≠
        ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ := by
      intro heq
      have hs := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact s.G.loopless.irrefl u (h1 ▸ hadj)
    exact s.hφ_ext _ _ he_ne ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ c hφ' hφ

lemma ord_resHead_card_le_one (w : Fin s.N) (u : {v : Fin s.N // v ∈ s.S}) :
    (Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧ ∃ v ∈ s.siteMembers (.inl u), ∃ hadj : s.G.Adj v w,
        s.φ_ext ⟨s(v, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card ≤
    (if ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w then 1 else 0) := by
  classical
  by_cases hex : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
  · simp only [hex, ↓reduceIte]
    refine Finset.card_le_one.2 fun c₁ hc₁ c₂ hc₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SiteSetup.siteMembers,
      Finset.mem_singleton, exists_eq_left] at hc₁ hc₂
    rcases hc₁.2 with ⟨hadj₁, hφ₁⟩
    rcases hc₂.2 with ⟨hadj₂, hφ₂⟩
    exact Option.some.inj (hφ₁.symm.trans hφ₂)
  · simp only [hex, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SiteSetup.siteMembers,
      Finset.mem_singleton, exists_eq_left, Finset.notMem_empty, iff_false]
    rintro ⟨hc, hadj, hφ⟩
    exact hex ⟨c, hc, (realHead_eq_some_iff s u.1 w c).2 ⟨hadj, hφ⟩⟩

lemma ord_resHead_sum_le_rq (w : Fin s.N) :
    (∑ k : Fin p.B,
      (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
        u ∈ st.V_rem ∧ st.ordStage u = k ∧
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card) ≤ p.rq s.q := by
  classical
  let resCols : Finset (Fin s.q) := Finset.univ.filter fun c : Fin s.q => p.mainN s.q ≤ c.1
  have hresCols_card : resCols.card = p.rq s.q := by
    have hle : p.rq s.q ≤ s.q := by
      have h1 : (p.rq s.q : ℝ) ≤ (s.q : ℝ) :=
        (rq_le_real p s.q).trans (by nlinarith [p.r_lt_half, Nat.cast_nonneg (α := ℝ) s.q])
      exact_mod_cast h1
    have hbij : resCols.card = (Finset.univ : Finset (Fin (p.rq s.q))).card := by
      refine Finset.card_bij
        (fun c hc => ⟨c.1 - p.mainN s.q, by
          have h1 : p.mainN s.q ≤ c.1 := (Finset.mem_filter.1 hc).2
          unfold TCC4Params.mainN at h1 ⊢; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ heq => by
          have h1 : p.mainN s.q ≤ c₁.1 := (Finset.mem_filter.1 hc₁).2
          have h2 : p.mainN s.q ≤ c₂.1 := (Finset.mem_filter.1 hc₂).2
          have hv : c₁.1 - p.mainN s.q = c₂.1 - p.mainN s.q := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨p.mainN s.q + r.1, by unfold TCC4Params.mainN; omega⟩,
          by simp [resCols], Fin.ext (by simp)⟩)
    simpa using hbij
  let Uall : Finset {v : Fin s.N // v ∈ s.S} :=
    Finset.univ.filter fun u => ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
  have hsum_le : (∑ k : Fin p.B,
      (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
        u ∈ st.V_rem ∧ st.ordStage u = k ∧
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card) ≤ Uall.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun u hu => ?_
      rcases Finset.mem_biUnion.1 hu with ⟨k, _, huk⟩
      simp only [Uall, Finset.mem_filter, Finset.mem_univ, true_and] at huk ⊢
      exact huk.2.2
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.1 hu1).2.2.1
      have h2 := (Finset.mem_filter.1 hu2).2.2.1
      exact hne (h1.symm.trans h2)
  have hUall_le : Uall.card ≤ resCols.card := by
    have hq_pos : 0 < s.q := by have := s.hq_lo; omega
    let pick : {v : Fin s.N // v ∈ s.S} → Fin s.q := fun u =>
      if h : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
      then Classical.choose h else ⟨0, hq_pos⟩
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro u hu
      have h1 : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
      simp only [pick, h1, ↓reduceDIte, Finset.mem_coe, resCols, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (Classical.choose_spec h1).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u₁.1 c = some w :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hu₁)).2
      have h2 : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u₂.1 c = some w :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 hu₂)).2
      simp only [pick, h1, h2, ↓reduceDIte] at heq
      set c₁ := Classical.choose h1
      have hrh1 : s.realHead u₁.1 c₁ = some w := (Classical.choose_spec h1).2
      have hrh2 : s.realHead u₂.1 c₁ = some w := heq ▸ (Classical.choose_spec h2).2
      rcases (realHead_eq_some_iff s u₁.1 w c₁).1 hrh1 with ⟨hadj₁, hφ₁⟩
      rcases (realHead_eq_some_iff s u₂.1 w c₁).1 hrh2 with ⟨hadj₂, hφ₂⟩
      apply Subtype.ext
      by_contra hne
      have he_ne : (⟨s(u₁.1, w), s.G.mem_edgeSet.2 hadj₁⟩ : s.G.edgeSet) ≠
          ⟨s(u₂.1, w), s.G.mem_edgeSet.2 hadj₂⟩ := by
        intro h
        have hs := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hne h1'
        · exact s.G.loopless.irrefl w (h1' ▸ hadj₁)
      exact s.hφ_ext _ _ he_ne ⟨w, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩ c₁ hφ₁ hφ₂
  exact hsum_le.trans (hUall_le.trans hresCols_card.le)

lemma mem_ballH_of_le_earlyRadius {r : ℕ} (hr : r ≤ earlyRadius p + 1) (e : Fin s.numEarly) :
    ballH s r e ⊆ ballH s (earlyRadius p + 1) e :=
  ballH_mono s hr e

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have hinter : 0 ≤ ∑ x ∈ A ∩ B, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left B (Finset.mem_inter.1 hx).1)
  linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (A := t a) (B := s.biUnion t) (f := f) fun x _ => hf x
    linarith

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P]
    [DecidablePred fun a : α => P (.inl a)] [DecidablePred fun b : β => P (.inr b)] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a : α => P (.inl a)).card +
      (Finset.univ.filter fun b : β => P (.inr b)).card := by
  have heq : Finset.univ.filter P =
      ((Finset.univ.filter fun a : α => P (.inl a)).image Sum.inl) ∪
      ((Finset.univ.filter fun b : β => P (.inr b)).image Sum.inr) := by
    ext z; cases z <;> simp
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  · rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.1 hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 hz2 with ⟨_, _, h⟩; cases h

private lemma card_filter_fst {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → Prop) [DecidablePred Q] [DecidablePred fun ab : α × β => Q ab.1] :
    (Finset.univ.filter fun ab : α × β => Q ab.1).card =
      (Finset.univ.filter Q).card * Fintype.card β := by
  have heq : (Finset.univ.filter fun ab : α × β => Q ab.1) =
      (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩; simp
  rw [heq, Finset.card_product, Finset.card_univ]

end Helpers

/-! ### 2. The 13 Bad-Event Families and Dependency Degree Bound -/

section BadEvents

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)

/-- Finite index type for all 13 early-phase bad-event families. -/
abbrev EarlyBadIdx {p : TCC4Params} (s : SiteSetup p) : Type :=
  (Fin s.numBlocks × Fin (p.mainN s.q)) ⊕
  (s.Site × Fin p.B) ⊕
  (Fin s.N × Fin p.B) ⊕
  (Fin s.numBlocks × Fin p.B) ⊕
  (s.Site × Fin p.B) ⊕
  (Fin s.N × Fin p.B) ⊕
  (Fin s.numBlocks × Fin p.B) ⊕
  s.Site ⊕
  Fin s.N ⊕
  Fin s.numBlocks ⊕
  (Fin s.numBlocks × Fin p.B × Fin (p.mainN s.q)) ⊕
  (Fin s.numBlocks × Fin p.B) ⊕
  (Fin s.numBlocks × Fin p.B)

/-- Uniform ball radius covering all stage-based early events (`2 * B + 2`). -/
noncomputable def earlyBallR (p : TCC4Params) : ℕ := earlyRadius p + 1

/-- Coordinate support of each bad event in `EarlyBadIdx s`. -/
noncomputable def earlyBadSupp (j : EarlyBadIdx s) : Finset (Fin s.numEarly) := by
  classical
  let R := earlyBallR p
  match j with
  | .inl (i, _) => exact blockEarlySupp s i
  | .inr (.inl (x, t)) =>
      exact (Finset.univ.filter fun e : Fin s.numEarly =>
        s.H.Adj x (.inr e) ∧ st.earlyStage e = t).biUnion (ballH s R)
  | .inr (.inr (.inl (w, t))) =>
      exact ((resHeadEarlySupp s w).filter fun e => st.earlyStage e = t).biUnion (ballH s R)
  | .inr (.inr (.inr (.inl (i, t)))) =>
      exact (blockStageEarly s st i t).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inl (x, t))))) =>
      exact (Finset.univ.filter fun e : Fin s.numEarly =>
        s.H.Adj x (.inr e) ∧ st.earlyStage e = t).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inr (.inl (w, t)))))) =>
      exact ((resHeadEarlySupp s w).filter fun e => st.earlyStage e = t).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))) =>
      exact (blockStageEarly s st i t).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) =>
      exact (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).biUnion (prefSupp s)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))))) =>
      exact (resHeadEarlySupp s w).biUnion (prefSupp s)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) =>
      exact (blockEarlySupp s i).biUnion (prefSupp s)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, _, _))))))))))) =>
      exact (blockEarlySupp s i).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, _)))))))))))) =>
      exact (blockEarlySupp s i).biUnion (ballH s R)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, _)))))))))))) =>
      exact (blockEarlySupp s i).biUnion (ballH s R)

/-- The 13 bad events on `EarlySpace s`. -/
def earlyBadEvent (hh : p.hstar ≤ p.mainN s.q) (j : EarlyBadIdx s) : Set (EarlySpace s) :=
  match j with
  | .inl (i, c) =>
      {ω | s.cutRatio i < TCC4Params.κ ∧
        TCC4Params.b < ∑ e ∈ tinyEarly s i,
          if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0}
  | .inr (.inl (x, t)) =>
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t
      {ω | (1 : ℝ) / 1000 * p.η * (S.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyFailMenu s st hh ω e then (1 : ℝ) else 0}
  | .inr (.inr (.inl (w, t))) =>
      let S := (resHeadEarlySupp s w).filter fun e => st.earlyStage e = t
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      {ω | (1 : ℝ) / 1000 * p.η * W + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyFailMenu s st hh ω e then (earlyResCard s w e : ℝ) / 2 else 0}
  | .inr (.inr (.inr (.inl (i, t)))) =>
      let S := blockStageEarly s st i t
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      {ω | (1 : ℝ) / 1000 * p.η * W + (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyFailMenu s st hh ω e then s.blockWeight i (.inr e) else 0}
  | .inr (.inr (.inr (.inr (.inl (x, t))))) =>
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t
      {ω | (4 : ℝ) / 10000 * p.η * (S.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyCollided s st ω e then (1 : ℝ) else 0}
  | .inr (.inr (.inr (.inr (.inr (.inl (w, t)))))) =>
      let S := (resHeadEarlySupp s w).filter fun e => st.earlyStage e = t
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      {ω | (4 : ℝ) / 10000 * p.η * W + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyCollided s st ω e then (earlyResCard s w e : ℝ) / 2 else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))) =>
      let S := blockStageEarly s st i t
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      {ω | (4 : ℝ) / 10000 * p.η * W + (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ) ≤
        ∑ e ∈ S, if earlyCollided s st ω e then s.blockWeight i (.inr e) else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) =>
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)
      {ω | (1 : ℝ) / 1000 * p.η * (S.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) ≤
        ∑ e ∈ S, if earlyFailPrefix s hh ω e then (1 : ℝ) else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))))) =>
      let S := resHeadEarlySupp s w
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      {ω | (1 : ℝ) / 1000 * p.η * W + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) ≤
        ∑ e ∈ S, if earlyFailPrefix s hh ω e then (earlyResCard s w e : ℝ) / 2 else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) =>
      let S := blockEarlySupp s i
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      {ω | (1 : ℝ) / 1000 * p.η * W + (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) ≤
        ∑ e ∈ S, if earlyFailPrefix s hh ω e then s.blockWeight i (.inr e) else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t, c))))))))))) =>
      {ω | TCC4Params.κ ≤ s.cutRatio i ∧
        (Real.log (s.q : ℝ)) ^ 2 ≤
          ∑ e ∈ blockStageEarly s st i t,
            if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t)))))))))))) =>
      let Xt := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
      {ω | TCC4Params.κ ≤ s.cutRatio i ∧
        Xt * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
          (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
        truncCrossSum s st ω i t}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, t)))))))))))) =>
      let Xt := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
      {ω | TCC4Params.κ ≤ s.cutRatio i ∧
        Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
        truncSameSum s st ω i t}

/-- Helper: a threshold event on a finite sum of indicator-weighted events depends on the union of their supports. -/
private lemma eventDependsOn_sum_ite {S : Finset (Fin s.numEarly)}
    {P : EarlySpace s → Fin s.numEarly → Prop} {w : Fin s.numEarly → ℝ}
    {supp : Fin s.numEarly → Finset (Fin s.numEarly)} {thr : ℝ}
    (hP : ∀ e ∈ S, EventDependsOn {ω | P ω e} (supp e)) :
    EventDependsOn {ω : EarlySpace s | thr ≤ ∑ e ∈ S, if P ω e then w e else 0} (S.biUnion supp) := by
  intro ω₁ ω₂ hagree
  simp only [Set.mem_ofPred_eq]
  have hsum : (∑ e ∈ S, if P ω₁ e then w e else 0) = ∑ e ∈ S, if P ω₂ e then w e else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hiff : P ω₁ e ↔ P ω₂ e :=
      hP e he ω₁ ω₂ fun z hz => hagree z (Finset.mem_biUnion.2 ⟨e, he, hz⟩)
    by_cases h : P ω₁ e
    · simp only [h, hiff.1 h, ↓reduceIte]
    · simp only [h, mt hiff.2 h, ↓reduceIte]
  rw [hsum]

/-- Every bad event depends only on its declared coordinate support. -/
lemma earlyBadEvent_dependsOn (hh : p.hstar ≤ p.mainN s.q) (j : EarlyBadIdx s) :
    EventDependsOn (earlyBadEvent s st hh j) (earlyBadSupp s st j) := by
  rcases j with ⟨i, c⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | x | w | i | ⟨i, t, c⟩ | ⟨i, t⟩ | ⟨i, t⟩
  · -- Type 1: tiny prefix
    intro ω₁ ω₂ hagree
    simp only [earlyBadEvent, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    have hsum : (∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω₁ e then s.blockWeight i (.inr e) else 0) =
        ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω₂ e then s.blockWeight i (.inr e) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have heB : e ∈ earlyBadSupp s st (.inl (i, c)) := (Finset.mem_filter.1 he).1
      rw [earlyMenu, earlyMenu, hagree e heB]
    rw [hsum]
  · -- Type 2: failMenu deg
    exact eventDependsOn_sum_ite s fun e _ =>
      eventDependsOn_mono (earlyFailMenu_dependsOn_ball s st hh e) (ballH_mono s (Nat.le_succ _) e)
  · -- Type 3: failMenu res
    exact eventDependsOn_sum_ite s fun e _ =>
      eventDependsOn_mono (earlyFailMenu_dependsOn_ball s st hh e) (ballH_mono s (Nat.le_succ _) e)
  · -- Type 4: failMenu blk
    exact eventDependsOn_sum_ite s fun e _ =>
      eventDependsOn_mono (earlyFailMenu_dependsOn_ball s st hh e) (ballH_mono s (Nat.le_succ _) e)
  · -- Type 5: collided deg
    exact eventDependsOn_sum_ite s fun e _ => earlyCollided_dependsOn_ball s st e
  · -- Type 6: collided res
    exact eventDependsOn_sum_ite s fun e _ => earlyCollided_dependsOn_ball s st e
  · -- Type 7: collided blk
    exact eventDependsOn_sum_ite s fun e _ => earlyCollided_dependsOn_ball s st e
  · -- Type 8: failPrefix deg
    exact eventDependsOn_sum_ite s fun e _ => earlyFailPrefix_dependsOn_prefSupp s hh e
  · -- Type 9: failPrefix res
    exact eventDependsOn_sum_ite s fun e _ => earlyFailPrefix_dependsOn_prefSupp s hh e
  · -- Type 10: failPrefix blk
    exact eventDependsOn_sum_ite s fun e _ => earlyFailPrefix_dependsOn_prefSupp s hh e
  · -- Type 11: largeCol
    intro ω₁ ω₂ hagree
    simp only [earlyBadEvent, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    have hsum : (∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω₁ e = c then s.blockWeight i (.inr e) else 0) =
        ∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω₂ e = c then s.blockWeight i (.inr e) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have heB : e ∈ blockEarlySupp s i := (Finset.mem_filter.1 he).1
      have hr : earlyRaw s st ω₁ e = earlyRaw s st ω₂ e :=
        earlyRaw_dependsOn_ball s st e ω₁ ω₂ fun z hz =>
          hagree z (Finset.mem_biUnion.2 ⟨e, heB, ballH_mono s (Nat.le_succ _) e hz⟩)
      rw [hr]
    rw [hsum]
  · -- Type 12: largeCross
    intro ω₁ ω₂ hagree
    simp only [earlyBadEvent, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    have heq : truncCrossSum s st ω₁ i t = truncCrossSum s st ω₂ i t := by
      unfold truncCrossSum
      refine Finset.sum_congr rfl fun e he => ?_
      have heB : e ∈ blockEarlySupp s i := (Finset.mem_filter.1 he).1
      have hr : earlyRaw s st ω₁ e = earlyRaw s st ω₂ e :=
        earlyRaw_dependsOn_ball s st e ω₁ ω₂ fun z hz =>
          hagree z (Finset.mem_biUnion.2 ⟨e, heB, ballH_mono s (Nat.le_succ _) e hz⟩)
      have hpm : prevColMass s st ω₁ i t (earlyRaw s st ω₁ e) =
          prevColMass s st ω₂ i t (earlyRaw s st ω₂ e) := by
        rw [hr]
        unfold prevColMass
        rw [add_right_inj]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e'
        simp only [Finset.mem_filter]
        refine and_congr_right fun he'B => and_congr_right fun _ => ?_
        have h2t : 2 * t.1 ≤ earlyBallR p := by
          unfold earlyBallR earlyRadius; have := t.2; omega
        have ht : earlyTent s st t.1 ω₁ e' = earlyTent s st t.1 ω₂ e' :=
          earlyTent_dependsOn_ball s st t.1 e' ω₁ ω₂ fun z hz =>
            hagree z (Finset.mem_biUnion.2 ⟨e', he'B, ballH_mono s h2t e' hz⟩)
        rw [ht]
      rw [hpm]
    rw [heq]
  · -- Type 13: largeSame
    intro ω₁ ω₂ hagree
    simp only [earlyBadEvent, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    have heq : truncSameSum s st ω₁ i t = truncSameSum s st ω₂ i t := by
      unfold truncSameSum
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun e he => ?_
      have heB : e ∈ blockEarlySupp s i := (Finset.mem_filter.1 he).1
      have hr : earlyRaw s st ω₁ e = earlyRaw s st ω₂ e :=
        earlyRaw_dependsOn_ball s st e ω₁ ω₂ fun z hz =>
          hagree z (Finset.mem_biUnion.2 ⟨e, heB, ballH_mono s (Nat.le_succ _) e hz⟩)
      rw [hr]
    rw [heq]

/-- Helper for biUnion cardinality bounds. -/
private lemma card_biUnion_ballH_le (T : Finset (Fin s.numEarly)) (r : ℕ) :
    (T.biUnion (ballH s r)).card ≤ T.card * (s.q + 1) ^ r := by
  calc
    (T.biUnion (ballH s r)).card ≤ ∑ e ∈ T, (ballH s r e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ T, (s.q + 1) ^ r := Finset.sum_le_sum fun e _ => ballH_card_le s r e
    _ = T.card * (s.q + 1) ^ r := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_biUnion_prefSupp_le (T : Finset (Fin s.numEarly)) :
    (T.biUnion (prefSupp s)).card ≤ T.card * (5 * s.q ^ 3) := by
  calc
    (T.biUnion (prefSupp s)).card ≤ ∑ e ∈ T, (prefSupp s e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ T, (5 * s.q ^ 3) := Finset.sum_le_sum fun e _ => prefSupp_card_le s e
    _ = T.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]

/-- Uniform support size bound across all 13 bad-event families: `≤ 10 * (q + 1)^(R + 5)`. -/
lemma earlyBadSupp_card_le (j : EarlyBadIdx s) :
    (earlyBadSupp s st j).card ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) := by
  have hq1 : 1 ≤ s.q + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hq_le : s.q ≤ s.q + 1 := Nat.le_succ s.q
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (s.q + 1) ^ a ≤ (s.q + 1) ^ b := fun h =>
    Nat.pow_le_pow_right hq1 h
  have hq_pow : ∀ k, s.q ^ k ≤ (s.q + 1) ^ k := fun k => Nat.pow_le_pow_left hq_le k
  have hdeg_e : ∀ (x : s.Site) (t : Fin p.B),
      (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t).card ≤ s.q := by
    intro x t
    have h1 : (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t).card ≤
        (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := by
      refine Finset.card_le_card_of_injOn Sum.inr ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he.1
      · intro _ _ _ _ h; exact Sum.inr.inj h
    exact h1.trans (H_deg_site_le_q s x)
  have hdeg_all : ∀ x : s.Site,
      (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).card ≤ s.q := by
    intro x
    have h1 : (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).card ≤
        (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := by
      refine Finset.card_le_card_of_injOn Sum.inr ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he
      · intro _ _ _ _ h; exact Sum.inr.inj h
    exact h1.trans (H_deg_site_le_q s x)
  have hblk_stage : ∀ i t, (blockStageEarly s st i t).card ≤ 2 * s.q ^ 2 := fun i t =>
    (Finset.card_filter_le _ _).trans (blockEarlySupp_card_le s i)
  have hres_stage : ∀ w t, ((resHeadEarlySupp s w).filter fun e => st.earlyStage e = t).card ≤ s.q :=
    fun w t => (Finset.card_filter_le _ _).trans (resHeadEarlySupp_card_le s w)
  have h1_bound : ∀ {T : Finset (Fin s.numEarly)}, T.card ≤ 2 * s.q ^ 2 →
      (T.biUnion (ballH s (earlyBallR p))).card ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) := by
    intro T hT
    calc
      (T.biUnion (ballH s (earlyBallR p))).card ≤ T.card * (s.q + 1) ^ earlyBallR p :=
        card_biUnion_ballH_le s T _
      _ ≤ (2 * (s.q + 1) ^ 2) * (s.q + 1) ^ earlyBallR p :=
        Nat.mul_le_mul_right _ (hT.trans (Nat.mul_le_mul_left 2 (hq_pow 2)))
      _ = 2 * (s.q + 1) ^ (earlyBallR p + 2) := by rw [pow_add]; ring
      _ ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) :=
        Nat.mul_le_mul (by norm_num) (hpow_mono (by omega))
  have hq_le_2q2 : s.q ≤ 2 * s.q ^ 2 := by
    have : s.q ≤ s.q * s.q := Nat.le_mul_self s.q
    nlinarith
  rcases j with ⟨i, c⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | x | w | i | ⟨i, t, c⟩ | ⟨i, t⟩ | ⟨i, t⟩
  · -- Type 1
    calc
      (blockEarlySupp s i).card ≤ 2 * s.q ^ 2 := blockEarlySupp_card_le s i
      _ ≤ 2 * (s.q + 1) ^ 2 := Nat.mul_le_mul_left 2 (hq_pow 2)
      _ ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) :=
        Nat.mul_le_mul (by norm_num) (hpow_mono (by omega))
  · exact h1_bound ((hdeg_e x t).trans hq_le_2q2)
  · exact h1_bound ((hres_stage w t).trans hq_le_2q2)
  · exact h1_bound (hblk_stage i t)
  · exact h1_bound ((hdeg_e x t).trans hq_le_2q2)
  · exact h1_bound ((hres_stage w t).trans hq_le_2q2)
  · exact h1_bound (hblk_stage i t)
  · -- Type 8
    calc
      ((Finset.univ.filter fun e => s.H.Adj x (.inr e)).biUnion (prefSupp s)).card
          ≤ s.q * (5 * s.q ^ 3) :=
        (card_biUnion_prefSupp_le s _).trans (Nat.mul_le_mul_right _ (hdeg_all x))
      _ = 5 * s.q ^ 4 := by ring
      _ ≤ 5 * (s.q + 1) ^ 4 := Nat.mul_le_mul_left 5 (hq_pow 4)
      _ ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) :=
        Nat.mul_le_mul (by norm_num) (hpow_mono (by omega))
  · -- Type 9
    calc
      ((resHeadEarlySupp s w).biUnion (prefSupp s)).card
          ≤ s.q * (5 * s.q ^ 3) :=
        (card_biUnion_prefSupp_le s _).trans (Nat.mul_le_mul_right _ (resHeadEarlySupp_card_le s w))
      _ = 5 * s.q ^ 4 := by ring
      _ ≤ 5 * (s.q + 1) ^ 4 := Nat.mul_le_mul_left 5 (hq_pow 4)
      _ ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) :=
        Nat.mul_le_mul (by norm_num) (hpow_mono (by omega))
  · -- Type 10
    calc
      ((blockEarlySupp s i).biUnion (prefSupp s)).card
          ≤ (2 * s.q ^ 2) * (5 * s.q ^ 3) :=
        (card_biUnion_prefSupp_le s _).trans (Nat.mul_le_mul_right _ (blockEarlySupp_card_le s i))
      _ = 10 * s.q ^ 5 := by ring
      _ ≤ 10 * (s.q + 1) ^ 5 := Nat.mul_le_mul_left 10 (hq_pow 5)
      _ ≤ 10 * (s.q + 1) ^ (earlyBallR p + 5) :=
        Nat.mul_le_mul_left 10 (hpow_mono (by omega))
  · exact h1_bound (blockEarlySupp_card_le s i)
  · exact h1_bound (blockEarlySupp_card_le s i)
  · exact h1_bound (blockEarlySupp_card_le s i)

private lemma card_filter_sum_le {α β : Type*} [Fintype α] [Fintype β]
    {P : α ⊕ β → Prop} [DecidablePred P] {a b : ℕ}
    (ha : (Finset.univ.filter fun x : α => P (.inl x)).card ≤ a)
    (hb : (Finset.univ.filter fun y : β => P (.inr y)).card ≤ b) :
    (Finset.univ.filter P).card ≤ a + b := by
  rw [card_filter_sum]
  exact Nat.add_le_add ha hb

private lemma card_filter_le_of_imp {α : Type*} [Fintype α]
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] {n : ℕ}
    (h : ∀ x, P x → Q x) (hn : (Finset.univ.filter Q).card ≤ n) :
    (Finset.univ.filter P).card ≤ n :=
  (Finset.card_le_card fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h x (Finset.mem_filter.1 hx).2⟩).trans hn

private lemma earlyBad_inc_branches (R : ℕ) (e₀ : Fin s.numEarly) :
    let M := p.B * (s.q + 1) ^ (R + 4)
    (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
      e₀ ∈ blockEarlySupp s ic.1).card ≤ 2 * M ∧
    (Finset.univ.filter fun xt : s.Site × Fin p.B =>
      e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly =>
        s.H.Adj xt.1 (.inr e) ∧ st.earlyStage e = xt.2).biUnion (ballH s R)).card ≤ M ∧
    (Finset.univ.filter fun wt : Fin s.N × Fin p.B =>
      e₀ ∈ ((resHeadEarlySupp s wt.1).filter fun e => st.earlyStage e = wt.2).biUnion (ballH s R)).card ≤ 2 * M ∧
    (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
      e₀ ∈ (blockStageEarly s st it.1 it.2).biUnion (ballH s R)).card ≤ 2 * M ∧
    (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
      e₀ ∈ (blockEarlySupp s it.1).biUnion (ballH s R)).card ≤ 2 * M ∧
    (Finset.univ.filter fun itc : Fin s.numBlocks × Fin p.B × Fin (p.mainN s.q) =>
      e₀ ∈ (blockEarlySupp s itc.1).biUnion (ballH s R)).card ≤ 2 * M ∧
    (Finset.univ.filter fun x : s.Site =>
      e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).biUnion (prefSupp s)).card ≤ 5 * M ∧
    (Finset.univ.filter fun w : Fin s.N =>
      e₀ ∈ (resHeadEarlySupp s w).biUnion (prefSupp s)).card ≤ 10 * M ∧
    (Finset.univ.filter fun i : Fin s.numBlocks =>
      e₀ ∈ (blockEarlySupp s i).biUnion (prefSupp s)).card ≤ 10 * M := by
  classical
  intro M
  have hB1 : 1 ≤ p.B := p.B_pos
  have hq1 : 1 ≤ s.q + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hq_le : s.q ≤ s.q + 1 := Nat.le_succ s.q
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (s.q + 1) ^ a ≤ (s.q + 1) ^ b := fun h =>
    Nat.pow_le_pow_right hq1 h
  have hq_pow : ∀ k, s.q ^ k ≤ (s.q + 1) ^ k := fun k => Nat.pow_le_pow_left hq_le k
  have hmain_le : p.mainN s.q ≤ s.q := Nat.sub_le s.q _
  -- Individual family incidence bounds
  -- (A) `x : s.Site` such that `∃ e ∈ ballH s R e₀, s.H.Adj x (.inr e)`
  have hSite_ball :
      (Finset.univ.filter fun x : s.Site =>
        ∃ e : Fin s.numEarly, s.H.Adj x (.inr e) ∧ e₀ ∈ ballH s R e).card ≤
        (s.q + 1) ^ (R + 1) := by
    have hsub : (Finset.univ.filter fun x : s.Site =>
        ∃ e : Fin s.numEarly, s.H.Adj x (.inr e) ∧ e₀ ∈ ballH s R e) ⊆
        (ballH s R e₀).biUnion fun e => Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨e, hadj, hball⟩
      exact Finset.mem_biUnion.2 ⟨e, (ballH_symm s R e e₀).1 hball, by simp [hadj.symm]⟩
    calc
      _ ≤ ((ballH s R e₀).biUnion fun e => Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ e ∈ ballH s R e₀, (Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ ballH s R e₀, s.q := Finset.sum_le_sum fun e _ => H_deg_early_le_q s e
      _ = (ballH s R e₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s.q + 1) ^ R * (s.q + 1) := Nat.mul_le_mul (ballH_card_le s R e₀) hq_le
      _ = (s.q + 1) ^ (R + 1) := (pow_succ _ _).symm
  -- (B) `w : Fin s.N` such that `∃ e ∈ resHeadEarlySupp s w, e₀ ∈ ballH s R e`
  have hHead_ball :
      (Finset.univ.filter fun w : Fin s.N =>
        ∃ e : Fin s.numEarly, e ∈ resHeadEarlySupp s w ∧ e₀ ∈ ballH s R e).card ≤
        2 * (s.q + 1) ^ (R + 1) := by
    have hsub : (Finset.univ.filter fun w : Fin s.N =>
        ∃ e : Fin s.numEarly, e ∈ resHeadEarlySupp s w ∧ e₀ ∈ ballH s R e) ⊆
        (ballH s R e₀).biUnion fun e => Finset.univ.filter fun w : Fin s.N => e ∈ resHeadEarlySupp s w := by
      intro w hw
      rcases (Finset.mem_filter.1 hw).2 with ⟨e, hres, hball⟩
      exact Finset.mem_biUnion.2 ⟨e, (ballH_symm s R e e₀).1 hball, by simp [hres]⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ ballH s R e₀, (Finset.univ.filter fun w : Fin s.N => e ∈ resHeadEarlySupp s w).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ ballH s R e₀, (2 * s.q) := Finset.sum_le_sum fun e _ => heads_touching_early_card_le s e
      _ = (ballH s R e₀).card * (2 * s.q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s.q + 1) ^ R * (2 * (s.q + 1)) := Nat.mul_le_mul (ballH_card_le s R e₀) (Nat.mul_le_mul_left 2 hq_le)
      _ = 2 * (s.q + 1) ^ (R + 1) := by rw [pow_succ]; ring
  -- (C) `i : Fin s.numBlocks` such that `∃ e ∈ blockEarlySupp s i, e₀ ∈ ballH s R e`
  have hBlk_ball :
      (Finset.univ.filter fun i : Fin s.numBlocks =>
        ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s i ∧ e₀ ∈ ballH s R e).card ≤
        2 * (s.q + 1) ^ (R + 1) := by
    have hsub : (Finset.univ.filter fun i : Fin s.numBlocks =>
        ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s i ∧ e₀ ∈ ballH s R e) ⊆
        (ballH s R e₀).biUnion fun e => Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i := by
      intro i hi
      rcases (Finset.mem_filter.1 hi).2 with ⟨e, hblk, hball⟩
      exact Finset.mem_biUnion.2 ⟨e, (ballH_symm s R e e₀).1 hball, by simp [hblk]⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ ballH s R e₀, (Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ ballH s R e₀, (2 * s.q) := Finset.sum_le_sum fun e _ => blocks_touching_early_card_le s e
      _ = (ballH s R e₀).card * (2 * s.q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s.q + 1) ^ R * (2 * (s.q + 1)) := Nat.mul_le_mul (ballH_card_le s R e₀) (Nat.mul_le_mul_left 2 hq_le)
      _ = 2 * (s.q + 1) ^ (R + 1) := by rw [pow_succ]; ring
  -- (D) `prefSupp` incidences for Site, Head, Block
  have hSite_pref :
      (Finset.univ.filter fun x : s.Site =>
        e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).biUnion (prefSupp s)).card ≤
        5 * (s.q + 1) ^ 4 := by
    have hsub : (Finset.univ.filter fun x : s.Site =>
        e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).biUnion (prefSupp s)) ⊆
        (prefSupp s e₀).biUnion fun e => Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x := by
      intro x hx
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hx).2 with ⟨e, he, hpe⟩
      exact Finset.mem_biUnion.2 ⟨e, (prefSupp_symm s e e₀).1 hpe, by simp [(Finset.mem_filter.1 he).2.symm]⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ prefSupp s e₀, (Finset.univ.filter fun x : s.Site => s.H.Adj (.inr e) x).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ prefSupp s e₀, s.q := Finset.sum_le_sum fun e _ => H_deg_early_le_q s e
      _ = (prefSupp s e₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right _ (prefSupp_card_le s e₀)
      _ = 5 * s.q ^ 4 := by ring
      _ ≤ 5 * (s.q + 1) ^ 4 := Nat.mul_le_mul_left 5 (hq_pow 4)
  have hHead_pref :
      (Finset.univ.filter fun w : Fin s.N => e₀ ∈ (resHeadEarlySupp s w).biUnion (prefSupp s)).card ≤
        10 * (s.q + 1) ^ 4 := by
    have hsub : (Finset.univ.filter fun w : Fin s.N => e₀ ∈ (resHeadEarlySupp s w).biUnion (prefSupp s)) ⊆
        (prefSupp s e₀).biUnion fun e => Finset.univ.filter fun w : Fin s.N => e ∈ resHeadEarlySupp s w := by
      intro w hw
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hw).2 with ⟨e, he, hpe⟩
      exact Finset.mem_biUnion.2 ⟨e, (prefSupp_symm s e e₀).1 hpe, by simp [he]⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ prefSupp s e₀, (Finset.univ.filter fun w : Fin s.N => e ∈ resHeadEarlySupp s w).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ prefSupp s e₀, (2 * s.q) := Finset.sum_le_sum fun e _ => heads_touching_early_card_le s e
      _ = (prefSupp s e₀).card * (2 * s.q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (5 * s.q ^ 3) * (2 * s.q) := Nat.mul_le_mul_right _ (prefSupp_card_le s e₀)
      _ = 10 * s.q ^ 4 := by ring
      _ ≤ 10 * (s.q + 1) ^ 4 := Nat.mul_le_mul_left 10 (hq_pow 4)
  have hBlk_pref :
      (Finset.univ.filter fun i : Fin s.numBlocks => e₀ ∈ (blockEarlySupp s i).biUnion (prefSupp s)).card ≤
        10 * (s.q + 1) ^ 4 := by
    have hsub : (Finset.univ.filter fun i : Fin s.numBlocks => e₀ ∈ (blockEarlySupp s i).biUnion (prefSupp s)) ⊆
        (prefSupp s e₀).biUnion fun e => Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i := by
      intro i hi
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hi).2 with ⟨e, he, hpe⟩
      exact Finset.mem_biUnion.2 ⟨e, (prefSupp_symm s e e₀).1 hpe, by simp [he]⟩
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ prefSupp s e₀, (Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ prefSupp s e₀, (2 * s.q) := Finset.sum_le_sum fun e _ => blocks_touching_early_card_le s e
      _ = (prefSupp s e₀).card * (2 * s.q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (5 * s.q ^ 3) * (2 * s.q) := Nat.mul_le_mul_right _ (prefSupp_card_le s e₀)
      _ = 10 * s.q ^ 4 := by ring
      _ ≤ 10 * (s.q + 1) ^ 4 := Nat.mul_le_mul_left 10 (hq_pow 4)
  -- Now bound each of the 13 branches!
  have hb1 : (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
      e₀ ∈ blockEarlySupp s ic.1).card ≤ 2 * p.B * (s.q + 1) ^ (R + 4) := by
    rw [card_filter_fst (β := Fin (p.mainN s.q)) (fun i : Fin s.numBlocks => e₀ ∈ blockEarlySupp s i),
      Fintype.card_fin]
    calc
      _ ≤ (2 * s.q) * s.q := Nat.mul_le_mul (blocks_touching_early_card_le s e₀) hmain_le
      _ = 2 * 1 * s.q ^ 2 := by ring
      _ ≤ 2 * p.B * (s.q + 1) ^ (R + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB1) ((hq_pow 2).trans (hpow_mono (by omega)))
  have hb_site : (Finset.univ.filter fun xt : s.Site × Fin p.B =>
      e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly =>
        s.H.Adj xt.1 (.inr e) ∧ st.earlyStage e = xt.2).biUnion (ballH s R)).card ≤
      p.B * (s.q + 1) ^ (R + 4) := by
    have hsub : (Finset.univ.filter fun xt : s.Site × Fin p.B =>
        e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly =>
          s.H.Adj xt.1 (.inr e) ∧ st.earlyStage e = xt.2).biUnion (ballH s R)) ⊆
        Finset.univ.filter fun xt : s.Site × Fin p.B =>
          ∃ e : Fin s.numEarly, s.H.Adj xt.1 (.inr e) ∧ e₀ ∈ ballH s R e := by
      intro ⟨x, t⟩ hxt
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hxt).2 with ⟨e, he, hball⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, (Finset.mem_filter.1 he).2.1, hball⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_fst (β := Fin p.B)
      (fun x : s.Site => ∃ e : Fin s.numEarly, s.H.Adj x (.inr e) ∧ e₀ ∈ ballH s R e),
      Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left p.B (hSite_ball.trans (hpow_mono (by omega)))
  have hb_head : (Finset.univ.filter fun wt : Fin s.N × Fin p.B =>
      e₀ ∈ ((resHeadEarlySupp s wt.1).filter fun e => st.earlyStage e = wt.2).biUnion (ballH s R)).card ≤
      2 * p.B * (s.q + 1) ^ (R + 4) := by
    have hsub : (Finset.univ.filter fun wt : Fin s.N × Fin p.B =>
        e₀ ∈ ((resHeadEarlySupp s wt.1).filter fun e => st.earlyStage e = wt.2).biUnion (ballH s R)) ⊆
        Finset.univ.filter fun wt : Fin s.N × Fin p.B =>
          ∃ e : Fin s.numEarly, e ∈ resHeadEarlySupp s wt.1 ∧ e₀ ∈ ballH s R e := by
      intro ⟨w, t⟩ hwt
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hwt).2 with ⟨e, he, hball⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, (Finset.mem_filter.1 he).1, hball⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_fst (β := Fin p.B)
      (fun w : Fin s.N => ∃ e : Fin s.numEarly, e ∈ resHeadEarlySupp s w ∧ e₀ ∈ ballH s R e),
      Fintype.card_fin]
    calc
      _ ≤ (2 * (s.q + 1) ^ (R + 1)) * p.B := Nat.mul_le_mul_right _ hHead_ball
      _ = 2 * p.B * (s.q + 1) ^ (R + 1) := by ring
      _ ≤ 2 * p.B * (s.q + 1) ^ (R + 4) := Nat.mul_le_mul_left _ (hpow_mono (by omega))
  have hb_blk : (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
      e₀ ∈ (blockStageEarly s st it.1 it.2).biUnion (ballH s R)).card ≤
      2 * p.B * (s.q + 1) ^ (R + 4) := by
    have hsub : (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
        e₀ ∈ (blockStageEarly s st it.1 it.2).biUnion (ballH s R)) ⊆
        Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
          ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s it.1 ∧ e₀ ∈ ballH s R e := by
      intro ⟨i, t⟩ hit
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hit).2 with ⟨e, he, hball⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, (Finset.mem_filter.1 he).1, hball⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_fst (β := Fin p.B)
      (fun i : Fin s.numBlocks => ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s i ∧ e₀ ∈ ballH s R e),
      Fintype.card_fin]
    calc
      _ ≤ (2 * (s.q + 1) ^ (R + 1)) * p.B := Nat.mul_le_mul_right _ hBlk_ball
      _ = 2 * p.B * (s.q + 1) ^ (R + 1) := by ring
      _ ≤ 2 * p.B * (s.q + 1) ^ (R + 4) := Nat.mul_le_mul_left _ (hpow_mono (by omega))
  have hb_blk_full : (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
      e₀ ∈ (blockEarlySupp s it.1).biUnion (ballH s R)).card ≤
      2 * p.B * (s.q + 1) ^ (R + 4) := by
    have hsub : (Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
        e₀ ∈ (blockEarlySupp s it.1).biUnion (ballH s R)) ⊆
        Finset.univ.filter fun it : Fin s.numBlocks × Fin p.B =>
          ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s it.1 ∧ e₀ ∈ ballH s R e := by
      intro ⟨i, t⟩ hit
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hit).2 with ⟨e, he, hball⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, hball⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_fst (β := Fin p.B)
      (fun i : Fin s.numBlocks => ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s i ∧ e₀ ∈ ballH s R e),
      Fintype.card_fin]
    calc
      _ ≤ (2 * (s.q + 1) ^ (R + 1)) * p.B := Nat.mul_le_mul_right _ hBlk_ball
      _ = 2 * p.B * (s.q + 1) ^ (R + 1) := by ring
      _ ≤ 2 * p.B * (s.q + 1) ^ (R + 4) := Nat.mul_le_mul_left _ (hpow_mono (by omega))
  have hb_col : (Finset.univ.filter fun itc : Fin s.numBlocks × Fin p.B × Fin (p.mainN s.q) =>
      e₀ ∈ (blockEarlySupp s itc.1).biUnion (ballH s R)).card ≤
      2 * p.B * (s.q + 1) ^ (R + 4) := by
    have hsub : (Finset.univ.filter fun itc : Fin s.numBlocks × Fin p.B × Fin (p.mainN s.q) =>
        e₀ ∈ (blockEarlySupp s itc.1).biUnion (ballH s R)) ⊆
        Finset.univ.filter fun itc : Fin s.numBlocks × Fin p.B × Fin (p.mainN s.q) =>
          ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s itc.1 ∧ e₀ ∈ ballH s R e := by
      intro ⟨i, t, c⟩ hitc
      rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hitc).2 with ⟨e, he, hball⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, hball⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_fst (β := Fin p.B × Fin (p.mainN s.q))
      (fun i : Fin s.numBlocks => ∃ e : Fin s.numEarly, e ∈ blockEarlySupp s i ∧ e₀ ∈ ballH s R e),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ (2 * (s.q + 1) ^ (R + 1)) * (p.B * (s.q + 1)) :=
        Nat.mul_le_mul hBlk_ball (Nat.mul_le_mul_left p.B (hmain_le.trans hq_le))
      _ = 2 * p.B * (s.q + 1) ^ (R + 2) := by rw [pow_succ]; ring
      _ ≤ 2 * p.B * (s.q + 1) ^ (R + 4) := Nat.mul_le_mul_left _ (hpow_mono (by omega))
  have hb8 : (Finset.univ.filter fun x : s.Site =>
      e₀ ∈ (Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)).biUnion (prefSupp s)).card ≤
      5 * p.B * (s.q + 1) ^ (R + 4) := by
    calc
      _ ≤ 5 * 1 * (s.q + 1) ^ 4 := by simpa using hSite_pref
      _ ≤ 5 * p.B * (s.q + 1) ^ (R + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 5 hB1) (hpow_mono (by omega))
  have hb9 : (Finset.univ.filter fun w : Fin s.N =>
      e₀ ∈ (resHeadEarlySupp s w).biUnion (prefSupp s)).card ≤
      10 * p.B * (s.q + 1) ^ (R + 4) := by
    calc
      _ ≤ 10 * 1 * (s.q + 1) ^ 4 := by simpa using hHead_pref
      _ ≤ 10 * p.B * (s.q + 1) ^ (R + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 hB1) (hpow_mono (by omega))
  have hb10 : (Finset.univ.filter fun i : Fin s.numBlocks =>
      e₀ ∈ (blockEarlySupp s i).biUnion (prefSupp s)).card ≤
      10 * p.B * (s.q + 1) ^ (R + 4) := by
    calc
      _ ≤ 10 * 1 * (s.q + 1) ^ 4 := by simpa using hBlk_pref
      _ ≤ 10 * p.B * (s.q + 1) ^ (R + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 hB1) (hpow_mono (by omega))
  have hM2 : 2 * p.B * (s.q + 1) ^ (R + 4) = 2 * M := by dsimp [M]; ring
  have hM5 : 5 * p.B * (s.q + 1) ^ (R + 4) = 5 * M := by dsimp [M]; ring
  have hM10 : 10 * p.B * (s.q + 1) ^ (R + 4) = 10 * M := by dsimp [M]; ring
  rw [hM2] at hb1 hb_head hb_blk hb_blk_full hb_col
  rw [hM5] at hb8
  rw [hM10] at hb9 hb10
  exact ⟨hb1, hb_site, hb_head, hb_blk, hb_blk_full, hb_col, hb8, hb9, hb10⟩

/-- Uniform coordinate-incidence bound: each `e₀` lies in `≤ 50 * B * (q + 1)^(R + 4)` bad-event supports. -/
lemma earlyBad_inc_card_le (e₀ : Fin s.numEarly) :
    (Finset.univ.filter fun j : EarlyBadIdx s => e₀ ∈ earlyBadSupp s st j).card ≤
      50 * p.B * (s.q + 1) ^ (earlyBallR p + 4) := by
  classical
  obtain ⟨hb1, hb_site, hb_head, hb_blk, hb_blk_full, hb_col, hb8, hb9, hb10⟩ :=
    earlyBad_inc_branches s st (earlyBallR p) e₀
  set M := p.B * (s.q + 1) ^ (earlyBallR p + 4)
  have h13 : (Finset.univ.filter fun j : EarlyBadIdx s => e₀ ∈ earlyBadSupp s st j).card ≤
      2 * M + (M + (2 * M + (2 * M + (M + (2 * M + (2 * M + (5 * M + (10 * M + (10 * M +
        (2 * M + (2 * M + 2 * M))))))))))) := by
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb1) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_site) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_head) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_blk) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_site) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_head) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_blk) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb8) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb9) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb10) ?_
    refine card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_col) ?_
    exact card_filter_sum_le (card_filter_le_of_imp (fun _ h => h) hb_blk_full)
      (card_filter_le_of_imp (fun _ h => h) hb_blk_full)
  refine h13.trans ?_
  have h50 : 50 * p.B * (s.q + 1) ^ (earlyBallR p + 4) = 50 * M := by dsimp [M]; ring
  rw [h50]
  omega

/-- Uniform dependency degree bound for Symmetric LLL: `D_dep = 500 * B * (q + 1)^(2R + 9)`. -/
lemma earlyBad_deg_le (j : EarlyBadIdx s) :
    (Finset.univ.filter fun j' : EarlyBadIdx s =>
      j' ≠ j ∧ ¬ Disjoint (earlyBadSupp s st j) (earlyBadSupp s st j')).card ≤
    500 * p.B * (s.q + 1) ^ (2 * earlyBallR p + 9) := by
  classical
  have hsub : (Finset.univ.filter fun j' : EarlyBadIdx s =>
      j' ≠ j ∧ ¬ Disjoint (earlyBadSupp s st j) (earlyBadSupp s st j')) ⊆
      (earlyBadSupp s st j).biUnion fun e₀ =>
        Finset.univ.filter fun j' : EarlyBadIdx s => e₀ ∈ earlyBadSupp s st j' := by
    intro j' hj'
    have hnd := (Finset.mem_filter.1 hj').2.2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨e₀, he1, he2⟩
    exact Finset.mem_biUnion.2 ⟨e₀, he1, Finset.mem_filter.2 ⟨Finset.mem_univ _, he2⟩⟩
  calc
    _ ≤ ((earlyBadSupp s st j).biUnion fun e₀ =>
          Finset.univ.filter fun j' : EarlyBadIdx s => e₀ ∈ earlyBadSupp s st j').card :=
      Finset.card_le_card hsub
    _ ≤ ∑ e₀ ∈ earlyBadSupp s st j,
          (Finset.univ.filter fun j' : EarlyBadIdx s => e₀ ∈ earlyBadSupp s st j').card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _e₀ ∈ earlyBadSupp s st j, (50 * p.B * (s.q + 1) ^ (earlyBallR p + 4)) :=
      Finset.sum_le_sum fun e₀ _ => earlyBad_inc_card_le s st e₀
    _ = (earlyBadSupp s st j).card * (50 * p.B * (s.q + 1) ^ (earlyBallR p + 4)) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (10 * (s.q + 1) ^ (earlyBallR p + 5)) * (50 * p.B * (s.q + 1) ^ (earlyBallR p + 4)) :=
      Nat.mul_le_mul_right _ (earlyBadSupp_card_le s st j)
    _ = 500 * p.B * (s.q + 1) ^ (2 * earlyBallR p + 9) := by
      have hexp : (s.q + 1) ^ (earlyBallR p + 5) * (s.q + 1) ^ (earlyBallR p + 4) =
          (s.q + 1) ^ (2 * earlyBallR p + 9) := by
        rw [← pow_add]; congr 1; omega
      calc
        10 * (s.q + 1) ^ (earlyBallR p + 5) * (50 * p.B * (s.q + 1) ^ (earlyBallR p + 4))
            = 500 * p.B * ((s.q + 1) ^ (earlyBallR p + 5) * (s.q + 1) ^ (earlyBallR p + 4)) := by ring
        _ = 500 * p.B * (s.q + 1) ^ (2 * earlyBallR p + 9) := by rw [hexp]

end BadEvents

/-! ### 3. Symmetric LLL Existence of a Good Early Configuration -/

/-- For `d ≥ d₀(p)`, Symmetric LLL guarantees a configuration `ω : EarlySpace s` avoiding
all 13 bad-event families simultaneously. -/
theorem early_lll_exists (hLoc : LocalConcentrationStmt) (hExp : ExpJointTailStmt)
    (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d →
      ∀ st : OrdinaryStageState s p.B,
        ∃ (_ : 0 < p.mainN s.q) (hh : p.hstar ≤ p.mainN s.q),
          2 ≤ Real.log (s.q : ℝ) ∧
          (p.B : ℝ) ≤ Real.log (s.q : ℝ) ∧
          (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ) ∧
          ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤
            (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ ∧
          p.B ≤ p.mainN s.q ∧
          ∃ ω : EarlySpace s, ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j := by
  let Kdep : ℕ := 2 * earlyBallR p + 9
  obtain ⟨m, hm_ge⟩ : ∃ m : ℕ, Kdep + 1 ≤ 2 ^ m :=
    ⟨Kdep + 2, by have hlt : Kdep + 2 < 2 ^ (Kdep + 2) := Nat.lt_two_pow_self; omega⟩
  obtain ⟨Ccol, hCcol, hColTail⟩ := early_collided_weighted_tail hLoc m
  obtain ⟨Cpref, hCpref, hPrefTail⟩ := early_failPrefix_weighted_tail hLoc hExp m
  obtain ⟨Csame, hCsame, hSameTail⟩ := early_large_same_tail hLoc m
  -- Target LLL constant: `ε_lll = (e * 501 * B * 2^Kdep)⁻¹`
  let ε : ℝ := (Real.exp 1 * 501 * (p.B : ℝ) * (2 : ℝ) ^ Kdep)⁻¹
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hε_pos : 0 < ε := by positivity [Real.exp_pos 1]
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have hκ_pos : (0 : ℝ) < TCC4Params.κ := by unfold TCC4Params.κ; norm_num
  have hmin_pos : 0 < min p.r TCC4Params.κ := lt_min p.r_pos hκ_pos
  -- Common linear deviation floor `c_dev > 0` for collided / failPrefix / failMenu
  let c_dev : ℝ := min ((99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ))
    ((1 : ℝ) / 1000 * p.η * TCC4Params.κ / (p.B : ℝ))
  have hcdev_pos : 0 < c_dev := by
    have h1 : 0 < (99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ) := by positivity [p.η_pos, p.r_pos]
    have h2 : 0 < (1 : ℝ) / 1000 * p.η * TCC4Params.κ / (p.B : ℝ) := by positivity [p.η_pos]
    exact lt_min h1 h2
  -- Thresholds from `ParamBounds`
  obtain ⟨N_log, hN_log⟩ := exists_log_ge (max 2 (max (p.B : ℝ)
    (max (10000 / p.η) (((p.B + 1 : ℕ) : ℝ) / ((1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ)))))
  obtain ⟨N_rq, hN_rq⟩ := exists_rq_ge_99 p
  -- Type 1 (tiny): `(1/2)^(b * log^2 q) = exp(-(b * log 2) * log^2 q)`
  obtain ⟨N_tiny, hN_tiny⟩ := exists_pow_mul_exp_neg_log_sq_le Kdep
    (mul_pos hb_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hε_pos
  -- Types 2, 3, 4 (failMenu): `exp(-(c_dev^2 / 2) * q)`
  obtain ⟨N_menu, hN_menu⟩ := exists_pow_mul_exp_neg_lin_le Kdep
    (div_pos (sq_pos_of_pos hcdev_pos) (by norm_num : (0 : ℝ) < 2)) hε_pos
  -- Types 5, 6, 7 (collided): `Ccol * (27 / c_dev^2)^(2^m) / q ≤ ε`
  let N_col : ℕ := Nat.ceil (Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε) + 1
  -- Types 8, 9, 10 (failPrefix): `Cpref * (8 / c_dev^2)^(2^m) * ((log q)^(12 * 2^m) / q) ≤ ε`
  obtain ⟨N_pref, hN_pref⟩ := exists_log_pow_div_self_le (12 * 2 ^ m)
    (div_pos hε_pos (mul_pos hCpref (pow_pos (div_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hcdev_pos)) (2 ^ m))))
  -- Type 11 (largeCol): `exp(-(1/6) * log^2 q)`
  obtain ⟨N_lcol, hN_lcol⟩ := exists_pow_mul_exp_neg_log_sq_le Kdep (by norm_num : (0 : ℝ) < 1 / 6) hε_pos
  -- Type 12 (largeCross): `(log q)^14 / q ≤ 1 / 40` AND `q^Kdep * exp(-log^2 q) ≤ ε`
  obtain ⟨N_cr1, hN_cr1⟩ := exists_log_pow_div_self_le 14 (by norm_num : (0 : ℝ) < 1 / 40)
  obtain ⟨N_cr2, hN_cr2⟩ := exists_pow_mul_exp_neg_log_sq_le Kdep (by norm_num : (0 : ℝ) < 1) hε_pos
  -- Type 13 (largeSame): `Csame * 36^(2^m) * ((log q)^(6 * 2^m) / q) ≤ ε`
  obtain ⟨N_same, hN_same⟩ := exists_log_pow_div_self_le (6 * 2 ^ m)
    (div_pos hε_pos (mul_pos hCsame (pow_pos (by norm_num : (0 : ℝ) < 36) (2 ^ m))))
  let N_main : ℕ := 2 * (p.hstar + p.B + 1) + 4
  let d₀ : ℕ := max N_main (max N_log (max N_rq (max N_tiny (max N_menu
    (max N_col (max N_pref (max N_lcol (max N_cr1 (max N_cr2 N_same)))))))))
  refine ⟨d₀, fun s hd st => ?_⟩
  have hq_ge_d₀ : d₀ ≤ s.q := le_trans hd (by have := s.hq_lo; omega)
  have hq_main : N_main ≤ s.q := le_trans (le_max_left _ _) hq_ge_d₀
  have hr1 := le_trans (le_max_right _ _) hq_ge_d₀
  have hq_log : N_log ≤ s.q := le_trans (le_max_left _ _) hr1
  have hr2 := le_trans (le_max_right _ _) hr1
  have hq_rq : N_rq ≤ s.q := le_trans (le_max_left _ _) hr2
  have hr3 := le_trans (le_max_right _ _) hr2
  have hq_tiny : N_tiny ≤ s.q := le_trans (le_max_left _ _) hr3
  have hr4 := le_trans (le_max_right _ _) hr3
  have hq_menu : N_menu ≤ s.q := le_trans (le_max_left _ _) hr4
  have hr5 := le_trans (le_max_right _ _) hr4
  have hq_col : N_col ≤ s.q := le_trans (le_max_left _ _) hr5
  have hr6 := le_trans (le_max_right _ _) hr5
  have hq_pref : N_pref ≤ s.q := le_trans (le_max_left _ _) hr6
  have hr7 := le_trans (le_max_right _ _) hr6
  have hq_lcol : N_lcol ≤ s.q := le_trans (le_max_left _ _) hr7
  have hr8 := le_trans (le_max_right _ _) hr7
  have hq_cr1 : N_cr1 ≤ s.q := le_trans (le_max_left _ _) hr8
  have hr9 := le_trans (le_max_right _ _) hr8
  have hq_cr2 : N_cr2 ≤ s.q := le_trans (le_max_left _ _) hr9
  have hq_same : N_same ≤ s.q := le_trans (le_max_right _ _) hr9
  have hq_pos_nat : 0 < s.q := by have := s.hq_lo; have := s.hd_pos; omega
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hq_ge_1 : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq_pos_nat
  -- Basic `mainN` and `log` inequalities
  have hn_ge_half : (1 : ℝ) / 2 * (s.q : ℝ) ≤ (p.mainN s.q : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [p.r_lt_half] : (1 : ℝ) / 2 ≤ 1 - p.r) hq_pos.le).trans
      (mainN_ge p s.q)
  have hh : p.hstar ≤ p.mainN s.q := by
    have h1 : (p.hstar : ℝ) ≤ (p.mainN s.q : ℝ) := by
      have : (2 * (p.hstar + p.B + 1) : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 2 * (p.hstar + p.B + 1) ≤ s.q)
      linarith only [this, hn_ge_half, hB_pos]
    exact_mod_cast h1
  have hB_le_n : p.B ≤ p.mainN s.q := by
    have h1 : (p.B : ℝ) ≤ (p.mainN s.q : ℝ) := by
      have : (2 * (p.hstar + p.B + 1) : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 2 * (p.hstar + p.B + 1) ≤ s.q)
      have hh0 : (0 : ℝ) ≤ (p.hstar : ℝ) := Nat.cast_nonneg _
      linarith only [this, hn_ge_half, hh0]
    exact_mod_cast h1
  have hn_pos : 0 < p.mainN s.q := lt_of_lt_of_le p.hstar_pos hh
  have hlog_all := hN_log s.q hq_log
  have hlog2 : 2 ≤ Real.log (s.q : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlogB : (p.B : ℝ) ≤ Real.log (s.q : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_all
  have hlog_col_rate : 10000 / p.η ≤ Real.log (s.q : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_all
  have hlog_err : ((p.B + 1 : ℕ) : ℝ) / ((1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ) ≤ Real.log (s.q : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_all
  have hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ) := hN_rq s.q hq_rq
  have herr_ratio : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ := by
    have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith only [hlog2]
    rw [div_le_iff₀ hlog_pos]
    rw [div_le_iff₀ (by positivity [p.η_pos])] at hlog_err
    linarith only [hlog_err]
  have hrate : (p.D_e / (p.B : ℝ) + 1 / Real.log (s.q : ℝ)) / ((599985 : ℝ) / 1000000) ≤
      (4 : ℝ) / 10000 * p.η := by
    have h1 := early_collision_rate_lt p
    have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith only [hlog2]
    have h2 : 1 / Real.log (s.q : ℝ) ≤ p.η / 10000 := by
      rw [div_le_iff₀ hlog_pos]
      rw [div_le_iff₀ p.η_pos] at hlog_col_rate
      linarith only [hlog_col_rate]
    have h3 : p.D_e / (p.B : ℝ) / ((599985 : ℝ) / 1000000) ≤ (1 : ℝ) / 10000 * p.η := by
      have hde_nn : 0 ≤ p.D_e := (D_e_pos p).le
      have : p.D_e / (p.B : ℝ) / ((599985 : ℝ) / 1000000) ≤ p.D_e / ((59998 : ℝ) / 100000) / (p.B : ℝ) := by
        rw [div_div, div_div, mul_comm ((59998 : ℝ) / 100000) (p.B : ℝ)]
        exact div_le_div_of_nonneg_left hde_nn (by positivity) (by nlinarith only [hB_pos])
      linarith only [this, h1]
    have h4 : (1 / Real.log (s.q : ℝ)) / ((599985 : ℝ) / 1000000) ≤ (3 : ℝ) / 10000 * p.η := by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [h2, p.η_pos]
    rw [add_div]
    linarith only [h3, h4]
  -- Uniform probability bound `p_fail := ε / (s.q : ℝ) ^ Kdep`
  let pfail : ℝ := ε / (s.q : ℝ) ^ Kdep
  have hprob : ∀ j : EarlyBadIdx s, (earlyDist s).probOf (earlyBadEvent s st hh j) ≤ pfail := by
    -- Helper: reduce Chernoff `exp(-Δ^2 / (2 * 0.001 η W + Δ)) ≤ pfail` when `W ≤ q` and `c_dev * q ≤ Δ ≤ q`
    have hChernoff_le : ∀ {W Δ : ℝ}, 0 ≤ W → W ≤ (s.q : ℝ) → c_dev * (s.q : ℝ) ≤ Δ → Δ ≤ (s.q : ℝ) →
        Real.exp (- Δ ^ 2 / (2 * ((1 : ℝ) / 1000 * p.η * W) + Δ)) ≤ pfail := by
      intro W Δ hW0 hWq hΔ_lo hΔ_hi
      have hden_pos : 0 < 2 * ((1 : ℝ) / 1000 * p.η * W) + Δ := by
        have h1 : 0 ≤ (1 : ℝ) / 1000 * p.η * W := by positivity [p.η_pos]
        have h2 : 0 < Δ := lt_of_lt_of_le (mul_pos hcdev_pos hq_pos) hΔ_lo
        linarith only [h1, h2]
      have hden_le : 2 * ((1 : ℝ) / 1000 * p.η * W) + Δ ≤ 2 * (s.q : ℝ) := by
        have hη := η_le p
        nlinarith only [hη, hW0, hWq, hΔ_hi, p.η_pos]
      have hexp_le : Real.exp (- Δ ^ 2 / (2 * ((1 : ℝ) / 1000 * p.η * W) + Δ)) ≤
          Real.exp (- (c_dev ^ 2 / 2) * (s.q : ℝ)) := by
        apply Real.exp_le_exp.2
        have hstep : (c_dev ^ 2 / 2) * (s.q : ℝ) ≤ Δ ^ 2 / (2 * ((1 : ℝ) / 1000 * p.η * W) + Δ) := by
          rw [le_div_iff₀ hden_pos]
          have hsq : (c_dev * (s.q : ℝ)) ^ 2 ≤ Δ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hΔ_lo 2
          calc
            (c_dev ^ 2 / 2) * (s.q : ℝ) * (2 * ((1 : ℝ) / 1000 * p.η * W) + Δ)
                ≤ (c_dev ^ 2 / 2) * (s.q : ℝ) * (2 * (s.q : ℝ)) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
            _ = (c_dev * (s.q : ℝ)) ^ 2 := by ring
            _ ≤ Δ ^ 2 := hsq
        rw [neg_div]
        linarith only [hstep]
      have hqK := hN_menu s.q hq_menu
      have hbound : Real.exp (- (c_dev ^ 2 / 2) * (s.q : ℝ)) ≤ pfail := by
        dsimp [pfail]
        rw [le_div_iff₀ (pow_pos hq_pos Kdep), mul_comm]
        exact hqK
      exact hexp_le.trans hbound
    -- Helper: collided moment bound `Ccol * (W * 27)^(2^m) / tdev^(2^(m+1)) ≤ pfail`
    have hCol_le : ∀ {W tdev : ℝ}, 0 ≤ W → W ≤ (s.q : ℝ) → c_dev * (s.q : ℝ) ≤ tdev →
        Ccol * (W * 27) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) ≤ pfail := by
      intro W tdev hW0 hWq htdev_lo
      have htdev_pos : 0 < tdev := lt_of_lt_of_le (mul_pos hcdev_pos hq_pos) htdev_lo
      have hratio : W * 27 / tdev ^ 2 ≤ (27 / c_dev ^ 2) / (s.q : ℝ) := by
        have hsq : (c_dev * (s.q : ℝ)) ^ 2 ≤ tdev ^ 2 :=
          pow_le_pow_left₀ (by positivity) htdev_lo 2
        calc
          W * 27 / tdev ^ 2 ≤ ((s.q : ℝ) * 27) / (c_dev * (s.q : ℝ)) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith only [hWq]) (by positivity) hsq
          _ = (27 / c_dev ^ 2) / (s.q : ℝ) := by field_simp [hq_pos.ne', hcdev_pos.ne']
      have hrew : Ccol * (W * 27) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) =
          Ccol * (W * 27 / tdev ^ 2) ^ (2 ^ m) := by
        rw [show tdev ^ (2 ^ (m + 1)) = (tdev ^ 2) ^ (2 ^ m) by rw [pow_succ, mul_comm, pow_mul],
          div_pow, mul_div_assoc]
      rw [hrew]
      have hpow_le : (W * 27 / tdev ^ 2) ^ (2 ^ m) ≤ ((27 / c_dev ^ 2) / (s.q : ℝ)) ^ (2 ^ m) :=
        pow_le_pow_left₀ (by positivity) hratio (2 ^ m)
      have hq_pow_ge : (s.q : ℝ) ^ (Kdep + 1) ≤ (s.q : ℝ) ^ (2 ^ m) :=
        pow_le_pow_right₀ hq_ge_1 hm_ge
      have hcol_q : Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε ≤ (s.q : ℝ) := by
        have h1 : Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε ≤
            (Nat.ceil (Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε) : ℝ) ≤ (s.q : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / ε) ≤ s.q)
        linarith only [h1, h2]
      dsimp [pfail]
      rw [le_div_iff₀ (pow_pos hq_pos Kdep)]
      calc
        Ccol * (W * 27 / tdev ^ 2) ^ (2 ^ m) * (s.q : ℝ) ^ Kdep
            ≤ Ccol * ((27 / c_dev ^ 2) / (s.q : ℝ)) ^ (2 ^ m) * (s.q : ℝ) ^ Kdep := by
          gcongr
        _ = Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (2 ^ m)) := by
          rw [div_pow]; ring
        _ ≤ Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq_pos _) hq_pow_ge
        _ = Ccol * (27 / c_dev ^ 2) ^ (2 ^ m) / (s.q : ℝ) := by
          rw [show (s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1) = (s.q : ℝ)⁻¹ by
            rw [pow_succ (s.q : ℝ) Kdep]; field_simp [hq_pos.ne'], ← div_eq_mul_inv]
        _ ≤ ε := by
          rw [div_le_iff₀ hq_pos]
          rw [div_le_iff₀ hε_pos] at hcol_q
          linarith only [hcol_q]
    -- Helper: failPrefix moment bound `Cpref * (W * (1 + (log q)^4)^3)^(2^m) / tdev^(2^(m+1)) ≤ pfail`
    have hPref_le : ∀ {W tdev : ℝ}, 0 ≤ W → W ≤ (s.q : ℝ) → c_dev * (s.q : ℝ) ≤ tdev →
        Cpref * (W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) ≤ pfail := by
      intro W tdev hW0 hWq htdev_lo
      have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith only [hlog2]
      have hlog1 : 1 ≤ Real.log (s.q : ℝ) := by linarith only [hlog2]
      have h1_le_log4 : (1 : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 4 := one_le_pow₀ hlog1
      have hcube : (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 ≤ 8 * (Real.log (s.q : ℝ)) ^ 12 := by
        have h1 : 1 + (Real.log (s.q : ℝ)) ^ 4 ≤ 2 * (Real.log (s.q : ℝ)) ^ 4 := by linarith only [h1_le_log4]
        calc
          (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 ≤ (2 * (Real.log (s.q : ℝ)) ^ 4) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
          _ = 8 * (Real.log (s.q : ℝ)) ^ 12 := by ring
      have hratio : W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 / tdev ^ 2 ≤
          (8 / c_dev ^ 2) * ((Real.log (s.q : ℝ)) ^ 12 / (s.q : ℝ)) := by
        have hsq : (c_dev * (s.q : ℝ)) ^ 2 ≤ tdev ^ 2 :=
          pow_le_pow_left₀ (by positivity) htdev_lo 2
        calc
          W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 / tdev ^ 2
              ≤ ((s.q : ℝ) * (8 * (Real.log (s.q : ℝ)) ^ 12)) / (c_dev * (s.q : ℝ)) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul hWq hcube (by positivity) hq_pos.le) (by positivity) hsq
          _ = (8 / c_dev ^ 2) * ((Real.log (s.q : ℝ)) ^ 12 / (s.q : ℝ)) := by
            field_simp [hq_pos.ne', hcdev_pos.ne']
      have hrew : Cpref * (W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) =
          Cpref * (W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 / tdev ^ 2) ^ (2 ^ m) := by
        rw [show tdev ^ (2 ^ (m + 1)) = (tdev ^ 2) ^ (2 ^ m) by rw [pow_succ, mul_comm, pow_mul],
          div_pow, mul_div_assoc]
      rw [hrew]
      have hq_pow_ge : (s.q : ℝ) ^ (Kdep + 1) ≤ (s.q : ℝ) ^ (2 ^ m) :=
        pow_le_pow_right₀ hq_ge_1 hm_ge
      have hlog_div := hN_pref s.q hq_pref
      dsimp [pfail]
      rw [le_div_iff₀ (pow_pos hq_pos Kdep)]
      calc
        Cpref * (W * (1 + (Real.log (s.q : ℝ)) ^ 4) ^ 3 / tdev ^ 2) ^ (2 ^ m) * (s.q : ℝ) ^ Kdep
            ≤ Cpref * ((8 / c_dev ^ 2) * ((Real.log (s.q : ℝ)) ^ 12 / (s.q : ℝ))) ^ (2 ^ m) * (s.q : ℝ) ^ Kdep := by
          gcongr
        _ = Cpref * (8 / c_dev ^ 2) ^ (2 ^ m) *
              ((Real.log (s.q : ℝ)) ^ (12 * 2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (2 ^ m))) := by
          rw [mul_pow, div_pow, ← pow_mul]; ring
        _ ≤ Cpref * (8 / c_dev ^ 2) ^ (2 ^ m) *
              ((Real.log (s.q : ℝ)) ^ (12 * 2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq_pos _) hq_pow_ge
        _ = Cpref * (8 / c_dev ^ 2) ^ (2 ^ m) * ((Real.log (s.q : ℝ)) ^ (12 * 2 ^ m) / (s.q : ℝ)) := by
          rw [show (s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1) = (s.q : ℝ)⁻¹ by
            rw [pow_succ (s.q : ℝ) Kdep]; field_simp [hq_pos.ne'], ← div_eq_mul_inv]
        _ ≤ Cpref * (8 / c_dev ^ 2) ^ (2 ^ m) *
              (ε / (Cpref * (8 / c_dev ^ 2) ^ (2 ^ m))) :=
          mul_le_mul_of_nonneg_left hlog_div (by positivity)
        _ = ε := by
          have hne : Cpref * (8 / c_dev ^ 2) ^ (2 ^ m) ≠ 0 := by positivity
          field_simp [hne]
    -- Common `W ≤ q`, `c_dev * q ≤ Δ ≤ q` helpers for deg, res, blk
    have hdeg_card_le : ∀ (x : s.Site) (S : Finset (Fin s.numEarly)),
        (∀ e ∈ S, s.H.Adj x (.inr e)) → (S.card : ℝ) ≤ (s.q : ℝ) := by
      intro x S hS
      have h1 : S.card ≤ (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := by
        refine Finset.card_le_card_of_injOn Sum.inr ?_ ?_
        · intro e he; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS e (Finset.mem_coe.1 he)⟩)
        · intro _ _ _ _ h; exact Sum.inr.inj h
      exact_mod_cast h1.trans (H_deg_site_le_q s x)
    have hres_W_le : ∀ (w : Fin s.N) (S : Finset (Fin s.numEarly)),
        ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2 ≤ (s.q : ℝ) := by
      intro w S
      calc
        ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
            ≤ ∑ e : Fin s.numEarly, (earlyResCard s w e : ℝ) / 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = ((∑ e : Fin s.numEarly, earlyResCard s w e : ℕ) : ℝ) / 2 := by
          rw [← Finset.sum_div, Nat.cast_sum]
        _ ≤ (p.rq s.q : ℝ) / 2 := div_le_div_of_nonneg_right (Nat.cast_le.2 (sum_earlyResCard_le_rq s w)) (by norm_num)
        _ ≤ (s.q : ℝ) := by nlinarith only [rq_le_real p s.q, p.r_lt_half, hq_pos]
    have hblk_W_le : ∀ (i : Fin s.numBlocks) (S : Finset (Fin s.numEarly)),
        ∑ e ∈ S, s.blockWeight i (.inr e) ≤ (s.q : ℝ) := by
      intro i S
      have hsub : S.image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
      have hK := K_le_const p
      have h1 := (ha.trans (s.hweight_sum_sites i)).trans
        (mul_le_mul_of_nonneg_right (s.hcut_le i) hq_pos.le)
      norm_num at hK; nlinarith only [h1, hK, hq_pos]
    have hcdev_deg_stage : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ) := by
      have h1 : c_dev ≤ (99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ) := min_le_left _ _
      have hr := p.r_lt_half
      have h2 : (99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ) ≤ (1 : ℝ) / 100 * p.η / (p.B : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hB_pos.le
        nlinarith only [hr, p.η_pos]
      have h3 : c_dev * (s.q : ℝ) ≤ ((1 : ℝ) / 100 * p.η / (p.B : ℝ)) * (s.q : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hq_pos.le
      linarith only [h3, show ((1 : ℝ) / 100 * p.η / (p.B : ℝ)) * (s.q : ℝ) = (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ) by ring]
    have hcdev_res_stage : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ) := by
      have h1 : c_dev ≤ (99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ) := min_le_left _ _
      calc
        c_dev * (s.q : ℝ) ≤ ((99 : ℝ) / 10000 * p.η * p.r / (p.B : ℝ)) * (s.q : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hq_pos.le
        _ = (1 : ℝ) / 100 * p.η * ((99 : ℝ) / 100 * p.r * (s.q : ℝ)) / (p.B : ℝ) := by ring
        _ ≤ (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrq99 (by positivity [p.η_pos])) hB_pos.le
    have hcdev_blk_stage : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ) := by
      have h1 : c_dev ≤ (1 : ℝ) / 1000 * p.η * TCC4Params.κ / (p.B : ℝ) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hq_pos.le
      linarith only [h2, show (1 : ℝ) / 1000 * p.η * TCC4Params.κ / (p.B : ℝ) * (s.q : ℝ) =
        (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ) by ring]
    have hB_ge1 : (1 : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast p.B_pos
    intro j
    rcases j with ⟨i, c⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | ⟨x, t⟩ | ⟨w, t⟩ | ⟨i, t⟩ | x | w | i | ⟨i, t, c⟩ | ⟨i, t⟩ | ⟨i, t⟩
    · -- Type 1: tiny
      have hsub : earlyBadEvent s st hh (.inl (i, c)) ⊆
          {ω | TCC4Params.b < ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0} :=
        fun _ h => h.2
      have h1 := ((earlyDist s).probOf_mono hsub).trans
        (early_tiny_prefix_tail hExp s hn_pos hh (by linarith only [hlog2]) i c)
      have heq : ((1 : ℝ) / 2) ^ (TCC4Params.b * (Real.log (s.q : ℝ)) ^ 2) =
          Real.exp (- (TCC4Params.b * Real.log 2) * (Real.log (s.q : ℝ)) ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 1
        have hlog2_inv : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        rw [hlog2_inv]; ring
      rw [heq] at h1
      have h2 : Real.exp (- (TCC4Params.b * Real.log 2) * (Real.log (s.q : ℝ)) ^ 2) ≤ pfail := by
        dsimp [pfail]
        rw [le_div_iff₀ (pow_pos hq_pos Kdep), mul_comm]
        exact hN_tiny s.q hq_tiny
      exact h1.trans h2
    · -- Type 2: failMenu deg
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t
      have hsumW : ∑ _e ∈ S, (1 : ℝ) ≤ (S.card : ℝ) := by simp
      have htail := early_failMenu_weighted_tail s st hn_pos hh t S (fun _ => (1 : ℝ))
        (W := (S.card : ℝ)) (Δ := (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2.2)
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) hsumW (Nat.cast_nonneg _) (by positivity [p.η_pos])
      refine htail.trans (hChernoff_le (Nat.cast_nonneg _)
        (hdeg_card_le x S fun e he => (Finset.mem_filter.1 he).2.1) hcdev_deg_stage ?_)
      rw [div_le_iff₀ hB_pos]
      have hη := η_le p
      nlinarith only [hη, hq_pos, hB_ge1]
    · -- Type 3: failMenu res
      let S := (resHeadEarlySupp s w).filter fun e => st.earlyStage e = t
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      have htail := early_failMenu_weighted_tail s st hn_pos hh t S (fun e => (earlyResCard s w e : ℝ) / 2)
        (W := W) (Δ := (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2)
        (fun e _ => ⟨by positivity, by
          have h2 : (earlyResCard s w e : ℝ) ≤ 2 := by exact_mod_cast earlyResCard_le_two s w e
          linarith only [h2]⟩) le_rfl (Finset.sum_nonneg fun _ _ => by positivity)
        (by
          have hrq_pos : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
          positivity [p.η_pos])
      refine htail.trans (hChernoff_le (Finset.sum_nonneg fun _ _ => by positivity)
        (hres_W_le w S) hcdev_res_stage ?_)
      rw [div_le_iff₀ hB_pos]
      have hη := η_le p
      have hrq := rq_le_real p s.q
      have hr := p.r_lt_half
      have hrq0 : (0 : ℝ) ≤ (p.rq s.q : ℝ) := Nat.cast_nonneg _
      nlinarith only [hη, hrq, hr, hrq0, hq_pos, hB_ge1, p.η_pos]
    · -- Type 4: failMenu blk
      let S := blockStageEarly s st i t
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      have htail := early_failMenu_weighted_tail s st hn_pos hh t S (fun e => s.blockWeight i (.inr e))
        (W := W) (Δ := (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2)
        (fun e _ => ⟨s.hweight_nonneg i (.inr e), (s.hweight_le_U i (.inr e)).trans (Ustar_le_one p)⟩)
        le_rfl (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)) (by positivity [p.η_pos])
      refine htail.trans (hChernoff_le (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e))
        (hblk_W_le i S) hcdev_blk_stage ?_)
      rw [div_le_iff₀ hB_pos]
      have hη : p.η ≤ 1 := (η_le p).trans (by norm_num)
      have hκ : TCC4Params.κ ≤ 1 := by unfold TCC4Params.κ; norm_num
      have hcoef : (1 : ℝ) / 1000 * p.η * TCC4Params.κ ≤ 1 := by nlinarith only [hη, hκ, hκ_pos, p.η_pos]
      calc
        (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) ≤ 1 * (s.q : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hq_pos.le
        _ = (s.q : ℝ) * 1 := by ring
        _ ≤ (s.q : ℝ) * (p.B : ℝ) := mul_le_mul_of_nonneg_left hB_ge1 hq_pos.le
    · -- Type 5: collided deg
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t
      have htail := hColTail s st t S (fun _ => (1 : ℝ)) (W := (S.card : ℝ))
        (tdev := (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2.2) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        (by simp) (Nat.cast_nonneg _) (by positivity [p.η_pos]) hrate
      exact htail.trans (hCol_le (Nat.cast_nonneg _)
        (hdeg_card_le x S fun e he => (Finset.mem_filter.1 he).2.1) hcdev_deg_stage)
    · -- Type 6: collided res
      let S := (resHeadEarlySupp s w).filter fun e => st.earlyStage e = t
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      have hrq_pos : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
      have htail := hColTail s st t S (fun e => (earlyResCard s w e : ℝ) / 2)
        (W := W) (tdev := (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2)
        (fun e _ => ⟨by positivity, by
          have h2 : (earlyResCard s w e : ℝ) ≤ 2 := by exact_mod_cast earlyResCard_le_two s w e
          linarith only [h2]⟩)
        le_rfl (Finset.sum_nonneg fun _ _ => by positivity) (by positivity [p.η_pos]) hrate
      exact htail.trans (hCol_le (Finset.sum_nonneg fun _ _ => by positivity)
        (hres_W_le w S) hcdev_res_stage)
    · -- Type 7: collided blk
      let S := blockStageEarly s st i t
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      have htail := hColTail s st t S (fun e => s.blockWeight i (.inr e))
        (W := W) (tdev := (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ))
        (fun e he => (Finset.mem_filter.1 he).2)
        (fun e _ => ⟨s.hweight_nonneg i (.inr e), (s.hweight_le_U i (.inr e)).trans (Ustar_le_one p)⟩)
        le_rfl (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)) (by positivity [p.η_pos]) hrate
      exact htail.trans (hCol_le (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e))
        (hblk_W_le i S) hcdev_blk_stage)
    · -- Type 8: failPrefix deg
      let S := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)
      have htail := hPrefTail s hn_pos hh (by linarith only [hlog2]) S (fun _ => (1 : ℝ))
        (W := (S.card : ℝ)) (tdev := (1 : ℝ) / 100 * p.η * (s.q : ℝ))
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) (by simp) (Nat.cast_nonneg _) (by positivity [p.η_pos])
      have hc : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
        refine hcdev_deg_stage.trans ?_
        exact div_le_self (by positivity [p.η_pos]) hB_ge1
      exact htail.trans (hPref_le (Nat.cast_nonneg _)
        (hdeg_card_le x S fun e he => (Finset.mem_filter.1 he).2) hc)
    · -- Type 9: failPrefix res
      let S := resHeadEarlySupp s w
      let W := ∑ e ∈ S, (earlyResCard s w e : ℝ) / 2
      have hrq_pos : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
      have htail := hPrefTail s hn_pos hh (by linarith only [hlog2]) S (fun e => (earlyResCard s w e : ℝ) / 2)
        (W := W) (tdev := (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ))
        (fun e _ => ⟨by positivity, by
          have h2 : (earlyResCard s w e : ℝ) ≤ 2 := by exact_mod_cast earlyResCard_le_two s w e
          linarith only [h2]⟩)
        le_rfl (Finset.sum_nonneg fun _ _ => by positivity) (by positivity [p.η_pos])
      have hc : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) :=
        hcdev_res_stage.trans (div_le_self (by positivity [p.η_pos]) hB_ge1)
      exact htail.trans (hPref_le (Finset.sum_nonneg fun _ _ => by positivity) (hres_W_le w S) hc)
    · -- Type 10: failPrefix blk
      let S := blockEarlySupp s i
      let W := ∑ e ∈ S, s.blockWeight i (.inr e)
      have htail := hPrefTail s hn_pos hh (by linarith only [hlog2]) S (fun e => s.blockWeight i (.inr e))
        (W := W) (tdev := (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ))
        (fun e _ => ⟨s.hweight_nonneg i (.inr e), (s.hweight_le_U i (.inr e)).trans (Ustar_le_one p)⟩)
        le_rfl (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)) (by positivity [p.η_pos])
      have hc : c_dev * (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) :=
        hcdev_blk_stage.trans (div_le_self (by positivity [p.η_pos]) hB_ge1)
      exact htail.trans (hPref_le (Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)) (hblk_W_le i S) hc)
    · -- Type 11: largeCol
      have hsub : earlyBadEvent s st hh (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t, c)))))))))))) ⊆
          {ω | (Real.log (s.q : ℝ)) ^ 2 ≤
            ∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0} :=
        fun _ h => h.2
      have h1 := ((earlyDist s).probOf_mono hsub).trans
        (early_large_col_tail s st i t c (by nlinarith only [hlog2]))
      have heq : - ((Real.log (s.q : ℝ)) ^ 2) / 6 = - ((1 : ℝ) / 6) * (Real.log (s.q : ℝ)) ^ 2 := by ring
      rw [heq] at h1
      have h2 : Real.exp (- ((1 : ℝ) / 6) * (Real.log (s.q : ℝ)) ^ 2) ≤ pfail := by
        dsimp [pfail]; rw [le_div_iff₀ (pow_pos hq_pos Kdep), mul_comm]
        exact hN_lcol s.q hq_lcol
      exact h1.trans h2
    · -- Type 12: largeCross
      let Xt := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
      have hsub : earlyBadEvent s st hh (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))))))))) ⊆
          {ω | Xt * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
            (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤ truncCrossSum s st ω i t} :=
        fun _ h => h.2
      have h1 := ((earlyDist s).probOf_mono hsub).trans (early_large_cross_tail s st i t hlog2)
      have hlog14 := hN_cr1 s.q hq_cr1
      have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith only [hlog2]
      have hexp_step : (Real.log (s.q : ℝ)) ^ 2 ≤ (s.q : ℝ) / (40 * (Real.log (s.q : ℝ)) ^ 12) := by
        rw [le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ hq_pos] at hlog14
        calc
          (Real.log (s.q : ℝ)) ^ 2 * (40 * (Real.log (s.q : ℝ)) ^ 12)
              = 40 * (Real.log (s.q : ℝ)) ^ 14 := by ring
          _ ≤ 40 * ((1 : ℝ) / 40 * (s.q : ℝ)) := by nlinarith only [hlog14]
          _ = (s.q : ℝ) := by ring
      have h2 : Real.exp (- (s.q : ℝ) / (40 * (Real.log (s.q : ℝ)) ^ 12)) ≤
          Real.exp (- (1 : ℝ) * (Real.log (s.q : ℝ)) ^ 2) := by
        apply Real.exp_le_exp.2
        rw [neg_div]; linarith only [hexp_step]
      have h3 : Real.exp (- (1 : ℝ) * (Real.log (s.q : ℝ)) ^ 2) ≤ pfail := by
        dsimp [pfail]; rw [le_div_iff₀ (pow_pos hq_pos Kdep), mul_comm]
        exact hN_cr2 s.q hq_cr2
      exact h1.trans (h2.trans h3)
    · -- Type 13: largeSame
      let Xt := ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
      have hsub : earlyBadEvent s st hh (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, t))))))))))))) ⊆
          {ω | Xt ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) ≤
            truncSameSum s st ω i t} :=
        fun _ h => h.2
      have h1 := ((earlyDist s).probOf_mono hsub).trans (hSameTail s st i t hlog2)
      have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith only [hlog2]
      have hrew : Csame * (9 * (Real.log (s.q : ℝ)) ^ 4 * (s.q : ℝ)) ^ (2 ^ m) /
            ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ (2 ^ (m + 1)) =
          Csame * (36 : ℝ) ^ (2 ^ m) * ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) / (s.q : ℝ) ^ (2 ^ m)) := by
        rw [show ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ (2 ^ (m + 1)) =
              (((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ 2) ^ (2 ^ m) by
            rw [pow_succ 2 m, mul_comm (2 ^ m) 2, pow_mul], mul_div_assoc, ← div_pow]
        have hbase : (9 * (Real.log (s.q : ℝ)) ^ 4 * (s.q : ℝ)) /
            ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ^ 2 =
            36 * ((Real.log (s.q : ℝ)) ^ 6 / (s.q : ℝ)) := by
          field_simp [hq_pos.ne', hlog_pos.ne']; ring
        rw [hbase, mul_pow, div_pow, ← pow_mul]; ring
      rw [hrew] at h1
      have hq_pow_ge : (s.q : ℝ) ^ (Kdep + 1) ≤ (s.q : ℝ) ^ (2 ^ m) :=
        pow_le_pow_right₀ hq_ge_1 hm_ge
      have h2 : Csame * (36 : ℝ) ^ (2 ^ m) *
            ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) / (s.q : ℝ) ^ (2 ^ m)) ≤ pfail := by
        dsimp [pfail]
        rw [le_div_iff₀ (pow_pos hq_pos Kdep)]
        calc
          Csame * (36 : ℝ) ^ (2 ^ m) *
              ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) / (s.q : ℝ) ^ (2 ^ m)) * (s.q : ℝ) ^ Kdep
              = Csame * (36 : ℝ) ^ (2 ^ m) *
                  ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (2 ^ m))) := by ring
          _ ≤ Csame * (36 : ℝ) ^ (2 ^ m) *
                ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) * ((s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq_pos _) hq_pow_ge
          _ = Csame * (36 : ℝ) ^ (2 ^ m) * ((Real.log (s.q : ℝ)) ^ (6 * 2 ^ m) / (s.q : ℝ)) := by
            rw [show (s.q : ℝ) ^ Kdep / (s.q : ℝ) ^ (Kdep + 1) = (s.q : ℝ)⁻¹ by
              rw [pow_succ (s.q : ℝ) Kdep]; field_simp [hq_pos.ne'], ← div_eq_mul_inv]
          _ ≤ Csame * (36 : ℝ) ^ (2 ^ m) * (ε / (Csame * (36 : ℝ) ^ (2 ^ m))) :=
            mul_le_mul_of_nonneg_left (hN_same s.q hq_same) (by positivity)
          _ = ε := by
            have hne : Csame * (36 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
            field_simp [hne]
      exact h1.trans h2
  -- Verify `Real.exp 1 * pfail * (D_dep + 1) ≤ 1`
  let Ddep : ℕ := 500 * p.B * (s.q + 1) ^ Kdep
  have hlll : Real.exp 1 * pfail * ((Ddep : ℝ) + 1) ≤ 1 := by
    have hD_le : (Ddep : ℝ) + 1 ≤ 501 * (p.B : ℝ) * (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep := by
      have hq1_le : (s.q : ℝ) + 1 ≤ 2 * (s.q : ℝ) := by linarith only [hq_ge_1]
      have hpow : ((s.q : ℝ) + 1) ^ Kdep ≤ (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hq1_le Kdep
      have h1_le : (1 : ℝ) ≤ (p.B : ℝ) * (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep := by
        have hB1 : (1 : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast p.B_pos
        have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ Kdep := one_le_pow₀ (by norm_num)
        have hqK : (1 : ℝ) ≤ (s.q : ℝ) ^ Kdep := one_le_pow₀ hq_ge_1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB1 h2K) hqK
      have hD_cast : (Ddep : ℝ) = 500 * (p.B : ℝ) * ((s.q : ℝ) + 1) ^ Kdep := by
        dsimp [Ddep]; push_cast; ring
      rw [hD_cast]
      calc
        500 * (p.B : ℝ) * ((s.q : ℝ) + 1) ^ Kdep + 1
            ≤ 500 * (p.B : ℝ) * ((2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep) +
                (p.B : ℝ) * (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep := by
          gcongr
        _ = 501 * (p.B : ℝ) * (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep := by ring
    calc
      Real.exp 1 * pfail * ((Ddep : ℝ) + 1)
          ≤ Real.exp 1 * pfail * (501 * (p.B : ℝ) * (2 : ℝ) ^ Kdep * (s.q : ℝ) ^ Kdep) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity [Real.exp_pos 1])
      _ = 1 := by
        dsimp [pfail, ε]
        have hne1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hne2 : (p.B : ℝ) ≠ 0 := hB_pos.ne'
        have hne3 : (2 : ℝ) ^ Kdep ≠ 0 := pow_ne_zero Kdep (by norm_num)
        have hne4 : (s.q : ℝ) ^ Kdep ≠ 0 := pow_ne_zero Kdep hq_pos.ne'
        field_simp [hne1, hne2, hne3, hne4]
  obtain ⟨_, ω, hω⟩ := prodDist_symmetric_lll_exp
    (fun _ : Fin s.numEarly => permUniform (p.mainN s.q))
    (earlyBadEvent s st hh) (earlyBadSupp s st)
    (p := pfail) (d := Ddep)
    (earlyBadEvent_dependsOn s st hh) hprob (earlyBad_deg_le s st) hlll
  exact ⟨hn_pos, hh, hlog2, hlogB, hrq99, herr_ratio, hB_le_n, ω, hω⟩

/-! ### 4. Deterministic Assembly of `EarlyOutput s st` -/

private lemma ord_none_cases {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (u : {v : Fin s.N // v ∈ s.S}) (hu : st.f_ord u = none) :
    u ∈ st.pilotBlanks ∨ u ∈ st.V_rem := by
  by_cases hV : u ∈ st.V_rem
  · exact Or.inr hV
  · refine Or.inl (st.hpilot_blanks_cover u hV ?_)
    cases hp : st.f_pilot u with
    | none => rfl
    | some c =>
      have := st.hf_extends_pilot u c hp
      rw [hu] at this; cases this

lemma earlyOutput_small_light {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q) (hlog2 : 2 ≤ Real.log (s.q : ℝ))
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j)
    (i : Fin s.numBlocks) (hsmall : s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN s.q)) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly =>
        earlyAssign s st hh ω e = some c ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b),
      s.blockWeight i (.inr e)) ≤ (6 : ℝ) / 1000 := by
  classical
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  let L := Finset.univ.filter fun e : Fin s.numEarly =>
    earlyAssign s st hh ω e = some c ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b
  let Ltiny := L.filter fun e => 0 < s.blockWeight i (.inr e) ∧
    s.blockWeight i (.inr e) < (Real.log (s.q : ℝ))⁻¹ ^ 2
  let Lnon := L.filter fun e => (Real.log (s.q : ℝ))⁻¹ ^ 2 ≤ s.blockWeight i (.inr e)
  have hsplit : ∑ e ∈ L, s.blockWeight i (.inr e) ≤
      (∑ e ∈ Ltiny, s.blockWeight i (.inr e)) + ∑ e ∈ Lnon, s.blockWeight i (.inr e) := by
    have hsub : (L.filter fun e => 0 < s.blockWeight i (.inr e)) ⊆ Ltiny ∪ Lnon := by
      intro e he
      rcases Finset.mem_filter.1 he with ⟨heL, hpos⟩
      rcases lt_or_ge (s.blockWeight i (.inr e)) ((Real.log (s.q : ℝ))⁻¹ ^ 2) with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heL, hpos, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heL, hge⟩)
    have hpos_eq : ∑ e ∈ L, s.blockWeight i (.inr e) =
        ∑ e ∈ L.filter (fun e => 0 < s.blockWeight i (.inr e)), s.blockWeight i (.inr e) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e)) with h0 | hpos
      · simp [← h0]
      · simp [hpos]
    have hdisj : Disjoint Ltiny Lnon := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      linarith [(Finset.mem_filter.1 h1).2.2, (Finset.mem_filter.1 h2).2]
    rw [hpos_eq, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => s.hweight_nonneg i (.inr e)
  have htiny_le : ∑ e ∈ Ltiny, s.blockWeight i (.inr e) ≤ TCC4Params.b := by
    have hnot := hgood (.inl (i, c))
    simp only [earlyBadEvent, Set.mem_ofPred_eq, not_and, not_lt] at hnot
    have hcap := hnot hsmall
    have hsub : Ltiny ⊆ (tinyEarly s i).filter (fun e => c ∈ earlyMenu s hh ω e) := by
      intro e he
      rcases Finset.mem_filter.1 he with ⟨heL, hpos, hlt⟩
      rcases Finset.mem_filter.1 heL with ⟨_, hea, _⟩
      have hmem := (earlyAssign_eq_some_implies s st hea).2.2.1
      have heB := mem_blockEarlySupp_of_weight_pos s hpos
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heB, hpos, hlt⟩, hmem⟩
    calc
      ∑ e ∈ Ltiny, s.blockWeight i (.inr e)
          ≤ ∑ e ∈ (tinyEarly s i).filter (fun e => c ∈ earlyMenu s hh ω e),
              s.blockWeight i (.inr e) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => s.hweight_nonneg i (.inr e)
      _ = ∑ e ∈ tinyEarly s i, if c ∈ earlyMenu s hh ω e then s.blockWeight i (.inr e) else 0 := by
        rw [Finset.sum_filter]
      _ ≤ TCC4Params.b := hcap
  have hnon_le : ∑ e ∈ Lnon, s.blockWeight i (.inr e) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
    have hsub : Lnon ⊆ (nontinyEarly s i).filter (fun e => earlyAssign s st hh ω e = some c) := by
      intro e he
      rcases Finset.mem_filter.1 he with ⟨heL, hge⟩
      rcases Finset.mem_filter.1 heL with ⟨_, hea, hleb⟩
      have hpos : 0 < s.blockWeight i (.inr e) := lt_of_lt_of_le (by positivity) hge
      have heB := mem_blockEarlySupp_of_weight_pos s hpos
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heB, hge, hleb⟩, hea⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => s.hweight_nonneg i (.inr e)).trans
      (earlyAssign_nontiny_le s st hh ω hsmall c)
  linarith

lemma earlyOutput_large_prod {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q) (hlog2 : 2 ≤ Real.log (s.q : ℝ))
    (hlogB : (p.B : ℝ) ≤ Real.log (s.q : ℝ)) (hB_le_n : p.B ≤ p.mainN s.q)
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j)
    (i : Fin s.numBlocks) (hlarge : TCC4Params.κ ≤ s.cutRatio i) :
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => earlyAssign s st hh ω e
    (∑ x : s.Site,
      ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
          y ≠ x ∧ ∃ c, fMain x = some c ∧ fMain y = some c),
        s.blockWeight i x * s.blockWeight i y) ≤
      Jconst p * ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
        ((3 * p.B + 2 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
  classical
  intro fMain
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  -- Step A: Ordinary-ordinary bound from `st.hlarge_prod i hlarge`
  have hord_ord :
      (∑ u : {v : Fin s.N // v ∈ s.S},
        ∑ v ∈ Finset.univ.filter (fun v : {v : Fin s.N // v ∈ s.S} =>
            v ≠ u ∧ ∃ c, st.f_ord u = some c ∧ st.f_ord v = some c),
          s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) ≤
        (1 + (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) *
          ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
        ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
    have hlp := st.hlarge_prod i hlarge
    dsimp only at hlp
    let X : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => st.ordStage u = k),
        s.blockWeight i (.inl u)
    let P : Fin p.B → ℝ := fun k =>
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} =>
          ∃ c ∈ colorBin p s.q k, st.f_pilot u = some c),
        s.blockWeight i (.inl u)
    have hfilt_univ : Finset.univ.filter (fun k : Fin p.B => k.1 < p.B) = Finset.univ := by
      ext k; simp
    rw [hfilt_univ] at hlp
    have h101D : (101 : ℝ) / 100 * p.Dstar ≤ (102 : ℝ) / 100 := by
      have hD := Dstar_le p; norm_num at hD ⊢; linarith
    have hX_sum : ∑ k : Fin p.B, X k ≤ s.cutRatio i * (s.q : ℝ) := by
      have hpart : ∑ k : Fin p.B, X k = ∑ u : {x : Fin s.N // x ∈ s.S}, s.blockWeight i (.inl u) := by
        dsimp [X]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hpart]
      have hsub : (Finset.univ : Finset {x : Fin s.N // x ∈ s.S}).image (Sum.inl : _ → s.Site) ⊆ Finset.univ :=
        Finset.subset_univ _
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)] at ha
      exact ha.trans (s.hweight_sum_sites i)
    have hterm : ∀ k : Fin p.B,
        ((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p s.q k : ℝ) ≤
        ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * s.cutRatio i * X k := by
      intro k
      have hm_pos : (0 : ℝ) < (binSize p s.q k : ℝ) := Nat.cast_pos.2 (binSize_pos_of_le p hB_le_n k)
      have hXk_nn : 0 ≤ X k := Finset.sum_nonneg fun u _ => s.hweight_nonneg i (.inl u)
      have hXk_le : X k ≤ (101 : ℝ) / 100 * p.Dstar * s.cutRatio i * (binSize p s.q k : ℝ) := by
        simpa [X, hlarge] using st.hblock_stage_weight i k
      have hPk_le : P k ≤ (101 : ℝ) / 100 * p.Dstar * s.cutRatio i * (binSize p s.q k : ℝ) := by
        simpa [P, hlarge] using st.hpilot_bin_mass i k
      have hC_nn : 0 ≤ s.cutRatio i := s.hcut_nonneg i
      have h1 : ((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p s.q k : ℝ) ≤
          ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2)) * s.cutRatio i * X k := by
        rw [div_le_iff₀ hm_pos]
        have hX2 : X k ≤ (102 : ℝ) / 100 * s.cutRatio i * (binSize p s.q k : ℝ) :=
          hXk_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h101D hC_nn) hm_pos.le)
        calc
          (p.hstar : ℝ) ^ 2 * (X k) ^ 2 = ((p.hstar : ℝ) ^ 2 * X k) * X k := by ring
          _ ≤ ((p.hstar : ℝ) ^ 2 * X k) * ((102 : ℝ) / 100 * s.cutRatio i * (binSize p s.q k : ℝ)) :=
            mul_le_mul_of_nonneg_left hX2 (by positivity)
          _ = (102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 * s.cutRatio i * X k * (binSize p s.q k : ℝ) := by ring
      have h2 : 2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p s.q k : ℝ) ≤
          (3 * (p.hstar : ℝ)) * s.cutRatio i * X k := by
        rw [div_le_iff₀ hm_pos]
        have hP2 : P k ≤ (3 : ℝ) / 2 * s.cutRatio i * (binSize p s.q k : ℝ) :=
          hPk_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hC_nn) hm_pos.le)
        calc
          2 * (p.hstar : ℝ) * X k * P k
              ≤ 2 * (p.hstar : ℝ) * X k * ((3 : ℝ) / 2 * s.cutRatio i * (binSize p s.q k : ℝ)) :=
            mul_le_mul_of_nonneg_left hP2 (by positivity)
          _ = 3 * (p.hstar : ℝ) * s.cutRatio i * X k * (binSize p s.q k : ℝ) := by ring
      linarith
    have hsum_k :
        (∑ k : Fin p.B, (((p.hstar : ℝ) ^ 2) * (X k) ^ 2 / (binSize p s.q k : ℝ) +
          2 * (p.hstar : ℝ) * (X k) * (P k) / (binSize p s.q k : ℝ))) ≤
        ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * ((s.cutRatio i) ^ 2) * (s.q : ℝ) := by
      calc
        _ ≤ ∑ k : Fin p.B, ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * s.cutRatio i * X k :=
          Finset.sum_le_sum fun k _ => hterm k
        _ = ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * s.cutRatio i * ∑ k : Fin p.B, X k :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * s.cutRatio i * (s.cutRatio i * (s.q : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_sum (by positivity [s.hcut_nonneg i])
        _ = ((102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * ((s.cutRatio i) ^ 2) * (s.q : ℝ) := by ring
    linarith
  -- Step B: Stage-`t` column caps hold for all `t, c` (from avoiding Type 11)
  have hcol_cap : ∀ (t : Fin p.B) (c : Fin (p.mainN s.q)),
      (∑ e ∈ blockStageEarly s st i t,
        if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0) ≤ (Real.log (s.q : ℝ)) ^ 2 := by
    intro t c
    have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t, c))))))))))))
    simp only [earlyBadEvent, Set.mem_ofPred_eq, not_and, not_le] at hnot
    exact (hnot hlarge).le
  have hprev_cap : ∀ (t : Fin p.B) (c : Fin (p.mainN s.q)),
      prevColMass s st ω i t c ≤ 3 * (Real.log (s.q : ℝ)) ^ 10 := by
    intro t c
    unfold prevColMass
    have hord_c := st.hlarge_col_mass i hlarge c
    have hearly_c : (∑ e' ∈ (blockEarlySupp s i).filter
          (fun e' => (st.earlyStage e').1 < t.1 ∧ earlyTent s st t.1 ω e' = some c),
        s.blockWeight i (.inr e')) ≤ (p.B : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      have hsub : (blockEarlySupp s i).filter
            (fun e' => (st.earlyStage e').1 < t.1 ∧ earlyTent s st t.1 ω e' = some c) ⊆
          (Finset.univ : Finset (Fin p.B)).biUnion fun t' =>
            (blockStageEarly s st i t').filter fun e' => earlyRaw s st ω e' = c := by
        intro e' he'
        rcases Finset.mem_filter.1 he' with ⟨heB, hlt, htent⟩
        refine Finset.mem_biUnion.2 ⟨st.earlyStage e', Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heB, rfl⟩, ?_⟩
        rw [earlyTent_eq_of_ge s st ω e' t.1 hlt] at htent
        by_cases hc : earlyCollided s st ω e'
        · simp only [hc, ↓reduceIte] at htent; cases htent
        · simp only [hc, ↓reduceIte] at htent
          exact Option.some.inj htent
      calc
        _ ≤ ∑ e' ∈ (Finset.univ : Finset (Fin p.B)).biUnion (fun t' =>
              (blockStageEarly s st i t').filter fun e' => earlyRaw s st ω e' = c),
              s.blockWeight i (.inr e') :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ => s.hweight_nonneg i (.inr e')
        _ ≤ ∑ t' : Fin p.B, ∑ e' ∈ (blockStageEarly s st i t').filter (fun e' => earlyRaw s st ω e' = c),
              s.blockWeight i (.inr e') :=
          sum_biUnion_le_of_nonneg fun e' => s.hweight_nonneg i (.inr e')
        _ ≤ ∑ _t' : Fin p.B, (Real.log (s.q : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun t' _ => ?_
          rw [Finset.sum_filter]
          exact hcol_cap t' c
        _ = (p.B : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hB_log8 : (p.B : ℝ) * (Real.log (s.q : ℝ)) ^ 2 ≤ (Real.log (s.q : ℝ)) ^ 10 := by
      have h1 : Real.log (s.q : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 8 := by
        have : (1 : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 7 := one_le_pow₀ (by linarith)
        nlinarith
      have h2 : (p.B : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 8 := hlogB.trans h1
      calc
        (p.B : ℝ) * (Real.log (s.q : ℝ)) ^ 2 ≤ (Real.log (s.q : ℝ)) ^ 8 * (Real.log (s.q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Real.log (s.q : ℝ)) ^ 10 := by ring
    linarith
  -- Step C: Decompose full site sum into `OrdOrd + 2 * (EarlyOrd + EarlyEarlyGt) + EarlyEarlyEq`
  let fE := earlyAssign s st hh ω
  let OrdOrd : ℝ := ∑ u : {v : Fin s.N // v ∈ s.S},
    ∑ v ∈ Finset.univ.filter (fun v : {v : Fin s.N // v ∈ s.S} =>
        v ≠ u ∧ ∃ c, st.f_ord u = some c ∧ st.f_ord v = some c),
      s.blockWeight i (.inl u) * s.blockWeight i (.inl v)
  let EarlyOrd : ℝ := ∑ e : Fin s.numEarly,
    ∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
        ∃ c, fE e = some c ∧ st.f_ord u = some c),
      s.blockWeight i (.inr e) * s.blockWeight i (.inl u)
  let OrdEarly : ℝ := ∑ u : {v : Fin s.N // v ∈ s.S},
    ∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly =>
        ∃ c, st.f_ord u = some c ∧ fE e = some c),
      s.blockWeight i (.inl u) * s.blockWeight i (.inr e)
  let EarlyEarlyGt : ℝ := ∑ e : Fin s.numEarly,
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly =>
        (st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c, fE e = some c ∧ fE e' = some c),
      s.blockWeight i (.inr e) * s.blockWeight i (.inr e')
  let EarlyEarlyLt : ℝ := ∑ e : Fin s.numEarly,
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly =>
        (st.earlyStage e).1 < (st.earlyStage e').1 ∧ ∃ c, fE e = some c ∧ fE e' = some c),
      s.blockWeight i (.inr e) * s.blockWeight i (.inr e')
  let EarlyEarlyEq : ℝ := ∑ e : Fin s.numEarly,
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly =>
        e' ≠ e ∧ st.earlyStage e' = st.earlyStage e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
      s.blockWeight i (.inr e) * s.blockWeight i (.inr e')
  have hOrdEarly_eq : OrdEarly = EarlyOrd := by
    dsimp [OrdEarly, EarlyOrd]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => ?_
    have hiff : (∃ c, st.f_ord u = some c ∧ fE e = some c) ↔ (∃ c, fE e = some c ∧ st.f_ord u = some c) :=
      exists_congr fun _ => and_comm
    by_cases h : ∃ c, st.f_ord u = some c ∧ fE e = some c
    · simp only [h, hiff.1 h, ↓reduceIte, mul_comm]
    · simp only [h, mt hiff.2 h, ↓reduceIte]
  have hLt_eq_Gt : EarlyEarlyLt = EarlyEarlyGt := by
    dsimp [EarlyEarlyLt, EarlyEarlyGt]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    have hiff : ((st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c, fE e' = some c ∧ fE e = some c) ↔
        ((st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c, fE e = some c ∧ fE e' = some c) :=
      and_congr_right fun _ => exists_congr fun _ => and_comm
    by_cases h : (st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c, fE e' = some c ∧ fE e = some c
    · simp only [h, hiff.1 h, mul_comm]
    · simp only [h, mt hiff.2 h, ↓reduceIte]
  have hfull_eq :
      (∑ x : s.Site,
        ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
            y ≠ x ∧ ∃ c, fMain x = some c ∧ fMain y = some c),
          s.blockWeight i x * s.blockWeight i y) =
      OrdOrd + 2 * (EarlyOrd + EarlyEarlyGt) + EarlyEarlyEq := by
    have h1 : (∑ x : s.Site,
        ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
            y ≠ x ∧ ∃ c, fMain x = some c ∧ fMain y = some c),
          s.blockWeight i x * s.blockWeight i y) =
        OrdOrd + OrdEarly + EarlyOrd + (EarlyEarlyGt + EarlyEarlyLt + EarlyEarlyEq) := by
      simp_rw [Finset.sum_filter]
      rw [Fintype.sum_sum_type]
      have hL : (∑ u : {v : Fin s.N // v ∈ s.S}, ∑ y : s.Site,
            if y ≠ .inl u ∧ ∃ c, fMain (.inl u) = some c ∧ fMain y = some c then
              s.blockWeight i (.inl u) * s.blockWeight i y else 0) = OrdOrd + OrdEarly := by
        dsimp [OrdOrd, OrdEarly, fMain, fE]
        simp_rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => by simp
      have hR : (∑ e : Fin s.numEarly, ∑ y : s.Site,
            if y ≠ .inr e ∧ ∃ c, fMain (.inr e) = some c ∧ fMain y = some c then
              s.blockWeight i (.inr e) * s.blockWeight i y else 0) =
          EarlyOrd + (EarlyEarlyGt + EarlyEarlyLt + EarlyEarlyEq) := by
        dsimp [EarlyOrd, EarlyEarlyGt, EarlyEarlyLt, EarlyEarlyEq, fMain, fE]
        simp_rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => by simp
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
          rcases lt_trichotomy (st.earlyStage e').1 (st.earlyStage e).1 with hlt | heq | hgt
          · have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hlt
            have hns : ¬ st.earlyStage e' = st.earlyStage e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hngt : ¬ (st.earlyStage e).1 < (st.earlyStage e').1 := by omega
            by_cases hc : ∃ c, earlyAssign s st hh ω e = some c ∧ earlyAssign s st hh ω e' = some c
            · simp [hne, hlt, hngt, hns, hc]
            · simp [hc]
          · have hst_eq : st.earlyStage e' = st.earlyStage e := Fin.ext heq
            have hnl : ¬ (st.earlyStage e').1 < (st.earlyStage e).1 := by omega
            have hng : ¬ (st.earlyStage e).1 < (st.earlyStage e').1 := by omega
            by_cases hc : e' ≠ e ∧ ∃ c, earlyAssign s st hh ω e = some c ∧ earlyAssign s st hh ω e' = some c
            · simp [hc.1, hc.2, hst_eq]
            · by_cases hne : e' = e
              · simp [hne]
              · have hnc : ¬ ∃ c, earlyAssign s st hh ω e = some c ∧ earlyAssign s st hh ω e' = some c :=
                  fun h => hc ⟨hne, h⟩
                simp [hnc]
          · have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ hgt
            have hns : ¬ st.earlyStage e' = st.earlyStage e := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
            have hnlt : ¬ (st.earlyStage e').1 < (st.earlyStage e).1 := by omega
            by_cases hc : ∃ c, earlyAssign s st hh ω e = some c ∧ earlyAssign s st hh ω e' = some c
            · simp [hne, hgt, hnlt, hns, hc]
            · simp [hc]
      rw [hL, hR]; ring
    rw [h1, hOrdEarly_eq, hLt_eq_Gt]; ring
  -- Step D: Bound `EarlyOrd + EarlyEarlyGt ≤ ∑ t, truncCrossSum s st ω i t`
  have hCross_le : EarlyOrd + EarlyEarlyGt ≤ ∑ t : Fin p.B, truncCrossSum s st ω i t := by
    have hstep1 : EarlyOrd + EarlyEarlyGt ≤
        ∑ t : Fin p.B, ∑ e ∈ blockStageEarly s st i t,
          s.blockWeight i (.inr e) * prevColMass s st ω i t (earlyRaw s st ω e) := by
      dsimp [EarlyOrd, EarlyEarlyGt]
      rw [← Finset.sum_add_distrib]
      have hpart : (∑ t : Fin p.B, ∑ e ∈ blockStageEarly s st i t,
            s.blockWeight i (.inr e) * prevColMass s st ω i t (earlyRaw s st ω e)) =
          ∑ e ∈ blockEarlySupp s i,
            s.blockWeight i (.inr e) * prevColMass s st ω i (st.earlyStage e) (earlyRaw s st ω e) := by
        have h1 : ∀ t : Fin p.B,
            (∑ e ∈ blockStageEarly s st i t,
              s.blockWeight i (.inr e) * prevColMass s st ω i t (earlyRaw s st ω e)) =
            ∑ e ∈ blockStageEarly s st i t,
              s.blockWeight i (.inr e) * prevColMass s st ω i (st.earlyStage e) (earlyRaw s st ω e) :=
          fun t => Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
        simp_rw [h1]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e; simp [blockStageEarly]
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e h1' h2'
          exact hne ((Finset.mem_filter.1 h1').2.symm.trans (Finset.mem_filter.1 h2').2)
      rw [hpart]
      refine (Finset.sum_subset (Finset.subset_univ (blockEarlySupp s i)) fun e _ heNot => ?_).symm.trans_le ?_
      · have hw0 : s.blockWeight i (.inr e) = 0 := by
          rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e)) with h0 | hpos
          · exact h0.symm
          · exact absurd (mem_blockEarlySupp_of_weight_pos s hpos) heNot
        simp [hw0]
      refine Finset.sum_le_sum fun e _ => ?_
      cases hf : fE e with
      | none =>
        have h0 : (0 : ℝ) ≤
            s.blockWeight i (.inr e) * prevColMass s st ω i (st.earlyStage e) (earlyRaw s st ω e) := by
          refine mul_nonneg (s.hweight_nonneg i (.inr e)) ?_
          unfold prevColMass
          exact add_nonneg (Finset.sum_nonneg fun _ _ => s.hweight_nonneg i _)
            (Finset.sum_nonneg fun _ _ => s.hweight_nonneg i _)
        calc
          _ = (0 : ℝ) + 0 := by
            congr 1
            · exact Finset.sum_eq_zero fun _ hu => by rcases (Finset.mem_filter.1 hu).2 with ⟨_, hc, _⟩; cases hc
            · exact Finset.sum_eq_zero fun _ he' => by rcases (Finset.mem_filter.1 he').2.2 with ⟨_, hc, _⟩; cases hc
          _ = 0 := add_zero 0
          _ ≤ _ := h0
      | some c =>
        have hraw : earlyRaw s st ω e = c := (earlyAssign_eq_some_implies s st hf).2.1
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hraw]
        refine mul_le_mul_of_nonneg_left ?_ (s.hweight_nonneg i (.inr e))
        unfold prevColMass
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => s.hweight_nonneg i (.inl u))
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with ⟨c', hc', hu'⟩
          have := Option.some.inj hc'
          subst this
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu'⟩
        · have hzero' : (∑ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly =>
              (st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c', some c = some c' ∧ fE e' = some c'),
              s.blockWeight i (.inr e')) =
            ∑ e' ∈ (blockEarlySupp s i).filter (fun e' =>
              (st.earlyStage e').1 < (st.earlyStage e).1 ∧ ∃ c', some c = some c' ∧ fE e' = some c'),
              s.blockWeight i (.inr e') := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine (Finset.sum_subset (Finset.subset_univ _) fun e' _ he'Not => ?_).symm
            have hw0 : s.blockWeight i (.inr e') = 0 := by
              rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e')) with h0 | hpos
              · exact h0.symm
              · exact absurd (mem_blockEarlySupp_of_weight_pos s hpos) he'Not
            simp [hw0]
          rw [hzero']
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e' _ _ => s.hweight_nonneg i (.inr e'))
          intro e' he'
          rcases Finset.mem_filter.1 he' with ⟨he'B, hlt, c', hc', he'f⟩
          have := Option.some.inj hc'
          subst this
          exact Finset.mem_filter.2 ⟨he'B, hlt, (earlyAssign_eq_some_implies s st he'f).2.2.2 _ hlt⟩
    refine hstep1.trans (Finset.sum_le_sum fun t _ => ?_)
    unfold truncCrossSum
    refine Finset.sum_le_sum fun e _ => ?_
    rw [min_eq_left (hprev_cap t (earlyRaw s st ω e))]
  -- Step E: Bound `EarlyEarlyEq ≤ ∑ t, truncSameSum s st ω i t`
  have hSame_le : EarlyEarlyEq ≤ ∑ t : Fin p.B, truncSameSum s st ω i t := by
    have hstep1 : EarlyEarlyEq ≤ ∑ t : Fin p.B,
        ∑ e₁ ∈ blockStageEarly s st i t, ∑ e₂ ∈ (blockStageEarly s st i t).erase e₁,
          if earlyRaw s st ω e₁ = earlyRaw s st ω e₂ then
            s.blockWeight i (.inr e₁) * s.blockWeight i (.inr e₂)
          else 0 := by
      -- Partition `EarlyEarlyEq` by `t = st.earlyStage e`, restricting to `blockEarlySupp s i`
      dsimp [EarlyEarlyEq]
      have hzero1 : (∑ e : Fin s.numEarly,
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly =>
            e' ≠ e ∧ st.earlyStage e' = st.earlyStage e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
            s.blockWeight i (.inr e) * s.blockWeight i (.inr e')) =
          ∑ e ∈ blockEarlySupp s i,
            ∑ e' ∈ (blockEarlySupp s i).filter (fun e' : Fin s.numEarly =>
              e' ≠ e ∧ st.earlyStage e' = st.earlyStage e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
              s.blockWeight i (.inr e) * s.blockWeight i (.inr e') := by
        refine (Finset.sum_subset (Finset.subset_univ (blockEarlySupp s i)) fun e _ heNot => ?_).symm.trans ?_
        · have hw0 : s.blockWeight i (.inr e) = 0 := by
            rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e)) with h0 | hpos
            · exact h0.symm
            · exact absurd (mem_blockEarlySupp_of_weight_pos s hpos) heNot
          simp [hw0]
        · refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_filter, Finset.sum_filter]
          refine (Finset.sum_subset (Finset.subset_univ _) fun e' _ he'Not => ?_).symm
          have hw0 : s.blockWeight i (.inr e') = 0 := by
            rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e')) with h0 | hpos
            · exact h0.symm
            · exact absurd (mem_blockEarlySupp_of_weight_pos s hpos) he'Not
          simp [hw0]
      rw [hzero1]
      have hpart : (∑ e ∈ blockEarlySupp s i,
          ∑ e' ∈ (blockEarlySupp s i).filter (fun e' : Fin s.numEarly =>
            e' ≠ e ∧ st.earlyStage e' = st.earlyStage e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
            s.blockWeight i (.inr e) * s.blockWeight i (.inr e')) =
        ∑ t : Fin p.B, ∑ e ∈ blockStageEarly s st i t,
          ∑ e' ∈ (blockStageEarly s st i t).filter (fun e' : Fin s.numEarly =>
            e' ≠ e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
            s.blockWeight i (.inr e) * s.blockWeight i (.inr e') := by
        have hrhs : (∑ t : Fin p.B, ∑ e ∈ blockStageEarly s st i t,
            ∑ e' ∈ (blockStageEarly s st i t).filter (fun e' : Fin s.numEarly =>
              e' ≠ e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
              s.blockWeight i (.inr e) * s.blockWeight i (.inr e')) =
            ∑ t : Fin p.B, ∑ e ∈ blockStageEarly s st i t,
              ∑ e' ∈ (blockEarlySupp s i).filter (fun e' : Fin s.numEarly =>
                e' ≠ e ∧ st.earlyStage e' = st.earlyStage e ∧ ∃ c, fE e = some c ∧ fE e' = some c),
                s.blockWeight i (.inr e) * s.blockWeight i (.inr e') := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e he => ?_
          have het : st.earlyStage e = t := (Finset.mem_filter.1 he).2
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e'
          simp only [blockStageEarly, Finset.mem_filter, het]
          tauto
        rw [hrhs, ← Finset.sum_biUnion]
        · refine Finset.sum_congr (by ext e; simp [blockStageEarly]) fun _ _ => rfl
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hpart]
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_filter]
      have hsub : (blockStageEarly s st i t).filter (fun e' => e' ≠ e ∧ ∃ c, fE e = some c ∧ fE e' = some c) ⊆
          ((blockStageEarly s st i t).erase e).filter (fun e' => earlyRaw s st ω e = earlyRaw s st ω e') := by
        intro e' he'
        rcases Finset.mem_filter.1 he' with ⟨he'S, hne, c, h1, h2⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, he'S⟩, ?_⟩
        rw [(earlyAssign_eq_some_implies s st h1).2.1, (earlyAssign_eq_some_implies s st h2).2.1]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ =>
        mul_nonneg (s.hweight_nonneg i (.inr e)) (s.hweight_nonneg i (.inr e'))
    refine hstep1.trans (Finset.sum_le_sum fun t _ => ?_)
    -- On the column-cap good event, `truncSameSum s st ω i t` equals the exact off-diagonal sum!
    let S := blockStageEarly s st i t
    have heq : (∑ e₁ ∈ S, ∑ e₂ ∈ S.erase e₁,
          if earlyRaw s st ω e₁ = earlyRaw s st ω e₂ then
            s.blockWeight i (.inr e₁) * s.blockWeight i (.inr e₂)
          else 0) = truncSameSum s st ω i t := by
      unfold truncSameSum
      dsimp only
      have hmin_eq : ∀ c : Fin (p.mainN s.q),
          min (∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0)
            ((Real.log (s.q : ℝ)) ^ 2) =
          ∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0 :=
        fun c => min_eq_left (hcol_cap t c)
      simp_rw [hmin_eq]
      have hsq : ∀ c : Fin (p.mainN s.q),
          (∑ e ∈ blockStageEarly s st i t, if earlyRaw s st ω e = c then s.blockWeight i (.inr e) else 0) ^ 2 =
          ∑ e₁ ∈ S, ∑ e₂ ∈ S,
            (if earlyRaw s st ω e₁ = c then s.blockWeight i (.inr e₁) else 0) *
            (if earlyRaw s st ω e₂ = c then s.blockWeight i (.inr e₂) else 0) :=
        fun c => by rw [sq, Finset.sum_mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : (∑ e₁ ∈ S, ∑ c : Fin (p.mainN s.q), ∑ e₂ ∈ S,
            (if earlyRaw s st ω e₁ = c then s.blockWeight i (.inr e₁) else 0) *
            (if earlyRaw s st ω e₂ = c then s.blockWeight i (.inr e₂) else 0)) =
          ∑ e₁ ∈ S, ∑ e₂ ∈ S,
            if earlyRaw s st ω e₁ = earlyRaw s st ω e₂ then
              s.blockWeight i (.inr e₁) * s.blockWeight i (.inr e₂)
            else 0 := by
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.sum_eq_single (earlyRaw s st ω e₁)]
        · by_cases h : earlyRaw s st ω e₁ = earlyRaw s st ω e₂
          · simp [h]
          · simp [h, Ne.symm h]
        · intro c _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hswap]
      have hdiag : ∀ e₁ ∈ S,
          (∑ e₂ ∈ S, if earlyRaw s st ω e₁ = earlyRaw s st ω e₂ then
              s.blockWeight i (.inr e₁) * s.blockWeight i (.inr e₂) else 0) =
          (s.blockWeight i (.inr e₁)) ^ 2 +
          ∑ e₂ ∈ S.erase e₁, if earlyRaw s st ω e₁ = earlyRaw s st ω e₂ then
            s.blockWeight i (.inr e₁) * s.blockWeight i (.inr e₂) else 0 := by
        intro e₁ he₁
        rw [← Finset.add_sum_erase S _ he₁, sq]
        simp only [↓reduceIte]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
      ring
    exact heq.le
  -- Step F: Sum the good-event upper bounds on `truncCrossSum` and `truncSameSum` over `t : Fin p.B`
  let Xt : Fin p.B → ℝ := fun t => ∑ e ∈ blockStageEarly s st i t, s.blockWeight i (.inr e)
  have hXt_nn : ∀ t, 0 ≤ Xt t := fun t => Finset.sum_nonneg fun e _ => s.hweight_nonneg i (.inr e)
  have hXt_sum : ∑ t : Fin p.B, Xt t ≤ s.cutRatio i * (s.q : ℝ) := by
    have hpart : ∑ t : Fin p.B, Xt t = ∑ e ∈ blockEarlySupp s i, s.blockWeight i (.inr e) := by
      dsimp [Xt]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e; simp [blockStageEarly]
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    have hsub : (blockEarlySupp s i).image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ :=
      Finset.subset_univ _
    have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
    exact ha.trans (s.hweight_sum_sites i)
  have hXt_sq_sum : ∑ t : Fin p.B, (Xt t) ^ 2 ≤ (s.cutRatio i * (s.q : ℝ)) ^ 2 := by
    have h1 : ∑ t : Fin p.B, (Xt t) ^ 2 ≤ (∑ t : Fin p.B, Xt t) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun t' => Xt t * Xt t')
        (fun t' _ => mul_nonneg (hXt_nn t) (hXt_nn t')) (Finset.mem_univ t)
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hXt_nn t) hXt_sum 2)
  have hCross_bd : ∑ t : Fin p.B, truncCrossSum s st ω i t ≤
      ((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000) +
        (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
    have hpt : ∀ t : Fin p.B, truncCrossSum s st ω i t ≤
        Xt t * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
          (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) := by
      intro t
      have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t)))))))))))))
      simp only [earlyBadEvent, Set.mem_ofPred_eq, not_and, not_le] at hnot
      exact (hnot hlarge).le
    calc
      ∑ t : Fin p.B, truncCrossSum s st ω i t
          ≤ ∑ t : Fin p.B, (Xt t * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
              (s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : Fin p.B, Xt t) * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (s.cutRatio i * (s.q : ℝ)) * (s.cutRatio i * (s.q : ℝ)) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        gcongr
        exact mul_nonneg (s.hcut_nonneg i) hq_pos.le
      _ = ((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        congr 1; field_simp [hq_pos.ne']
  have hSame_bd : ∑ t : Fin p.B, truncSameSum s st ω i t ≤
      ((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000) +
        (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
    have hpt : ∀ t : Fin p.B, truncSameSum s st ω i t ≤
        (Xt t) ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) + (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) := by
      intro t
      have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, t)))))))))))))
      simp only [earlyBadEvent, Set.mem_ofPred_eq, not_and, not_le] at hnot
      exact (hnot hlarge).le
    calc
      ∑ t : Fin p.B, truncSameSum s st ω i t
          ≤ ∑ t : Fin p.B, ((Xt t) ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
              (s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := Finset.sum_le_sum fun t _ => hpt t
      _ = (∑ t : Fin p.B, (Xt t) ^ 2) / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (s.cutRatio i * (s.q : ℝ)) ^ 2 / ((599985 : ℝ) / 1000000 * (s.q : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        gcongr
      _ = ((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000) +
            (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) := by
        congr 1; field_simp [hq_pos.ne']
  -- Step G: Combine! `(1 + 1.02 h_*^2 + 3 h_*) + 3 / 0.599985 ≤ 1.02 h_*^2 + 3 h_* + 9 = Jconst p`!
  rw [hfull_eq]
  have hcoeff : (1 : ℝ) + (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ) +
      3 / ((599985 : ℝ) / 1000000) ≤ Jconst p := by
    unfold Jconst; linarith
  have hC2q : 0 ≤ ((s.cutRatio i) ^ 2) * (s.q : ℝ) := by positivity
  have hqlog_nn : 0 ≤ (s.q : ℝ) / Real.log (s.q : ℝ) := by positivity
  have hcomb_main :
      (1 + (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
        2 * (((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000)) +
        (((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000)) ≤
      Jconst p * ((s.cutRatio i) ^ 2) * (s.q : ℝ) := by
    have heq :
        (1 + (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ)) * ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
          2 * (((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000)) +
          (((s.cutRatio i) ^ 2) * (s.q : ℝ) / ((599985 : ℝ) / 1000000)) =
        ((1 : ℝ) + (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ) +
          3 / ((599985 : ℝ) / 1000000)) * (((s.cutRatio i) ^ 2) * (s.q : ℝ)) := by ring
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff hC2q
  have hcomb_err :
      ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) +
        2 * ((p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ)))) +
        (p.B : ℝ) * ((s.q : ℝ) / (2 * Real.log (s.q : ℝ))) ≤
      ((3 * p.B + 2 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
    have heq1 : (s.q : ℝ) / (2 * Real.log (s.q : ℝ)) = ((s.q : ℝ) / Real.log (s.q : ℝ)) / 2 := by ring
    rw [heq1]
    push_cast
    nlinarith
  linarith [hord_ord, hCross_le, hCross_bd, hSame_le, hSame_bd]

lemma earlyOutput_unfin_deg {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q)
    (herr : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ)
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j)
    (x : s.Site) :
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => earlyAssign s st hh ω e
    (((Finset.univ.filter fun y : s.Site => s.H.Adj x y ∧ fMain y = none).card : ℕ) : ℝ) ≤
      p.η * (s.q : ℝ) := by
  classical
  intro fMain
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hord_none := ord_none_cases s st
  let Uord := Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} => s.H.Adj x (.inl u) ∧ st.f_ord u = none
  let Uear := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ earlyAssign s st hh ω e = none
  have hsplit_card : ((Finset.univ.filter fun y : s.Site => s.H.Adj x y ∧ fMain y = none).card : ℝ) =
      (Uord.card : ℝ) + (Uear.card : ℝ) := by
    have heq : (Finset.univ.filter fun y : s.Site => s.H.Adj x y ∧ fMain y = none) =
        Uord.image Sum.inl ∪ Uear.image Sum.inr := by
      ext y; cases y <;> simp [Uord, Uear, fMain]
    rw [heq, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Nat.cast_add]
    · rw [Finset.disjoint_left]; intro y h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩; cases h
  -- Ordinary unfinished degree `≤ 0.008 η q + (B + 1) q / log q`
  have hord_le : (Uord.card : ℝ) ≤ (8 : ℝ) / 1000 * p.η * (s.q : ℝ) +
      ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
    have hsub : Uord ⊆ (st.pilotBlanks.filter fun u => s.H.Adj x (.inl u)) ∪
        (Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨hadj, hnone⟩
      rcases hord_none u hnone with hpb | hV
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpb, hadj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨st.ordStage u, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hV, rfl⟩, hnone⟩⟩)
    have hcard_le : (Uord.card : ℝ) ≤
        ((st.pilotBlanks.filter fun u => s.H.Adj x (.inl u)).card : ℝ) +
        ∑ k : Fin p.B, (((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hbi : ((Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none).card ≤
          ∑ k : Fin p.B, ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none).card :=
        Finset.card_biUnion_le
      exact_mod_cast h1.trans (Nat.add_le_add_left hbi _)
    have hsum_Vk : (∑ k : Fin p.B,
          ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).card : ℝ)) ≤ (s.q : ℝ) := by
      have hnat : (∑ k : Fin p.B,
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).card) ≤ s.q := by
        rw [← Finset.card_biUnion]
        · have hsub2 : ((Finset.univ : Finset (Fin p.B)).biUnion fun k =>
              Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).image (Sum.inl : _ → s.Site) ⊆
              Finset.univ.filter fun y : s.Site => s.H.Adj x y := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
            rcases Finset.mem_biUnion.1 hu with ⟨k, _, huk⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 huk).2.1⟩
          calc
            _ = (((Finset.univ : Finset (Fin p.B)).biUnion _).image (Sum.inl : _ → s.Site)).card :=
              (Finset.card_image_of_injective _ Sum.inl_injective).symm
            _ ≤ (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := Finset.card_le_card hsub2
            _ ≤ s.q := H_deg_site_le_q s x
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.2.2.symm.trans (Finset.mem_filter.1 h2).2.2.2)
      exact_mod_cast hnat
    have hstages : (∑ k : Fin p.B, (((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none).card : ℝ)) ≤
        (7 : ℝ) / 1000 * p.η * (s.q : ℝ) + (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
      calc
        _ ≤ ∑ k : Fin p.B, ((7 : ℝ) / 1000 * p.η *
              ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).card : ℝ) +
              (s.q : ℝ) / Real.log (s.q : ℝ)) :=
          Finset.sum_le_sum fun k _ => st.hord_unfin_deg x k k.2
        _ = (7 : ℝ) / 1000 * p.η * (∑ k : Fin p.B,
              ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                s.H.Adj x (.inl u) ∧ u ∈ st.V_rem ∧ st.ordStage u = k).card : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (7 : ℝ) / 1000 * p.η * (s.q : ℝ) + (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          gcongr; positivity [p.η_pos]
    have hpb := st.hpilot_blank_deg x
    push_cast
    linarith
  -- Early unfinished degree `≤ 0.04 η q` (from avoiding Types 2, 5, 8)
  have hear_le : (Uear.card : ℝ) ≤ (4 : ℝ) / 100 * p.η * (s.q : ℝ) := by
    let Sall := Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e)
    let St : Fin p.B → Finset (Fin s.numEarly) := fun t =>
      Finset.univ.filter fun e : Fin s.numEarly => s.H.Adj x (.inr e) ∧ st.earlyStage e = t
    have hSall_le : (Sall.card : ℝ) ≤ (s.q : ℝ) := by
      have h1 : Sall.card ≤ (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card := by
        refine Finset.card_le_card_of_injOn Sum.inr ?_ ?_
        · intro e he; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2⟩)
        · intro _ _ _ _ h; exact Sum.inr.inj h
      exact_mod_cast h1.trans (H_deg_site_le_q s x)
    have hSt_sum : ∑ t : Fin p.B, ((St t).card : ℝ) = (Sall.card : ℝ) := by
      have hnat : ∑ t : Fin p.B, (St t).card = Sall.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext e; simp [St, Sall]
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e h1 h2; exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
      exact_mod_cast hnat
    have hUear_split : (Uear.card : ℝ) ≤
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then (1 : ℝ) else 0) +
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then (1 : ℝ) else 0) +
        (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then (1 : ℝ) else 0) := by
      have h1 : (Uear.card : ℝ) = ∑ e ∈ Sall, if earlyAssign s st hh ω e = none then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        have heq : Sall.filter (fun e => earlyAssign s st hh ω e = none) = Uear := by
          ext e; simp [Sall, Uear]
        rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpart_fn : ∀ f : Fin s.numEarly → ℝ, (∑ t : Fin p.B, ∑ e ∈ St t, f e) = ∑ e ∈ Sall, f e := by
        intro f
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr (by ext e; simp [St, Sall]) fun _ _ => rfl
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e h1 h2; exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
      rw [h1, hpart_fn, hpart_fn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hnone : earlyAssign s st hh ω e = none
      · simp only [hnone, ↓reduceIte]
        rcases (earlyAssign_eq_none_iff s st hh ω e).1 hnone with hc | hfm | hfp
        · simp only [hc, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfm, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfp, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hnone, ↓reduceIte]; split_ifs <;> linarith
    have hfm_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then (1 : ℝ) else 0) ≤
        (1 : ℝ) / 1000 * p.η * (Sall.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((1 : ℝ) / 1000 * p.η * ((St t).card : ℝ) +
              (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inl (x, t)))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (1 : ℝ) / 1000 * p.η * (∑ t : Fin p.B, ((St t).card : ℝ)) +
              (p.B : ℝ) * ((1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (1 : ℝ) / 1000 * p.η * (Sall.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
          rw [hSt_sum, mul_div_cancel₀ _ hB_pos.ne']
    have hcol_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then (1 : ℝ) else 0) ≤
        (4 : ℝ) / 10000 * p.η * (Sall.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((4 : ℝ) / 10000 * p.η * ((St t).card : ℝ) +
              (1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inr (.inr (.inr (.inl (x, t))))))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (4 : ℝ) / 10000 * p.η * (∑ t : Fin p.B, ((St t).card : ℝ)) +
              (p.B : ℝ) * ((1 : ℝ) / 100 * p.η * (s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (4 : ℝ) / 10000 * p.η * (Sall.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
          rw [hSt_sum, mul_div_cancel₀ _ hB_pos.ne']
    have hfp_bd : (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then (1 : ℝ) else 0) ≤
        (1 : ℝ) / 1000 * p.η * (Sall.card : ℝ) + (1 : ℝ) / 100 * p.η * (s.q : ℝ) := by
      have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))
      simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
      exact hnot.le
    have hSall_mul : ((24 : ℝ) / 10000 * p.η) * (Sall.card : ℝ) ≤ ((24 : ℝ) / 10000 * p.η) * (s.q : ℝ) :=
      mul_le_mul_of_nonneg_left hSall_le (by positivity [p.η_pos])
    have hηq_nn : 0 ≤ p.η * (s.q : ℝ) := mul_nonneg p.η_pos.le hq_pos.le
    linarith
  have herr_q : ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤ (1 : ℝ) / 1000 * p.η * (s.q : ℝ) := by
    have h1 : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η := by
      have hmin : min p.r TCC4Params.κ ≤ 1 := (min_le_left _ _).trans (by linarith [p.r_lt_half])
      exact herr.trans (by
        calc
          (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ ≤ (1 : ℝ) / 1000 * p.η * 1 :=
            mul_le_mul_of_nonneg_left hmin (by positivity [p.η_pos])
          _ = (1 : ℝ) / 1000 * p.η := mul_one _)
    calc
      ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
          = (((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ)) * (s.q : ℝ) := by ring
      _ ≤ ((1 : ℝ) / 1000 * p.η) * (s.q : ℝ) := mul_le_mul_of_nonneg_right h1 hq_pos.le
      _ = (1 : ℝ) / 1000 * p.η * (s.q : ℝ) := by ring
  rw [hsplit_card]
  have hηq_nn : 0 ≤ p.η * (s.q : ℝ) := mul_nonneg p.η_pos.le hq_pos.le
  linarith

lemma earlyOutput_unfin_res_head {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q)
    (hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ))
    (herr : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ)
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j)
    (w : Fin s.N) :
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => earlyAssign s st hh ω e
    (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none),
      ((Finset.univ.filter fun c : Fin s.q =>
        p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ)) ≤
      p.η * (p.rq s.q : ℝ) := by
  classical
  intro fMain
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hord_none := ord_none_cases s st
  let cardAt : s.Site → ℝ := fun x =>
    ((Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ)
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none), cardAt x) =
      (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none), cardAt (.inl u)) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
        (earlyResCard s w e : ℝ)) := by
    simp_rw [Finset.sum_filter]
    rw [Fintype.sum_sum_type]
    congr 1
  -- Ordinary part `≤ 0.008 η r_q + (B + 1) q / log q`
  have hord_le : (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
        cardAt (.inl u)) ≤
      (8 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
    let Ures := Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
      st.f_ord u = none ∧ ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
    have h1 : (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
          cardAt (.inl u)) ≤ (Ures.card : ℝ) := by
      calc
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
              if ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h := ord_resHead_card_le_one s w u
          by_cases hex : ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w
          · simp only [hex, ↓reduceIte] at h ⊢; dsimp only [cardAt]; exact_mod_cast h
          · simp only [hex, ↓reduceIte] at h ⊢; dsimp only [cardAt]; exact_mod_cast h
        _ = (Ures.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext u; simp [Ures]
    have hsub : Ures ⊆
        (st.pilotBlanks.filter fun u => ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w) ∪
        (Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k ∧
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).filter fun u => st.f_ord u = none := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨hnone, hres⟩
      rcases hord_none u hnone with hpb | hV
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpb, hres⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨st.ordStage u, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hV, rfl, hres⟩, hnone⟩⟩)
    have hcard_le : (Ures.card : ℝ) ≤
        ((st.pilotBlanks.filter fun u =>
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℝ) +
        ∑ k : Fin p.B, (((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k ∧
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).filter fun u => st.f_ord u = none).card : ℝ) := by
      have ha := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hbi : ((Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k ∧
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).filter fun u => st.f_ord u = none).card ≤
          ∑ k : Fin p.B, ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k ∧
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).filter fun u => st.f_ord u = none).card :=
        Finset.card_biUnion_le
      exact_mod_cast ha.trans (Nat.add_le_add_left hbi _)
    have hstages : (∑ k : Fin p.B, (((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k ∧
              ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).filter fun u => st.f_ord u = none).card : ℝ)) ≤
        (7 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
      calc
        _ ≤ ∑ k : Fin p.B, ((7 : ℝ) / 1000 * p.η *
              ((Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                u ∈ st.V_rem ∧ st.ordStage u = k ∧
                  ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℝ) +
              (s.q : ℝ) / Real.log (s.q : ℝ)) :=
          Finset.sum_le_sum fun k _ => st.hord_unfin_res_head w k k.2
        _ = (7 : ℝ) / 1000 * p.η * ((∑ k : Fin p.B,
              (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                u ∈ st.V_rem ∧ st.ordStage u = k ∧
                  ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ) +
            (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (7 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          gcongr
          · positivity [p.η_pos]
          · exact_mod_cast ord_resHead_sum_le_rq s st w
    have hpb := st.hpilot_blank_res_head w
    push_cast
    linarith
  -- Early part `≤ 0.08 η r_q` (from avoiding Types 3, 6, 9)
  have hear_le : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
        (earlyResCard s w e : ℝ)) ≤ (8 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
    let Sall := resHeadEarlySupp s w
    let St : Fin p.B → Finset (Fin s.numEarly) := fun t => Sall.filter fun e => st.earlyStage e = t
    let wres : Fin s.numEarly → ℝ := fun e => (earlyResCard s w e : ℝ) / 2
    have hWall_le : ∑ e ∈ Sall, wres e ≤ (p.rq s.q : ℝ) / 2 := by
      calc
        ∑ e ∈ Sall, wres e ≤ ∑ e : Fin s.numEarly, wres e :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = ((∑ e : Fin s.numEarly, earlyResCard s w e : ℕ) : ℝ) / 2 := by
          dsimp [wres]; rw [← Finset.sum_div, Nat.cast_sum]
        _ ≤ (p.rq s.q : ℝ) / 2 := div_le_div_of_nonneg_right (Nat.cast_le.2 (sum_earlyResCard_le_rq s w)) (by norm_num)
    have hpart_fn : ∀ f : Fin s.numEarly → ℝ, (∑ t : Fin p.B, ∑ e ∈ St t, f e) = ∑ e ∈ Sall, f e := by
      intro f
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext e; simp [St]) fun _ _ => rfl
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e h1 h2; exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hhalf : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
          (earlyResCard s w e : ℝ)) / 2 ≤
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then wres e else 0) +
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then wres e else 0) +
        (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then wres e else 0) := by
      have h1 : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
            (earlyResCard s w e : ℝ)) / 2 =
          ∑ e ∈ Sall, if earlyAssign s st hh ω e = none then wres e else 0 := by
        rw [Finset.sum_div, Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ _) fun e _ heNot => ?_).symm
        have h0 : earlyResCard s w e = 0 := by
          have : ¬ 0 < earlyResCard s w e := fun hpos => heNot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
          omega
        simp [h0]
      rw [h1, hpart_fn, hpart_fn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hw0 : 0 ≤ wres e := by positivity
      by_cases hnone : earlyAssign s st hh ω e = none
      · simp only [hnone, ↓reduceIte]
        rcases (earlyAssign_eq_none_iff s st hh ω e).1 hnone with hc | hfm | hfp
        · simp only [hc, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfm, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfp, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hnone, ↓reduceIte]; split_ifs <;> linarith
    have hfm_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then wres e else 0) ≤
        (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, wres e) + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((1 : ℝ) / 1000 * p.η * (∑ e ∈ St t, wres e) +
              (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inr (.inl (w, t))))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (1 : ℝ) / 1000 * p.η * (∑ t : Fin p.B, ∑ e ∈ St t, wres e) +
              (p.B : ℝ) * ((1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, wres e) + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
          rw [hpart_fn, mul_div_cancel₀ _ hB_pos.ne']
    have hcol_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then wres e else 0) ≤
        (4 : ℝ) / 10000 * p.η * (∑ e ∈ Sall, wres e) + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((4 : ℝ) / 10000 * p.η * (∑ e ∈ St t, wres e) +
              (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inl (w, t)))))))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (4 : ℝ) / 10000 * p.η * (∑ t : Fin p.B, ∑ e ∈ St t, wres e) +
              (p.B : ℝ) * ((1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (4 : ℝ) / 10000 * p.η * (∑ e ∈ Sall, wres e) + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
          rw [hpart_fn, mul_div_cancel₀ _ hB_pos.ne']
    have hfp_bd : (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then wres e else 0) ≤
        (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, wres e) + (1 : ℝ) / 100 * p.η * (p.rq s.q : ℝ) := by
      have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))))))
      simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
      exact hnot.le
    have hW_mul : ((24 : ℝ) / 10000 * p.η) * (∑ e ∈ Sall, wres e) ≤
        ((24 : ℝ) / 10000 * p.η) * ((p.rq s.q : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hWall_le (by positivity [p.η_pos])
    have hηr_nn : 0 ≤ p.η * (p.rq s.q : ℝ) := mul_nonneg p.η_pos.le (Nat.cast_nonneg _)
    linarith
  have herr_rq : ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤
      (2 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := by
    have h1 : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η * p.r :=
      herr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity [p.η_pos]))
    have hrq_mul : (1 : ℝ) / 1000 * p.η * (p.r * (s.q : ℝ)) ≤ (2 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := by
      have h2 : p.r * (s.q : ℝ) ≤ 2 * (p.rq s.q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (p.rq s.q)]
      calc
        (1 : ℝ) / 1000 * p.η * (p.r * (s.q : ℝ))
            ≤ (1 : ℝ) / 1000 * p.η * (2 * (p.rq s.q : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity [p.η_pos])
        _ = (2 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := by ring
    calc
      ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
          = (((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ)) * (s.q : ℝ) := by ring
      _ ≤ ((1 : ℝ) / 1000 * p.η * p.r) * (s.q : ℝ) := mul_le_mul_of_nonneg_right h1 hq_pos.le
      _ = (1 : ℝ) / 1000 * p.η * (p.r * (s.q : ℝ)) := by ring
      _ ≤ (2 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) := hrq_mul
  rw [hsplit]
  have hηr_nn : 0 ≤ p.η * (p.rq s.q : ℝ) := mul_nonneg p.η_pos.le (Nat.cast_nonneg _)
  linarith

lemma earlyOutput_unfin_block {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q)
    (herr : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ)
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j)
    (i : Fin s.numBlocks) :
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => earlyAssign s st hh ω e
    (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none), s.blockWeight i x) ≤
      (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) +
        (1 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by
  classical
  intro fMain
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hord_none := ord_none_cases s st
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none), s.blockWeight i x) =
      (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
        s.blockWeight i (.inl u)) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
        s.blockWeight i (.inr e)) := by
    simp_rw [Finset.sum_filter]
    rw [Fintype.sum_sum_type]
  -- Ordinary block unfinished `≤ 0.008 η C_i q + (B + 1) q / log q`
  have hord_le : (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
        s.blockWeight i (.inl u)) ≤
      (8 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) +
        ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
    have hsub : (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none) ⊆
        st.pilotBlanks ∪ (Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none := by
      intro u hu
      have hnone := (Finset.mem_filter.1 hu).2
      rcases hord_none u hnone with hpb | hV
      · exact Finset.mem_union_left _ hpb
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨st.ordStage u, Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hV, rfl⟩, hnone⟩⟩)
    have hsum_split : (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} => st.f_ord u = none),
          s.blockWeight i (.inl u)) ≤
        (∑ u ∈ st.pilotBlanks, s.blockWeight i (.inl u)) +
        ∑ k : Fin p.B, ∑ u ∈ (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k).filter (fun u => st.f_ord u = none),
          s.blockWeight i (.inl u) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => s.hweight_nonneg i (.inl u)
      have h2 := sum_union_le_of_nonneg (A := st.pilotBlanks)
        (B := (Finset.univ : Finset (Fin p.B)).biUnion fun k =>
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none)
        (f := fun u : {v : Fin s.N // v ∈ s.S} => s.blockWeight i (.inl u))
        (fun u _ => s.hweight_nonneg i (.inl u))
      have h3 := sum_biUnion_le_of_nonneg (s := (Finset.univ : Finset (Fin p.B)))
        (t := fun k => (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
          u ∈ st.V_rem ∧ st.ordStage u = k).filter fun u => st.f_ord u = none)
        (f := fun u => s.blockWeight i (.inl u)) (fun u => s.hweight_nonneg i (.inl u))
      linarith
    have hVk_tot : (∑ k : Fin p.B, ∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
          u ∈ st.V_rem ∧ st.ordStage u = k), s.blockWeight i (.inl u)) ≤ s.cutRatio i * (s.q : ℝ) := by
      rw [← Finset.sum_biUnion]
      · have hsub2 : ((Finset.univ : Finset (Fin p.B)).biUnion fun k =>
            Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
              u ∈ st.V_rem ∧ st.ordStage u = k).image (Sum.inl : _ → s.Site) ⊆ Finset.univ :=
          Finset.subset_univ _
        have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun z _ _ => s.hweight_nonneg i z
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)] at ha
        exact ha.trans (s.hweight_sum_sites i)
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u h1 h2; exact hne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
    have hstages : (∑ k : Fin p.B, ∑ u ∈ (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            u ∈ st.V_rem ∧ st.ordStage u = k).filter (fun u => st.f_ord u = none),
          s.blockWeight i (.inl u)) ≤
        (7 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) +
          (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
      calc
        _ ≤ ∑ k : Fin p.B, ((7 : ℝ) / 1000 * p.η *
              (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
                u ∈ st.V_rem ∧ st.ordStage u = k), s.blockWeight i (.inl u)) +
              (s.q : ℝ) / Real.log (s.q : ℝ)) :=
          Finset.sum_le_sum fun k _ => st.hord_unfin_block i k k.2
        _ = (7 : ℝ) / 1000 * p.η * (∑ k : Fin p.B, ∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
              u ∈ st.V_rem ∧ st.ordStage u = k), s.blockWeight i (.inl u)) +
            (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (7 : ℝ) / 1000 * p.η * (s.cutRatio i * (s.q : ℝ)) +
            (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
          gcongr; positivity [p.η_pos]
        _ = (7 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) +
            (p.B : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by ring
    have hpb := st.hpilot_blank_block i
    push_cast
    linarith
  -- Early block unfinished `≤ 0.003 η C_i q + 0.003 η κ q` (from avoiding Types 4, 7, 10)
  have hear_le : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
        s.blockWeight i (.inr e)) ≤
      (3 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) +
        (3 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
    let Sall := blockEarlySupp s i
    let St : Fin p.B → Finset (Fin s.numEarly) := fun t => blockStageEarly s st i t
    have hWall_le : ∑ e ∈ Sall, s.blockWeight i (.inr e) ≤ s.cutRatio i * (s.q : ℝ) := by
      have hsub : Sall.image (Sum.inr : Fin s.numEarly → s.Site) ⊆ Finset.univ := Finset.subset_univ _
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => s.hweight_nonneg i z
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at ha
      exact ha.trans (s.hweight_sum_sites i)
    have hpart_fn : ∀ f : Fin s.numEarly → ℝ, (∑ t : Fin p.B, ∑ e ∈ St t, f e) = ∑ e ∈ Sall, f e := by
      intro f
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext e; simp [St, blockStageEarly, Sall]) fun _ _ => rfl
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e h1 h2; exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hUear_split : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
          s.blockWeight i (.inr e)) ≤
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then s.blockWeight i (.inr e) else 0) +
        (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then s.blockWeight i (.inr e) else 0) +
        (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then s.blockWeight i (.inr e) else 0) := by
      have h1 : (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly => earlyAssign s st hh ω e = none),
            s.blockWeight i (.inr e)) =
          ∑ e ∈ Sall, if earlyAssign s st hh ω e = none then s.blockWeight i (.inr e) else 0 := by
        rw [Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ _) fun e _ heNot => ?_).symm
        have hw0 : s.blockWeight i (.inr e) = 0 := by
          rcases eq_or_lt_of_le (s.hweight_nonneg i (.inr e)) with h0 | hpos
          · exact h0.symm
          · exact absurd (mem_blockEarlySupp_of_weight_pos s hpos) heNot
        simp [hw0]
      rw [h1, hpart_fn, hpart_fn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have hw0 := s.hweight_nonneg i (.inr e)
      by_cases hnone : earlyAssign s st hh ω e = none
      · simp only [hnone, ↓reduceIte]
        rcases (earlyAssign_eq_none_iff s st hh ω e).1 hnone with hc | hfm | hfp
        · simp only [hc, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfm, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hfp, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hnone, ↓reduceIte]; split_ifs <;> linarith
    have hfm_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyFailMenu s st hh ω e then s.blockWeight i (.inr e) else 0) ≤
        (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, s.blockWeight i (.inr e)) +
          (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((1 : ℝ) / 1000 * p.η * (∑ e ∈ St t, s.blockWeight i (.inr e)) +
              (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inr (.inr (.inl (i, t)))))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (1 : ℝ) / 1000 * p.η * (∑ t : Fin p.B, ∑ e ∈ St t, s.blockWeight i (.inr e)) +
              (p.B : ℝ) * ((1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, s.blockWeight i (.inr e)) +
              (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
          rw [hpart_fn, mul_div_cancel₀ _ hB_pos.ne']
    have hcol_bd : (∑ t : Fin p.B, ∑ e ∈ St t, if earlyCollided s st ω e then s.blockWeight i (.inr e) else 0) ≤
        (4 : ℝ) / 10000 * p.η * (∑ e ∈ Sall, s.blockWeight i (.inr e)) +
          (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
      calc
        _ ≤ ∑ t : Fin p.B, ((4 : ℝ) / 10000 * p.η * (∑ e ∈ St t, s.blockWeight i (.inr e)) +
              (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, t))))))))
          simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
          exact hnot.le
        _ = (4 : ℝ) / 10000 * p.η * (∑ t : Fin p.B, ∑ e ∈ St t, s.blockWeight i (.inr e)) +
              (p.B : ℝ) * ((1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) / (p.B : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (4 : ℝ) / 10000 * p.η * (∑ e ∈ Sall, s.blockWeight i (.inr e)) +
              (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
          rw [hpart_fn, mul_div_cancel₀ _ hB_pos.ne']
    have hfp_bd : (∑ e ∈ Sall, if earlyFailPrefix s hh ω e then s.blockWeight i (.inr e) else 0) ≤
        (1 : ℝ) / 1000 * p.η * (∑ e ∈ Sall, s.blockWeight i (.inr e)) +
          (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
      have hnot := hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))))
      simp only [earlyBadEvent, Set.mem_ofPred_eq, not_le] at hnot
      exact hnot.le
    have hW_mul : ((24 : ℝ) / 10000 * p.η) * (∑ e ∈ Sall, s.blockWeight i (.inr e)) ≤
        ((24 : ℝ) / 10000 * p.η) * (s.cutRatio i * (s.q : ℝ)) :=
      mul_le_mul_of_nonneg_left hWall_le (by positivity [p.η_pos])
    have hηC : 0 ≤ p.η * s.cutRatio i * (s.q : ℝ) := by positivity [p.η_pos, s.hcut_nonneg i]
    linarith
  have herr_κ : ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤
      (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by
    have h1 : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 1000 * p.η * TCC4Params.κ :=
      herr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity [p.η_pos]))
    calc
      ((p.B + 1 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
          = (((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ)) * (s.q : ℝ) := by ring
      _ ≤ ((1 : ℝ) / 1000 * p.η * TCC4Params.κ) * (s.q : ℝ) := mul_le_mul_of_nonneg_right h1 hq_pos.le
      _ = (1 : ℝ) / 1000 * p.η * TCC4Params.κ * (s.q : ℝ) := by ring
  rw [hsplit]
  have hηC : 0 ≤ p.η * s.cutRatio i * (s.q : ℝ) := by positivity [p.η_pos, s.hcut_nonneg i]
  have hηκ : 0 ≤ p.η * TCC4Params.κ * (s.q : ℝ) := by
    have : (0 : ℝ) ≤ TCC4Params.κ := by unfold TCC4Params.κ; norm_num
    positivity [p.η_pos]
  linarith

/-- Assemble `EarlyOutput s st` from a good configuration `ω : EarlySpace s`. -/
noncomputable def earlyOutputOfGood {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
    (hh : p.hstar ≤ p.mainN s.q)
    (hlog2 : 2 ≤ Real.log (s.q : ℝ))
    (hlogB : (p.B : ℝ) ≤ Real.log (s.q : ℝ))
    (hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ))
    (herr : ((p.B + 1 : ℕ) : ℝ) / Real.log (s.q : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * min p.r TCC4Params.κ)
    (hB_le_n : p.B ≤ p.mainN s.q)
    (ω : EarlySpace s) (hgood : ∀ j : EarlyBadIdx s, ω ∉ earlyBadEvent s st hh j) :
    EarlyOutput s st where
  f_early := earlyAssign s st hh ω
  hf_early_proper := earlyAssign_proper s st hh ω
  hf_early_vs_ord := earlyAssign_vs_ord s st hh ω
  hf_early_zero_send := earlyAssign_zero_send s st hh ω
  hsmall_early_light := earlyOutput_small_light s st hh hlog2 ω hgood
  hlarge_prod_all := earlyOutput_large_prod s st hh hlog2 hlogB hB_le_n ω hgood
  hunfin_deg := earlyOutput_unfin_deg s st hh herr ω hgood
  hunfin_res_head := earlyOutput_unfin_res_head s st hh hrq99 herr ω hgood
  hunfin_block := earlyOutput_unfin_block s st hh herr ω hgood

/-- Main Early-Phase theorem: for all `p : TCC4Params`, there exists `d₀` such that any
`OrdinaryStageState s p.B` with `d₀ ≤ s.d` yields a valid `EarlyOutput s st`. -/
theorem early_phase_exists (hLoc : LocalConcentrationStmt) (hExp : ExpJointTailStmt)
    (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d →
      ∀ st : OrdinaryStageState s p.B, Nonempty (EarlyOutput s st) := by
  obtain ⟨d₀, hd₀⟩ := early_lll_exists hLoc hExp p
  refine ⟨d₀, fun s hd st => ?_⟩
  obtain ⟨_, hh, hlog2, hlogB, hrq99, herr, hB_le_n, ω, hgood⟩ := hd₀ s hd st
  exact ⟨earlyOutputOfGood s st hh hlog2 hlogB hrq99 herr hB_le_n ω hgood⟩

end TCC4.M4
