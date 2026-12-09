module

public import TCC4.Contracts

@[expose] public section

/-!
# Alternating Paths on Two Partial Matchings

Shared elementary engine for:
1. Kempe chains in Vizing's theorem (`Vizing.lean`);
2. Two-color exterior alternating paths AND linked opposite-sign endpoint chains
   in Exterior Balancing (`ExteriorBalancing.lean`).

Crucially, `M₁` and `M₂` are NOT required to be edge-disjoint: any walk starting
at a vertex `u` with `M₂.mate u = none` is strictly vertex-simple, terminates at
a unique endpoint `w`, reverses identically from `w`, and its vertex set is closed
under both `M₁` and `M₂`.
-/

namespace TCC4.M1

/-- A symmetric, irreflexive partial matching on `α`. -/
structure PartialMatching (α : Type*) where
  mate : α → Option α
  symm : ∀ {u v}, mate u = some v → mate v = some u
  irrefl : ∀ u, mate u ≠ some u

namespace PartialMatching

variable {α : Type*} (M : PartialMatching α)

lemma mate_eq_some_iff {u v : α} : M.mate u = some v ↔ M.mate v = some u :=
  ⟨M.symm, M.symm⟩

lemma ne_of_mate_eq_some {u v : α} (h : M.mate u = some v) : u ≠ v := by
  intro heq
  subst heq
  exact M.irrefl u h

lemma mate_injective {u₁ u₂ v : α} (h₁ : M.mate u₁ = some v) (h₂ : M.mate u₂ = some v) :
    u₁ = u₂ := by
  have h1' := M.symm h₁
  have h2' := M.symm h₂
  rw [h1'] at h2'
  exact Option.some.inj h2'

/-- Alternating walk starting at `u`, stepping by `M₁` on even steps and `M₂` on odd steps. -/
def altWalk (M₁ M₂ : PartialMatching α) (u : α) : ℕ → Option α
  | 0 => some u
  | k + 1 => (altWalk M₁ M₂ u k).bind (fun x => if Even k then M₁.mate x else M₂.mate x)

lemma altWalk_zero (M₁ M₂ : PartialMatching α) (u : α) :
    altWalk M₁ M₂ u 0 = some u := rfl

lemma altWalk_succ_of_some {M₁ M₂ : PartialMatching α} {u x : α} {k : ℕ}
    (h : altWalk M₁ M₂ u k = some x) :
    altWalk M₁ M₂ u (k + 1) = (if Even k then M₁.mate x else M₂.mate x) := by
  simp [altWalk, h]

lemma altWalk_succ_of_none {M₁ M₂ : PartialMatching α} {u : α} {k : ℕ}
    (h : altWalk M₁ M₂ u k = none) :
    altWalk M₁ M₂ u (k + 1) = none := by
  simp [altWalk, h]

lemma altWalk_none_of_le {M₁ M₂ : PartialMatching α} {u : α} {k m : ℕ}
    (h : altWalk M₁ M₂ u k = none) (hkm : k ≤ m) :
    altWalk M₁ M₂ u m = none := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact altWalk_succ_of_none ih

lemma altWalk_isSome_of_le {M₁ M₂ : PartialMatching α} {u : α} {k m : ℕ}
    (h : (altWalk M₁ M₂ u m).isSome) (hkm : k ≤ m) :
    (altWalk M₁ M₂ u k).isSome := by
  cases hk : altWalk M₁ M₂ u k with
  | none =>
    have hm := altWalk_none_of_le hk hkm
    rw [hm] at h
    simp at h
  | some _ => rfl

lemma altWalk_exists_of_le {M₁ M₂ : PartialMatching α} {u x : α} {k m : ℕ}
    (h : altWalk M₁ M₂ u m = some x) (hkm : k ≤ m) :
    ∃ y, altWalk M₁ M₂ u k = some y := by
  have hs : (altWalk M₁ M₂ u k).isSome := altWalk_isSome_of_le (by simp [h]) hkm
  exact Option.isSome_iff_exists.1 hs

/-- Vertex simplicity of an alternating walk starting at `u` with `M₂.mate u = none`. -/
theorem altWalk_injective {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    ∀ {i j : ℕ} {x : α},
      altWalk M₁ M₂ u i = some x → altWalk M₁ M₂ u j = some x → i = j := by
  have hmain : ∀ j : ℕ, ∀ i < j, ∀ x : α,
      altWalk M₁ M₂ u i = some x → altWalk M₁ M₂ u j = some x → False := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hij x hi hj
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hij2
      · -- `j = i + 1`
        rw [altWalk_succ_of_some hi] at hj
        split_ifs at hj
        · exact M₁.irrefl x hj
        · exact M₂.irrefl x hj
      · -- `i + 1 < j`, so `j ≥ 2`
        obtain ⟨y, hy⟩ := altWalk_exists_of_le hj (Nat.sub_le j 1)
        have hj_step : altWalk M₁ M₂ u (j - 1 + 1) = some x := by
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
        rw [altWalk_succ_of_some hy] at hj_step
        cases i with
        | zero =>
          have hxu : x = u := Option.some.inj hi.symm
          rw [hxu] at hj_step
          by_cases hev : Even (j - 1)
          · simp only [hev, ite_true] at hj_step
            have hM1u : M₁.mate u = some y := M₁.symm hj_step
            have h1 : altWalk M₁ M₂ u 1 = some y := by
              simpa [altWalk] using hM1u
            have hlt : 1 < j - 1 := by
              rcases hev with ⟨m, hm⟩
              omega
            exact ih (j - 1) (by omega) 1 hlt y h1 hy
          · simp only [hev, ite_false] at hj_step
            have hM2u : M₂.mate u = some y := M₂.symm hj_step
            rw [h0] at hM2u
            simp at hM2u
        | succ i' =>
          obtain ⟨z, hz⟩ := altWalk_exists_of_le hi (Nat.le_succ i')
          have hi_step := hi
          rw [altWalk_succ_of_some hz] at hi_step
          by_cases hevi : Even i' <;> by_cases hevj : Even (j - 1)
          · simp only [hevi, ite_true] at hi_step
            simp only [hevj, ite_true] at hj_step
            have hzy : z = y := M₁.mate_injective hi_step hj_step
            subst hzy
            exact ih (j - 1) (by omega) i' (by omega) z hz hy
          · simp only [hevi, ite_true] at hi_step
            simp only [hevj, ite_false] at hj_step
            have hodd_succ : ¬ Even (i' + 1) := by
              rcases hevi with ⟨m, hm⟩
              rintro ⟨r, hr⟩
              omega
            have hnext : altWalk M₁ M₂ u (i' + 2) = M₂.mate x := by
              have hs := altWalk_succ_of_some hi
              simpa [hodd_succ] using hs
            have hM2x : M₂.mate x = some y := M₂.symm hj_step
            rw [hM2x] at hnext
            have hlt : i' + 2 < j - 1 := by
              rcases hevi with ⟨m, hm⟩
              rcases Nat.even_or_odd (j - 1) with he | ⟨r, hr⟩
              · exact absurd he hevj
              · omega
            exact ih (j - 1) (by omega) (i' + 2) hlt y hnext hy
          · simp only [hevi, ite_false] at hi_step
            simp only [hevj, ite_true] at hj_step
            have hev_succ : Even (i' + 1) := by
              rcases Nat.even_or_odd i' with he | ⟨m, hm⟩
              · exact absurd he hevi
              · exact ⟨m + 1, by omega⟩
            have hnext : altWalk M₁ M₂ u (i' + 2) = M₁.mate x := by
              have hs := altWalk_succ_of_some hi
              simpa [hev_succ] using hs
            have hM1x : M₁.mate x = some y := M₁.symm hj_step
            rw [hM1x] at hnext
            have hlt : i' + 2 < j - 1 := by
              rcases hevj with ⟨r, hr⟩
              rcases Nat.even_or_odd i' with he | ⟨m, hm⟩
              · exact absurd he hevi
              · omega
            exact ih (j - 1) (by omega) (i' + 2) hlt y hnext hy
          · simp only [hevi, ite_false] at hi_step
            simp only [hevj, ite_false] at hj_step
            have hzy : z = y := M₂.mate_injective hi_step hj_step
            subst hzy
            exact ih (j - 1) (by omega) i' (by omega) z hz hy
  intro i j x hi hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (hmain j i hij x hi hj)
  · rfl
  · exact False.elim (hmain i j hji x hj hi)

/-- On a finite type, an alternating walk starting at `u` with `M₂.mate u = none`
terminates in strictly fewer than `Fintype.card α` steps. -/
theorem altWalk_terminates [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    ∃ L : ℕ, L < Fintype.card α ∧
      (altWalk M₁ M₂ u L).isSome ∧ altWalk M₁ M₂ u (L + 1) = none := by
  classical
  have hnone_card : altWalk M₁ M₂ u (Fintype.card α) = none := by
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    let f : Fin (Fintype.card α + 1) → α := fun k =>
      (altWalk M₁ M₂ u k.1).get (altWalk_isSome_of_le (by simp [hx]) (Nat.le_of_lt_succ k.2))
    have hinj : Function.Injective f := by
      intro k₁ k₂ heq
      have h1 : altWalk M₁ M₂ u k₁.1 = some (f k₁) := (Option.some_get _).symm
      have h2 : altWalk M₁ M₂ u k₂.1 = some (f k₂) := (Option.some_get _).symm
      rw [heq] at h1
      exact Fin.ext (altWalk_injective h0 h1 h2)
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle
    omega
  have hex : ∃ n : ℕ, altWalk M₁ M₂ u n = none := ⟨Fintype.card α, hnone_card⟩
  let n := Nat.find hex
  have hn_none : altWalk M₁ M₂ u n = none := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0n
    have hn0 : n = 0 := by omega
    rw [hn0, altWalk_zero] at hn_none
    simp at hn_none
  have hn_le : n ≤ Fintype.card α := Nat.find_min' hex hnone_card
  refine ⟨n - 1, by omega, ?_, ?_⟩
  · have hlt : n - 1 < n := by omega
    have hne : altWalk M₁ M₂ u (n - 1) ≠ none := Nat.find_min hex hlt
    exact Option.isSome_iff_ne_none.2 hne
  · rwa [Nat.sub_add_cancel hn_pos]

/-- Exact length `L` of the maximal alternating walk starting at `u` (`M₂.mate u = none`). -/
noncomputable def altLen [Fintype α] (M₁ M₂ : PartialMatching α) (u : α)
    (h0 : M₂.mate u = none) : ℕ :=
  Classical.choose (altWalk_terminates (M₁ := M₁) (M₂ := M₂) h0)

lemma altLen_spec [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    altLen M₁ M₂ u h0 < Fintype.card α ∧
    (altWalk M₁ M₂ u (altLen M₁ M₂ u h0)).isSome ∧
    altWalk M₁ M₂ u (altLen M₁ M₂ u h0 + 1) = none :=
  Classical.choose_spec (altWalk_terminates (M₁ := M₁) (M₂ := M₂) h0)

lemma altLen_unique [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {L : ℕ}
    (hs : (altWalk M₁ M₂ u L).isSome) (hn : altWalk M₁ M₂ u (L + 1) = none) :
    altLen M₁ M₂ u h0 = L := by
  have hsp := altLen_spec (M₁ := M₁) h0
  rcases lt_trichotomy (altLen M₁ M₂ u h0) L with hlt | heq | hgt
  · have hnone := altWalk_none_of_le hsp.2.2 (Nat.succ_le_of_lt hlt)
    rw [hnone] at hs
    simp at hs
  · exact heq
  · have hnone := altWalk_none_of_le hn (Nat.succ_le_of_lt hgt)
    have hs' := hsp.2.1
    rw [hnone] at hs'
    simp at hs'

/-- Vertex at step `k ≤ altLen` along the maximal alternating walk. -/
noncomputable def altVert [Fintype α] (M₁ M₂ : PartialMatching α) (u : α)
    (h0 : M₂.mate u = none) (k : ℕ) (hk : k ≤ altLen M₁ M₂ u h0) : α :=
  (altWalk M₁ M₂ u k).get (altWalk_isSome_of_le (altLen_spec (M₁ := M₁) h0).2.1 hk)

lemma altWalk_eq_some_altVert [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {k : ℕ} (hk : k ≤ altLen M₁ M₂ u h0) :
    altWalk M₁ M₂ u k = some (altVert M₁ M₂ u h0 k hk) :=
  (Option.some_get _).symm

/-- Terminal vertex of the maximal alternating walk starting at `u`. -/
noncomputable def altEnd [Fintype α] (M₁ M₂ : PartialMatching α) (u : α)
    (h0 : M₂.mate u = none) : α :=
  altVert M₁ M₂ u h0 (altLen M₁ M₂ u h0) le_rfl

lemma altWalk_altLen_eq_some_altEnd [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    altWalk M₁ M₂ u (altLen M₁ M₂ u h0) = some (altEnd M₁ M₂ u h0) :=
  altWalk_eq_some_altVert (M₁ := M₁) h0 le_rfl

lemma altEnd_mate_none [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    (if Even (altLen M₁ M₂ u h0) then M₁.mate (altEnd M₁ M₂ u h0)
     else M₂.mate (altEnd M₁ M₂ u h0)) = none := by
  have h1 := (altLen_spec (M₁ := M₁) h0).2.2
  rw [altWalk_succ_of_some (altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0)] at h1
  exact h1

lemma altLen_pos_of_mate_ne_none [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) (h1 : M₁.mate u ≠ none) :
    0 < altLen M₁ M₂ u h0 := by
  by_contra hle
  have hL0 : altLen M₁ M₂ u h0 = 0 := by omega
  have hn := (altLen_spec (M₁ := M₁) h0).2.2
  rw [hL0] at hn
  simp [altWalk] at hn
  exact h1 hn

lemma altEnd_ne_start_of_mate_ne_none [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) (h1 : M₁.mate u ≠ none) :
    altEnd M₁ M₂ u h0 ≠ u := by
  intro heq
  have hpos := altLen_pos_of_mate_ne_none h0 h1
  have hL := altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0
  rw [heq] at hL
  have h0w : altWalk M₁ M₂ u 0 = some u := rfl
  have hEq0 := altWalk_injective h0 hL h0w
  omega

lemma altEnd_other_mate_ne_none [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) (h1 : M₁.mate u ≠ none) :
    (if Even (altLen M₁ M₂ u h0) then M₂.mate (altEnd M₁ M₂ u h0)
     else M₁.mate (altEnd M₁ M₂ u h0)) ≠ none := by
  set L := altLen M₁ M₂ u h0
  have hpos : 0 < L := altLen_pos_of_mate_ne_none h0 h1
  have hprev : altWalk M₁ M₂ u (L - 1) = some (altVert M₁ M₂ u h0 (L - 1) (by omega)) :=
    altWalk_eq_some_altVert (M₁ := M₁) h0 (by omega)
  have hstep : altWalk M₁ M₂ u (L - 1 + 1) = some (altEnd M₁ M₂ u h0) := by
    rw [Nat.sub_add_cancel hpos]
    exact altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0
  rw [altWalk_succ_of_some hprev] at hstep
  by_cases hev : Even L
  · have hodd : ¬ Even (L - 1) := by
      rcases hev with ⟨m, hm⟩
      rintro ⟨r, hr⟩
      omega
    simp only [hodd, ite_false] at hstep
    simp only [hev, ite_true]
    rw [M₂.symm hstep]
    exact Option.some_ne_none _
  · have hev1 : Even (L - 1) := by
      rcases Nat.even_or_odd L with he | ⟨m, hm⟩
      · exact absurd he hev
      · exact ⟨m, by omega⟩
    simp only [hev1, ite_true] at hstep
    simp only [hev, ite_false]
    rw [M₁.symm hstep]
    exact Option.some_ne_none _

/-- Reversal theorem: walking back from `w = altEnd` visits the exact same vertices in reverse. -/
theorem altWalk_reverse [Fintype α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) :
    let L := altLen M₁ M₂ u h0
    let w := altEnd M₁ M₂ u h0
    let M₁' := if Even L then M₂ else M₁
    let M₂' := if Even L then M₁ else M₂
    (∀ k ≤ L, altWalk M₁' M₂' w k = altWalk M₁ M₂ u (L - k)) ∧
    altWalk M₁' M₂' w (L + 1) = none := by
  set L := altLen M₁ M₂ u h0
  set w := altEnd M₁ M₂ u h0
  let M₁' := if Even L then M₂ else M₁
  let M₂' := if Even L then M₁ else M₂
  have hrev : ∀ k ≤ L, altWalk M₁' M₂' w k = altWalk M₁ M₂ u (L - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, altWalk_zero]
      exact (altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0).symm
    | succ k ih =>
      intro hk
      have hkL : k ≤ L := Nat.le_of_succ_le hk
      have hcur : altWalk M₁' M₂' w k = some (altVert M₁ M₂ u h0 (L - k) (by omega)) := by
        rw [ih hkL]
        exact altWalk_eq_some_altVert (M₁ := M₁) h0 (by omega)
      have hprev : altWalk M₁ M₂ u (L - (k + 1)) =
          some (altVert M₁ M₂ u h0 (L - (k + 1)) (by omega)) :=
        altWalk_eq_some_altVert (M₁ := M₁) h0 (by omega)
      have hfwd : altWalk M₁ M₂ u (L - (k + 1) + 1) =
          some (altVert M₁ M₂ u h0 (L - k) (by omega)) := by
        have hidx : L - (k + 1) + 1 = L - k := by omega
        rw [hidx]
        exact altWalk_eq_some_altVert (M₁ := M₁) h0 (by omega)
      rw [altWalk_succ_of_some hprev] at hfwd
      rw [altWalk_succ_of_some hcur, hprev]
      by_cases hevL : Even L
      · simp only [M₁', M₂', hevL, ite_true]
        by_cases hevk : Even k
        · have hodd_idx : ¬ Even (L - (k + 1)) := by
            rcases hevL with ⟨a, ha⟩
            rcases hevk with ⟨b, hb⟩
            rintro ⟨c, hc⟩
            omega
          simp only [hevk, ite_true]
          simp only [hodd_idx, ite_false] at hfwd
          exact M₂.symm hfwd
        · have hev_idx : Even (L - (k + 1)) := by
            rcases hevL with ⟨a, ha⟩
            rcases Nat.even_or_odd k with he | ⟨b, hb⟩
            · exact absurd he hevk
            · exact ⟨a - b - 1, by omega⟩
          simp only [hevk, ite_false]
          simp only [hev_idx, ite_true] at hfwd
          exact M₁.symm hfwd
      · simp only [M₁', M₂', hevL, ite_false]
        by_cases hevk : Even k
        · have hev_idx : Even (L - (k + 1)) := by
            rcases Nat.even_or_odd L with he | ⟨a, ha⟩
            · exact absurd he hevL
            · rcases hevk with ⟨b, hb⟩
              exact ⟨a - b, by omega⟩
          simp only [hevk, ite_true]
          simp only [hev_idx, ite_true] at hfwd
          exact M₁.symm hfwd
        · have hodd_idx : ¬ Even (L - (k + 1)) := by
            rcases Nat.even_or_odd L with he | ⟨a, ha⟩
            · exact absurd he hevL
            · rcases Nat.even_or_odd k with he2 | ⟨b, hb⟩
              · exact absurd he2 hevk
              · rintro ⟨c, hc⟩; omega
          simp only [hevk, ite_false]
          simp only [hodd_idx, ite_false] at hfwd
          exact M₂.symm hfwd
  refine ⟨hrev, ?_⟩
  have hlast : altWalk M₁' M₂' w L = some u := by
    rw [hrev L le_rfl, Nat.sub_self, altWalk_zero]
  rw [altWalk_succ_of_some hlast]
  by_cases hevL : Even L
  · simp only [M₁', M₂', hevL, ite_true]
    exact h0
  · simp only [M₁', M₂', hevL, ite_false]
    exact h0

/-- The finite set of vertices visited by the maximal alternating walk from `u`. -/
noncomputable def altVerts [Fintype α] [DecidableEq α] (M₁ M₂ : PartialMatching α) (u : α)
    (h0 : M₂.mate u = none) : Finset α :=
  (Finset.range (altLen M₁ M₂ u h0 + 1)).attach.image fun k =>
    altVert M₁ M₂ u h0 k.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2))

lemma mem_altVerts_iff [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {x : α} :
    x ∈ altVerts M₁ M₂ u h0 ↔ ∃ k ≤ altLen M₁ M₂ u h0, altWalk M₁ M₂ u k = some x := by
  constructor
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨⟨k, hk⟩, _, rfl⟩
    have hkle : k ≤ altLen M₁ M₂ u h0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨k, hkle, altWalk_eq_some_altVert (M₁ := M₁) h0 hkle⟩
  · rintro ⟨k, hkle, hwalk⟩
    refine Finset.mem_image.2 ⟨⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkle)⟩,
      Finset.mem_attach _ _, ?_⟩
    have hv := altWalk_eq_some_altVert (M₁ := M₁) h0 hkle
    rw [hwalk] at hv
    exact Option.some.inj hv.symm

lemma start_mem_altVerts [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) : u ∈ altVerts M₁ M₂ u h0 :=
  (mem_altVerts_iff h0).2 ⟨0, Nat.zero_le _, rfl⟩

lemma end_mem_altVerts [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) : altEnd M₁ M₂ u h0 ∈ altVerts M₁ M₂ u h0 :=
  (mem_altVerts_iff h0).2 ⟨altLen M₁ M₂ u h0, le_rfl, altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0⟩

/-- Closure of `altVerts` under `M₁`. -/
lemma mem_altVerts_of_mate₁ [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {x y : α}
    (hx : x ∈ altVerts M₁ M₂ u h0) (hm : M₁.mate x = some y) :
    y ∈ altVerts M₁ M₂ u h0 := by
  rcases (mem_altVerts_iff h0).1 hx with ⟨k, hkle, hwk⟩
  by_cases hev : Even k
  · have hsucc : altWalk M₁ M₂ u (k + 1) = some y := by
      rw [altWalk_succ_of_some hwk]
      simpa [hev] using hm
    have hk1 : k + 1 ≤ altLen M₁ M₂ u h0 := by
      by_contra hgt
      have hge : altLen M₁ M₂ u h0 + 1 ≤ k + 1 := by omega
      have hnone := altWalk_none_of_le (altLen_spec (M₁ := M₁) h0).2.2 hge
      rw [hnone] at hsucc
      simp at hsucc
    exact (mem_altVerts_iff h0).2 ⟨k + 1, hk1, hsucc⟩
  · have hkpos : 0 < k := by
      by_contra h0k
      have : k = 0 := by omega
      subst this
      exact hev ⟨0, rfl⟩
    obtain ⟨z, hz⟩ := altWalk_exists_of_le hwk (Nat.sub_le k 1)
    have hstep : altWalk M₁ M₂ u (k - 1 + 1) = some x := by
      rwa [Nat.sub_add_cancel hkpos]
    rw [altWalk_succ_of_some hz] at hstep
    have hev1 : Even (k - 1) := by
      rcases Nat.even_or_odd k with he | ⟨m, hm'⟩
      · exact absurd he hev
      · exact ⟨m, by omega⟩
    simp only [hev1, ite_true] at hstep
    have hzx : M₁.mate x = some z := M₁.symm hstep
    rw [hm] at hzx
    have hyz : y = z := Option.some.inj hzx
    subst hyz
    exact (mem_altVerts_iff h0).2 ⟨k - 1, by omega, hz⟩

/-- Closure of `altVerts` under `M₂`. -/
lemma mem_altVerts_of_mate₂ [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {x y : α}
    (hx : x ∈ altVerts M₁ M₂ u h0) (hm : M₂.mate x = some y) :
    y ∈ altVerts M₁ M₂ u h0 := by
  rcases (mem_altVerts_iff h0).1 hx with ⟨k, hkle, hwk⟩
  by_cases hev : Even k
  · have hkpos : 0 < k := by
      by_contra h0k
      have hk0 : k = 0 := by omega
      subst hk0
      have hxu : x = u := Option.some.inj hwk.symm
      subst hxu
      rw [h0] at hm
      simp at hm
    obtain ⟨z, hz⟩ := altWalk_exists_of_le hwk (Nat.sub_le k 1)
    have hstep : altWalk M₁ M₂ u (k - 1 + 1) = some x := by
      rwa [Nat.sub_add_cancel hkpos]
    rw [altWalk_succ_of_some hz] at hstep
    have hodd1 : ¬ Even (k - 1) := by
      rcases hev with ⟨m, hm'⟩
      rintro ⟨r, hr⟩
      omega
    simp only [hodd1, ite_false] at hstep
    have hzx : M₂.mate x = some z := M₂.symm hstep
    rw [hm] at hzx
    have hyz : y = z := Option.some.inj hzx
    subst hyz
    exact (mem_altVerts_iff h0).2 ⟨k - 1, by omega, hz⟩
  · have hsucc : altWalk M₁ M₂ u (k + 1) = some y := by
      rw [altWalk_succ_of_some hwk]
      simpa [hev] using hm
    have hk1 : k + 1 ≤ altLen M₁ M₂ u h0 := by
      by_contra hgt
      have hge : altLen M₁ M₂ u h0 + 1 ≤ k + 1 := by omega
      have hnone := altWalk_none_of_le (altLen_spec (M₁ := M₁) h0).2.2 hge
      rw [hnone] at hsucc
      simp at hsucc
    exact (mem_altVerts_iff h0).2 ⟨k + 1, hk1, hsucc⟩

/-- Every interior vertex of `altVerts` (i.e. `x ≠ u` and `x ≠ altEnd`) has both `M₁.mate`
and `M₂.mate` present. -/
lemma altVerts_interior_both_mates [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {x : α} (hx : x ∈ altVerts M₁ M₂ u h0)
    (hne_u : x ≠ u) (hne_w : x ≠ altEnd M₁ M₂ u h0) :
    (M₁.mate x).isSome ∧ (M₂.mate x).isSome := by
  rcases (mem_altVerts_iff h0).1 hx with ⟨k, hkle, hwk⟩
  have hk_pos : 0 < k := by
    by_contra h0k
    have hk0 : k = 0 := by omega
    subst hk0
    exact hne_u (Option.some.inj hwk.symm)
  have hk_lt : k < altLen M₁ M₂ u h0 := by
    rcases lt_or_eq_of_le hkle with hlt | rfl
    · exact hlt
    · have hEnd := altWalk_altLen_eq_some_altEnd (M₁ := M₁) h0
      rw [hwk] at hEnd
      exact absurd (Option.some.inj hEnd) hne_w
  obtain ⟨z, hz⟩ := altWalk_exists_of_le hwk (Nat.sub_le k 1)
  have hprev_step : altWalk M₁ M₂ u (k - 1 + 1) = some x := by
    rwa [Nat.sub_add_cancel hk_pos]
  rw [altWalk_succ_of_some hz] at hprev_step
  have hnext_isSome : (altWalk M₁ M₂ u (k + 1)).isSome :=
    altWalk_isSome_of_le (altLen_spec (M₁ := M₁) h0).2.1 (Nat.succ_le_of_lt hk_lt)
  rw [altWalk_succ_of_some hwk] at hnext_isSome
  by_cases hev : Even k
  · have hodd1 : ¬ Even (k - 1) := by
      rcases hev with ⟨m, hm⟩
      rintro ⟨r, hr⟩
      omega
    simp only [hev, ite_true] at hnext_isSome
    simp only [hodd1, ite_false] at hprev_step
    exact ⟨hnext_isSome, by simp [M₂.symm hprev_step]⟩
  · have hev1 : Even (k - 1) := by
      rcases Nat.even_or_odd k with he | ⟨m, hm⟩
      · exact absurd he hev
      · exact ⟨m, by omega⟩
    simp only [hev, ite_false] at hnext_isSome
    simp only [hev1, ite_true] at hprev_step
    exact ⟨by simp [M₁.symm hprev_step], hnext_isSome⟩

/-- If an alternating walk vertex misses `M₁` or `M₂`, it must be `u` or `altEnd`. -/
lemma mem_altVerts_eq_start_or_end [Fintype α] [DecidableEq α] {M₁ M₂ : PartialMatching α} {u : α}
    (h0 : M₂.mate u = none) {x : α} (hx : x ∈ altVerts M₁ M₂ u h0)
    (hmiss : M₁.mate x = none ∨ M₂.mate x = none) :
    x = u ∨ x = altEnd M₁ M₂ u h0 := by
  by_contra hneither
  push Not at hneither
  have ⟨h1, h2⟩ := altVerts_interior_both_mates h0 hx hneither.1 hneither.2
  rcases hmiss with hm1 | hm2
  · rw [hm1] at h1; simp at h1
  · rw [hm2] at h2; simp at h2

end PartialMatching

end TCC4.M1
