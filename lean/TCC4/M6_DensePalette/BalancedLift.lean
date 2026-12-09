module

public import TCC4.M6_DensePalette.Defs
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Section 6.1: Directed Lift of a Balanced Augmented Subgraph

Defines the formal role vertices `FormalOldVert m q` (`rowA`, `rowB`, `col`), the directed
multigraph `D*` offering two directed alternatives per edge of `D ⊆ B`, and proves
`exists_balanced_lift`: every balanced `J ⊆ D` lifts to a balanced directed selection `S ⊆ D*`
using exactly one alternative per edge of `J`.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4

/-- Formal vertices of the directed lift `D*`: two roles `rowA v`, `rowB v` per row `v`,
and one vertex `col c` per color `c`. -/
inductive FormalOldVert (m q : ℕ) where
  | rowA (v : Fin m)
  | rowB (v : Fin m)
  | col (c : Fin q)
  deriving DecidableEq

/-- Canonical equivalence `FormalOldVert m q ≃ (Fin m ⊕ Fin m) ⊕ Fin q`. -/
def formalOldVertEquiv (m q : ℕ) : FormalOldVert m q ≃ (Fin m ⊕ Fin m) ⊕ Fin q where
  toFun
    | .rowA v => .inl (.inl v)
    | .rowB v => .inl (.inr v)
    | .col c => .inr c
  invFun
    | .inl (.inl v) => .rowA v
    | .inl (.inr v) => .rowB v
    | .inr c => .col c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v) | c <;> rfl

instance (m q : ℕ) : Fintype (FormalOldVert m q) :=
  Fintype.ofEquiv _ (formalOldVertEquiv m q).symm

lemma card_formalOldVert (m q : ℕ) : Fintype.card (FormalOldVert m q) = 2 * m + q := by
  rw [Fintype.card_congr (formalOldVertEquiv m q)]
  simp
  omega

/-- Project a formal old vertex to its physical augmented vertex (`rowA, rowB ↦ inl`, `col ↦ inr`). -/
def projectOld {m q : ℕ} : FormalOldVert m q → AugVert m q
  | .rowA v => .inl v
  | .rowB v => .inl v
  | .col c => .inr c

/-- Canonical ordered endpoints `(min x y, max x y)` of an unordered pair `e : Sym2 (Fin m)`. -/
def sym2OrderedPair {m : ℕ} : Sym2 (Fin m) → Fin m × Fin m :=
  Sym2.lift ⟨fun x y => (min x y, max x y), fun x y => by simp [min_comm, max_comm]⟩

lemma sym2OrderedPair_mk {m : ℕ} (x y : Fin m) :
    sym2OrderedPair s(x, y) = (min x y, max x y) := rfl

lemma sym2OrderedPair_eq_self {m : ℕ} (e : Sym2 (Fin m)) :
    s((sym2OrderedPair e).1, (sym2OrderedPair e).2) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sym2OrderedPair_mk]
    rcases le_total x y with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

lemma sym2OrderedPair_ne {m : ℕ} {e : Sym2 (Fin m)} (hnd : ¬ e.IsDiag) :
    (sym2OrderedPair e).1 ≠ (sym2OrderedPair e).2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [sym2OrderedPair_mk]
    rcases lt_or_gt_of_ne hxy with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne]
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne]

lemma sym2OrderedPair_fst_mem {m : ℕ} (e : Sym2 (Fin m)) :
    (sym2OrderedPair e).1 ∈ e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sym2OrderedPair_mk]
    rcases le_total x y with h | h
    · rw [min_eq_left h]; exact Sym2.mem_mk_left x y
    · rw [min_eq_right h]; exact Sym2.mem_mk_right x y

lemma sym2OrderedPair_snd_mem {m : ℕ} (e : Sym2 (Fin m)) :
    (sym2OrderedPair e).2 ∈ e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sym2OrderedPair_mk]
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact Sym2.mem_mk_right x y
    · rw [max_eq_left h]; exact Sym2.mem_mk_left x y

/-- Endpoints of the two directed alternatives `(ae, b)` for an augmented edge `ae`.
- For a real edge `e = s(u, v)` (`(u, v) = sym2OrderedPair e`):
  `false` gives `rowA u → rowB v`; `true` gives `rowA v → rowB u`.
- For a request `(v, c)`:
  `false` gives `rowB v → col c`; `true` gives `col c → rowA v`. -/
def liftTail {m q : ℕ} : AugEdge m q × Bool → FormalOldVert m q
  | (.real e, false) => .rowA (sym2OrderedPair e).1
  | (.real e, true) => .rowA (sym2OrderedPair e).2
  | (.req v _, false) => .rowB v
  | (.req _ c, true) => .col c

def liftHead {m q : ℕ} : AugEdge m q × Bool → FormalOldVert m q
  | (.real e, false) => .rowB (sym2OrderedPair e).2
  | (.real e, true) => .rowB (sym2OrderedPair e).1
  | (.req _ c, false) => .col c
  | (.req v _, true) => .rowA v

lemma liftTail_ne_liftHead {m q : ℕ} (a : AugEdge m q × Bool) :
    liftTail a ≠ liftHead a := by
  rcases a with ⟨ae, b⟩
  cases ae <;> cases b <;> simp [liftTail, liftHead]

lemma projectOld_lift_ne {m q : ℕ} {a : AugEdge m q × Bool}
    (hnd : ∀ e, a.1 = .real e → ¬ e.IsDiag) :
    projectOld (liftTail a) ≠ projectOld (liftHead a) := by
  rcases a with ⟨ae, b⟩
  cases ae with
  | real e =>
    have hne := sym2OrderedPair_ne (hnd e rfl)
    cases b <;> simp [liftTail, liftHead, projectOld, hne, Ne.symm hne]
  | req v c =>
    cases b <;> simp [liftTail, liftHead, projectOld]

lemma lift_total_deg_le {m q : ℕ} (D : Finset (AugEdge m q))
    (x : FormalOldVert m q) :
    ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftTail a = x).card +
    ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftHead a = x).card ≤
      2 * augDeg D (projectOld x) := by
  classical
  have hsub : ∀ p : AugEdge m q × Bool,
      (liftTail p = x ∨ liftHead p = x) → incident (projectOld x) p.1 := by
    rintro ⟨ae, b⟩ hor
    cases ae with
    | real e =>
      cases b
      · rcases hor with h | h <;> rw [← h] <;> simp only [liftTail, liftHead, projectOld, incident]
        · exact sym2OrderedPair_fst_mem e
        · exact sym2OrderedPair_snd_mem e
      · rcases hor with h | h <;> rw [← h] <;> simp only [liftTail, liftHead, projectOld, incident]
        · exact sym2OrderedPair_snd_mem e
        · exact sym2OrderedPair_fst_mem e
    | req v c =>
      cases b <;> rcases hor with h | h <;> rw [← h] <;>
        simp [liftTail, liftHead, projectOld, incident]
  have hdisj : Disjoint
      ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftTail a = x)
      ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftHead a = x) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact liftTail_ne_liftHead a (h1.2.trans h2.2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hle : (((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftTail a = x) ∪
      ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftHead a = x)) ⊆
      (D.filter (incident (projectOld x))) ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at ha ⊢
    rcases ha with ⟨haD, ht⟩ | ⟨haD, hh⟩
    · exact ⟨haD, hsub a (Or.inl ht)⟩
    · exact ⟨haD, hsub a (Or.inr hh)⟩
  calc
    _ ≤ ((D.filter (incident (projectOld x))) ×ˢ (Finset.univ : Finset Bool)).card :=
      Finset.card_le_card hle
    _ = augDeg D (projectOld x) * 2 := by simp [augDeg]
    _ = 2 * augDeg D (projectOld x) := Nat.mul_comm _ _

/-! ### Helper: Fixed-Point-Free Involution on Even-Order Finite Types & Orbit Selection -/

private lemma exists_fpf_involution {α : Type*} [Fintype α] (heven : Even (Fintype.card α)) :
    ∃ τ : Equiv.Perm α, (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) := by
  classical
  rcases heven with ⟨k, hk⟩
  let e : α ≃ Fin (k + k) := Fintype.equivFinOfCardEq hk
  let swapFin : Fin (k + k) → Fin (k + k) := fun i =>
    if hi : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hinv : ∀ i : Fin (k + k), swapFin (swapFin i) = i := by
    intro i
    apply Fin.ext
    dsimp only [swapFin]
    by_cases hi : i.1 % 2 = 0
    · rw [dite_eq_left hi]
      have hne : ¬ (i.1 + 1) % 2 = 0 := by omega
      rw [dite_eq_right hne]
      dsimp
    · rw [dite_eq_right hi]
      have hev : (i.1 - 1) % 2 = 0 := by omega
      rw [dite_eq_left hev]
      dsimp; omega
  have hfpf : ∀ i : Fin (k + k), swapFin i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp only [swapFin] at hv
    by_cases hi : i.1 % 2 = 0
    · rw [dite_eq_left hi] at hv; dsimp at hv; omega
    · rw [dite_eq_right hi] at hv; dsimp at hv; omega
  let permFin : Equiv.Perm (Fin (k + k)) := ⟨swapFin, swapFin, hinv, hinv⟩
  let τ : Equiv.Perm α := (e.trans permFin).trans e.symm
  refine ⟨τ, ?_, ?_⟩
  · intro x
    change e.symm (permFin (e (e.symm (permFin (e x))))) = x
    rw [Equiv.apply_symm_apply]
    change e.symm (swapFin (swapFin (e x))) = x
    rw [hinv, Equiv.symm_apply_apply]
  · intro x h
    have h1 : permFin (e x) = e x := by
      have := congrArg e h
      simpa [τ] using this
    exact hfpf (e x) h1

/-- Given a permutation `φ` and fixed-point-free involution `rev` on a finite type `α` satisfying
`rev (φ x) = φ.symm (rev x)` and `∀ x, φ x ≠ rev x`, there is a `φ`-invariant subset `Choice`
selecting exactly one element from each pair `{x, rev x}`. -/
private lemma exists_invariant_half_choice {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) (rev : α → α)
    (hrev_inv : ∀ x, rev (rev x) = x)
    (hrev_fpf : ∀ x, rev x ≠ x)
    (hcomm : ∀ x, rev (φ x) = φ.symm (rev x))
    (hno1 : ∀ x, φ x ≠ rev x) :
    ∃ Choice : Finset α,
      (∀ x, φ x ∈ Choice ↔ x ∈ Choice) ∧
      (∀ x, (x ∈ Choice ∧ rev x ∉ Choice) ∨ (x ∉ Choice ∧ rev x ∈ Choice)) := by
  classical
  have hcomm_symm : ∀ x, φ (rev x) = rev (φ.symm x) := by
    intro x
    have h := hcomm (φ.symm x)
    rw [Equiv.apply_symm_apply] at h
    have h2 := congrArg φ h
    rw [Equiv.apply_symm_apply] at h2
    exact h2
  have hno_iter : ∀ k : ℕ, ∀ x : α, φ^[k] x ≠ rev x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x
      match k with
      | 0 => exact fun h => hrev_fpf x h.symm
      | 1 => exact hno1 x
      | k + 2 =>
        intro h
        have hstep : φ (φ^[k + 1] x) = rev x := by
          simpa [Function.iterate_succ_apply'] using h
        have h1 : φ^[k + 1] x = φ.symm (rev x) := by
          rw [← hstep, Equiv.symm_apply_apply]
        rw [← hcomm x] at h1
        have h2 : φ^[k] (φ x) = rev (φ x) := by
          simpa [Function.iterate_succ_apply] using h1
        exact ih k (by omega) (φ x) h2
  have hcomm_iter : ∀ k : ℕ, ∀ x : α, φ^[k] (rev x) = rev (φ.symm^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, hcomm_symm,
        ← Function.iterate_succ_apply' (⇑φ.symm) k x]
  have hsymm_cancel : ∀ k : ℕ, ∀ x : α, φ.symm^[k] (φ^[k] x) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
  have hstrong : ∀ n : ℕ, ∀ U : Finset α, U.card ≤ n →
      (∀ x, x ∈ U → φ x ∈ U) → (∀ x, x ∈ U → rev x ∈ U) →
      ∃ C : Finset α, C ⊆ U ∧
        (∀ x, φ x ∈ C ↔ x ∈ C) ∧
        (∀ x ∈ U, (x ∈ C ∧ rev x ∉ C) ∨ (x ∉ C ∧ rev x ∈ C)) := by
    intro n
    induction n with
    | zero =>
      intro U hU _ _
      have hUe : U = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hU)
      subst hUe
      exact ⟨∅, Finset.Subset.refl _, fun _ => by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | succ n ih =>
      intro U hU hUφ hUrev
      by_cases hne : U.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        let N := Fintype.card α + 1
        let O : Finset α := (Finset.range N).image fun k => φ^[k] x₀
        have hper : ∃ p : ℕ, 0 < p ∧ p < N ∧ φ^[p] x₀ = x₀ := by
          have hnot_inj : ¬ Function.Injective (fun k : Fin N => φ^[k.1] x₀) := by
            intro hinj
            have hle := Fintype.card_le_of_injective _ hinj
            simp [N] at hle
          unfold Function.Injective at hnot_inj
          push Not at hnot_inj
          rcases hnot_inj with ⟨i, j, hij, hne_ij⟩
          have hne_v : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
          rcases lt_or_gt_of_ne hne_v with hlt | hgt
          · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
            have hadd : φ^[i.1] (φ^[j.1 - i.1] x₀) = φ^[i.1] x₀ := by
              rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega, hij]
            have := congrArg (φ.symm^[i.1]) hadd
            simpa [hsymm_cancel] using this
          · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
            have hadd : φ^[j.1] (φ^[i.1 - j.1] x₀) = φ^[j.1] x₀ := by
              rw [← Function.iterate_add_apply, show j.1 + (i.1 - j.1) = i.1 by omega, hij]
            have := congrArg (φ.symm^[j.1]) hadd
            simpa [hsymm_cancel] using this
        rcases hper with ⟨p, hp_pos, hp_lt, hp_eq⟩
        have hiter_mod : ∀ k : ℕ, φ^[k] x₀ = φ^[k % p] x₀ := by
          intro k
          have hdiv : k = k % p + p * (k / p) := by
            have := Nat.mod_add_div k p; omega
          have hmul : ∀ m : ℕ, φ^[p * m] x₀ = x₀ := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [Nat.mul_succ, Function.iterate_add_apply, hp_eq, ihm]
          conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul]
        have hO_mem : ∀ y : α, y ∈ O ↔ ∃ k : ℕ, φ^[k] x₀ = y := by
          intro y
          constructor
          · intro hy
            rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
            exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩
            refine Finset.mem_image.2 ⟨k % p, Finset.mem_range.2 (lt_trans (Nat.mod_lt k hp_pos) hp_lt), ?_⟩
            exact (hiter_mod k).symm
        have hO_inv : ∀ y : α, φ y ∈ O ↔ y ∈ O := by
          intro y
          rw [hO_mem, hO_mem]
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k + p - 1, ?_⟩
            have h1 : φ (φ^[k + p - 1] x₀) = φ y := by
              rw [← Function.iterate_succ_apply' (⇑φ) (k + p - 1) x₀,
                show (k + p - 1).succ = k + p by omega,
                Function.iterate_add_apply, hp_eq, hk]
            exact φ.injective h1
          · rintro ⟨k, rfl⟩
            exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
        have hO_sub : O ⊆ U := by
          intro y hy
          rcases (hO_mem y).1 hy with ⟨k, rfl⟩
          clear hy
          induction k with
          | zero => exact hx₀
          | succ k ihk => rw [Function.iterate_succ_apply']; exact hUφ _ ihk
        let Orev : Finset α := O.image rev
        have hOrev_sub : Orev ⊆ U := by
          intro y hy
          rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
          exact hUrev z (hO_sub hz)
        have hO_disj : Disjoint O Orev := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases (hO_mem y).1 hy1 with ⟨i, hi⟩
          rcases Finset.mem_image.1 hy2 with ⟨z, hz, rfl⟩
          rcases (hO_mem z).1 hz with ⟨j, rfl⟩
          have h1 : φ^[i + j] x₀ = rev x₀ := by
            rw [Nat.add_comm, Function.iterate_add_apply, hi, hcomm_iter, hsymm_cancel]
          exact hno_iter (i + j) x₀ h1
        have hOrev_inv : ∀ y : α, φ y ∈ Orev ↔ y ∈ Orev := by
          intro y
          simp only [Orev, Finset.mem_image]
          constructor
          · rintro ⟨z, hz, hzeq⟩
            refine ⟨φ z, (hO_inv z).2 hz, ?_⟩
            rw [hcomm z, hzeq, Equiv.symm_apply_apply]
          · rintro ⟨z, hz, rfl⟩
            refine ⟨φ.symm z, (hO_inv (φ.symm z)).1 (by simpa using hz), ?_⟩
            exact (hcomm_symm z).symm
        let U' : Finset α := U \ (O ∪ Orev)
        have hU'_sub : U' ⊆ U := Finset.sdiff_subset
        have hU'_card : U'.card ≤ n := by
          have hx0O : x₀ ∈ O ∪ Orev := Finset.mem_union_left _ ((hO_mem x₀).2 ⟨0, rfl⟩)
          have hsub : O ∪ Orev ⊆ U := Finset.union_subset hO_sub hOrev_sub
          have hsum : U'.card + (O ∪ Orev).card = U.card := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
          have hpos : 0 < (O ∪ Orev).card := Finset.card_pos.2 ⟨x₀, hx0O⟩
          omega
        have hU'φ : ∀ x, x ∈ U' → φ x ∈ U' := by
          intro x hx
          simp only [U', Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          refine ⟨hUφ x hx.1, ?_⟩
          rintro (h1 | h2)
          · exact hx.2 (Or.inl ((hO_inv x).1 h1))
          · exact hx.2 (Or.inr ((hOrev_inv x).1 h2))
        have hU'rev : ∀ x, x ∈ U' → rev x ∈ U' := by
          intro x hx
          simp only [U', Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          refine ⟨hUrev x hx.1, ?_⟩
          rintro (h1 | h2)
          · exact hx.2 (Or.inr (Finset.mem_image.2 ⟨rev x, h1, hrev_inv x⟩))
          · rcases Finset.mem_image.1 h2 with ⟨z, hz, hzeq⟩
            have hzx : z = x := by rw [← hrev_inv z, hzeq, hrev_inv x]
            exact hx.2 (Or.inl (hzx ▸ hz))
        obtain ⟨C', hC'sub, hC'φ, hC'half⟩ := ih U' hU'_card hU'φ hU'rev
        refine ⟨C' ∪ O, Finset.union_subset (hC'sub.trans hU'_sub) hO_sub, ?_, ?_⟩
        · intro x
          simp only [Finset.mem_union, hC'φ x, hO_inv x]
        · intro x hx
          by_cases hxO : x ∈ O
          · left
            refine ⟨Finset.mem_union_right _ hxO, ?_⟩
            intro hrev
            rcases Finset.mem_union.1 hrev with h1 | h2
            · have h1' := hC'sub h1
              simp only [U', Finset.mem_sdiff, Finset.mem_union] at h1'
              exact h1'.2 (Or.inr (Finset.mem_image.2 ⟨x, hxO, rfl⟩))
            · exact Finset.disjoint_left.1 hO_disj h2 (Finset.mem_image.2 ⟨x, hxO, rfl⟩)
          · by_cases hxOr : x ∈ Orev
            · right
              rcases Finset.mem_image.1 hxOr with ⟨z, hz, rfl⟩
              rw [hrev_inv]
              refine ⟨?_, Finset.mem_union_right _ hz⟩
              intro hmem
              rcases Finset.mem_union.1 hmem with h1 | h2
              · have h1' := hC'sub h1
                simp only [U', Finset.mem_sdiff, Finset.mem_union] at h1'
                exact h1'.2 (Or.inr hxOr)
              · exact hxO h2
            · have hxU' : x ∈ U' := Finset.mem_sdiff.2 ⟨hx, by simp [hxO, hxOr]⟩
              have hrevU' : rev x ∈ U' := hU'rev x hxU'
              have hrevO : rev x ∉ O := fun h => by
                have := (Finset.mem_sdiff.1 hrevU').2
                exact this (Finset.mem_union_left _ h)
              rcases hC'half x hxU' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Finset.mem_union_left _ h1, by simp [h2, hrevO]⟩
              · exact Or.inr ⟨by simp [h1, hxO], Finset.mem_union_left _ h2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.Subset.refl _, fun _ => by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  obtain ⟨C, _, hCφ, hChalf⟩ := hstrong _ Finset.univ le_rfl (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
  exact ⟨C, hCφ, fun x => hChalf x (Finset.mem_univ x)⟩

/-! ### Section 6.1 Main Theorem: Balanced Lifting `J ⊆ D` to `S ⊆ D*` -/

/-- Auxiliary worker taking explicit pairings `π` and `τ` as opaque parameters to keep
kernel reduction fast. -/
private lemma exists_balanced_lift_of_pairings {m q : ℕ}
    (D J : Finset (AugEdge m q))
    (hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag)
    (hJD : J ⊆ D)
    (π : ∀ v : Fin m, {u : Fin m // AugEdge.real s(v, u) ∈ J} ≃ {c : Fin q // AugEdge.req v c ∈ J})
    (τ : ∀ c : Fin q, Equiv.Perm {v : Fin m // AugEdge.req v c ∈ J})
    (hτ_inv : ∀ c x, τ c (τ c x) = x)
    (hτ_fpf : ∀ c x, τ c x ≠ x) :
    ∃ S : Finset (AugEdge m q × Bool),
      S ⊆ D ×ˢ (Finset.univ : Finset Bool) ∧
      (∀ ae ∈ D,
        ((ae, false) ∈ S ∧ (ae, true) ∉ S ∨ (ae, false) ∉ S ∧ (ae, true) ∈ S) ↔ ae ∈ J) ∧
      (∀ ae ∈ D, ae ∉ J → (ae, false) ∉ S ∧ (ae, true) ∉ S) ∧
      (∀ x : FormalOldVert m q,
        (S.filter fun a => liftTail a = x).card = (S.filter fun a => liftHead a = x).card) := by
  classical
  let DirReal := {p : Fin m × Fin m // AugEdge.real s(p.1, p.2) ∈ J}
  let rev : DirReal → DirReal := fun ⟨⟨u, v⟩, h⟩ =>
    ⟨(v, u), by rwa [Sym2.eq_swap]⟩
  have hrev_inv : ∀ x : DirReal, rev (rev x) = x := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hrev_fpf : ∀ x : DirReal, rev x ≠ x := by
    rintro ⟨⟨u, v⟩, h⟩ heq
    have huv : v = u := (Prod.mk.inj (congrArg Subtype.val heq)).1
    have hdiag := hnd s(u, v) (hJD h)
    rw [huv] at hdiag
    exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
  let stepFn : DirReal → DirReal := fun ⟨⟨u, v⟩, h⟩ =>
    let cSub := π v ⟨u, by rwa [Sym2.eq_swap]⟩
    let wSub := τ cSub.1 ⟨v, cSub.2⟩
    let zSub := (π wSub.1).symm ⟨cSub.1, wSub.2⟩
    ⟨(wSub.1, zSub.1), zSub.2⟩
  have hstep_val : ∀ (u v : Fin m) (h : AugEdge.real s(u, v) ∈ J),
      let cSub := π v ⟨u, by rwa [Sym2.eq_swap]⟩
      let wSub := τ cSub.1 ⟨v, cSub.2⟩
      let zSub := (π wSub.1).symm ⟨cSub.1, wSub.2⟩
      (stepFn ⟨(u, v), h⟩).1 = (wSub.1, zSub.1) := fun _ _ _ => rfl
  have hstep_rev : ∀ x : DirReal, stepFn (rev (stepFn (rev x))) = x := by
    rintro ⟨⟨u, v⟩, h⟩
    let cSub := π u ⟨v, h⟩
    let wSub := τ cSub.1 ⟨u, cSub.2⟩
    let zSub := (π wSub.1).symm ⟨cSub.1, wSub.2⟩
    have h1 : rev (stepFn (rev ⟨(u, v), h⟩)) =
        ⟨(zSub.1, wSub.1), by have := zSub.2; rwa [Sym2.eq_swap]⟩ := by
      apply Subtype.ext
      have hsr : (stepFn (rev ⟨(u, v), h⟩)).1 = (wSub.1, zSub.1) := rfl
      exact Prod.ext (congrArg Prod.snd hsr) (congrArg Prod.fst hsr)
    rw [h1]
    apply Subtype.ext
    rw [hstep_val zSub.1 wSub.1 (by have := zSub.2; rwa [Sym2.eq_swap])]
    have hpi_z : π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩ = ⟨cSub.1, wSub.2⟩ :=
      (π wSub.1).apply_symm_apply ⟨cSub.1, wSub.2⟩
    have hc1 : (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1 = cSub.1 :=
      congrArg Subtype.val hpi_z
    have hgen_w : ∀ (c' : Fin q) (hc' : AugEdge.req wSub.1 c' ∈ J), c' = cSub.1 →
        (τ c' ⟨wSub.1, hc'⟩).1 = (τ cSub.1 wSub).1 := by rintro _ _ rfl; rfl
    have hw_val : (τ (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
        ⟨wSub.1, (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1 = u := by
      rw [hgen_w _ _ hc1]
      exact congrArg Subtype.val (hτ_inv cSub.1 ⟨u, cSub.2⟩)
    have hgen_z : ∀ (w' : Fin m) (c' : Fin q) (hwc : AugEdge.req w' c' ∈ J),
        w' = u → c' = cSub.1 → ((π w').symm ⟨c', hwc⟩).1 = ((π u).symm cSub).1 := by
      rintro _ _ _ rfl rfl; rfl
    have hz_val : ((π (τ (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
        ⟨wSub.1, (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1).symm
        ⟨(π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1,
         (τ (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
           ⟨wSub.1, (π wSub.1 ⟨zSub.1, by have := zSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).2⟩).1 = v := by
      rw [hgen_z _ _ _ hw_val hc1]
      exact congrArg Subtype.val ((π u).symm_apply_apply ⟨v, h⟩)
    exact Prod.ext hw_val hz_val
  let φ : Equiv.Perm DirReal :=
    ⟨stepFn, fun x => rev (stepFn (rev x)),
      fun x => by simpa [hrev_inv] using congrArg rev (hstep_rev (rev x)),
      fun x => hstep_rev x⟩
  have hcomm : ∀ x : DirReal, rev (φ x) = φ.symm (rev x) := by
    intro x
    change rev (stepFn x) = rev (stepFn (rev (rev x)))
    rw [hrev_inv]
  have hno1 : ∀ x : DirReal, φ x ≠ rev x := by
    rintro ⟨⟨u, v⟩, h⟩ heq
    have hwv : (τ (π v ⟨u, by rwa [Sym2.eq_swap]⟩).1 ⟨v, (π v ⟨u, by rwa [Sym2.eq_swap]⟩).2⟩).1 = v :=
      (Prod.mk.inj (congrArg Subtype.val heq)).1
    exact hτ_fpf _ ⟨v, (π v ⟨u, by rwa [Sym2.eq_swap]⟩).2⟩ (Subtype.ext hwv)
  obtain ⟨Choice, hChoiceφ, hChoiceHalf⟩ :=
    exists_invariant_half_choice φ rev hrev_inv hrev_fpf hcomm hno1
  let chooseDir : {ae : AugEdge m q // ae ∈ J} → Bool := fun ⟨ae, hae⟩ =>
    match ae, hae with
    | .real e, he =>
      let p := sym2OrderedPair e
      let dr : DirReal := ⟨p, by rw [sym2OrderedPair_eq_self e]; exact he⟩
      if dr ∈ Choice then false else true
    | .req v c, hvc =>
      let uSub := (π v).symm ⟨c, hvc⟩
      let dr : DirReal := ⟨(uSub.1, v), by have := uSub.2; rwa [Sym2.eq_swap]⟩
      if dr ∈ Choice then false else true
  let S : Finset (AugEdge m q × Bool) :=
    (D ×ˢ (Finset.univ : Finset Bool)).filter fun a =>
      ∃ hJ : a.1 ∈ J, chooseDir ⟨a.1, hJ⟩ = a.2
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro ae hae
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, hae, true_and]
    constructor
    · rintro (⟨⟨hJ, _⟩, _⟩ | ⟨_, ⟨hJ, _⟩⟩) <;> exact hJ
    · intro hJ
      cases hcd : chooseDir ⟨ae, hJ⟩
      · left; exact ⟨⟨hJ, hcd⟩, fun ⟨_, h⟩ => by rw [hcd] at h; cases h⟩
      · right; exact ⟨(fun ⟨_, h⟩ => by rw [hcd] at h; cases h), ⟨hJ, hcd⟩⟩
  · intro ae hae hnot
    simp [S, hae, hnot]
  · intro x
    cases x with
    | rowA v =>
      have hOut : (S.filter fun a => liftTail a = .rowA v).card =
          (Finset.univ.filter fun u : {u : Fin m // AugEdge.real s(v, u) ∈ J} =>
            (⟨(v, u.1), u.2⟩ : DirReal) ∈ Choice).card := by
        refine (Finset.card_bij
          (fun (u : {u : Fin m // AugEdge.real s(v, u) ∈ J}) _ =>
            let e := s(v, u.1)
            let b : Bool := if (sym2OrderedPair e).1 = v then false else true
            (AugEdge.real e, b)) ?_ ?_ ?_).symm
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          set e := s(v, u.1)
          have heJ : AugEdge.real e ∈ J := u.2
          have heD : AugEdge.real e ∈ D := hJD heJ
          have hp_eq := sym2OrderedPair_eq_self e
          have hne_vu : v ≠ u.1 := by
            have := hnd e heD; simpa [e, Sym2.mk_isDiag_iff] using this
          by_cases hv1 : (sym2OrderedPair e).1 = v
          · have hv2 : (sym2OrderedPair e).2 = u.1 := by
              rw [hv1] at hp_eq; rw [Sym2.eq_iff] at hp_eq
              rcases hp_eq with ⟨_, h⟩ | ⟨h1, _⟩
              · exact h
              · exact absurd h1 hne_vu
            have hdr : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) =
                ⟨(v, u.1), u.2⟩ := Subtype.ext (Prod.ext hv1 hv2)
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨heD, Finset.mem_univ _⟩,
              ⟨heJ, ?_⟩⟩, ?_⟩
            · dsimp only [chooseDir]; rw [ite_eq_left (by rw [hdr]; exact hu), ite_eq_left hv1]
            · simp [liftTail, hv1]
          · have hv2 : (sym2OrderedPair e).2 = v ∧ (sym2OrderedPair e).1 = u.1 := by
              rw [Sym2.eq_iff] at hp_eq
              rcases hp_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact absurd h1 hv1
              · exact ⟨h2, h1⟩
            have hdr : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) =
                rev ⟨(v, u.1), u.2⟩ := Subtype.ext (Prod.ext hv2.2 hv2.1)
            have hnot : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) ∉ Choice := by
              rw [hdr]
              rcases hChoiceHalf ⟨(v, u.1), u.2⟩ with ⟨_, hnr⟩ | ⟨hn, _⟩
              · exact hnr
              · exact absurd hu hn
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨heD, Finset.mem_univ _⟩,
              ⟨heJ, ?_⟩⟩, ?_⟩
            · dsimp only [chooseDir]; rw [ite_eq_right hnot, ite_eq_right hv1]
            · simp [liftTail, hv1, hv2.1]
        · intro u₁ _ u₂ _ heq
          have he : s(v, u₁.1) = s(v, u₂.1) := by
            have h1 := (Prod.mk.inj heq).1; injection h1
          rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h⟩ | ⟨_, h2⟩
          · exact Subtype.ext h
          · have hne : v ≠ u₁.1 := by
              have := hnd s(v, u₁.1) (hJD u₁.2); simpa [Sym2.mk_isDiag_iff] using this
            exact absurd h2.symm hne
        · intro a ha
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
          rcases ha with ⟨⟨haD, hJ, hcd⟩, htail⟩
          rcases a with ⟨ae, b⟩
          cases ae with
          | req _ _ => cases b <;> simp [liftTail] at htail
          | real e =>
            have hp_eq := sym2OrderedPair_eq_self e
            have hne_p := sym2OrderedPair_ne (hnd e haD)
            cases b
            · simp only [liftTail, FormalOldVert.rowA.injEq] at htail
              have he_eq : e = s(v, (sym2OrderedPair e).2) := by rw [← htail]; exact hp_eq.symm
              let u : {u : Fin m // AugEdge.real s(v, u) ∈ J} :=
                ⟨(sym2OrderedPair e).2, by rw [← he_eq]; exact hJ⟩
              have hmemC : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ : DirReal) ∈ Choice := by
                dsimp only [chooseDir] at hcd
                by_contra hnot; simp [hnot] at hcd
              have hdr : (⟨(v, u.1), u.2⟩ : DirReal) =
                  ⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ :=
                Subtype.ext (Prod.ext htail.symm rfl)
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, by rw [hdr]; exact hmemC⟩, ?_⟩
              have hv1 : (sym2OrderedPair s(v, u.1)).1 = v := by rw [← he_eq]; exact htail
              exact Prod.ext (congrArg AugEdge.real he_eq.symm) (by simp [hv1])
            · simp only [liftTail, FormalOldVert.rowA.injEq] at htail
              have he_eq : e = s(v, (sym2OrderedPair e).1) := by
                rw [← htail, Sym2.eq_swap]; exact hp_eq.symm
              let u : {u : Fin m // AugEdge.real s(v, u) ∈ J} :=
                ⟨(sym2OrderedPair e).1, by rw [← he_eq]; exact hJ⟩
              have hnotC : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ : DirReal) ∉ Choice := by
                dsimp only [chooseDir] at hcd
                intro hmem; simp [hmem] at hcd
              have hdr : rev (⟨(v, u.1), u.2⟩ : DirReal) =
                  ⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ :=
                Subtype.ext (Prod.ext rfl htail.symm)
              have hmemC : (⟨(v, u.1), u.2⟩ : DirReal) ∈ Choice := by
                rcases hChoiceHalf ⟨(v, u.1), u.2⟩ with ⟨h, _⟩ | ⟨_, hr⟩
                · exact h
                · rw [hdr] at hr; exact absurd hr hnotC
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hmemC⟩, ?_⟩
              have hv1 : (sym2OrderedPair s(v, u.1)).1 ≠ v := by
                rw [← he_eq, ← htail]; exact hne_p
              exact Prod.ext (congrArg AugEdge.real he_eq.symm) (by simp [hv1])
      have hIn : (S.filter fun a => liftHead a = .rowA v).card =
          (Finset.univ.filter fun u : {u : Fin m // AugEdge.real s(v, u) ∈ J} =>
            (⟨(v, u.1), u.2⟩ : DirReal) ∈ Choice).card := by
        refine (Finset.card_bij (fun (u : {u : Fin m // AugEdge.real s(v, u) ∈ J}) _ =>
            (AugEdge.req v (π v u).1, true)) ?_ ?_ ?_).symm
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hcJ : AugEdge.req v (π v u).1 ∈ J := (π v u).2
          have hcD : AugEdge.req v (π v u).1 ∈ D := hJD hcJ
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hcD, Finset.mem_univ _⟩,
            ⟨hcJ, ?_⟩⟩, rfl⟩
          dsimp only [chooseDir]
          have hsym : ((π v).symm (π v u)) = u := (π v).symm_apply_apply u
          have hdr : (⟨(((π v).symm ⟨(π v u).1, hcJ⟩).1, v), by
              have := ((π v).symm ⟨(π v u).1, hcJ⟩).2; rwa [Sym2.eq_swap]⟩ : DirReal) =
              rev ⟨(v, u.1), u.2⟩ :=
            Subtype.ext (Prod.ext (congrArg Subtype.val hsym) rfl)
          have hnot : (⟨(((π v).symm ⟨(π v u).1, hcJ⟩).1, v), by
              have := ((π v).symm ⟨(π v u).1, hcJ⟩).2; rwa [Sym2.eq_swap]⟩ : DirReal) ∉ Choice := by
            rw [hdr]
            rcases hChoiceHalf ⟨(v, u.1), u.2⟩ with ⟨_, hnr⟩ | ⟨hn, _⟩
            · exact hnr
            · exact absurd hu hn
          exact ite_eq_right hnot
        · intro u₁ _ u₂ _ heq
          have hc : (π v u₁).1 = (π v u₂).1 := by
            have h1 := (Prod.mk.inj heq).1; injection h1
          exact (π v).injective (Subtype.ext hc)
        · intro a ha
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
          rcases ha with ⟨⟨_, hJ, hcd⟩, hhead⟩
          rcases a with ⟨ae, b⟩
          cases ae with
          | real _ => cases b <;> simp [liftHead] at hhead
          | req v' c =>
            cases b
            · simp [liftHead] at hhead
            · simp only [liftHead, FormalOldVert.rowA.injEq] at hhead
              subst hhead
              let u : {u : Fin m // AugEdge.real s(v', u) ∈ J} := (π v').symm ⟨c, hJ⟩
              have hnotC : rev (⟨(v', u.1), u.2⟩ : DirReal) ∉ Choice := by
                dsimp only [chooseDir] at hcd
                intro hmem; simp [u, rev] at hmem; simp [hmem] at hcd
              have hmemC : (⟨(v', u.1), u.2⟩ : DirReal) ∈ Choice := by
                rcases hChoiceHalf ⟨(v', u.1), u.2⟩ with ⟨h, _⟩ | ⟨_, hr⟩
                · exact h
                · exact absurd hr hnotC
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hmemC⟩, ?_⟩
              have hpi : (π v' u).1 = c := congrArg Subtype.val ((π v').apply_symm_apply ⟨c, hJ⟩)
              rw [hpi]
      rw [hOut, hIn]
    | rowB v =>
      have hOut : (S.filter fun a => liftTail a = .rowB v).card =
          (Finset.univ.filter fun u : {u : Fin m // AugEdge.real s(v, u) ∈ J} =>
            (⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice).card := by
        refine (Finset.card_bij (fun (u : {u : Fin m // AugEdge.real s(v, u) ∈ J}) _ =>
            (AugEdge.req v (π v u).1, false)) ?_ ?_ ?_).symm
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hcJ : AugEdge.req v (π v u).1 ∈ J := (π v u).2
          have hcD : AugEdge.req v (π v u).1 ∈ D := hJD hcJ
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hcD, Finset.mem_univ _⟩,
            ⟨hcJ, ?_⟩⟩, rfl⟩
          dsimp only [chooseDir]
          have hsym : ((π v).symm (π v u)) = u := (π v).symm_apply_apply u
          have hdr : (⟨(((π v).symm ⟨(π v u).1, hcJ⟩).1, v), by
              have := ((π v).symm ⟨(π v u).1, hcJ⟩).2; rwa [Sym2.eq_swap]⟩ : DirReal) =
              ⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ :=
            Subtype.ext (Prod.ext (congrArg Subtype.val hsym) rfl)
          exact ite_eq_left (by rw [hdr]; exact hu)
        · intro u₁ _ u₂ _ heq
          have hc : (π v u₁).1 = (π v u₂).1 := by
            have h1 := (Prod.mk.inj heq).1; injection h1
          exact (π v).injective (Subtype.ext hc)
        · intro a ha
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
          rcases ha with ⟨⟨_, hJ, hcd⟩, htail⟩
          rcases a with ⟨ae, b⟩
          cases ae with
          | real _ => cases b <;> simp [liftTail] at htail
          | req v' c =>
            cases b
            · simp only [liftTail, FormalOldVert.rowB.injEq] at htail
              subst htail
              let u : {u : Fin m // AugEdge.real s(v', u) ∈ J} := (π v').symm ⟨c, hJ⟩
              have hmemC : (⟨(u.1, v'), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice := by
                dsimp only [chooseDir] at hcd
                by_contra hnot; simp [u] at hnot; simp [hnot] at hcd
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hmemC⟩, ?_⟩
              have hpi : (π v' u).1 = c := congrArg Subtype.val ((π v').apply_symm_apply ⟨c, hJ⟩)
              rw [hpi]
            · simp [liftTail] at htail
      have hIn : (S.filter fun a => liftHead a = .rowB v).card =
          (Finset.univ.filter fun u : {u : Fin m // AugEdge.real s(v, u) ∈ J} =>
            (⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice).card := by
        refine (Finset.card_bij
          (fun (u : {u : Fin m // AugEdge.real s(v, u) ∈ J}) _ =>
            let e := s(v, u.1)
            let b : Bool := if (sym2OrderedPair e).2 = v then false else true
            (AugEdge.real e, b)) ?_ ?_ ?_).symm
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          set e := s(v, u.1)
          have heJ : AugEdge.real e ∈ J := u.2
          have heD : AugEdge.real e ∈ D := hJD heJ
          have hp_eq := sym2OrderedPair_eq_self e
          have hne_vu : v ≠ u.1 := by
            have := hnd e heD; simpa [e, Sym2.mk_isDiag_iff] using this
          by_cases hv2 : (sym2OrderedPair e).2 = v
          · have hv1 : (sym2OrderedPair e).1 = u.1 := by
              rw [hv2] at hp_eq; rw [Sym2.eq_iff] at hp_eq
              rcases hp_eq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd h2 hne_vu
              · exact h1
            have hdr : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) =
                ⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ := Subtype.ext (Prod.ext hv1 hv2)
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨heD, Finset.mem_univ _⟩,
              ⟨heJ, ?_⟩⟩, ?_⟩
            · dsimp only [chooseDir]; rw [ite_eq_left (by rw [hdr]; exact hu), ite_eq_left hv2]
            · simp [liftHead, hv2]
          · have hv1 : (sym2OrderedPair e).1 = v ∧ (sym2OrderedPair e).2 = u.1 := by
              rw [Sym2.eq_iff] at hp_eq
              rcases hp_eq with ⟨h1, h2⟩ | ⟨_, h2⟩
              · exact ⟨h1, h2⟩
              · exact absurd h2 hv2
            have hdr : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) =
                rev ⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ := Subtype.ext (Prod.ext hv1.1 hv1.2)
            have hnot : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact heJ⟩ : DirReal) ∉ Choice := by
              rw [hdr]
              rcases hChoiceHalf ⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ with ⟨_, hnr⟩ | ⟨hn, _⟩
              · exact hnr
              · exact absurd hu hn
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨heD, Finset.mem_univ _⟩,
              ⟨heJ, ?_⟩⟩, ?_⟩
            · dsimp only [chooseDir]; rw [ite_eq_right hnot, ite_eq_right hv2]
            · simp [liftHead, hv2, hv1.1]
        · intro u₁ _ u₂ _ heq
          have he : s(v, u₁.1) = s(v, u₂.1) := by
            have h1 := (Prod.mk.inj heq).1; injection h1
          rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h⟩ | ⟨_, h2⟩
          · exact Subtype.ext h
          · have hne : v ≠ u₁.1 := by
              have := hnd s(v, u₁.1) (hJD u₁.2); simpa [Sym2.mk_isDiag_iff] using this
            exact absurd h2.symm hne
        · intro a ha
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
          rcases ha with ⟨⟨haD, hJ, hcd⟩, hhead⟩
          rcases a with ⟨ae, b⟩
          cases ae with
          | req _ _ => cases b <;> simp [liftHead] at hhead
          | real e =>
            have hp_eq := sym2OrderedPair_eq_self e
            have hne_p := sym2OrderedPair_ne (hnd e haD)
            cases b
            · simp only [liftHead, FormalOldVert.rowB.injEq] at hhead
              have he_eq : e = s(v, (sym2OrderedPair e).1) := by
                rw [← hhead, Sym2.eq_swap]; exact hp_eq.symm
              let u : {u : Fin m // AugEdge.real s(v, u) ∈ J} :=
                ⟨(sym2OrderedPair e).1, by rw [← he_eq]; exact hJ⟩
              have hmemC : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ : DirReal) ∈ Choice := by
                dsimp only [chooseDir] at hcd
                by_contra hnot; simp [hnot] at hcd
              have hdr : (⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) =
                  ⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ :=
                Subtype.ext (Prod.ext rfl hhead.symm)
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, by rw [hdr]; exact hmemC⟩, ?_⟩
              have hv2 : (sym2OrderedPair s(v, u.1)).2 = v := by rw [← he_eq]; exact hhead
              exact Prod.ext (congrArg AugEdge.real he_eq.symm) (by simp [hv2])
            · simp only [liftHead, FormalOldVert.rowB.injEq] at hhead
              have he_eq : e = s(v, (sym2OrderedPair e).2) := by rw [← hhead]; exact hp_eq.symm
              let u : {u : Fin m // AugEdge.real s(v, u) ∈ J} :=
                ⟨(sym2OrderedPair e).2, by rw [← he_eq]; exact hJ⟩
              have hnotC : (⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ : DirReal) ∉ Choice := by
                dsimp only [chooseDir] at hcd
                intro hmem; simp [hmem] at hcd
              have hdr : rev (⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) =
                  ⟨sym2OrderedPair e, by rw [sym2OrderedPair_eq_self e]; exact hJ⟩ :=
                Subtype.ext (Prod.ext hhead.symm rfl)
              have hmemC : (⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice := by
                rcases hChoiceHalf ⟨(u.1, v), by have := u.2; rwa [Sym2.eq_swap]⟩ with ⟨h, _⟩ | ⟨_, hr⟩
                · exact h
                · rw [hdr] at hr; exact absurd hr hnotC
              refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hmemC⟩, ?_⟩
              have hv2 : (sym2OrderedPair s(v, u.1)).2 ≠ v := by
                rw [← he_eq, ← hhead]; exact hne_p.symm
              exact Prod.ext (congrArg AugEdge.real he_eq.symm) (by simp [hv2])
      rw [hOut, hIn]
    | col c =>
      refine (Finset.card_bij
        (fun (a : AugEdge m q × Bool) _ =>
          match a.1 with
          | .req v c' =>
            if h : AugEdge.req v c' ∈ J then (AugEdge.req (τ c' ⟨v, h⟩).1 c', true) else a
          | .real _ => a) ?_ ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
        rcases ha with ⟨⟨_, hJ, hcd⟩, hhead⟩
        rcases a with ⟨ae, b⟩
        cases ae with
        | real _ => cases b <;> simp [liftHead] at hhead
        | req v c' =>
          cases b
          · simp only [liftHead, FormalOldVert.col.injEq] at hhead
            subst hhead
            simp only [dite_eq_left hJ]
            set wSub := τ c' ⟨v, hJ⟩
            have hwJ : AugEdge.req wSub.1 c' ∈ J := wSub.2
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hJD hwJ, Finset.mem_univ _⟩,
              ⟨hwJ, ?_⟩⟩, rfl⟩
            set uSub := (π v).symm ⟨c', hJ⟩
            have huC : (⟨(uSub.1, v), by have := uSub.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice := by
              dsimp only [chooseDir] at hcd
              by_contra hnot; simp [uSub] at hnot; simp [hnot] at hcd
            have hφC : φ ⟨(uSub.1, v), by have := uSub.2; rwa [Sym2.eq_swap]⟩ ∈ Choice :=
              (hChoiceφ _).2 huC
            set zSub := (π wSub.1).symm ⟨c', hwJ⟩
            have hφ_eq : φ ⟨(uSub.1, v), by have := uSub.2; rwa [Sym2.eq_swap]⟩ =
                ⟨(wSub.1, zSub.1), zSub.2⟩ := by
              apply Subtype.ext
              dsimp only [φ, stepFn]
              have hpi_u : π v ⟨uSub.1, uSub.2⟩ = ⟨c', hJ⟩ := (π v).apply_symm_apply ⟨c', hJ⟩
              have hc1 : (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1 = c' :=
                congrArg Subtype.val hpi_u
              have hw1 : (τ (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                  ⟨v, (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1 = wSub.1 := by
                have hgen : ∀ (c₁ : Fin q) (h₁ : AugEdge.req v c₁ ∈ J), c₁ = c' →
                    (τ c₁ ⟨v, h₁⟩).1 = (τ c' ⟨v, hJ⟩).1 := by rintro _ _ rfl; rfl
                exact hgen _ _ hc1
              have hz1 : ((π (τ (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                  ⟨v, (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1).symm
                  ⟨(π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1,
                   (τ (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                     ⟨v, (π v ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).2⟩).1 = zSub.1 := by
                have hgen : ∀ (w₁ : Fin m) (c₁ : Fin q) (h₁ : AugEdge.req w₁ c₁ ∈ J),
                    w₁ = wSub.1 → c₁ = c' →
                    ((π w₁).symm ⟨c₁, h₁⟩).1 = ((π wSub.1).symm ⟨c', hwJ⟩).1 := by
                  rintro _ _ _ rfl rfl; rfl
                exact hgen _ _ _ hw1 hc1
              exact Prod.ext hw1 hz1
            rw [hφ_eq] at hφC
            have hnot_rev : (⟨(zSub.1, wSub.1), by have := zSub.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∉ Choice := by
              rcases hChoiceHalf ⟨(wSub.1, zSub.1), zSub.2⟩ with ⟨_, hnr⟩ | ⟨hn, _⟩
              · exact hnr
              · exact absurd hφC hn
            dsimp only [chooseDir]
            simp [zSub] at hnot_rev
            simp [hnot_rev]
          · simp [liftHead] at hhead
      · intro a₁ h1 a₂ h2 heq
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
        rcases a₁ with ⟨ae₁, b₁⟩; rcases a₂ with ⟨ae₂, b₂⟩
        cases ae₁ with
        | real _ => cases b₁ <;> simp [liftHead] at h1
        | req v₁ c₁ =>
          cases b₁
          · cases ae₂ with
            | real _ => cases b₂ <;> simp [liftHead] at h2
            | req v₂ c₂ =>
              cases b₂
              · have hc1 : c₁ = c := by simpa [liftHead] using h1.2
                have hc2 : c₂ = c := by simpa [liftHead] using h2.2
                rcases hc1, hc2 with ⟨rfl, rfl⟩
                have hJ1 : AugEdge.req v₁ c₂ ∈ J := h1.1.2.1
                have hJ2 : AugEdge.req v₂ c₂ ∈ J := h2.1.2.1
                simp only [dite_eq_left hJ1, dite_eq_left hJ2] at heq
                have hv_eq : (τ c₂ ⟨v₁, hJ1⟩).1 = (τ c₂ ⟨v₂, hJ2⟩).1 := by
                  have h1' := (Prod.mk.inj heq).1; injection h1'
                have hv : v₁ = v₂ := congrArg Subtype.val ((τ c₂).injective (Subtype.ext hv_eq))
                rw [hv]
              · simp [liftHead] at h2
          · simp [liftHead] at h1
      · intro a ha
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, and_true] at ha
        rcases ha with ⟨⟨_, hJ, hcd⟩, htail⟩
        rcases a with ⟨ae, b⟩
        cases ae with
        | real _ => cases b <;> simp [liftTail] at htail
        | req w c' =>
          cases b
          · simp [liftTail] at htail
          · simp only [liftTail, FormalOldVert.col.injEq] at htail
            subst htail
            set vSub := τ c' ⟨w, hJ⟩
            have hvJ : AugEdge.req vSub.1 c' ∈ J := vSub.2
            refine ⟨(AugEdge.req vSub.1 c', false), ?_, ?_⟩
            · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hJD hvJ, Finset.mem_univ _⟩,
                ⟨hvJ, ?_⟩⟩, rfl⟩
              set zSub := (π w).symm ⟨c', hJ⟩
              have hnot_zw : (⟨(zSub.1, w), by have := zSub.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∉ Choice := by
                dsimp only [chooseDir] at hcd
                intro hmem; simp [zSub] at hmem; simp [hmem] at hcd
              have hwzC : (⟨(w, zSub.1), zSub.2⟩ : DirReal) ∈ Choice := by
                rcases hChoiceHalf ⟨(w, zSub.1), zSub.2⟩ with ⟨h, _⟩ | ⟨_, hr⟩
                · exact h
                · exact absurd hr hnot_zw
              set uSub := (π vSub.1).symm ⟨c', hvJ⟩
              have hφ_eq : φ ⟨(uSub.1, vSub.1), by have := uSub.2; rwa [Sym2.eq_swap]⟩ =
                  ⟨(w, zSub.1), zSub.2⟩ := by
                apply Subtype.ext
                dsimp only [φ, stepFn]
                have hpi_u : π vSub.1 ⟨uSub.1, uSub.2⟩ = ⟨c', hvJ⟩ := (π vSub.1).apply_symm_apply ⟨c', hvJ⟩
                have hc1 : (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1 = c' :=
                  congrArg Subtype.val hpi_u
                have hw1 : (τ (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                    ⟨vSub.1, (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1 = w := by
                  have hgen : ∀ (c₁ : Fin q) (h₁ : AugEdge.req vSub.1 c₁ ∈ J), c₁ = c' →
                      (τ c₁ ⟨vSub.1, h₁⟩).1 = (τ c' vSub).1 := by rintro _ _ rfl; rfl
                  rw [hgen _ _ hc1]
                  exact congrArg Subtype.val (hτ_inv c' ⟨w, hJ⟩)
                have hz1 : ((π (τ (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                    ⟨vSub.1, (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).1).symm
                    ⟨(π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1,
                     (τ (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).1
                       ⟨vSub.1, (π vSub.1 ⟨uSub.1, by have := uSub.2; rwa [Sym2.eq_swap, Sym2.eq_swap]⟩).2⟩).2⟩).1 = zSub.1 := by
                  have hgen : ∀ (w₁ : Fin m) (c₁ : Fin q) (h₁ : AugEdge.req w₁ c₁ ∈ J),
                      w₁ = w → c₁ = c' →
                      ((π w₁).symm ⟨c₁, h₁⟩).1 = ((π w).symm ⟨c', hJ⟩).1 := by
                    rintro _ _ _ rfl rfl; rfl
                  exact hgen _ _ _ hw1 hc1
                exact Prod.ext hw1 hz1
              have huvC : (⟨(uSub.1, vSub.1), by have := uSub.2; rwa [Sym2.eq_swap]⟩ : DirReal) ∈ Choice := by
                rw [← hChoiceφ, hφ_eq]; exact hwzC
              dsimp only [chooseDir]
              simp [uSub] at huvC
              simp [huvC]
            · simp only [dite_eq_left hvJ]
              have hback : (τ c' vSub).1 = w := congrArg Subtype.val (hτ_inv c' ⟨w, hJ⟩)
              rw [hback]

/-- **Section 6.1 (Balanced Lifting)**:
Given `D ⊆ E(B)` (so all real edges in `D` are non-diagonal) and any balanced `J ⊆ D`,
there is a balanced directed selection `S ⊆ D × Bool` using exactly one alternative per edge
of `J` and zero alternatives for edges of `D \ J`. -/
theorem exists_balanced_lift {m q : ℕ} (D : Finset (AugEdge m q))
    (hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag)
    (J : Finset (AugEdge m q)) (hJD : J ⊆ D) (hbal : IsBalanced J) :
    ∃ S : Finset (AugEdge m q × Bool),
      S ⊆ D ×ˢ (Finset.univ : Finset Bool) ∧
      (∀ ae ∈ D,
        ((ae, false) ∈ S ∧ (ae, true) ∉ S ∨ (ae, false) ∉ S ∧ (ae, true) ∈ S) ↔ ae ∈ J) ∧
      (∀ ae ∈ D, ae ∉ J → (ae, false) ∉ S ∧ (ae, true) ∉ S) ∧
      (∀ x : FormalOldVert m q,
        (S.filter fun a => liftTail a = x).card = (S.filter fun a => liftHead a = x).card) := by
  classical
  have hreal_card : ∀ v : Fin m, Fintype.card {u : Fin m // AugEdge.real s(v, u) ∈ J} = realDeg J v := by
    intro v
    simp only [Fintype.card_subtype, realDeg]
    refine Finset.card_bij (fun u _ => AugEdge.real s(v, u)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu, Sym2.mem_mk_left v u⟩
    · intro u₁ h1 u₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hsym : s(v, u₁) = s(v, u₂) := by injection heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨_, h2v⟩
      · exact h
      · have hne : v ≠ u₁ := by
          have := hnd s(v, u₁) (hJD h1)
          simpa [Sym2.mk_isDiag_iff] using this
        exact absurd h2v.symm hne
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | req _ _ => simp [isRealInc] at hae
      | real e =>
        rcases Sym2.mem_iff_exists.1 hae.2 with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hae.1⟩, rfl⟩
  have hreq_card : ∀ v : Fin m, Fintype.card {c : Fin q // AugEdge.req v c ∈ J} = reqDeg J v := by
    intro v
    simp only [Fintype.card_subtype, reqDeg]
    refine Finset.card_bij (fun c _ => AugEdge.req v c) ?_ ?_ ?_
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact ⟨hc, rfl⟩
    · intro c₁ _ c₂ _ heq; injection heq
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | real _ => simp [isReqRow] at hae
      | req u c =>
        have huv : u = v := hae.2; subst huv
        exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hae.1⟩, rfl⟩
  have hcol_card : ∀ c : Fin q, Fintype.card {v : Fin m // AugEdge.req v c ∈ J} = colDeg J c := by
    intro c
    simp only [Fintype.card_subtype, colDeg]
    refine Finset.card_bij (fun v _ => AugEdge.req v c) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact ⟨hv, rfl⟩
    · intro v₁ _ v₂ _ heq; injection heq
    · intro ae hae
      simp only [Finset.mem_filter] at hae
      cases ae with
      | real _ => simp [isReqCol] at hae
      | req v c' =>
        have hcc : c' = c := hae.2; subst hcc
        exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hae.1⟩, rfl⟩
  let π : ∀ v : Fin m, {u : Fin m // AugEdge.real s(v, u) ∈ J} ≃ {c : Fin q // AugEdge.req v c ∈ J} :=
    fun v => Fintype.equivOfCardEq (by rw [hreal_card, hreq_card, hbal.1 v])
  have hex_τ : ∀ c : Fin q, ∃ τ : Equiv.Perm {v : Fin m // AugEdge.req v c ∈ J},
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) :=
    fun c => exists_fpf_involution (by rw [hcol_card]; exact hbal.2 c)
  exact exists_balanced_lift_of_pairings D J hnd hJD π
    (fun c => Classical.choose (hex_τ c))
    (fun c => (Classical.choose_spec (hex_τ c)).1)
    (fun c => (Classical.choose_spec (hex_τ c)).2)

end TCC4.M6
