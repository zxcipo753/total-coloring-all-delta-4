module

public import TCC4.M6_DensePalette.CircuitNetworkCore
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Lemma 5.3 Dynamic Circuit Network Routing & Assembly (`CircuitNetwork`)

Completes Lemma 5.3 (`lem:list`) on top of `CircuitNetworkCore.lean`:
1. Proves `NetParams.hpartition`: for every balanced selection `S ⊆ E_old`, constructs a
   partition `Sel : Finset P.ValidCirc` of `E_aux ⊔ S` via old-arc choice, old-vertex
   Benes-cube permutation routing (`cube_route_perm`), and the padded macro-step / buffer
   board switchboard (`cube_route_sets` + `cube_route_perm`).
2. Exports `build_circuit_network`: constructs `CircuitNetworkData tailOld headOld` from any
   loopless directed multigraph together with explicit vertex, arc, and degree bounds.
-/

namespace TCC4.M6

open scoped BigOperators

/-! ### 1. General Helper Lemmas -/

/-- A valid coordinate step of a permutation on `CubePos h` is an involution swapping or fixing
each coordinate-`c` pair `{z, flipBit c z}`. -/
private lemma cube_step_pair {h : ℕ} (c : Fin h) (π₀ π₁ : Equiv.Perm (CubePos h))
    (hstep : ∀ x : CubePos h, π₁ x = π₀ x ∨ π₁ x = flipBit c (π₀ x)) :
    let σ : Equiv.Perm (CubePos h) := π₀.symm.trans π₁
    ∀ z : CubePos h,
      (σ z = z ∧ σ (flipBit c z) = flipBit c z) ∨
      (σ z = flipBit c z ∧ σ (flipBit c z) = z) := by
  intro σ z
  have hz : σ z = z ∨ σ z = flipBit c z := by
    have := hstep (π₀.symm z)
    simpa [σ] using this
  have hfz : σ (flipBit c z) = flipBit c z ∨ σ (flipBit c z) = z := by
    have := hstep (π₀.symm (flipBit c z))
    simpa [σ, flipBit_flipBit] using this
  rcases hz with h1 | h1 <;> rcases hfz with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exfalso; exact flipBit_ne c z (σ.injective (h2.trans h1.symm))
  · exfalso; exact flipBit_ne c z (σ.injective (h1.trans h2.symm)).symm
  · exact Or.inr ⟨h1, h2⟩

/-- Explicit equivalence between `Fin (2 ^ h)` and `CubePos h`. -/
noncomputable def finEquivCubePos (h : ℕ) : Fin (2 ^ h) ≃ CubePos h :=
  Fintype.equivOfCardEq (by simp [CubePos])

/-- Balanced hash of a finite type into `CubePos hB`: every bucket receives at most
`card V / 2^hB + 1` vertices. -/
private lemma exists_balanced_buckets {V : Type*} [Fintype V] [DecidableEq V] (hB : ℕ) :
    ∃ buck : V → CubePos hB,
      ∀ b : CubePos hB,
        (Finset.univ.filter fun u : V => buck u = b).card ≤ Fintype.card V / 2 ^ hB + 1 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eC : Fin (2 ^ hB) ≃ CubePos hB := finEquivCubePos hB
  have hpos : 0 < 2 ^ hB := Nat.two_pow_pos hB
  let buck : V → CubePos hB := fun u => eC ⟨(eV u).1 % 2 ^ hB, Nat.mod_lt _ hpos⟩
  refine ⟨buck, fun b => ?_⟩
  let r : ℕ := (eC.symm b).1
  have hr : r < 2 ^ hB := (eC.symm b).isLt
  -- Map `u ↦ (eV u).1 / 2 ^ hB` injectively into `Fin (Fintype.card V / 2 ^ hB + 1)`
  let f : V → Fin (Fintype.card V / 2 ^ hB + 1) := fun u =>
    ⟨(eV u).1 / 2 ^ hB, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (eV u).isLt))⟩
  have hinj : Set.InjOn f (Finset.univ.filter fun u : V => buck u = b) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, buck] at hu₁ hu₂
    have hm1 : (eV u₁).1 % 2 ^ hB = r := by
      have := congrArg (fun x => (eC.symm x).1) hu₁
      simpa [r] using this
    have hm2 : (eV u₂).1 % 2 ^ hB = r := by
      have := congrArg (fun x => (eC.symm x).1) hu₂
      simpa [r] using this
    have hd : (eV u₁).1 / 2 ^ hB = (eV u₂).1 / 2 ^ hB := congrArg Fin.val hfeq
    have hv : (eV u₁).1 = (eV u₂).1 := by
      have h1 := Nat.div_add_mod (eV u₁).1 (2 ^ hB)
      have h2 := Nat.div_add_mod (eV u₂).1 (2 ^ hB)
      rw [← h1, ← h2, hd, hm1, hm2]
    exact eV.injective (Fin.ext hv)
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- Given `map : E → V` where every fiber has cardinality `≤ 2 ^ hU`, there exists a slot
assignment `slot : E → CubePos hU` injective on every fiber. -/
private lemma exists_fiber_slot {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hU : ℕ) (proj : E → V)
    (hdeg : ∀ u : V, (Finset.univ.filter fun e : E => proj e = u).card ≤ 2 ^ hU) :
    ∃ slot : E → CubePos hU,
      ∀ e₁ e₂ : E, proj e₁ = proj e₂ → slot e₁ = slot e₂ → e₁ = e₂ := by
  classical
  let eC : Fin (2 ^ hU) ≃ CubePos hU := finEquivCubePos hU
  let fiberEquiv (u : V) : {e : E // proj e = u} ≃ Fin (Fintype.card {e : E // proj e = u}) :=
    Fintype.equivFin _
  have hcard : ∀ u : V, Fintype.card {e : E // proj e = u} ≤ 2 ^ hU := by
    intro u
    rw [Fintype.card_subtype]
    exact hdeg u
  let slot : E → CubePos hU := fun e =>
    let k := fiberEquiv (proj e) ⟨e, rfl⟩
    eC ⟨k.1, lt_of_lt_of_le k.isLt (hcard (proj e))⟩
  refine ⟨slot, fun e₁ e₂ hp hs => ?_⟩
  have h1 := eC.injective hs
  have hv : (fiberEquiv (proj e₁) ⟨e₁, rfl⟩).1 = (fiberEquiv (proj e₂) ⟨e₂, rfl⟩).1 :=
    congrArg Fin.val h1
  have hsub : (⟨e₁, rfl⟩ : {e : E // proj e = proj e₁}) = ⟨e₂, hp.symm⟩ := by
    apply (fiberEquiv (proj e₁)).injective
    apply Fin.ext
    have heq_f : ∀ (v : V) (hv' : proj e₂ = v),
        (fiberEquiv v ⟨e₂, hv'⟩).1 = (fiberEquiv (proj e₂) ⟨e₂, rfl⟩).1 := by
      intro v hv'; subst hv'; rfl
    rw [heq_f (proj e₁) hp.symm]
    exact hv
  exact congrArg Subtype.val hsub

namespace NetParams

variable (P : NetParams)

/-- Raw membership predicate: `raw` is valid (`some L`) and contains arc `x`. -/
def InRaw (r : P.CircRaw) (x : P.E_old ⊕ P.AuxArc) : Prop :=
  ∃ L, P.rawCircArcs r = some L ∧ x ∈ L

lemma card_validCirc_filter_eq_one (SelRaw : Finset P.CircRaw) (x : P.E_old ⊕ P.AuxArc)
    (huniq : ∃! r : P.CircRaw, r ∈ SelRaw ∧ P.InRaw r x) :
    ((Finset.univ.filter fun f : P.ValidCirc => f.1 ∈ SelRaw).filter
      fun f : P.ValidCirc => x ∈ P.validCircArcs f).card = 1 := by
  classical
  rcases huniq with ⟨r₀, ⟨hr₀_mem, ⟨L₀, hL₀, hxL₀⟩⟩, hr₀_uniq⟩
  have hsome₀ : (P.rawCircArcs r₀).isSome := by rw [hL₀]; rfl
  let f₀ : P.ValidCirc := ⟨r₀, hsome₀⟩
  have heq : ((Finset.univ.filter fun f : P.ValidCirc => f.1 ∈ SelRaw).filter
      fun f : P.ValidCirc => x ∈ P.validCircArcs f) = {f₀} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hf_mem, hx⟩
      rcases Option.isSome_iff_exists.1 f.2 with ⟨L, hL⟩
      rw [P.validCircArcs_eq_of_some hL] at hx
      exact Subtype.ext (hr₀_uniq f.1 ⟨hf_mem, L, hL, hx⟩)
    · rintro rfl
      refine ⟨hr₀_mem, ?_⟩
      rw [P.validCircArcs_eq_of_some hL₀]
      exact hxL₀
  rw [heq, Finset.card_singleton]

lemma card_validCirc_filter_eq_zero (SelRaw : Finset P.CircRaw) (x : P.E_old ⊕ P.AuxArc)
    (hnone : ∀ r ∈ SelRaw, ¬ P.InRaw r x) :
    ((Finset.univ.filter fun f : P.ValidCirc => f.1 ∈ SelRaw).filter
      fun f : P.ValidCirc => x ∈ P.validCircArcs f).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rcases Option.isSome_iff_exists.1 f.2 with ⟨L, hL⟩
  rw [P.validCircArcs_eq_of_some hL] at hf
  exact hnone f.1 hf.1 ⟨L, hL, hf.2⟩

/-! ### 2. `InRaw` Classification for Each Circuit Family -/

lemma inRaw_inl_iff (r : P.CircRaw) (e : P.E_old) :
    P.InRaw r (.inl e) ↔ r = .oldFive e := by
  constructor
  · rintro ⟨L, hL, he⟩
    cases r with
    | oldFive e' =>
      simp [rawCircArcs] at hL; subst hL; simp at he; rw [he]
    | oldDigon _ k =>
      fin_cases k <;> (simp [rawCircArcs] at hL; subst hL; simp at he)
    | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at he
    | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at he
    | oldTrans u s p sw =>
      dsimp [rawCircArcs] at hL
      cases h1 : P.oldRouterIn u s p <;>
        cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) <;>
        simp [h1, h2] at hL
      subst hL; simp at he
    | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at he
    | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at he
    | boardStay t x col =>
      dsimp [rawCircArcs] at hL
      cases h1 : P.boardIn t x col <;> cases h2 : P.boardOut t x col <;> simp [h1, h2] at hL
      subst hL; simp at he
    | boardSquare t x col d =>
      dsimp [rawCircArcs] at hL
      by_cases hcond : x (cubeCoord P.hB (P.layerMacro t)) = false ∧ P.isPrimaryColSide t col = true
      · rw [ite_eq_left hcond] at hL
        cases hp : P.boardColPartner t col with
        | none => simp [hp] at hL
        | some col' =>
          simp only [hp] at hL
          cases d
          · simp only [↓reduceIte] at hL
            cases h1 : P.boardIn t x col <;>
              cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col <;>
              cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' <;>
              cases h4 : P.boardOut t x col' <;> simp [h1, h2, h3, h4] at hL
            subst hL; simp at he
          · simp only [Bool.true_eq_false, ↓reduceIte] at hL
            cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col <;>
              cases h2 : P.boardOut t x col <;>
              cases h3 : P.boardIn t x col' <;>
              cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' <;>
              simp [h1, h2, h3, h4] at hL
            subst hL; simp at he
      · rw [ite_eq_right hcond] at hL; cases hL
  · rintro rfl
    exact ⟨_, rfl, by simp⟩

/-- Inversion for `InRaw (.oldTrans ...)` on an auxiliary arc `a`. -/
lemma inRaw_oldTrans_iff (u : P.V_old) (s : Fin (2 * P.hU)) (p : CubePos P.hU) (sw : Bool)
    (a : P.AuxArc) :
    P.InRaw (.oldTrans u s p sw) (.inr a) ↔
      let q := if sw then flipBit (cubeCoord P.hU s) p else p
      (P.oldRouterIn u s p = some a ∧ (P.oldRouterOut u s q).isSome) ∨
      ((P.oldRouterIn u s p).isSome ∧ P.oldRouterOut u s q = some a) := by
  dsimp only
  constructor
  · rintro ⟨L, hL, ha⟩
    dsimp [rawCircArcs] at hL
    set q := if sw then flipBit (cubeCoord P.hU s) p else p
    cases h1 : P.oldRouterIn u s p with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.oldRouterOut u s q with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; subst hL
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at ha
        rcases ha with rfl | rfl
        · left; exact ⟨rfl, by simp⟩
        · right; exact ⟨by simp, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases Option.isSome_iff_exists.1 h2 with ⟨a2, ha2⟩
      refine ⟨[.inr a, .inr a2], ?_, by simp⟩
      simp [rawCircArcs, h1, ha2]
    · rcases Option.isSome_iff_exists.1 h1 with ⟨a1, ha1⟩
      refine ⟨[.inr a1, .inr a], ?_, by simp⟩
      simp [rawCircArcs, ha1, h2]

/-- Inversion for `InRaw (.boardStay ...)` on an auxiliary arc `a`. -/
lemma inRaw_boardStay_iff (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol)
    (a : P.AuxArc) :
    P.InRaw (.boardStay t x col) (.inr a) ↔
      (P.boardIn t x col = some a ∧ (P.boardOut t x col).isSome) ∨
      ((P.boardIn t x col).isSome ∧ P.boardOut t x col = some a) := by
  constructor
  · rintro ⟨L, hL, ha⟩
    dsimp [rawCircArcs] at hL
    cases h1 : P.boardIn t x col with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.boardOut t x col with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; subst hL
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at ha
        rcases ha with rfl | rfl
        · left; exact ⟨rfl, by simp⟩
        · right; exact ⟨by simp, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases Option.isSome_iff_exists.1 h2 with ⟨a2, ha2⟩
      exact ⟨[.inr a, .inr a2], by simp [rawCircArcs, h1, ha2], by simp⟩
    · rcases Option.isSome_iff_exists.1 h1 with ⟨a1, ha1⟩
      exact ⟨[.inr a1, .inr a], by simp [rawCircArcs, ha1, h2], by simp⟩

/-- Inversion for `InRaw (.boardSquare ...)` on an auxiliary arc `a`. -/
lemma inRaw_boardSquare_iff (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol) (d : Bool)
    (a : P.AuxArc) :
    P.InRaw (.boardSquare t x col d) (.inr a) ↔
      let c := cubeCoord P.hB (P.layerMacro t)
      let y := flipBit c x
      x c = false ∧ P.isPrimaryColSide t col = true ∧
      ∃ col', P.boardColPartner t col = some col' ∧
        if d = false then
          (P.boardIn t x col).isSome ∧ (P.boardOut t y col).isSome ∧
          (P.boardIn t y col').isSome ∧ (P.boardOut t x col').isSome ∧
          (P.boardIn t x col = some a ∨ P.boardOut t y col = some a ∨
           P.boardIn t y col' = some a ∨ P.boardOut t x col' = some a)
        else
          (P.boardIn t y col).isSome ∧ (P.boardOut t x col).isSome ∧
          (P.boardIn t x col').isSome ∧ (P.boardOut t y col').isSome ∧
          (P.boardIn t y col = some a ∨ P.boardOut t x col = some a ∨
           P.boardIn t x col' = some a ∨ P.boardOut t y col' = some a) := by
  dsimp only
  constructor
  · rintro ⟨L, hL, ha⟩
    dsimp [rawCircArcs] at hL
    set c := cubeCoord P.hB (P.layerMacro t)
    set y := flipBit c x
    by_cases hcond : x c = false ∧ P.isPrimaryColSide t col = true
    · rw [ite_eq_left hcond] at hL
      cases hp : P.boardColPartner t col with
      | none => simp [hp] at hL
      | some col' =>
        simp only [hp] at hL
        refine ⟨hcond.1, hcond.2, col', rfl, ?_⟩
        cases d
        · simp only [↓reduceIte] at hL ⊢
          cases h1 : P.boardIn t x col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t y col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t y col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t x col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; subst hL
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at ha
                  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
                  rcases ha with rfl | rfl | rfl | rfl <;> simp
        · simp only [Bool.true_eq_false, ↓reduceIte] at hL ⊢
          cases h1 : P.boardIn t y col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t x col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t x col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t y col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; subst hL
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at ha
                  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
                  rcases ha with rfl | rfl | rfl | rfl <;> simp
    · rw [ite_eq_right hcond] at hL; cases hL
  · rintro ⟨hxc, hprim, col', hp, hbody⟩
    cases d
    · simp only [↓reduceIte] at hbody
      rcases hbody with ⟨h1, h2, h3, h4, hmem⟩
      rcases Option.isSome_iff_exists.1 h1 with ⟨a1, ha1⟩
      rcases Option.isSome_iff_exists.1 h2 with ⟨a2, ha2⟩
      rcases Option.isSome_iff_exists.1 h3 with ⟨a3, ha3⟩
      rcases Option.isSome_iff_exists.1 h4 with ⟨a4, ha4⟩
      refine ⟨[.inr a1, .inr a2, .inr a3, .inr a4], ?_, ?_⟩
      · dsimp [rawCircArcs]
        rw [ite_eq_left ⟨hxc, hprim⟩]
        simp [hp, ha1, ha2, ha3, ha4]
      · rw [ha1, ha2, ha3, ha4] at hmem
        rcases hmem with h | h | h | h <;> (injection h with h'; subst h'; simp)
    · simp only [Bool.true_eq_false, ↓reduceIte] at hbody
      rcases hbody with ⟨h1, h2, h3, h4, hmem⟩
      rcases Option.isSome_iff_exists.1 h1 with ⟨a1, ha1⟩
      rcases Option.isSome_iff_exists.1 h2 with ⟨a2, ha2⟩
      rcases Option.isSome_iff_exists.1 h3 with ⟨a3, ha3⟩
      rcases Option.isSome_iff_exists.1 h4 with ⟨a4, ha4⟩
      refine ⟨[.inr a1, .inr a2, .inr a3, .inr a4], ?_, ?_⟩
      · dsimp [rawCircArcs]
        rw [ite_eq_left ⟨hxc, hprim⟩]
        simp [hp, ha1, ha2, ha3, ha4]
      · rw [ha1, ha2, ha3, ha4] at hmem
        rcases hmem with h | h | h | h <;> (injection h with h'; subst h'; simp)

/-- Helper: `boardIn` / `boardOut` never hit an arc incident to an old vertex (`oldTrans`). -/
lemma not_inRaw_board_of_oldVert (r : P.CircRaw) (a : P.AuxArc)
    (hold : (∃ u, P.tailAux a = .inl u) ∨ (∃ u, P.headAux a = .inl u))
    (hboard : (∃ t x col, r = .boardStay t x col) ∨ (∃ t x col d, r = .boardSquare t x col d)) :
    ¬ P.InRaw r (.inr a) := by
  intro hin
  have hnb : ∀ t x col, P.boardIn t x col ≠ some a ∧ P.boardOut t x col ≠ some a := by
    intro t x col
    constructor
    · intro h; have he := P.boardIn_endpoints h
      rcases hold with ⟨u, hu⟩ | ⟨u, hu⟩ <;> [rw [he.1] at hu; rw [he.2] at hu] <;> cases hu
    · intro h; have he := P.boardOut_endpoints h
      rcases hold with ⟨u, hu⟩ | ⟨u, hu⟩ <;> [rw [he.1] at hu; rw [he.2] at hu] <;> cases hu
  rcases hboard with ⟨t, x, col, rfl⟩ | ⟨t, x, col, d, rfl⟩
  · rw [P.inRaw_boardStay_iff] at hin
    rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hnb t x col).1 h1
    · exact (hnb t x col).2 h2
  · rw [P.inRaw_boardSquare_iff] at hin
    rcases hin with ⟨_, _, col', _, hbody⟩
    cases d <;> simp only [↓reduceIte, Bool.true_eq_false] at hbody
    · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
      · exact (hnb _ _ _).1 h1
      · exact (hnb _ _ _).2 h2
      · exact (hnb _ _ _).1 h3
      · exact (hnb _ _ _).2 h4
    · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
      · exact (hnb _ _ _).1 h1
      · exact (hnb _ _ _).2 h2
      · exact (hnb _ _ _).1 h3
      · exact (hnb _ _ _).2 h4

/-- Helper: `oldTrans` never hits an arc with both endpoints in `NewVert`. -/
lemma not_inRaw_oldTrans_of_newVert (u : P.V_old) (s : Fin (2 * P.hU)) (p : CubePos P.hU)
    (sw : Bool) (a : P.AuxArc)
    (ht : ∃ x, P.tailAux a = .inr x) (hh : ∃ x, P.headAux a = .inr x) :
    ¬ P.InRaw (.oldTrans u s p sw) (.inr a) := by
  intro hin
  rw [P.inRaw_oldTrans_iff] at hin
  rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
  · rcases ht with ⟨x, hx⟩; rw [(P.oldRouterIn_endpoints h1).1] at hx; cases hx
  · rcases hh with ⟨x, hx⟩; rw [(P.oldRouterOut_endpoints h2).2] at hx; cases hx

/-! ### 3. Abstract Board Routing Selection & Exact-Cover Theorem -/

/-- A valid layer-by-layer board routing specification: primary column activity across
`0..boardLen`, per-macro-step buffer activity across `0..subLen`, and canonical swap decisions. -/
structure BoardPlan (S : Finset P.E_old) where
  pad : CubePos P.hB → Finset (CubePos P.hR)
  actPrim : Fin (P.boardLen + 1) → CubePos P.hB → P.PrimCol → Bool
  actBuf : Fin (2 * P.hB) → Fin (P.subLen + 1) → CubePos P.hB → P.BufCol → Bool
  doSwap : Fin P.boardLen → CubePos P.hB → P.BoardCol → Bool
  hprim_start_real : ∀ x j,
    actPrim 0 x (false, j) = true ↔ ∃ e ∈ S, P.buck (P.tailOld e) = x ∧ P.lbl e = j
  hprim_end_real : ∀ x j,
    actPrim ⟨P.boardLen, by omega⟩ x (false, j) = true ↔
      ∃ e ∈ S, P.buck (P.headOld e) = x ∧ P.lbl e = j
  hprim_start_pad : ∀ x j, actPrim 0 x (true, j) = true ↔ j ∈ pad x
  hprim_end_pad : ∀ x j, actPrim ⟨P.boardLen, by omega⟩ x (true, j) = true ↔ j ∈ pad x
  hbuf_start : ∀ s x d i,
    actBuf s 0 x (d, i) = true ↔ d = !(x (cubeCoord P.hB s))
  hbuf_end : ∀ s x d i,
    actBuf s ⟨P.subLen, by omega⟩ x (d, i) = true ↔ d = !(x (cubeCoord P.hB s))
  hswap_cond : ∀ t x col, doSwap t x col = true →
    let c := cubeCoord P.hB (P.layerMacro t)
    let y := flipBit c x
    let entry (row : CubePos P.hB) (cl : P.BoardCol) : Bool :=
      match cl with
      | .inl i => actPrim t.castSucc row i
      | .inr b => actBuf (P.layerMacro t) (P.layerSub t).castSucc row b
    x c = false ∧ P.isPrimaryColSide t col = true ∧
    ∃ col', P.boardColPartner t col = some col' ∧
      entry x col ≠ entry y col ∧
      entry y col' = entry x col ∧
      entry x col' = entry y col
  hstep : ∀ t row col,
    let c := cubeCoord P.hB (P.layerMacro t)
    let x₀ := if row c = false then row else flipBit c row
    let col₀ := if P.isPrimaryColSide t col = true then col else (P.boardColPartner t col).getD col
    let entry (r : CubePos P.hB) (cl : P.BoardCol) : Bool :=
      match cl with
      | .inl i => actPrim t.castSucc r i
      | .inr b => actBuf (P.layerMacro t) (P.layerSub t).castSucc r b
    let exit (r : CubePos P.hB) (cl : P.BoardCol) : Bool :=
      match cl with
      | .inl i => actPrim t.succ r i
      | .inr b => actBuf (P.layerMacro t) (P.layerSub t).succ r b
    exit row col =
      if (P.boardColPartner t col).isSome ∧ doSwap t x₀ col₀ = true then
        !(entry row col)
      else
        entry row col

def canonRow (t : Fin P.boardLen) (row : CubePos P.hB) : CubePos P.hB :=
  let c := cubeCoord P.hB (P.layerMacro t)
  if row c = false then row else flipBit c row

def canonCol (t : Fin P.boardLen) (col : P.BoardCol) : P.BoardCol :=
  if P.isPrimaryColSide t col = true then col else (P.boardColPartner t col).getD col

lemma canonRow_eq_self {t : Fin P.boardLen} {x : CubePos P.hB}
    (hx : x (cubeCoord P.hB (P.layerMacro t)) = false) :
    P.canonRow t x = x := by
  simp [canonRow, hx]

lemma canonRow_flip {t : Fin P.boardLen} {x : CubePos P.hB}
    (hx : x (cubeCoord P.hB (P.layerMacro t)) = false) :
    P.canonRow t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) = x := by
  simp [canonRow, flipBit, hx]

lemma canonCol_primary {t : Fin P.boardLen} {col : P.BoardCol}
    (h : P.isPrimaryColSide t col = true) : P.canonCol t col = col := by
  simp [canonCol, h]

lemma canonCol_partner {t : Fin P.boardLen} {col col' : P.BoardCol}
    (hp : P.boardColPartner t col = some col') (hprim : P.isPrimaryColSide t col = true) :
    P.canonCol t col' = col := by
  have h1 : P.isPrimaryColSide t col' = false := by
    rw [P.isPrimaryColSide_partner_ne hp, hprim]; rfl
  have h2 : P.boardColPartner t col' = some col := P.boardColPartner_symm hp
  simp [canonCol, h1, h2]

namespace BoardPlan

variable {P} {S : Finset P.E_old} (B : P.BoardPlan S)

def entry (t : Fin P.boardLen) (row : CubePos P.hB) (col : P.BoardCol) : Bool :=
  match col with
  | .inl i => B.actPrim t.castSucc row i
  | .inr b => B.actBuf (P.layerMacro t) (P.layerSub t).castSucc row b

def exit (t : Fin P.boardLen) (row : CubePos P.hB) (col : P.BoardCol) : Bool :=
  match col with
  | .inl i => B.actPrim t.succ row i
  | .inr b => B.actBuf (P.layerMacro t) (P.layerSub t).succ row b

def isInSwap (t : Fin P.boardLen) (row : CubePos P.hB) (col : P.BoardCol) : Bool :=
  (P.boardColPartner t col).isSome && B.doSwap t (P.canonRow t row) (P.canonCol t col)

lemma exit_eq (t : Fin P.boardLen) (row : CubePos P.hB) (col : P.BoardCol) :
    B.exit t row col =
      if (P.boardColPartner t col).isSome ∧ B.doSwap t (P.canonRow t row) (P.canonCol t col) = true then
        !(B.entry t row col)
      else
        B.entry t row col :=
  B.hstep t row col

lemma entry_implies_boardIn_isSome {t : Fin P.boardLen} {row : CubePos P.hB} {col : P.BoardCol}
    (h : B.entry t row col = true) : (P.boardIn t row col).isSome := by
  classical
  unfold boardIn
  rcases col with ⟨b, j⟩ | ⟨d, i⟩
  · cases b
    · dsimp only
      by_cases ht : t.1 = 0
      · rw [dite_eq_left ht]
        have ht0 : t.castSucc = (0 : Fin (P.boardLen + 1)) := Fin.ext ht
        dsimp [entry] at h; rw [ht0] at h
        rcases (B.hprim_start_real row j).1 h with ⟨e, _, hb, hl⟩
        have hex : ∃ e : P.E_old, P.buck (P.tailOld e) = row ∧ P.lbl e = j := ⟨e, hb, hl⟩
        rw [dite_eq_left hex]; rfl
      · rw [dite_eq_right ht]; rfl
    · dsimp only
      by_cases ht : t.1 = 0
      · rw [dite_eq_left ht]; rfl
      · rw [dite_eq_right ht]; rfl
  · dsimp only
    by_cases hsub : (P.layerSub t).1 = 0
    · rw [dite_eq_left hsub]
      have hs0 : (P.layerSub t).castSucc = (0 : Fin (P.subLen + 1)) := Fin.ext hsub
      dsimp [entry] at h; rw [hs0] at h
      have hd : d = !(row (cubeCoord P.hB (P.layerMacro t))) := (B.hbuf_start _ _ _ _).1 h
      rw [ite_eq_left hd]; rfl
    · rw [dite_eq_right hsub]; rfl

lemma exit_implies_boardOut_isSome {t : Fin P.boardLen} {row : CubePos P.hB} {col : P.BoardCol}
    (h : B.exit t row col = true) : (P.boardOut t row col).isSome := by
  classical
  unfold boardOut
  rcases col with ⟨b, j⟩ | ⟨d, i⟩
  · cases b
    · dsimp only
      by_cases ht : t.1 + 1 = P.boardLen
      · rw [dite_eq_left ht]
        have ht1 : t.succ = ⟨P.boardLen, by omega⟩ := Fin.ext ht
        dsimp [exit] at h; rw [ht1] at h
        rcases (B.hprim_end_real row j).1 h with ⟨e, _, hb, hl⟩
        have hex : ∃ e : P.E_old, P.buck (P.headOld e) = row ∧ P.lbl e = j := ⟨e, hb, hl⟩
        rw [dite_eq_left hex]; rfl
      · rw [dite_eq_right ht]; rfl
    · dsimp only
      by_cases ht : t.1 + 1 = P.boardLen
      · rw [dite_eq_left ht]; rfl
      · rw [dite_eq_right ht]; rfl
  · dsimp only
    by_cases hsub : (P.layerSub t).1 + 1 = P.subLen
    · rw [dite_eq_left hsub]
      have hs1 : (P.layerSub t).succ = ⟨P.subLen, by omega⟩ := Fin.ext hsub
      dsimp [exit] at h; rw [hs1] at h
      have hd : d = !(row (cubeCoord P.hB (P.layerMacro t))) := (B.hbuf_end _ _ _ _).1 h
      rw [ite_eq_left hd]; rfl
    · rw [dite_eq_right hsub]; rfl

/-- The board layer circuits (`boardStay` and `boardSquare`) selected by plan `B`. -/
noncomputable def selLayer : Finset P.CircRaw := by
  classical
  exact Finset.univ.filter fun r =>
    match r with
    | .boardStay t row col =>
      B.isInSwap t row col = false ∧ B.entry t row col = true
    | .boardSquare t x col d =>
      B.doSwap t x col = true ∧ d = !(B.entry t x col)
    | _ => false

/-- Exact cover of every `boardIn t row col = some a` by `B.selLayer` iff `B.entry t row col = true`. -/
lemma selLayer_boardIn_unique {t : Fin P.boardLen} {row : CubePos P.hB} {col : P.BoardCol}
    {a : P.AuxArc} (hIn : P.boardIn t row col = some a) :
    (B.entry t row col = true → ∃! r : P.CircRaw, r ∈ B.selLayer ∧ P.InRaw r (.inr a)) ∧
    (B.entry t row col = false → ∀ r ∈ B.selLayer, ¬ P.InRaw r (.inr a)) := by
  classical
  -- First show that any `r ∈ B.selLayer` with `P.InRaw r (.inr a)` must match `(t, row, col)` and requires `B.entry t row col = true`.
  have hmust : ∀ r ∈ B.selLayer, P.InRaw r (.inr a) →
      B.entry t row col = true ∧
      if B.isInSwap t row col = false then
        r = .boardStay t row col
      else
        r = .boardSquare t (P.canonRow t row) (P.canonCol t col)
              (!(B.entry t (P.canonRow t row) (P.canonCol t col))) := by
    intro r hr hin
    simp only [selLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    cases r with
    | boardStay t' row' col' =>
      rcases hr with ⟨hns, hent⟩
      rw [P.inRaw_boardStay_iff] at hin
      rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
      · rcases P.boardIn_inj h1 hIn with ⟨rfl, rfl, rfl⟩
        exact ⟨hent, by simp [hns]⟩
      · exact absurd (P.boardIn_ne_boardOut hIn h2) id
    | boardSquare t' x' col' d' =>
      rcases hr with ⟨hsw, hd'⟩
      rw [P.inRaw_boardSquare_iff] at hin
      rcases hin with ⟨hxc, hprim, col'', hp, hbody⟩
      have hsc := B.hswap_cond t' x' col' hsw
      rcases hsc with ⟨_, _, col₂, hp₂, hne, hyc', hxc'⟩
      have hcol_eq : col'' = col₂ := Option.some.inj (hp.symm.trans hp₂)
      subst hcol_eq
      set c' := cubeCoord P.hB (P.layerMacro t')
      set y' := flipBit c' x'
      cases hEx : B.entry t' x' col'
      · -- `entry x' col' = false`, so `d' = true`, `entry y' col' = true`, `entry x' col'' = true`, `entry y' col'' = false`
        have hd_val : d' = true := by rw [hd', hEx]; rfl
        subst hd_val
        simp only [Bool.true_eq_false, ↓reduceIte] at hbody
        rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
        · rcases P.boardIn_inj h1 hIn with ⟨rfl, rfl, rfl⟩
          have hEy : B.entry t' y' col' = true := by
            cases h : B.entry t' y' col'
            · exfalso; exact hne (hEx.trans h.symm)
            · rfl
          have hcr : P.canonRow t' y' = x' := P.canonRow_flip hxc
          have hcc : P.canonCol t' col' = col' := P.canonCol_primary hprim
          have his : B.isInSwap t' y' col' = true := by simp [isInSwap, hp, hcr, hcc, hsw]
          exact ⟨hEy, by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut hIn h2) id
        · rcases P.boardIn_inj h3 hIn with ⟨rfl, rfl, rfl⟩
          have hEy : B.entry t' y' col' = true := by
            cases h : B.entry t' y' col'
            · exfalso; exact hne (hEx.trans h.symm)
            · rfl
          have hExc'' : B.entry t' x' col'' = true := hxc'.trans hEy
          have hcr : P.canonRow t' x' = x' := P.canonRow_eq_self hxc
          have hcc : P.canonCol t' col'' = col' := P.canonCol_partner hp hprim
          have hp' : P.boardColPartner t' col'' = some col' := P.boardColPartner_symm hp
          have his : B.isInSwap t' x' col'' = true := by simp [isInSwap, hp', hcr, hcc, hsw]
          exact ⟨hExc'', by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut hIn h4) id
      · -- `entry x' col' = true`, so `d' = false`, `entry y' col' = false`, `entry y' col'' = true`, `entry x' col'' = false`
        have hd_val : d' = false := by rw [hd', hEx]; rfl
        subst hd_val
        simp only [↓reduceIte] at hbody
        rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
        · rcases P.boardIn_inj h1 hIn with ⟨rfl, rfl, rfl⟩
          have hcr : P.canonRow t' x' = x' := P.canonRow_eq_self hxc
          have hcc : P.canonCol t' col' = col' := P.canonCol_primary hprim
          have his : B.isInSwap t' x' col' = true := by simp [isInSwap, hp, hcr, hcc, hsw]
          exact ⟨hEx, by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut hIn h2) id
        · rcases P.boardIn_inj h3 hIn with ⟨rfl, rfl, rfl⟩
          have hEyc'' : B.entry t' y' col'' = true := hyc'.trans hEx
          have hcr : P.canonRow t' y' = x' := P.canonRow_flip hxc
          have hcc : P.canonCol t' col'' = col' := P.canonCol_partner hp hprim
          have hp' : P.boardColPartner t' col'' = some col' := P.boardColPartner_symm hp
          have his : B.isInSwap t' y' col'' = true := by simp [isInSwap, hp', hcr, hcc, hsw]
          exact ⟨hEyc'', by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut hIn h4) id
    | _ => simp at hr
  constructor
  · intro hent
    cases his : B.isInSwap t row col
    · -- Covered uniquely by `boardStay t row col`
      refine ⟨.boardStay t row col, ⟨?_, ?_⟩, fun r ⟨hr, hin⟩ => ?_⟩
      · simp [selLayer, his, hent]
      · rw [P.inRaw_boardStay_iff]; left
        have hexit : B.exit t row col = true := by
          rw [B.exit_eq]
          have hneg : ¬ ((P.boardColPartner t col).isSome ∧ B.doSwap t (P.canonRow t row) (P.canonCol t col) = true) := by
            intro ⟨h1, h2⟩; simp [isInSwap, h1, h2] at his
          rw [ite_eq_right hneg]; exact hent
        exact ⟨hIn, B.exit_implies_boardOut_isSome hexit⟩
      · have h := (hmust r hr hin).2; simpa [his] using h
    · -- Covered uniquely by `boardSquare t x₀ col₀ (!(entry t x₀ col₀))`
      set x₀ := P.canonRow t row
      set col₀ := P.canonCol t col
      have hsw : B.doSwap t x₀ col₀ = true := by
        dsimp [isInSwap] at his; simp only [Bool.and_eq_true] at his; exact his.2
      have hpart_some : (P.boardColPartner t col).isSome := by
        dsimp [isInSwap] at his; simp only [Bool.and_eq_true] at his; exact his.1
      rcases B.hswap_cond t x₀ col₀ hsw with ⟨hxc, hprim, col', hp, hne, hyc', hxc'⟩
      set c := cubeCoord P.hB (P.layerMacro t)
      set y₀ := flipBit c x₀
      -- Prove `exit` values on the 4 corners of the square
      have hrow_cases : row = x₀ ∨ row = y₀ := by
        dsimp [x₀, canonRow, y₀, c]
        cases hrc : row c
        · left; simp
        · right; simp [flipBit_flipBit]
      have hcol_cases : col = col₀ ∨ col = col' := by
        rcases Option.isSome_iff_exists.1 hpart_some with ⟨col_p, hcp⟩
        by_cases hpc : P.isPrimaryColSide t col = true
        · left; simp [col₀, canonCol, hpc]
        · right
          have hpc' : P.isPrimaryColSide t col = false := Bool.eq_false_iff.2 hpc
          have hcc : col₀ = col_p := by simp [col₀, canonCol, hpc', hcp]
          have hsym := P.boardColPartner_symm hcp
          rw [← hcc] at hsym
          exact Option.some.inj (hsym.symm.trans hp)
      have hexit_all : ∀ r_c cl_c, (r_c = x₀ ∨ r_c = y₀) → (cl_c = col₀ ∨ cl_c = col') →
          B.exit t r_c cl_c = !(B.entry t r_c cl_c) := by
        intro r_c cl_c hrc hclc
        rw [B.exit_eq]
        have hcr' : P.canonRow t r_c = x₀ := by
          rcases hrc with rfl | rfl
          · exact P.canonRow_eq_self hxc
          · exact P.canonRow_flip hxc
        have hcc' : P.canonCol t cl_c = col₀ := by
          rcases hclc with rfl | rfl
          · exact P.canonCol_primary hprim
          · exact P.canonCol_partner hp hprim
        have hp_c : (P.boardColPartner t cl_c).isSome := by
          rcases hclc with rfl | rfl
          · rw [hp]; rfl
          · rw [P.boardColPartner_symm hp]; rfl
        have hcond' : (P.boardColPartner t cl_c).isSome ∧
            B.doSwap t (P.canonRow t r_c) (P.canonCol t cl_c) = true := by
          rw [hcr', hcc']; exact ⟨hp_c, hsw⟩
        exact ite_eq_left hcond'
      refine ⟨.boardSquare t x₀ col₀ (!(B.entry t x₀ col₀)), ⟨?_, ?_⟩, fun r ⟨hr, hin⟩ => ?_⟩
      · simp [selLayer, hsw]
      · rw [P.inRaw_boardSquare_iff]
        refine ⟨hxc, hprim, col', hp, ?_⟩
        cases hEx : B.entry t x₀ col₀
        · -- `d = true`
          simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
          have hEy : B.entry t y₀ col₀ = true := by
            cases h : B.entry t y₀ col₀
            · exfalso; exact hne (hEx.trans h.symm)
            · rfl
          have hExc' : B.entry t x₀ col' = true := hxc'.trans hEy
          have hEyc' : B.entry t y₀ col' = false := hyc'.trans hEx
          have hOut_x : B.exit t x₀ col₀ = true := by
            rw [hexit_all x₀ col₀ (Or.inl rfl) (Or.inl rfl), hEx]; rfl
          have hOut_yc' : B.exit t y₀ col' = true := by
            rw [hexit_all y₀ col' (Or.inr rfl) (Or.inr rfl), hEyc']; rfl
          refine ⟨B.entry_implies_boardIn_isSome hEy, B.exit_implies_boardOut_isSome hOut_x,
                  B.entry_implies_boardIn_isSome hExc', B.exit_implies_boardOut_isSome hOut_yc', ?_⟩
          rcases hrow_cases with hrow | hrow <;> rcases hcol_cases with hcol | hcol
          · rw [hrow, hcol, hEx] at hent; cases hent
          · right; right; left; rw [hrow, hcol] at hIn; exact hIn
          · left; rw [hrow, hcol] at hIn; exact hIn
          · rw [hrow, hcol, hEyc'] at hent; cases hent
        · -- `d = false`
          simp only [Bool.not_true, ↓reduceIte]
          have hEy : B.entry t y₀ col₀ = false := by
            cases h : B.entry t y₀ col₀
            · rfl
            · exfalso; exact hne (hEx.trans h.symm)
          have hEyc' : B.entry t y₀ col' = true := hyc'.trans hEx
          have hExc' : B.entry t x₀ col' = false := hxc'.trans hEy
          have hOut_y : B.exit t y₀ col₀ = true := by
            rw [hexit_all y₀ col₀ (Or.inr rfl) (Or.inl rfl), hEy]; rfl
          have hOut_xc' : B.exit t x₀ col' = true := by
            rw [hexit_all x₀ col' (Or.inl rfl) (Or.inr rfl), hExc']; rfl
          refine ⟨B.entry_implies_boardIn_isSome hEx, B.exit_implies_boardOut_isSome hOut_y,
                  B.entry_implies_boardIn_isSome hEyc', B.exit_implies_boardOut_isSome hOut_xc', ?_⟩
          rcases hrow_cases with hrow | hrow <;> rcases hcol_cases with hcol | hcol
          · left; rw [hrow, hcol] at hIn; exact hIn
          · rw [hrow, hcol, hExc'] at hent; cases hent
          · rw [hrow, hcol, hEy] at hent; cases hent
          · right; right; left; rw [hrow, hcol] at hIn; exact hIn
      · have h := (hmust r hr hin).2; simpa [his, x₀, col₀] using h
  · intro hfalse r hr hin
    have htrue := (hmust r hr hin).1
    rw [hfalse] at htrue; cases htrue

/-- Exact cover of every `boardOut t row col = some a` by `B.selLayer` iff `B.exit t row col = true`. -/
lemma selLayer_boardOut_unique {t : Fin P.boardLen} {row : CubePos P.hB} {col : P.BoardCol}
    {a : P.AuxArc} (hOut : P.boardOut t row col = some a) :
    (B.exit t row col = true → ∃! r : P.CircRaw, r ∈ B.selLayer ∧ P.InRaw r (.inr a)) ∧
    (B.exit t row col = false → ∀ r ∈ B.selLayer, ¬ P.InRaw r (.inr a)) := by
  classical
  have hmust : ∀ r ∈ B.selLayer, P.InRaw r (.inr a) →
      B.exit t row col = true ∧
      if B.isInSwap t row col = false then
        r = .boardStay t row col
      else
        r = .boardSquare t (P.canonRow t row) (P.canonCol t col)
              (!(B.entry t (P.canonRow t row) (P.canonCol t col))) := by
    intro r hr hin
    simp only [selLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    cases r with
    | boardStay t' row' col' =>
      rcases hr with ⟨hns, hent⟩
      rw [P.inRaw_boardStay_iff] at hin
      rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (P.boardIn_ne_boardOut h1 hOut) id
      · rcases P.boardOut_inj h2 hOut with ⟨rfl, rfl, rfl⟩
        have hexit : B.exit t' row' col' = true := by
          rw [B.exit_eq]
          have hneg : ¬ ((P.boardColPartner t' col').isSome ∧
              B.doSwap t' (P.canonRow t' row') (P.canonCol t' col') = true) := by
            intro ⟨h1, h2⟩; simp [isInSwap, h1, h2] at hns
          rw [ite_eq_right hneg]; exact hent
        exact ⟨hexit, by simp [hns]⟩
    | boardSquare t' x' col' d' =>
      rcases hr with ⟨hsw, hd'⟩
      rw [P.inRaw_boardSquare_iff] at hin
      rcases hin with ⟨hxc, hprim, col'', hp, hbody⟩
      have hsc := B.hswap_cond t' x' col' hsw
      rcases hsc with ⟨_, _, col₂, hp₂, hne, hyc', hxc'⟩
      have hcol_eq : col'' = col₂ := Option.some.inj (hp.symm.trans hp₂)
      subst hcol_eq
      set c' := cubeCoord P.hB (P.layerMacro t')
      set y' := flipBit c' x'
      cases hEx : B.entry t' x' col'
      · have hd_val : d' = true := by rw [hd', hEx]; rfl
        subst hd_val
        simp only [Bool.true_eq_false, ↓reduceIte] at hbody
        rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
        · exact absurd (P.boardIn_ne_boardOut h1 hOut) id
        · rcases P.boardOut_inj h2 hOut with ⟨rfl, rfl, rfl⟩
          have hcr : P.canonRow t' x' = x' := P.canonRow_eq_self hxc
          have hcc : P.canonCol t' col' = col' := P.canonCol_primary hprim
          have his : B.isInSwap t' x' col' = true := by simp [isInSwap, hp, hcr, hcc, hsw]
          have hexit : B.exit t' x' col' = true := by
            rw [B.exit_eq, ite_eq_left (by rw [hcr, hcc]; exact ⟨by rw [hp]; rfl, hsw⟩), hEx]; rfl
          exact ⟨hexit, by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut h3 hOut) id
        · rcases P.boardOut_inj h4 hOut with ⟨rfl, rfl, rfl⟩
          have hcr : P.canonRow t' y' = x' := P.canonRow_flip hxc
          have hcc : P.canonCol t' col'' = col' := P.canonCol_partner hp hprim
          have hp' : P.boardColPartner t' col'' = some col' := P.boardColPartner_symm hp
          have his : B.isInSwap t' y' col'' = true := by simp [isInSwap, hp', hcr, hcc, hsw]
          have hEyc'' : B.entry t' y' col'' = false := hyc'.trans hEx
          have hexit : B.exit t' y' col'' = true := by
            rw [B.exit_eq, ite_eq_left (by rw [hcr, hcc]; exact ⟨by rw [hp']; rfl, hsw⟩), hEyc'']; rfl
          exact ⟨hexit, by simp [his, hcr, hcc, hEx]⟩
      · have hd_val : d' = false := by rw [hd', hEx]; rfl
        subst hd_val
        simp only [↓reduceIte] at hbody
        rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
        · exact absurd (P.boardIn_ne_boardOut h1 hOut) id
        · rcases P.boardOut_inj h2 hOut with ⟨rfl, rfl, rfl⟩
          have hEy : B.entry t' y' col' = false := by
            cases h : B.entry t' y' col'
            · rfl
            · exfalso; exact hne (hEx.trans h.symm)
          have hcr : P.canonRow t' y' = x' := P.canonRow_flip hxc
          have hcc : P.canonCol t' col' = col' := P.canonCol_primary hprim
          have his : B.isInSwap t' y' col' = true := by simp [isInSwap, hp, hcr, hcc, hsw]
          have hexit : B.exit t' y' col' = true := by
            rw [B.exit_eq, ite_eq_left (by rw [hcr, hcc]; exact ⟨by rw [hp]; rfl, hsw⟩), hEy]; rfl
          exact ⟨hexit, by simp [his, hcr, hcc, hEx]⟩
        · exact absurd (P.boardIn_ne_boardOut h3 hOut) id
        · rcases P.boardOut_inj h4 hOut with ⟨rfl, rfl, rfl⟩
          have hEy : B.entry t' y' col' = false := by
            cases h : B.entry t' y' col'
            · rfl
            · exfalso; exact hne (hEx.trans h.symm)
          have hExc'' : B.entry t' x' col'' = false := hxc'.trans hEy
          have hcr : P.canonRow t' x' = x' := P.canonRow_eq_self hxc
          have hcc : P.canonCol t' col'' = col' := P.canonCol_partner hp hprim
          have hp' : P.boardColPartner t' col'' = some col' := P.boardColPartner_symm hp
          have his : B.isInSwap t' x' col'' = true := by simp [isInSwap, hp', hcr, hcc, hsw]
          have hexit : B.exit t' x' col'' = true := by
            rw [B.exit_eq, ite_eq_left (by rw [hcr, hcc]; exact ⟨by rw [hp']; rfl, hsw⟩), hExc'']; rfl
          exact ⟨hexit, by simp [his, hcr, hcc, hEx]⟩
    | _ => simp at hr
  constructor
  · intro hexit
    cases his : B.isInSwap t row col
    · refine ⟨.boardStay t row col, ⟨?_, ?_⟩, fun r ⟨hr, hin⟩ => ?_⟩
      · have hent : B.entry t row col = true := by
          have hs := B.exit_eq t row col
          have hneg : ¬ ((P.boardColPartner t col).isSome ∧
              B.doSwap t (P.canonRow t row) (P.canonCol t col) = true) := by
            intro ⟨h1, h2⟩; simp [isInSwap, h1, h2] at his
          rw [ite_eq_right hneg] at hs
          exact hs.symm.trans hexit
        simp [selLayer, his, hent]
      · rw [P.inRaw_boardStay_iff]; right
        have hent : B.entry t row col = true := by
          have hs := B.exit_eq t row col
          have hneg : ¬ ((P.boardColPartner t col).isSome ∧
              B.doSwap t (P.canonRow t row) (P.canonCol t col) = true) := by
            intro ⟨h1, h2⟩; simp [isInSwap, h1, h2] at his
          rw [ite_eq_right hneg] at hs
          exact hs.symm.trans hexit
        exact ⟨B.entry_implies_boardIn_isSome hent, hOut⟩
      · have h := (hmust r hr hin).2; simpa [his] using h
    · set x₀ := P.canonRow t row
      set col₀ := P.canonCol t col
      have hsw : B.doSwap t x₀ col₀ = true := by
        dsimp [isInSwap] at his; simp only [Bool.and_eq_true] at his; exact his.2
      have hpart_some : (P.boardColPartner t col).isSome := by
        dsimp [isInSwap] at his; simp only [Bool.and_eq_true] at his; exact his.1
      rcases B.hswap_cond t x₀ col₀ hsw with ⟨hxc, hprim, col', hp, hne, hyc', hxc'⟩
      set c := cubeCoord P.hB (P.layerMacro t)
      set y₀ := flipBit c x₀
      have hrow_cases : row = x₀ ∨ row = y₀ := by
        dsimp [x₀, canonRow, y₀, c]
        cases hrc : row c
        · left; simp
        · right; simp [flipBit_flipBit]
      have hcol_cases : col = col₀ ∨ col = col' := by
        rcases Option.isSome_iff_exists.1 hpart_some with ⟨col_p, hcp⟩
        by_cases hpc : P.isPrimaryColSide t col = true
        · left; simp [col₀, canonCol, hpc]
        · right
          have hpc' : P.isPrimaryColSide t col = false := Bool.eq_false_iff.2 hpc
          have hcc : col₀ = col_p := by simp [col₀, canonCol, hpc', hcp]
          have hsym := P.boardColPartner_symm hcp
          rw [← hcc] at hsym
          exact Option.some.inj (hsym.symm.trans hp)
      have hexit_all : ∀ r_c cl_c, (r_c = x₀ ∨ r_c = y₀) → (cl_c = col₀ ∨ cl_c = col') →
          B.exit t r_c cl_c = !(B.entry t r_c cl_c) := by
        intro r_c cl_c hrc hclc
        rw [B.exit_eq]
        have hcr' : P.canonRow t r_c = x₀ := by
          rcases hrc with rfl | rfl
          · exact P.canonRow_eq_self hxc
          · exact P.canonRow_flip hxc
        have hcc' : P.canonCol t cl_c = col₀ := by
          rcases hclc with rfl | rfl
          · exact P.canonCol_primary hprim
          · exact P.canonCol_partner hp hprim
        have hp_c : (P.boardColPartner t cl_c).isSome := by
          rcases hclc with rfl | rfl
          · rw [hp]; rfl
          · rw [P.boardColPartner_symm hp]; rfl
        have hcond' : (P.boardColPartner t cl_c).isSome ∧
            B.doSwap t (P.canonRow t r_c) (P.canonCol t cl_c) = true := by
          rw [hcr', hcc']; exact ⟨hp_c, hsw⟩
        exact ite_eq_left hcond'
      have hent_false : B.entry t row col = false := by
        have h := hexit_all row col hrow_cases hcol_cases
        rw [hexit] at h
        cases he : B.entry t row col <;> simp [he] at h ⊢
      refine ⟨.boardSquare t x₀ col₀ (!(B.entry t x₀ col₀)), ⟨?_, ?_⟩, fun r ⟨hr, hin⟩ => ?_⟩
      · simp [selLayer, hsw]
      · rw [P.inRaw_boardSquare_iff]
        refine ⟨hxc, hprim, col', hp, ?_⟩
        cases hEx : B.entry t x₀ col₀
        · simp only [Bool.not_false, Bool.true_eq_false, ↓reduceIte]
          have hEy : B.entry t y₀ col₀ = true := by
            cases h : B.entry t y₀ col₀
            · exfalso; exact hne (hEx.trans h.symm)
            · rfl
          have hExc' : B.entry t x₀ col' = true := hxc'.trans hEy
          have hEyc' : B.entry t y₀ col' = false := hyc'.trans hEx
          have hOut_x : B.exit t x₀ col₀ = true := by
            rw [hexit_all x₀ col₀ (Or.inl rfl) (Or.inl rfl), hEx]; rfl
          have hOut_yc' : B.exit t y₀ col' = true := by
            rw [hexit_all y₀ col' (Or.inr rfl) (Or.inr rfl), hEyc']; rfl
          refine ⟨B.entry_implies_boardIn_isSome hEy, B.exit_implies_boardOut_isSome hOut_x,
                  B.entry_implies_boardIn_isSome hExc', B.exit_implies_boardOut_isSome hOut_yc', ?_⟩
          rcases hrow_cases with hrow | hrow <;> rcases hcol_cases with hcol | hcol
          · right; left; rw [hrow, hcol] at hOut; exact hOut
          · rw [hrow, hcol, hExc'] at hent_false; cases hent_false
          · rw [hrow, hcol, hEy] at hent_false; cases hent_false
          · right; right; right; rw [hrow, hcol] at hOut; exact hOut
        · simp only [Bool.not_true, ↓reduceIte]
          have hEy : B.entry t y₀ col₀ = false := by
            cases h : B.entry t y₀ col₀
            · rfl
            · exfalso; exact hne (hEx.trans h.symm)
          have hEyc' : B.entry t y₀ col' = true := hyc'.trans hEx
          have hExc' : B.entry t x₀ col' = false := hxc'.trans hEy
          have hOut_y : B.exit t y₀ col₀ = true := by
            rw [hexit_all y₀ col₀ (Or.inr rfl) (Or.inl rfl), hEy]; rfl
          have hOut_xc' : B.exit t x₀ col' = true := by
            rw [hexit_all x₀ col' (Or.inl rfl) (Or.inr rfl), hExc']; rfl
          refine ⟨B.entry_implies_boardIn_isSome hEx, B.exit_implies_boardOut_isSome hOut_y,
                  B.entry_implies_boardIn_isSome hEyc', B.exit_implies_boardOut_isSome hOut_xc', ?_⟩
          rcases hrow_cases with hrow | hrow <;> rcases hcol_cases with hcol | hcol
          · rw [hrow, hcol, hEx] at hent_false; cases hent_false
          · right; right; right; rw [hrow, hcol] at hOut; exact hOut
          · right; left; rw [hrow, hcol] at hOut; exact hOut
          · rw [hrow, hcol, hEyc'] at hent_false; cases hent_false
      · have h := (hmust r hr hin).2; simpa [his, x₀, col₀] using h
  · intro hfalse r hr hin
    have htrue := (hmust r hr hin).1
    rw [hfalse] at htrue; cases htrue

end BoardPlan

/-! ### 4. Constructing a Concrete `BoardPlan` for Any Balanced `S ⊆ E_old` -/

/-- Existence of a valid `BoardPlan S` for any balanced `S ⊆ E_old`, using `cube_route_sets` for
macro-steps and `cube_route_perm` for per-macro-step buffer restoration. -/
private lemma exists_boardPlan (S : Finset P.E_old)
    (hbal : ∀ u : P.V_old,
      (S.filter fun e => P.tailOld e = u).card = (S.filter fun e => P.headOld e = u).card) :
    Nonempty (P.BoardPlan S) := by
  classical
  -- Step 1: Real out/in label sets per bucket and explicit complement padding
  let R_out : CubePos P.hB → Finset (CubePos P.hR) := fun x =>
    (S.filter fun e => P.buck (P.tailOld e) = x).image P.lbl
  let R_in : CubePos P.hB → Finset (CubePos P.hR) := fun x =>
    (S.filter fun e => P.buck (P.headOld e) = x).image P.lbl
  have hRout_card : ∀ x, (R_out x).card = (S.filter fun e => P.buck (P.tailOld e) = x).card := by
    intro x
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hl => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    by_contra hne
    exact P.hlbl_tail e₁ e₂ hne (he₁.2.trans he₂.2.symm) hl
  have hRin_card : ∀ x, (R_in x).card = (S.filter fun e => P.buck (P.headOld e) = x).card := by
    intro x
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hl => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    by_contra hne
    exact P.hlbl_head e₁ e₂ hne (he₁.2.trans he₂.2.symm) hl
  have hR_eq : ∀ x, (R_out x).card = (R_in x).card := by
    intro x
    rw [hRout_card, hRin_card]
    have hsum_t : (S.filter fun e => P.buck (P.tailOld e) = x).card =
        ∑ u ∈ Finset.univ.filter (fun u : P.V_old => P.buck u = x),
          (S.filter fun e => P.tailOld e = u).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hb : P.buck (P.tailOld e) = x
      · rw [ite_eq_left hb]
        rw [Finset.sum_eq_single (P.tailOld e)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      · rw [ite_eq_right hb]
        exact (Finset.sum_eq_zero fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : P.tailOld e ≠ u := fun h => hb (h ▸ hu)
          simp [hne]).symm
    have hsum_h : (S.filter fun e => P.buck (P.headOld e) = x).card =
        ∑ u ∈ Finset.univ.filter (fun u : P.V_old => P.buck u = x),
          (S.filter fun e => P.headOld e = u).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hb : P.buck (P.headOld e) = x
      · rw [ite_eq_left hb]
        rw [Finset.sum_eq_single (P.headOld e)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      · rw [ite_eq_right hb]
        exact (Finset.sum_eq_zero fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : P.headOld e ≠ u := fun h => hb (h ▸ hu)
          simp [hne]).symm
    rw [hsum_t, hsum_h]
    exact Finset.sum_congr rfl fun u _ => hbal u
  let pad : CubePos P.hB → Finset (CubePos P.hR) := fun x => Finset.univ \ R_out x
  let A : CubePos P.hB → Finset P.PrimCol := fun x =>
    (R_out x).image (fun j => (false, j)) ∪ (pad x).image (fun j => (true, j))
  let B : CubePos P.hB → Finset P.PrimCol := fun x =>
    (R_in x).image (fun j => (false, j)) ∪ (pad x).image (fun j => (true, j))
  have hA_card : ∀ x, (A x).card = 2 ^ P.hR := by
    intro x
    have hdisj : Disjoint ((R_out x).image (fun j => (false, j))) ((pad x).image (fun j => (true, j))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, heq⟩
      cases heq
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hun : (R_out x).card + (pad x).card = (Finset.univ : Finset (CubePos P.hR)).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    simpa [CubePos] using hun
  have hB_card : ∀ x, (B x).card = 2 ^ P.hR := by
    intro x
    have hdisj : Disjoint ((R_in x).image (fun j => (false, j))) ((pad x).image (fun j => (true, j))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, heq⟩
      cases heq
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), ← hR_eq x]
    have hun : (R_out x).card + (pad x).card = (Finset.univ : Finset (CubePos P.hR)).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    simpa [CubePos] using hun
  have hcnt : ∀ i : P.PrimCol,
      (Finset.univ.filter fun x => i ∈ A x).card = (Finset.univ.filter fun x => i ∈ B x).card := by
    rintro ⟨isPad, j⟩
    cases isPad
    · -- Real label `(false, j)`: both sides equal `(S.filter (lbl = j)).card`
      have h1 : (Finset.univ.filter fun x => (false, j) ∈ A x) =
          (S.filter fun e => P.lbl e = j).image (fun e => P.buck (P.tailOld e)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A, R_out,
          Finset.mem_union, Prod.mk.injEq, Bool.true_eq_false, false_and, and_false, exists_false, or_false]
        constructor
        · rintro ⟨j', ⟨e, ⟨heS, hbx⟩, hlj⟩, rfl⟩; exact ⟨e, ⟨heS, hlj⟩, hbx⟩
        · rintro ⟨e, ⟨heS, hlj⟩, rfl⟩; exact ⟨j, ⟨e, ⟨heS, rfl⟩, hlj⟩, rfl⟩
      have h2 : (Finset.univ.filter fun x => (false, j) ∈ B x) =
          (S.filter fun e => P.lbl e = j).image (fun e => P.buck (P.headOld e)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, B, R_in,
          Finset.mem_union, Prod.mk.injEq, Bool.true_eq_false, false_and, and_false, exists_false, or_false]
        constructor
        · rintro ⟨j', ⟨e, ⟨heS, hbx⟩, hlj⟩, rfl⟩; exact ⟨e, ⟨heS, hlj⟩, hbx⟩
        · rintro ⟨e, ⟨heS, hlj⟩, rfl⟩; exact ⟨j, ⟨e, ⟨heS, rfl⟩, hlj⟩, rfl⟩
      rw [h1, h2]
      rw [Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hb => by
        simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        by_contra hne; exact P.hlbl_tail e₁ e₂ hne hb (he₁.2.trans he₂.2.symm)]
      rw [Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hb => by
        simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        by_contra hne; exact P.hlbl_head e₁ e₂ hne hb (he₁.2.trans he₂.2.symm)]
    · -- Padding label `(true, j)`: identical filters!
      congr 1; ext x
      simp [A, B]
  -- Step 2: Macro-step cube routing of primary sets
  obtain ⟨M, hM0, hMend, hMcard, hMstep⟩ := cube_route_sets P.hB (2 ^ P.hR) A B hA_card hB_card hcnt
  -- Step 3: For each macro-step `s` and canonical pair `(x, y)` (`x c = false`, `y = flipBit c x`),
  -- define the primary moves `Up` (x → y at sub = 0) and `Down` (y → x at sub = 1),
  -- and construct the buffer restoration permutation route `bufPos s x` on `CubePos (hR + 2)`.
  let upSet (s : Fin (2 * P.hB)) (x : CubePos P.hB) : Finset P.PrimCol :=
    let y := flipBit (cubeCoord P.hB s) x
    (M s.castSucc x) \ (M s.succ x)
  let downSet (s : Fin (2 * P.hB)) (x : CubePos P.hB) : Finset P.PrimCol :=
    let y := flipBit (cubeCoord P.hB s) x
    (M s.succ x) \ (M s.castSucc x)
  have hUp_spec : ∀ s x i, i ∈ upSet s x ↔
      i ∈ M s.castSucc x ∧ i ∉ M s.castSucc (flipBit (cubeCoord P.hB s) x) ∧
      i ∉ M s.succ x ∧ i ∈ M s.succ (flipBit (cubeCoord P.hB s) x) := by
    intro s x i
    have hcons := (hMstep s).2 x i
    simp only [upSet, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2, ?_⟩
      · intro h3
        by_cases h4 : i ∈ M s.succ (flipBit (cubeCoord P.hB s) x) <;> simp [h1, h2, h3, h4] at hcons
      · by_contra h4
        by_cases h3 : i ∈ M s.castSucc (flipBit (cubeCoord P.hB s) x) <;> simp [h1, h2, h3, h4] at hcons
    · rintro ⟨h1, _, h2, _⟩; exact ⟨h1, h2⟩
  have hDown_spec : ∀ s x i, i ∈ downSet s x ↔
      i ∉ M s.castSucc x ∧ i ∈ M s.castSucc (flipBit (cubeCoord P.hB s) x) ∧
      i ∈ M s.succ x ∧ i ∉ M s.succ (flipBit (cubeCoord P.hB s) x) := by
    intro s x i
    have hcons := (hMstep s).2 x i
    simp only [downSet, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_, h1, ?_⟩
      · by_contra h3
        by_cases h4 : i ∈ M s.succ (flipBit (cubeCoord P.hB s) x) <;> simp [h1, h2, h3, h4] at hcons
      · intro h4
        by_cases h3 : i ∈ M s.castSucc (flipBit (cubeCoord P.hB s) x) <;> simp [h1, h2, h3, h4] at hcons
    · rintro ⟨h2, _, h1, _⟩; exact ⟨h1, h2⟩
  have hUpDown_card : ∀ s x, (upSet s x).card = (downSet s x).card := by
    intro s x
    have h1 : (M s.castSucc x \ M s.succ x).card + (M s.castSucc x ∩ M s.succ x).card = (M s.castSucc x).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    have h2 : (M s.succ x \ M s.castSucc x).card + (M s.castSucc x ∩ M s.succ x).card = (M s.succ x).card := by
      rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    have hc1 := hMcard s.castSucc x
    have hc2 := hMcard s.succ x
    dsimp [upSet, downSet]
    omega
  -- Buffer set at `x` (when `x c = false`) at entry of `sub = 2`:
  -- `{(false, i) | i ∈ upSet s x} ∪ {(true, i) | i ∉ downSet s x}`
  let bufAtX2 (s : Fin (2 * P.hB)) (x : CubePos P.hB) : Finset P.BufCol :=
    (upSet s x).image (fun i => (false, i)) ∪
    ((Finset.univ \ downSet s x).image (fun i => (true, i)))
  let bufAtXEnd : Finset P.BufCol :=
    (Finset.univ : Finset P.PrimCol).image (fun i => (true, i))
  have hbuf2_card : ∀ s x, (bufAtX2 s x).card = bufAtXEnd.card := by
    intro s x
    have hdisj : Disjoint ((upSet s x).image (fun i => (false, i)))
        ((Finset.univ \ downSet s x).image (fun i => (true, i))) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, heq⟩
      cases heq
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      hUpDown_card s x]
    have hun : (downSet s x).card + (Finset.univ \ downSet s x).card = (Finset.univ : Finset P.PrimCol).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact hun
  -- For each `(s, x)`, route `(bufAtX2 s x).image bufEquiv` to `bufAtXEnd.image bufEquiv`
  have hbufRoute : ∀ s x,
      ∃ pos : Fin (2 * (P.hR + 2) + 1) → Equiv.Perm (CubePos (P.hR + 2)),
        pos 0 = Equiv.refl _ ∧
        ((bufAtX2 s x).image P.bufEquiv).image (pos ⟨2 * (P.hR + 2), by omega⟩) =
          bufAtXEnd.image P.bufEquiv ∧
        ∀ (k : Fin (2 * (P.hR + 2))) (z : CubePos (P.hR + 2)),
          pos k.succ z = pos k.castSucc z ∨
          pos k.succ z = flipBit (cubeCoord (P.hR + 2) k) (pos k.castSucc z) := by
    intro s x
    let S₁ := (bufAtX2 s x).image P.bufEquiv
    let S₂ := bufAtXEnd.image P.bufEquiv
    have hcard : S₁.card = S₂.card := by
      rw [Finset.card_image_of_injective _ P.bufEquiv.injective,
        Finset.card_image_of_injective _ P.bufEquiv.injective, hbuf2_card]
    have hcard_sub : Fintype.card {z // z ∈ S₁} = Fintype.card {z // z ∈ S₂} := by
      simpa [Fintype.card_subtype] using hcard
    let f : {z // z ∈ S₁} ≃ {z // z ∈ S₂} := Fintype.equivOfCardEq hcard_sub
    obtain ⟨π, hπ⟩ := exists_perm_extending_subset_bij S₁ S₂ hcard f
    obtain ⟨pos, hpos0, hposEnd, hposStep⟩ := cube_route_perm (P.hR + 2) π
    refine ⟨pos, hpos0, ?_, hposStep⟩
    rw [hposEnd]
    change S₁.image π = S₂
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hπ z hz]
      exact (f ⟨z, hz⟩).2
    · intro hw
      refine ⟨(f.symm ⟨w, hw⟩).1, (f.symm ⟨w, hw⟩).2, ?_⟩
      rw [hπ _ (f.symm ⟨w, hw⟩).2]
      simp
  let bufPos (s : Fin (2 * P.hB)) (x : CubePos P.hB) :
      Fin (2 * (P.hR + 2) + 1) → Equiv.Perm (CubePos (P.hR + 2)) :=
    Classical.choose (hbufRoute s x)
  have hbufPos_spec : ∀ s x,
      bufPos s x 0 = Equiv.refl _ ∧
      ((bufAtX2 s x).image P.bufEquiv).image (bufPos s x ⟨2 * (P.hR + 2), by omega⟩) =
        bufAtXEnd.image P.bufEquiv ∧
      ∀ (k : Fin (2 * (P.hR + 2))) (z : CubePos (P.hR + 2)),
        bufPos s x k.succ z = bufPos s x k.castSucc z ∨
        bufPos s x k.succ z = flipBit (cubeCoord (P.hR + 2) k) (bufPos s x k.castSucc z) :=
    fun s x => Classical.choose_spec (hbufRoute s x)
  -- Active buffer set at canonical `x` (`x c = false`) at buffer sub-step `k ∈ 0..2*(hR+2)`:
  let bufSetAt (s : Fin (2 * P.hB)) (x : CubePos P.hB) (k : Fin (2 * (P.hR + 2) + 1)) :
      Finset P.BufCol :=
    (((bufAtX2 s x).image P.bufEquiv).image (bufPos s x k)).image P.bufEquiv.symm
  -- Helper: canonical row of `row` in macro-step `s`
  let cRow (s : Fin (2 * P.hB)) (row : CubePos P.hB) : CubePos P.hB :=
    let c := cubeCoord P.hB s
    if row c = false then row else flipBit c row
  -- Step 4: Define `actPrim`, `actBuf`, and `doSwap` explicitly!
  -- For `actPrim` at boundary `u : Fin (boardLen + 1)`:
  --   if `u.1 = boardLen`, use `M (2*hB)` (= B);
  --   else let `s = layerMacro ⟨u.1, _⟩`, `sub = layerSub ⟨u.1, _⟩`:
  --     `sub = 0`: `M s.castSucc`
  --     `sub = 1`: after `Up` moves (`x → y` for `i ∈ upSet s x₀`, where `x₀ = cRow s row`)
  --     `sub ≥ 2`: `M s.succ`
  let actPrim : Fin (P.boardLen + 1) → CubePos P.hB → P.PrimCol → Bool := fun u row i =>
    if hu : u.1 = P.boardLen then
      decide (i ∈ M ⟨2 * P.hB, by omega⟩ row)
    else
      let t : Fin P.boardLen := ⟨u.1, by omega⟩
      let s := P.layerMacro t
      let sub := P.layerSub t
      if sub.1 = 0 then
        decide (i ∈ M s.castSucc row)
      else if sub.1 = 1 then
        let x₀ := cRow s row
        if i ∈ upSet s x₀ then
          decide (row (cubeCoord P.hB s) = true)
        else
          decide (i ∈ M s.castSucc row)
      else
        decide (i ∈ M s.succ row)
  -- For `actBuf s u row b` (`u : Fin (subLen + 1)`):
  --   `u = 0`: `b.1 = !(row c)`
  --   `u = 1`: at canonical `x₀ = cRow s row`, `(false, i)` is at `x₀` iff `i ∈ upSet s x₀`,
  --            `(true, i)` is at `x₀` always; at `y₀`, the exact negation!
  --   `u ≥ 2`: at `x₀`, `b ∈ bufSetAt s x₀ ⟨u - 2, _⟩`; at `y₀`, the exact negation!
  let actBuf : Fin (2 * P.hB) → Fin (P.subLen + 1) → CubePos P.hB → P.BufCol → Bool := fun s u row b =>
    let c := cubeCoord P.hB s
    let x₀ := cRow s row
    if h0 : u.1 = 0 then
      decide (b.1 = !(row c))
    else if h1 : u.1 = 1 then
      let atX : Bool := if b.1 = false then decide (b.2 ∈ upSet s x₀) else true
      if row c = false then atX else !atX
    else
      let k : Fin (2 * (P.hR + 2) + 1) := ⟨u.1 - 2, by have := u.isLt; unfold subLen at this; omega⟩
      let atX : Bool := decide (b ∈ bufSetAt s x₀ k)
      if row c = false then atX else !atX
  -- Define `doSwap t x col`:
  let doSwap : Fin P.boardLen → CubePos P.hB → P.BoardCol → Bool := fun t x col =>
    let s := P.layerMacro t
    let sub := P.layerSub t
    let c := cubeCoord P.hB s
    if x c = false ∧ P.isPrimaryColSide t col = true then
      if h0 : sub.1 = 0 then
        match col with
        | .inl i => decide (i ∈ upSet s x)
        | .inr _ => false
      else if h1 : sub.1 = 1 then
        match col with
        | .inl i => decide (i ∈ downSet s x)
        | .inr _ => false
      else
        let k : Fin (2 * (P.hR + 2)) := ⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩
        match col with
        | .inl _ => false
        | .inr b =>
          let z := P.bufEquiv b
          let z' := flipBit (cubeCoord (P.hR + 2) k) z
          let b' := P.bufEquiv.symm z'
          let σ := (bufPos s x k.castSucc).symm.trans (bufPos s x k.succ)
          decide (σ z = z' ∧ decide (b ∈ bufSetAt s x k.castSucc) ≠ decide (b' ∈ bufSetAt s x k.castSucc))
    else false
  -- Helper lemmas for `actPrim` and `actBuf` transitions
  have hactPrim_end_sub : ∀ s : Fin (2 * P.hB), ∀ row i,
      actPrim (P.mkLayer s ⟨P.subLen - 1, by have := P.subLen_ge; omega⟩).succ row i =
        decide (i ∈ M s.succ row) := by
    intro s row i
    have hsub_ge := P.subLen_ge
    let t_end := P.mkLayer s ⟨P.subLen - 1, by omega⟩
    have hval : t_end.succ.1 = (s.1 + 1) * P.subLen := by
      dsimp [t_end, mkLayer]
      have h1 : s.1 * P.subLen + (P.subLen - 1) + 1 = s.1 * P.subLen + P.subLen := by omega
      rw [h1]; ring
    dsimp only [actPrim]
    by_cases hlast : t_end.succ.1 = P.boardLen
    · rw [dite_eq_left hlast]
      have hs_last : s.1 + 1 = 2 * P.hB := by
        have hlast' : (s.1 + 1) * P.subLen = 2 * P.hB * P.subLen := by
          rw [← hval, hlast]; rfl
        exact Nat.eq_of_mul_eq_mul_right (by omega) hlast'
      have hss : s.succ = ⟨2 * P.hB, by omega⟩ := Fin.ext hs_last
      rw [hss]
    · rw [dite_eq_right hlast]
      have hs_lt : s.1 + 1 < 2 * P.hB := by
        have := s.isLt
        by_contra hge
        have heq : s.1 + 1 = 2 * P.hB := by omega
        apply hlast; rw [hval, heq]; rfl
      have hmk : (⟨t_end.succ.1, by omega⟩ : Fin P.boardLen) =
          P.mkLayer ⟨s.1 + 1, hs_lt⟩ ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp [mkLayer]
        have hval' : t_end.1 + 1 = (s.1 + 1) * P.subLen := hval
        omega
      rw [hmk, P.layerMacro_mkLayer, P.layerSub_mkLayer]
      simp only [↓reduceIte]
      have hcast : (⟨s.1 + 1, hs_lt⟩ : Fin (2 * P.hB)).castSucc = s.succ := Fin.ext rfl
      rw [hcast]
  have hactPrim_mk : ∀ (s : Fin (2 * P.hB)) (sub : Fin P.subLen) (row : CubePos P.hB) (i : P.PrimCol),
      actPrim (P.mkLayer s sub).castSucc row i =
        if sub.1 = 0 then decide (i ∈ M s.castSucc row)
        else if sub.1 = 1 then
          if i ∈ upSet s (cRow s row) then decide (row (cubeCoord P.hB s) = true)
          else decide (i ∈ M s.castSucc row)
        else decide (i ∈ M s.succ row) := by
    intro s sub row i
    have hlt : (P.mkLayer s sub).castSucc.1 ≠ P.boardLen := ne_of_lt (P.mkLayer s sub).isLt
    dsimp only [actPrim]
    rw [dite_eq_right hlt]
    have heq : (⟨(P.mkLayer s sub).castSucc.1, by omega⟩ : Fin P.boardLen) = P.mkLayer s sub :=
      Fin.ext rfl
    rw [heq, P.layerMacro_mkLayer, P.layerSub_mkLayer]
  have hactPrim_succ_lt : ∀ (s : Fin (2 * P.hB)) (sub : Fin P.subLen) (hsub : sub.1 + 1 < P.subLen)
      (row : CubePos P.hB) (i : P.PrimCol),
      actPrim (P.mkLayer s sub).succ row i =
        actPrim (P.mkLayer s ⟨sub.1 + 1, hsub⟩).castSucc row i := by
    intro s sub hsub row i
    exact congrArg (fun u => actPrim u row i) (Fin.ext (by dsimp [mkLayer]; omega))
  -- Helper: `bufSetAt s x 0 = bufAtX2 s x` and `bufSetAt s x (2*(hR+2)) = bufAtXEnd`
  have hbufSet0 : ∀ s x, bufSetAt s x 0 = bufAtX2 s x := by
    intro s x
    dsimp [bufSetAt]
    rw [(hbufPos_spec s x).1]
    ext b
    simp only [Finset.mem_image, Equiv.refl_apply, exists_eq_right, Equiv.symm_apply_eq]
    constructor
    · rintro ⟨b', hb', h⟩; rw [← P.bufEquiv.injective h]; exact hb'
    · intro hb; exact ⟨b, hb, rfl⟩
  have hbufSetEnd : ∀ s x, bufSetAt s x ⟨2 * (P.hR + 2), by omega⟩ = bufAtXEnd := by
    intro s x
    dsimp [bufSetAt]
    rw [(hbufPos_spec s x).2.1]
    ext b
    simp only [Finset.mem_image, Equiv.symm_apply_eq]
    constructor
    · rintro ⟨w, ⟨b', hb', rfl⟩, h⟩; rw [← P.bufEquiv.injective h]; exact hb'
    · intro hb; exact ⟨P.bufEquiv b, ⟨b, hb, rfl⟩, rfl⟩
  -- Helper: `bufSetAt` step under `σ`
  have hbufSet_step : ∀ (s : Fin (2 * P.hB)) (x : CubePos P.hB) (k : Fin (2 * (P.hR + 2)))
      (b : P.BufCol),
      let z := P.bufEquiv b
      let z' := flipBit (cubeCoord (P.hR + 2) k) z
      let b' := P.bufEquiv.symm z'
      let σ := (bufPos s x k.castSucc).symm.trans (bufPos s x k.succ)
      (b ∈ bufSetAt s x k.succ ↔
        if σ z = z' then b' ∈ bufSetAt s x k.castSucc else b ∈ bufSetAt s x k.castSucc) := by
    intro s x k b
    dsimp only
    set z := P.bufEquiv b
    set c_k := cubeCoord (P.hR + 2) k
    set z' := flipBit c_k z
    set b' := P.bufEquiv.symm z'
    set σ := (bufPos s x k.castSucc).symm.trans (bufPos s x k.succ)
    have hpair := cube_step_pair c_k (bufPos s x k.castSucc) (bufPos s x k.succ) ((hbufPos_spec s x).2.2 k)
    have hmem_iff : ∀ (j : Fin (2 * (P.hR + 2) + 1)) (u : P.BufCol),
        u ∈ bufSetAt s x j ↔ (bufPos s x j).symm (P.bufEquiv u) ∈ (bufAtX2 s x).image P.bufEquiv := by
      intro j u
      simp only [bufSetAt, Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, hu⟩
        have hw : P.bufEquiv u = bufPos s x j v := by
          rw [← hu, P.bufEquiv.apply_symm_apply]
        rw [hw, Equiv.symm_apply_apply]; exact hv
      · intro hu
        refine ⟨P.bufEquiv u, ⟨(bufPos s x j).symm (P.bufEquiv u), hu, Equiv.apply_symm_apply _ _⟩,
          P.bufEquiv.symm_apply_apply u⟩
    rw [hmem_iff, hmem_iff, hmem_iff]
    have hsymm_eq : (bufPos s x k.succ).symm z = (bufPos s x k.castSucc).symm (σ.symm z) := by
      simp [σ]
    rw [hsymm_eq]
    rcases hpair z with ⟨hfix, _⟩ | ⟨hsw1, hsw2⟩
    · have hne : σ z ≠ z' := by rw [hfix]; exact (flipBit_ne c_k z).symm
      rw [ite_eq_right hne]
      have hsym : σ.symm z = z := (Equiv.symm_apply_eq σ).2 hfix.symm
      rw [hsym]
    · rw [ite_eq_left hsw1]
      have hsym : σ.symm z = z' := (Equiv.symm_apply_eq σ).2 hsw2.symm
      rw [hsym, P.bufEquiv.apply_symm_apply]
  -- Assemble the `BoardPlan`!
  refine ⟨{
    pad := pad
    actPrim := actPrim
    actBuf := actBuf
    doSwap := doSwap
    hprim_start_real := by
      intro x j
      have h0 : (0 : Fin (P.boardLen + 1)) = (P.mkLayer ⟨0, by have := P.hhB; omega⟩ ⟨0, by have := P.subLen_ge; omega⟩).castSucc := by
        apply Fin.ext; simp [mkLayer]
      rw [h0, hactPrim_mk]
      have hM0' : (⟨0, by have := P.hhB; omega⟩ : Fin (2 * P.hB)).castSucc = 0 := Fin.ext rfl
      simp only [↓reduceIte, hM0', hM0, A, R_out, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq, decide_eq_true_eq, Bool.true_eq_false, true_and, false_and, and_false,
        exists_false, or_false, Finset.mem_filter]
      constructor
      · rintro ⟨j', ⟨e, ⟨heS, hb⟩, hl⟩, rfl⟩; exact ⟨e, heS, hb, hl⟩
      · rintro ⟨e, heS, hb, hl⟩; exact ⟨j, ⟨e, ⟨heS, hb⟩, hl⟩, rfl⟩
    hprim_end_real := by
      intro x j
      dsimp only [actPrim]
      rw [dite_eq_left rfl, hMend]
      simp only [B, R_in, Finset.mem_union, Finset.mem_image, Prod.mk.injEq, decide_eq_true_eq,
        Bool.true_eq_false, true_and, false_and, and_false, exists_false, or_false, Finset.mem_filter]
      constructor
      · rintro ⟨j', ⟨e, ⟨heS, hb⟩, hl⟩, rfl⟩; exact ⟨e, heS, hb, hl⟩
      · rintro ⟨e, heS, hb, hl⟩; exact ⟨j, ⟨e, ⟨heS, hb⟩, hl⟩, rfl⟩
    hprim_start_pad := by
      intro x j
      have h0 : (0 : Fin (P.boardLen + 1)) = (P.mkLayer ⟨0, by have := P.hhB; omega⟩ ⟨0, by have := P.subLen_ge; omega⟩).castSucc := by
        apply Fin.ext; simp [mkLayer]
      rw [h0, hactPrim_mk]
      have hM0' : (⟨0, by have := P.hhB; omega⟩ : Fin (2 * P.hB)).castSucc = 0 := Fin.ext rfl
      simp [hM0', hM0, A]
    hprim_end_pad := by
      intro x j
      dsimp only [actPrim]
      rw [dite_eq_left rfl, hMend]
      simp [B]
    hbuf_start := by
      intro s x d i
      simp [actBuf]
    hbuf_end := by
      intro s x d i
      dsimp only [actBuf]
      have hsub_ge := P.subLen_ge
      have h0 : P.subLen ≠ 0 := by omega
      have h1 : P.subLen ≠ 1 := by omega
      rw [dite_eq_right h0, dite_eq_right h1]
      have hk : (⟨P.subLen - 2, by unfold subLen; omega⟩ : Fin (2 * (P.hR + 2) + 1)) =
          ⟨2 * (P.hR + 2), by omega⟩ := by
        apply Fin.ext; dsimp [subLen]; omega
      rw [hk, hbufSetEnd]
      have hmem : (d, i) ∈ bufAtXEnd ↔ d = true := by simp [bufAtXEnd]
      cases hx : x (cubeCoord P.hB s) <;> cases d <;> simp [hmem]
    hswap_cond := by
      intro t x col hsw
      dsimp only [doSwap] at hsw
      by_cases hcond : x (cubeCoord P.hB (P.layerMacro t)) = false ∧ P.isPrimaryColSide t col = true
      · rw [ite_eq_left hcond] at hsw
        set s := P.layerMacro t
        set sub := P.layerSub t
        set c := cubeCoord P.hB s
        set y := flipBit c x
        have hxc' : x (cubeCoord P.hB s) = false := hcond.1
        have hyc' : (flipBit c x) (cubeCoord P.hB s) = true := by simp [flipBit, hxc', c]
        have hcrx : cRow s x = x := by simp [cRow, hxc']
        have hcry : cRow s (flipBit c x) = x := by simp [cRow, hyc', c]
        have hmk : t = P.mkLayer s sub := (P.mkLayer_layerMacro_layerSub t).symm
        refine ⟨hcond.1, hcond.2, ?_⟩
        by_cases h0 : sub.1 = 0
        · rw [dite_eq_left h0] at hsw
          rcases col with i | b
          · simp only [decide_eq_true_eq] at hsw
            have hp : P.boardColPartner t (.inl i) = some (.inr (false, i)) := by
              unfold boardColPartner; dsimp only; rw [dite_eq_left h0]
            refine ⟨.inr (false, i), hp, ?_, ?_, ?_⟩
            · dsimp only; rw [hmk, hactPrim_mk, hactPrim_mk]
              simp only [h0, ↓reduceIte]
              rcases (hUp_spec s x i).1 hsw with ⟨h1, h2, _, _⟩
              have h2' : i ∉ M s.castSucc (flipBit c x) := h2
              simp [h1, h2']
            · dsimp only; rw [hmk, hactPrim_mk]
              simp only [h0, ↓reduceIte]
              dsimp only [actBuf, Fin.val_castSucc]; simp only [dite_eq_left h0]
              rcases (hUp_spec s x i).1 hsw with ⟨h1, _, _, _⟩
              simp [h1, hyc']
            · dsimp only; rw [hmk, hactPrim_mk]
              simp only [h0, ↓reduceIte]
              dsimp only [actBuf, Fin.val_castSucc]; simp only [dite_eq_left h0]
              rcases (hUp_spec s x i).1 hsw with ⟨_, h2, _, _⟩
              have h2' : i ∉ M s.castSucc (flipBit c x) := h2
              simp [h2', hxc']
          · cases hsw
        · rw [dite_eq_right h0] at hsw
          by_cases h1 : sub.1 = 1
          · rw [dite_eq_left h1] at hsw
            rcases col with i | b
            · simp only [decide_eq_true_eq] at hsw
              have hp : P.boardColPartner t (.inl i) = some (.inr (true, i)) := by
                unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
              have hnotUp : i ∉ upSet s x := by
                intro hu
                have hu' := (hUp_spec s x i).1 hu
                have hd' := (hDown_spec s x i).1 hsw
                exact hd'.1 hu'.1
              refine ⟨.inr (true, i), hp, ?_, ?_, ?_⟩
              · dsimp only; rw [hmk, hactPrim_mk, hactPrim_mk]
                simp only [h1, ↓reduceIte, hcrx, hcry, hnotUp]
                rcases (hDown_spec s x i).1 hsw with ⟨hx0, hy0, _, _⟩
                have hy0' : i ∈ M s.castSucc (flipBit c x) := hy0
                simp [hx0, hy0']
              · dsimp only; rw [hmk, hactPrim_mk]
                simp only [h1, ↓reduceIte, hcrx, hnotUp]
                dsimp only [actBuf, Fin.val_castSucc]; simp only [dite_eq_right h0, dite_eq_left h1]
                rcases (hDown_spec s x i).1 hsw with ⟨hx0, _, _, _⟩
                simp [hx0, hyc']
              · dsimp only; rw [hmk, hactPrim_mk]
                simp only [h1, ↓reduceIte, hcry, hnotUp]
                dsimp only [actBuf, Fin.val_castSucc]; simp only [dite_eq_right h0, dite_eq_left h1]
                rcases (hDown_spec s x i).1 hsw with ⟨_, hy0, _, _⟩
                have hy0' : i ∈ M s.castSucc (flipBit c x) := hy0
                simp [hy0', hxc']
            · cases hsw
          · rw [dite_eq_right h1] at hsw
            rcases col with i | b
            · cases hsw
            · set k : Fin (2 * (P.hR + 2)) := ⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩
              set z := P.bufEquiv b
              set z' := flipBit (cubeCoord (P.hR + 2) k) z
              set b' := P.bufEquiv.symm z'
              simp only [decide_eq_true_eq] at hsw
              have hp : P.boardColPartner t (.inr b) = some (.inr b') := by
                unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
              have hk_eq : (⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩ :
                  Fin (2 * (P.hR + 2) + 1)) = k.castSucc := rfl
              refine ⟨.inr b', hp, ?_, ?_, ?_⟩
              · dsimp only [actBuf, Fin.val_castSucc]
                simp only [dite_eq_right h0, dite_eq_right h1, hxc', hyc', ↓reduceIte,
                  Bool.true_eq_false, hcrx, hcry, hk_eq]
                cases decide (b ∈ bufSetAt s x k.castSucc) <;> decide
              · dsimp only [actBuf, Fin.val_castSucc]
                simp only [dite_eq_right h0, dite_eq_right h1, hxc', hyc', ↓reduceIte,
                  Bool.true_eq_false, hcrx, hcry, hk_eq]
                have hne := hsw.2
                cases hb : decide (b ∈ bufSetAt s x k.castSucc) <;>
                cases hb' : decide (b' ∈ bufSetAt s x k.castSucc)
                · exfalso; exact hne (hb.trans hb'.symm)
                · rfl
                · rfl
                · exfalso; exact hne (hb.trans hb'.symm)
              · dsimp only [actBuf, Fin.val_castSucc]
                simp only [dite_eq_right h0, dite_eq_right h1, hxc', hyc', ↓reduceIte,
                  Bool.true_eq_false, hcrx, hcry, hk_eq]
                have hne := hsw.2
                cases hb : decide (b ∈ bufSetAt s x k.castSucc) <;>
                cases hb' : decide (b' ∈ bufSetAt s x k.castSucc)
                · exfalso; exact hne (hb.trans hb'.symm)
                · rfl
                · rfl
                · exfalso; exact hne (hb.trans hb'.symm)
      · rw [ite_eq_right hcond] at hsw; cases hsw
    hstep := by
      intro t row col
      set s := P.layerMacro t
      set sub := P.layerSub t
      set c := cubeCoord P.hB s
      set x₀ := if row c = false then row else flipBit c row
      have hx₀c : x₀ c = false := by
        dsimp [x₀]; cases h : row c <;> simp [h, flipBit]
      have hcr : cRow s row = x₀ := rfl
      have hcrx₀ : cRow s x₀ = x₀ := by simp [cRow, hx₀c, c]
      have hmk : t = P.mkLayer s sub := (P.mkLayer_layerMacro_layerSub t).symm
      have hsub_ge := P.subLen_ge
      by_cases h0 : sub.1 = 0
      · -- Sub-layer `0`: pairs `inl i ↔ inr (false, i)`
        have hsub1_lt : sub.1 + 1 < P.subLen := by omega
        rcases col with i | ⟨d, i⟩
        · -- Primary column `inl i` at `sub = 0`
          have hp : P.boardColPartner t (.inl i) = some (.inr (false, i)) := by
            unfold boardColPartner; dsimp only; rw [dite_eq_left h0]
          have hprim : P.isPrimaryColSide t (.inl i) = true := by
            unfold isPrimaryColSide; dsimp only; rw [dite_eq_left h0]
          have hsw_val : doSwap t x₀ (.inl i) = decide (i ∈ upSet s x₀) := by
            dsimp only [doSwap]; rw [ite_eq_left ⟨hx₀c, hprim⟩, dite_eq_left h0]
          dsimp only
          rw [hp, hprim, ite_eq_left rfl, hsw_val]
          rw [hmk, hactPrim_succ_lt s sub hsub1_lt, hactPrim_mk, hactPrim_mk]
          have hsub1 : (⟨sub.1 + 1, hsub1_lt⟩ : Fin P.subLen).1 = 1 := by simp [h0]
          have hsub0 : (⟨sub.1 + 1, hsub1_lt⟩ : Fin P.subLen).1 ≠ 0 := by omega
          simp only [h0, ↓reduceIte, Option.isSome_some, true_and, decide_eq_true_eq]
          by_cases hup : i ∈ upSet s x₀
          · rw [ite_eq_left hup, ite_eq_left hup]
            rcases (hUp_spec s x₀ i).1 hup with ⟨hx1, hy1, _, _⟩
            cases hrc : row c
            · have hrx : row = x₀ := by simp [x₀, hrc]
              rw [hrx]; simp [hx1]
            · have hry : row = flipBit c x₀ := by simp [x₀, hrc, flipBit_flipBit]
              rw [hry]; simp [hy1, c]
          · rw [ite_eq_right hup, ite_eq_right hup]
            rfl
        · -- Buffer column `inr (d, i)` at `sub = 0`
          cases d
          · -- Down-buffer `(false, i)`
            have hp : P.boardColPartner t (.inr (false, i)) = some (.inl i) := by
              unfold boardColPartner; dsimp only; rw [dite_eq_left h0]
            have hprim_f : P.isPrimaryColSide t (.inr (false, i)) = false := by
              unfold isPrimaryColSide; dsimp only; rw [dite_eq_left h0]
            have hprim_i : P.isPrimaryColSide t (.inl i) = true := by
              unfold isPrimaryColSide; dsimp only; rw [dite_eq_left h0]
            have hsw_val : doSwap t x₀ (.inl i) = decide (i ∈ upSet s x₀) := by
              dsimp only [doSwap]; rw [ite_eq_left ⟨hx₀c, hprim_i⟩, dite_eq_left h0]
            dsimp only
            rw [show (if row c = false then row else flipBit c row) = x₀ from rfl]
            rw [hp, hprim_f]; simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some,
              Option.isSome_some, true_and]
            rw [hsw_val]; simp only [decide_eq_true_eq]
            dsimp only [actBuf, Fin.val_castSucc]
            have hs0 : sub.succ.1 ≠ 0 := by dsimp; omega
            have hs1 : sub.succ.1 = 1 := by dsimp; omega
            rw [dite_eq_right hs0, dite_eq_left hs1, dite_eq_left h0]
            cases hrc : row c <;> by_cases hup : i ∈ upSet s x₀ <;>
              simp [hup, hcr]
          · -- Up-buffer `(true, i)`: no partner at `sub = 0`, stays
            have hp : P.boardColPartner t (.inr (true, i)) = none := by
              unfold boardColPartner; dsimp only; rw [dite_eq_left h0]
            dsimp only
            rw [hp]; simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
            dsimp only [actBuf, Fin.val_castSucc]
            have hs0 : sub.succ.1 ≠ 0 := by dsimp; omega
            have hs1 : sub.succ.1 = 1 := by dsimp; omega
            rw [dite_eq_right hs0, dite_eq_left hs1, dite_eq_left h0]
            cases hrc : row c <;> simp
      · by_cases h1 : sub.1 = 1
        · -- Sub-layer `1`: pairs `inl i ↔ inr (true, i)`
          have hsub2_lt : sub.1 + 1 < P.subLen := by omega
          rcases col with i | ⟨d, i⟩
          · -- Primary column `inl i` at `sub = 1`
            have hp : P.boardColPartner t (.inl i) = some (.inr (true, i)) := by
              unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
            have hprim : P.isPrimaryColSide t (.inl i) = true := by
              unfold isPrimaryColSide; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
            have hsw_val : doSwap t x₀ (.inl i) = decide (i ∈ downSet s x₀) := by
              dsimp only [doSwap]; rw [ite_eq_left ⟨hx₀c, hprim⟩, dite_eq_right h0, dite_eq_left h1]
            dsimp only
            rw [hp, hprim, ite_eq_left rfl, hsw_val]
            rw [hmk, hactPrim_succ_lt s sub hsub2_lt, hactPrim_mk, hactPrim_mk]
            have hs2_0 : (⟨sub.1 + 1, hsub2_lt⟩ : Fin P.subLen).1 ≠ 0 := by dsimp; omega
            have hs2_1 : (⟨sub.1 + 1, hsub2_lt⟩ : Fin P.subLen).1 ≠ 1 := by dsimp; omega
            simp only [h1, ↓reduceIte, Option.isSome_some, true_and, decide_eq_true_eq]
            by_cases hdn : i ∈ downSet s x₀
            · have hnup : i ∉ upSet s x₀ := fun hu => ((hDown_spec s x₀ i).1 hdn).1 ((hUp_spec s x₀ i).1 hu).1
              rw [ite_eq_left hdn, ite_eq_right hnup]
              rcases (hDown_spec s x₀ i).1 hdn with ⟨hx0, hy0, hx1, hy1⟩
              cases hrc : row c
              · have hrx : row = x₀ := by simp [x₀, hrc]
                rw [hrx]; simp [hx0, hx1]
              · have hry : row = flipBit c x₀ := by simp [x₀, hrc, flipBit_flipBit]
                rw [hry]; simp [hy0, hy1, c]
            · rw [ite_eq_right hdn]
              by_cases hup : i ∈ upSet s x₀
              · rw [ite_eq_left hup]
                rcases (hUp_spec s x₀ i).1 hup with ⟨_, _, hx1, hy1⟩
                cases hrc : row c
                · have hrx : row = x₀ := by simp [x₀, hrc]
                  rw [hrx]; simp [hx1]
                · have hry : row = flipBit c x₀ := by simp [x₀, hrc, flipBit_flipBit]
                  rw [hry]; simp [hy1, c]
              · rw [ite_eq_right hup]
                -- Neither `up` nor `down`: `i ∈ M s.succ row ↔ i ∈ M s.castSucc row`!
                have hsame : i ∈ M s.succ row ↔ i ∈ M s.castSucc row := by
                  have hcons := (hMstep s).2 x₀ i
                  have hx_same : i ∈ M s.succ x₀ ↔ i ∈ M s.castSucc x₀ := by
                    constructor
                    · intro h; by_contra hn; exact hdn (Finset.mem_sdiff.2 ⟨h, hn⟩)
                    · intro h; by_contra hn; exact hup (Finset.mem_sdiff.2 ⟨h, hn⟩)
                  cases hrc : row c
                  · have hrx : row = x₀ := by simp [x₀, hrc]
                    rw [hrx]; exact hx_same
                  · have hry : row = flipBit c x₀ := by simp [x₀, hrc, flipBit_flipBit]
                    rw [hry]
                    by_cases h1a : i ∈ M s.castSucc x₀
                    · have h1b := hx_same.2 h1a
                      by_cases h2a : i ∈ M s.castSucc (flipBit c x₀) <;>
                      by_cases h2b : i ∈ M s.succ (flipBit c x₀) <;>
                      simp [h1a, h1b, h2a, h2b, c] at hcons ⊢
                    · have h1b : i ∉ M s.succ x₀ := fun h => h1a (hx_same.1 h)
                      by_cases h2a : i ∈ M s.castSucc (flipBit c x₀) <;>
                      by_cases h2b : i ∈ M s.succ (flipBit c x₀) <;>
                      simp [h1a, h1b, h2a, h2b, c] at hcons ⊢
                simp [hsame]
          · -- Buffer column `inr (d, i)` at `sub = 1`
            have hs0 : sub.succ.1 ≠ 0 := by dsimp; omega
            have hs1 : sub.succ.1 ≠ 1 := by dsimp; omega
            have hk0 : (⟨sub.succ.1 - 2, by have := sub.succ.isLt; dsimp [subLen] at this ⊢; omega⟩ :
                Fin (2 * (P.hR + 2) + 1)) = 0 := by apply Fin.ext; dsimp; omega
            cases d
            · -- Down-buffer `(false, i)`: no partner at `sub = 1`, stays
              have hp : P.boardColPartner t (.inr (false, i)) = none := by
                unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
              dsimp only
              rw [hp]; simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
              dsimp only [actBuf, Fin.val_castSucc]
              rw [dite_eq_right hs0, dite_eq_right hs1, dite_eq_right h0, dite_eq_left h1]
              simp only [hk0, hbufSet0, hcr]
              have hmem : (false, i) ∈ bufAtX2 s x₀ ↔ i ∈ upSet s x₀ := by simp [bufAtX2]
              cases hrc : row c <;> simp [hmem]
            · -- Up-buffer `(true, i)`: swaps iff `i ∈ downSet s x₀`
              have hp : P.boardColPartner t (.inr (true, i)) = some (.inl i) := by
                unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
              have hprim_f : P.isPrimaryColSide t (.inr (true, i)) = false := by
                unfold isPrimaryColSide; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
              have hprim_i : P.isPrimaryColSide t (.inl i) = true := by
                unfold isPrimaryColSide; dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
              have hsw_val : doSwap t x₀ (.inl i) = decide (i ∈ downSet s x₀) := by
                dsimp only [doSwap]; rw [ite_eq_left ⟨hx₀c, hprim_i⟩, dite_eq_right h0, dite_eq_left h1]
              dsimp only
              rw [show (if row c = false then row else flipBit c row) = x₀ from rfl]
              rw [hp, hprim_f]; simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some,
                Option.isSome_some, true_and]
              rw [hsw_val]; simp only [decide_eq_true_eq]
              dsimp only [actBuf, Fin.val_castSucc]
              rw [dite_eq_right hs0, dite_eq_right hs1, dite_eq_right h0, dite_eq_left h1]
              simp only [hk0, hbufSet0, hcr]
              have hmem : (true, i) ∈ bufAtX2 s x₀ ↔ i ∉ downSet s x₀ := by simp [bufAtX2]
              cases hrc : row c <;> by_cases hdn : i ∈ downSet s x₀ <;> simp [hdn, hmem]
        · -- Sub-layer `sub ≥ 2`: buffer permutation restoration step `k = sub - 2`
          rcases col with i | b
          · -- Primary column `inl i`: no partner, stays at `M s.succ row`!
            have hp : P.boardColPartner t (.inl i) = none := by
              unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
            dsimp only
            rw [hp]; simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
            rw [hmk]
            by_cases hlast_sub : sub.1 + 1 < P.subLen
            · rw [hactPrim_succ_lt s sub hlast_sub, hactPrim_mk, hactPrim_mk]
              have hs0 : (⟨sub.1 + 1, hlast_sub⟩ : Fin P.subLen).1 ≠ 0 := by dsimp; omega
              have hs1 : (⟨sub.1 + 1, hlast_sub⟩ : Fin P.subLen).1 ≠ 1 := by dsimp; omega
              simp [h0, h1]
            · have hsub_eq : sub = ⟨P.subLen - 1, by omega⟩ := by
                apply Fin.ext; dsimp; have := sub.isLt; omega
              rw [hsub_eq, hactPrim_end_sub, hactPrim_mk]
              have he0 : P.subLen - 1 ≠ 0 := by omega
              have he1 : P.subLen - 1 ≠ 1 := by omega
              simp [he0, he1]
          · -- Buffer column `inr b` at `sub = 2 + k`
            set k : Fin (2 * (P.hR + 2)) := ⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩
            set c_k := cubeCoord (P.hR + 2) k
            set z := P.bufEquiv b
            set z' := flipBit c_k z
            set b' := P.bufEquiv.symm z'
            have hp : P.boardColPartner t (.inr b) = some (.inr b') := by
              unfold boardColPartner; dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
            have hprim_val : P.isPrimaryColSide t (.inr b) = !(z c_k) := by
              unfold isPrimaryColSide; dsimp only; rw [dite_eq_right h0, dite_eq_right h1]
            set σ := (bufPos s x₀ k.castSucc).symm.trans (bufPos s x₀ k.succ)
            have hpair := cube_step_pair c_k (bufPos s x₀ k.castSucc) (bufPos s x₀ k.succ)
              ((hbufPos_spec s x₀).2.2 k)
            have hstep_b := hbufSet_step s x₀ k b
            have hs0 : sub.succ.1 ≠ 0 := by dsimp; omega
            have hs1 : sub.succ.1 ≠ 1 := by dsimp; omega
            have hk_cast : (⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩ :
                Fin (2 * (P.hR + 2) + 1)) = k.castSucc := rfl
            have hk_succ : (⟨sub.succ.1 - 2, by have := sub.succ.isLt; dsimp [subLen] at this ⊢; omega⟩ :
                Fin (2 * (P.hR + 2) + 1)) = k.succ := by apply Fin.ext; dsimp [k]; omega
            -- Canonical column `col₀` is `.inr b` if `z c_k = false`, else `.inr b'`
            have hsw_iff : doSwap t x₀ (if P.isPrimaryColSide t (.inr b) = true then .inr b else
                (P.boardColPartner t (.inr b)).getD (.inr b)) = true ↔
                σ z = z' ∧ decide (b ∈ bufSetAt s x₀ k.castSucc) ≠ decide (b' ∈ bufSetAt s x₀ k.castSucc) := by
              rw [hprim_val, hp]
              cases hzc : z c_k
              · simp only [Bool.not_false, ↓reduceIte]
                dsimp only [doSwap]
                have hpb : P.isPrimaryColSide t (.inr b) = true := by rw [hprim_val, hzc]; rfl
                rw [ite_eq_left ⟨hx₀c, hpb⟩, dite_eq_right h0, dite_eq_right h1]
                simp only [decide_eq_true_eq]
                rfl
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
                dsimp only [doSwap]
                have hpb' : P.isPrimaryColSide t (.inr b') = true := by
                  rw [P.isPrimaryColSide_partner_ne hp, hprim_val, hzc]; rfl
                rw [ite_eq_left ⟨hx₀c, hpb'⟩, dite_eq_right h0, dite_eq_right h1]
                have hbz' : P.bufEquiv b' = z' := P.bufEquiv.apply_symm_apply z'
                have hfz' : flipBit c_k z' = z := flipBit_flipBit c_k z
                have hb'' : P.bufEquiv.symm z = b := P.bufEquiv.symm_apply_apply b
                change (decide (σ (P.bufEquiv b') = flipBit c_k (P.bufEquiv b') ∧
                    decide (b' ∈ bufSetAt s x₀ k.castSucc) ≠
                    decide (P.bufEquiv.symm (flipBit c_k (P.bufEquiv b')) ∈ bufSetAt s x₀ k.castSucc)) = true) ↔ _
                simp only [hbz', hfz', hb'', decide_eq_true_eq]
                constructor
                · rintro ⟨h1', h2'⟩
                  rcases hpair z with ⟨_, hfix'⟩ | ⟨hsw1, _⟩
                  · exfalso; exact flipBit_ne c_k z (hfix'.symm.trans h1')
                  · exact ⟨hsw1, h2'.symm⟩
                · rintro ⟨h1', h2'⟩
                  rcases hpair z with ⟨hfix, _⟩ | ⟨_, hsw2⟩
                  · exfalso; exact flipBit_ne c_k z (h1'.symm.trans hfix)
                  · exact ⟨hsw2, h2'.symm⟩
            dsimp only
            rw [show (if row c = false then row else flipBit c row) = x₀ from rfl]
            rw [show (P.boardColPartner t (.inr b)).isSome = true by rw [hp]; rfl]
            simp only [true_and, hsw_iff]
            dsimp only [actBuf, Fin.val_castSucc]
            rw [dite_eq_right hs0, dite_eq_right hs1, dite_eq_right h0, dite_eq_right h1]
            simp only [hk_cast, hk_succ, hcr]
            have hdec : decide (b ∈ bufSetAt s x₀ k.succ) =
                if σ z = z' then decide (b' ∈ bufSetAt s x₀ k.castSucc)
                else decide (b ∈ bufSetAt s x₀ k.castSucc) := by
              dsimp only at hstep_b
              by_cases hsw_case : σ z = z'
              · rw [ite_eq_left hsw_case] at hstep_b ⊢
                exact decide_eq_decide.2 hstep_b
              · rw [ite_eq_right hsw_case] at hstep_b ⊢
                exact decide_eq_decide.2 hstep_b
            rw [hdec]
            by_cases hsw_case : σ z = z'
            · simp only [hsw_case, ↓reduceIte, true_and]
              cases hb1 : decide (b ∈ bufSetAt s x₀ k.castSucc) <;>
              cases hb2 : decide (b' ∈ bufSetAt s x₀ k.castSucc) <;>
              cases hrc : row c <;> simp
            · simp only [hsw_case, ↓reduceIte, false_and]
  }⟩

/-! ### 5. Main Dynamic Partition Theorem (`NetParams.hpartition`) -/

/-- For every balanced selection `S ⊆ E_old`, there exists `Sel : Finset P.ValidCirc`
partitioning `E_aux ⊔ S` (every auxiliary arc covered once, old arcs covered iff in `S`). -/
theorem hpartition (S : Finset P.E_old)
    (hbal : ∀ u : P.V_old,
      (S.filter fun e => P.tailOld e = u).card = (S.filter fun e => P.headOld e = u).card) :
    ∃ Sel : Finset P.ValidCirc,
      (∀ a : P.AuxArc, (Sel.filter fun f => .inr a ∈ P.validCircArcs f).card = 1) ∧
      (∀ e : P.E_old, (Sel.filter fun f => .inl e ∈ P.validCircArcs f).card = if e ∈ S then 1 else 0) := by
  classical
  -- Part 1: Old-vertex routers via `exists_perm_extending_subset_bij` + `cube_route_perm`
  let S_out (u : P.V_old) : Finset (CubePos P.hU) :=
    (S.filter fun e => P.tailOld e = u).image P.outSlot
  let S_in (u : P.V_old) : Finset (CubePos P.hU) :=
    (S.filter fun e => P.headOld e = u).image P.inSlot
  have hS_out_card : ∀ u, (S_out u).card = (S.filter fun e => P.tailOld e = u).card := fun u =>
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hs => by
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact P.houtSlot_inj e₁ e₂ (he₁.2.trans he₂.2.symm) hs
  have hS_in_card : ∀ u, (S_in u).card = (S.filter fun e => P.headOld e = u).card := fun u =>
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hs => by
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact P.hinSlot_inj e₁ e₂ (he₁.2.trans he₂.2.symm) hs
  have hrouteOld : ∀ u : P.V_old,
      ∃ pos : Fin (2 * P.hU + 1) → Equiv.Perm (CubePos P.hU),
        pos 0 = Equiv.refl _ ∧
        (S_out u).image (pos ⟨2 * P.hU, by omega⟩) = S_in u ∧
        ∀ (s : Fin (2 * P.hU)) (p : CubePos P.hU),
          pos s.succ p = pos s.castSucc p ∨
          pos s.succ p = flipBit (cubeCoord P.hU s) (pos s.castSucc p) := by
    intro u
    have hcard : (S_out u).card = (S_in u).card := by rw [hS_out_card, hS_in_card, hbal]
    have hsub : Fintype.card {p // p ∈ S_out u} = Fintype.card {q // q ∈ S_in u} := by
      simpa [Fintype.card_subtype] using hcard
    let f : {p // p ∈ S_out u} ≃ {q // q ∈ S_in u} := Fintype.equivOfCardEq hsub
    obtain ⟨π, hπ⟩ := exists_perm_extending_subset_bij (S_out u) (S_in u) hcard f
    obtain ⟨pos, h0, hend, hstep⟩ := cube_route_perm P.hU π
    refine ⟨pos, h0, ?_, hstep⟩
    rw [hend]
    ext q; simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; rw [hπ p hp]; exact (f ⟨p, hp⟩).2
    · intro hq
      refine ⟨(f.symm ⟨q, hq⟩).1, (f.symm ⟨q, hq⟩).2, ?_⟩
      rw [hπ _ (f.symm ⟨q, hq⟩).2]; simp
  let posOld (u : P.V_old) := Classical.choose (hrouteOld u)
  have hposOld_spec : ∀ u,
      posOld u 0 = Equiv.refl _ ∧
      (S_out u).image (posOld u ⟨2 * P.hU, by omega⟩) = S_in u ∧
      ∀ (s : Fin (2 * P.hU)) (p : CubePos P.hU),
        posOld u s.succ p = posOld u s.castSucc p ∨
        posOld u s.succ p = flipBit (cubeCoord P.hU s) (posOld u s.castSucc p) :=
    fun u => Classical.choose_spec (hrouteOld u)
  let actOld (u : P.V_old) (t : Fin (2 * P.hU + 1)) : Finset (CubePos P.hU) :=
    (S_out u).image (posOld u t)
  let oldStep (u : P.V_old) (s : Fin (2 * P.hU)) : Equiv.Perm (CubePos P.hU) :=
    (posOld u s.castSucc).symm.trans (posOld u s.succ)
  have holdStep_move : ∀ u s p,
      oldStep u s p = p ∨ oldStep u s p = flipBit (cubeCoord P.hU s) p := by
    intro u s p
    have := (hposOld_spec u).2.2 s ((posOld u s.castSucc).symm p)
    simpa [oldStep] using this
  have hactOld_succ : ∀ u s q, q ∈ actOld u s.succ ↔ (oldStep u s).symm q ∈ actOld u s.castSucc := by
    intro u s q
    simp only [actOld, oldStep, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simp
    · rintro ⟨x, hx, hxq⟩
      refine ⟨x, hx, ?_⟩
      have := congrArg (oldStep u s) hxq
      simpa [oldStep] using this
  have hactOld_in_isSome : ∀ u s p, p ∈ actOld u s.castSucc → (P.oldRouterIn u s p).isSome := by
    intro u s p hp
    unfold oldRouterIn
    by_cases hs : s.1 = 0
    · rw [dite_eq_left hs]
      have hs0 : s.castSucc = 0 := Fin.ext hs
      rw [hs0] at hp
      simp only [actOld, (hposOld_spec u).1, Finset.mem_image, Equiv.refl_apply, exists_eq_right,
        S_out, Finset.mem_filter] at hp
      rcases hp with ⟨e, ⟨_, ht⟩, hslot⟩
      have hex : ∃ e : P.E_old, P.tailOld e = u ∧ P.outSlot e = p := ⟨e, ht, hslot⟩
      rw [dite_eq_left hex]; rfl
    · rw [dite_eq_right hs]; rfl
  have hactOld_out_isSome : ∀ u s q, q ∈ actOld u s.succ → (P.oldRouterOut u s q).isSome := by
    intro u s q hq
    unfold oldRouterOut
    by_cases hs : s.1 + 1 = 2 * P.hU
    · rw [dite_eq_left hs]
      have hsend : s.succ = ⟨2 * P.hU, by omega⟩ := Fin.ext hs
      rw [hsend] at hq
      have hq' : q ∈ S_in u := by simpa [actOld, (hposOld_spec u).2.1] using hq
      simp only [S_in, Finset.mem_image, Finset.mem_filter] at hq'
      rcases hq' with ⟨e, ⟨_, hh⟩, hslot⟩
      have hex : ∃ e : P.E_old, P.headOld e = u ∧ P.inSlot e = q := ⟨e, hh, hslot⟩
      rw [dite_eq_left hex]; rfl
    · rw [dite_eq_right hs]; rfl
  -- Part 2: Board plan `B`
  obtain ⟨B⟩ := P.exists_boardPlan S hbal
  -- Part 3: Assemble `SelRaw : Finset P.CircRaw`
  let SelRaw : Finset P.CircRaw := Finset.univ.filter fun r =>
    match r with
    | .oldFive e => e ∈ S
    | .oldDigon e _ => e ∉ S
    | .padDigon x j => j ∉ B.pad x
    | .oldMidDigon u t p => p ∉ actOld u ⟨t.1 + 1, by omega⟩
    | .oldTrans u s p sw =>
      p ∈ actOld u s.castSucc ∧ sw = decide (oldStep u s p ≠ p)
    | .primMidDigon t x i => B.actPrim ⟨t.1 + 1, by omega⟩ x i = false
    | .bufMidDigon s sub x b => B.actBuf s ⟨sub.1 + 1, by omega⟩ x b = false
    | .boardStay t row col => r ∈ B.selLayer
    | .boardSquare t x col d => r ∈ B.selLayer
  -- Helper: `r ∈ B.selLayer ↔ (r ∈ SelRaw ∧ r is boardStay or boardSquare)`
  have hmem_board : ∀ r, r ∈ B.selLayer → r ∈ SelRaw := by
    intro r hr
    simp only [BoardPlan.selLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    cases r <;> simp_all [SelRaw, BoardPlan.selLayer]
  -- Helper: unique cover by `oldTrans` on `oldRouterIn` and `oldRouterOut`
  have htrans_in : ∀ u s p a, P.oldRouterIn u s p = some a →
      (p ∈ actOld u s.castSucc →
        ∃! r : P.CircRaw, r ∈ SelRaw ∧ (∃ u' s' p' sw', r = .oldTrans u' s' p' sw') ∧ P.InRaw r (.inr a)) ∧
      (p ∉ actOld u s.castSucc →
        ∀ u' s' p' sw', (.oldTrans u' s' p' sw') ∈ SelRaw → ¬ P.InRaw (.oldTrans u' s' p' sw') (.inr a)) := by
    intro u s p a hIn
    have huniq_raw : ∀ u' s' p' sw', (.oldTrans u' s' p' sw') ∈ SelRaw →
        P.InRaw (.oldTrans u' s' p' sw') (.inr a) →
        u' = u ∧ s' = s ∧ p' = p ∧ sw' = decide (oldStep u s p ≠ p) ∧ p ∈ actOld u s.castSucc := by
      intro u' s' p' sw' hr hin
      simp only [SelRaw, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [P.inRaw_oldTrans_iff] at hin
      rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
      · rcases P.oldRouterIn_inj h1 hIn with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, hr.2, hr.1⟩
      · exact absurd (P.oldRouterIn_ne_oldRouterOut hIn h2) id
    constructor
    · intro hp
      let sw₀ := decide (oldStep u s p ≠ p)
      have hq_eq : (if sw₀ then flipBit (cubeCoord P.hU s) p else p) = oldStep u s p := by
        dsimp [sw₀]
        rcases holdStep_move u s p with h | h
        · rw [ite_eq_right (by simp [h]), h]
        · have hne : oldStep u s p ≠ p := by rw [h]; exact flipBit_ne _ _
          rw [ite_eq_left (by simp [hne]), h]
      have hq_act : (if sw₀ then flipBit (cubeCoord P.hU s) p else p) ∈ actOld u s.succ := by
        rw [hq_eq, hactOld_succ]; simpa using hp
      refine ⟨.oldTrans u s p sw₀, ⟨by simp [SelRaw, hp, sw₀], ⟨u, s, p, sw₀, rfl⟩, ?_⟩, ?_⟩
      · rw [P.inRaw_oldTrans_iff]; left; exact ⟨hIn, hactOld_out_isSome u s _ hq_act⟩
      · rintro r ⟨hr, ⟨u', s', p', sw', rfl⟩, hin⟩
        rcases huniq_raw u' s' p' sw' hr hin with ⟨rfl, rfl, rfl, rfl, _⟩; rfl
    · intro hnp u' s' p' sw' hr hin
      exact hnp (huniq_raw u' s' p' sw' hr hin).2.2.2.2
  have htrans_out : ∀ u s q a, P.oldRouterOut u s q = some a →
      (q ∈ actOld u s.succ →
        ∃! r : P.CircRaw, r ∈ SelRaw ∧ (∃ u' s' p' sw', r = .oldTrans u' s' p' sw') ∧ P.InRaw r (.inr a)) ∧
      (q ∉ actOld u s.succ →
        ∀ u' s' p' sw', (.oldTrans u' s' p' sw') ∈ SelRaw → ¬ P.InRaw (.oldTrans u' s' p' sw') (.inr a)) := by
    intro u s q a hOut
    have huniq_raw : ∀ u' s' p' sw', (.oldTrans u' s' p' sw') ∈ SelRaw →
        P.InRaw (.oldTrans u' s' p' sw') (.inr a) →
        u' = u ∧ s' = s ∧ p' = (oldStep u s).symm q ∧
        sw' = decide (oldStep u s ((oldStep u s).symm q) ≠ (oldStep u s).symm q) ∧
        q ∈ actOld u s.succ := by
      intro u' s' p' sw' hr hin
      simp only [SelRaw, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [P.inRaw_oldTrans_iff] at hin
      rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (P.oldRouterIn_ne_oldRouterOut h1 hOut) id
      · rcases P.oldRouterOut_inj h2 hOut with ⟨rfl, rfl, hq'⟩
        have hstep_eq : (if sw' then flipBit (cubeCoord P.hU s') p' else p') = oldStep u' s' p' := by
          rw [hr.2]
          rcases holdStep_move u' s' p' with h | h
          · rw [ite_eq_right (by simp [h]), h]
          · have hne : oldStep u' s' p' ≠ p' := by rw [h]; exact flipBit_ne _ _
            rw [ite_eq_left (by simp [hne]), h]
        rw [hstep_eq] at hq'
        have hp' : p' = (oldStep u' s').symm q := by rw [← hq', Equiv.symm_apply_apply]
        have hq_act : q ∈ actOld u' s'.succ := by rw [hactOld_succ, ← hp']; exact hr.1
        refine ⟨rfl, rfl, hp', ?_, hq_act⟩
        rw [← hp']; exact hr.2
    constructor
    · intro hq
      let p₀ := (oldStep u s).symm q
      let sw₀ := decide (oldStep u s p₀ ≠ p₀)
      have hp₀_act : p₀ ∈ actOld u s.castSucc := (hactOld_succ u s q).1 hq
      have hq_eq : (if sw₀ then flipBit (cubeCoord P.hU s) p₀ else p₀) = q := by
        dsimp [sw₀]
        rcases holdStep_move u s p₀ with h | h
        · rw [ite_eq_right (by simp [h]), ← h]; exact Equiv.apply_symm_apply _ _
        · have hne : oldStep u s p₀ ≠ p₀ := by rw [h]; exact flipBit_ne _ _
          rw [ite_eq_left (by simp [hne]), ← h]; exact Equiv.apply_symm_apply _ _
      refine ⟨.oldTrans u s p₀ sw₀, ⟨by simp [SelRaw, hp₀_act, sw₀], ⟨u, s, p₀, sw₀, rfl⟩, ?_⟩, ?_⟩
      · rw [P.inRaw_oldTrans_iff]; right; rw [hq_eq]; exact ⟨hactOld_in_isSome u s p₀ hp₀_act, hOut⟩
      · rintro r ⟨hr, ⟨u', s', p', sw', rfl⟩, hin⟩
        rcases huniq_raw u' s' p' sw' hr hin with ⟨rfl, rfl, rfl, rfl, _⟩; rfl
    · intro hnq u' s' p' sw' hr hin
      exact hnq (huniq_raw u' s' p' sw' hr hin).2.2.2.2
  -- Helper: no non-board circuit hits a board-only arc, and no static circuit hits a different type
  let Sel : Finset P.ValidCirc := Finset.univ.filter fun f : P.ValidCirc => f.1 ∈ SelRaw
  refine ⟨Sel, ?_, ?_⟩
  · -- Prove every auxiliary arc `a : P.AuxArc` is covered ONCE by `Sel`!
    intro a
    refine P.card_validCirc_filter_eq_one SelRaw (.inr a) ?_
    cases a with
    | oldAux e k d =>
      fin_cases k
      · -- `k = 0`: `false` by `oldFive`/`oldDigon 0`; `true` by `oldDigon 0` (if `e ∉ S`) or `oldTrans` (if `e ∈ S`)
        cases d
        · -- `oldAux e 0 false`
          have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨0, by omega⟩ false)) →
              r = .oldFive e ∨ r = .oldDigon e ⟨0, by omega⟩ := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive e' =>
              simp [rawCircArcs] at hL; subst hL
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                AuxArc.oldAux.injEq, false_or] at ha
              rcases ha with ⟨rfl, _, _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩
              · left; rfl
              · cases h'
              · cases h'
              · cases h'
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              rcases ha with ⟨rfl, _⟩; right; rfl
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso
              have hin : P.InRaw (.oldTrans u s p sw) (.inr (.oldAux e ⟨0, by omega⟩ false)) := ⟨L, hL, ha⟩
              rw [P.inRaw_oldTrans_iff] at hin
              rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
              · have := (P.oldRouterIn_eq_some_iff_oldAux.1 h1).2.2.1; cases this
              · have := (P.oldRouterOut_eq_some_iff_oldAux.1 h2).2.2.1; cases this
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inl ⟨P.headOld e, rfl⟩) (Or.inl ⟨t, x, col, rfl⟩) ⟨L, hL, ha⟩
            | boardSquare t x col dd =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inl ⟨P.headOld e, rfl⟩) (Or.inr ⟨t, x, col, dd, rfl⟩) ⟨L, hL, ha⟩
          by_cases heS : e ∈ S
          · refine ⟨.oldFive e, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · rfl
            · simp [SelRaw, heS] at hr
          · refine ⟨.oldDigon e ⟨0, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · simp [SelRaw, heS] at hr
            · rfl
        · -- `oldAux e 0 true`
          have hOut : P.oldRouterOut (P.headOld e) ⟨2 * P.hU - 1, by have := P.oldPortLen_ge; omega⟩ (P.inSlot e) =
              some (.oldAux e ⟨0, by omega⟩ true) := by
            rw [P.oldRouterOut_eq_some_iff_oldAux]
            have := P.oldPortLen_ge; exact ⟨by dsimp; omega, rfl, rfl, rfl, rfl⟩
          have hact_iff : P.inSlot e ∈ actOld (P.headOld e)
              (⟨2 * P.hU - 1, by have := P.oldPortLen_ge; omega⟩ : Fin (2 * P.hU)).succ ↔ e ∈ S := by
            have hs : (⟨2 * P.hU - 1, by have := P.oldPortLen_ge; omega⟩ : Fin (2 * P.hU)).succ =
                ⟨2 * P.hU, by omega⟩ := by apply Fin.ext; dsimp; have := P.oldPortLen_ge; omega
            rw [hs]; dsimp [actOld]; rw [(hposOld_spec _).2.1]
            simp only [S_in, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨e', ⟨he'S, hh⟩, hslot⟩
              have heq := P.hinSlot_inj e' e hh hslot; subst heq; exact he'S
            · intro heS; exact ⟨e, ⟨heS, rfl⟩, rfl⟩
          have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨0, by omega⟩ true)) →
              r = .oldDigon e ⟨0, by omega⟩ ∨ ∃ u s p sw, r = .oldTrans u s p sw := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              left; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw => right; exact ⟨u, s, p, sw, rfl⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inr ⟨P.headOld e, rfl⟩) (Or.inl ⟨t, x, col, rfl⟩) ⟨L, hL, ha⟩
            | boardSquare t x col dd =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inr ⟨P.headOld e, rfl⟩) (Or.inr ⟨t, x, col, dd, rfl⟩) ⟨L, hL, ha⟩
          by_cases heS : e ∈ S
          · rcases (htrans_out _ _ _ _ hOut).1 (hact_iff.2 heS) with ⟨r₀, ⟨hr₀, _, hin₀⟩, huniq⟩
            refine ⟨r₀, ⟨hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | htr
            · simp [SelRaw, heS] at hr
            · exact huniq r ⟨hr, htr, hin⟩
          · refine ⟨.oldDigon e ⟨0, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | ⟨u', s', p', sw', rfl⟩
            · rfl
            · exfalso; exact (htrans_out _ _ _ _ hOut).2 (by rwa [hact_iff]) u' s' p' sw' hr hin
      · -- `k = 1`: `false` by `oldFive`/`oldDigon 1`; `true` by `oldDigon 1` or `boardOut (boardLen - 1)`
        cases d
        · have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨1, by omega⟩ false)) →
              r = .oldFive e ∨ r = .oldDigon e ⟨1, by omega⟩ := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive e' =>
              simp [rawCircArcs] at hL; subst hL
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                AuxArc.oldAux.injEq, false_or] at ha
              rcases ha with ⟨rfl, h', _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩
              · cases h'
              · left; rfl
              · cases h'
              · cases h'
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              right; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _
                ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso
              have hin : P.InRaw (.boardStay t x col) (.inr (.oldAux e ⟨1, by omega⟩ false)) := ⟨L, hL, ha⟩
              rw [P.inRaw_boardStay_iff] at hin
              rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
              · unfold boardIn at h1; rcases col with ⟨bb, jj⟩ | ⟨dd, ii⟩
                · cases bb <;> dsimp only at h1 <;>
                    (by_cases ht : t.1 = 0 <;> [rw [dite_eq_left ht] at h1; rw [dite_eq_right ht] at h1])
                  · by_cases hex : ∃ e', P.buck (P.tailOld e') = x ∧ P.lbl e' = jj
                    · rw [dite_eq_left hex] at h1; cases h1
                    · rw [dite_eq_right hex] at h1; cases h1
                  · cases h1
                  · cases h1
                  · cases h1
                · dsimp only at h1
                  by_cases hsub : (P.layerSub t).1 = 0
                  · rw [dite_eq_left hsub] at h1; split_ifs at h1; cases h1
                  · rw [dite_eq_right hsub] at h1; cases h1
              · have he := (P.boardOut_endpoints h2).1; simp [tailAux] at he
            | boardSquare t x col dd =>
              exfalso
              have hin : P.InRaw (.boardSquare t x col dd) (.inr (.oldAux e ⟨1, by omega⟩ false)) := ⟨L, hL, ha⟩
              have hno : ∀ t' x' col', P.boardIn t' x' col' ≠ some (.oldAux e ⟨1, by omega⟩ false) ∧
                  P.boardOut t' x' col' ≠ some (.oldAux e ⟨1, by omega⟩ false) := by
                intro t' x' col'
                constructor
                · intro h1; unfold boardIn at h1; rcases col' with ⟨bb, jj⟩ | ⟨dd', ii⟩
                  · cases bb <;> dsimp only at h1 <;>
                      (by_cases ht : t'.1 = 0 <;> [rw [dite_eq_left ht] at h1; rw [dite_eq_right ht] at h1])
                    · by_cases hex : ∃ e', P.buck (P.tailOld e') = x' ∧ P.lbl e' = jj
                      · rw [dite_eq_left hex] at h1; cases h1
                      · rw [dite_eq_right hex] at h1; cases h1
                    · cases h1
                    · cases h1
                    · cases h1
                  · dsimp only at h1
                    by_cases hsub : (P.layerSub t').1 = 0
                    · rw [dite_eq_left hsub] at h1; split_ifs at h1; cases h1
                    · rw [dite_eq_right hsub] at h1; cases h1
                · intro h2; have he := (P.boardOut_endpoints h2).1; simp [tailAux] at he
              rw [P.inRaw_boardSquare_iff] at hin
              rcases hin with ⟨_, _, _, _, hbody⟩
              cases dd <;> simp only [↓reduceIte, Bool.true_eq_false] at hbody
              · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
                · exact (hno _ _ _).1 h1
                · exact (hno _ _ _).2 h2
                · exact (hno _ _ _).1 h3
                · exact (hno _ _ _).2 h4
              · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
                · exact (hno _ _ _).1 h1
                · exact (hno _ _ _).2 h2
                · exact (hno _ _ _).1 h3
                · exact (hno _ _ _).2 h4
          by_cases heS : e ∈ S
          · refine ⟨.oldFive e, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · rfl
            · simp [SelRaw, heS] at hr
          · refine ⟨.oldDigon e ⟨1, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · simp [SelRaw, heS] at hr
            · rfl
        · -- `oldAux e 1 true`: `boardOut (boardLen - 1) (buck (headOld e)) (inl (false, lbl e))`
          let t_last : Fin P.boardLen := ⟨P.boardLen - 1, by have := P.boardLen_ge; omega⟩
          have hOut : P.boardOut t_last (P.buck (P.headOld e)) (.inl (false, P.lbl e)) =
              some (.oldAux e ⟨1, by omega⟩ true) := by
            unfold boardOut; dsimp only
            have ht : t_last.1 + 1 = P.boardLen := by dsimp [t_last]; have := P.boardLen_ge; omega
            rw [dite_eq_left ht]
            have hex : ∃ e' : P.E_old, P.buck (P.headOld e') = P.buck (P.headOld e) ∧ P.lbl e' = P.lbl e :=
              ⟨e, rfl, rfl⟩
            rw [dite_eq_left hex]
            have hspec := Classical.choose_spec hex
            have heq : Classical.choose hex = e := by
              by_contra hne; exact P.hlbl_head _ _ hne hspec.1 hspec.2
            rw [heq]
          have hexit_iff : B.exit t_last (P.buck (P.headOld e)) (.inl (false, P.lbl e)) = true ↔ e ∈ S := by
            have hs : t_last.succ = ⟨P.boardLen, by omega⟩ := by
              apply Fin.ext; dsimp [t_last]; have := P.boardLen_ge; omega
            dsimp [BoardPlan.exit]; rw [hs, B.hprim_end_real]
            constructor
            · rintro ⟨e', he'S, hb, hl⟩
              have heq : e' = e := by by_contra hne; exact P.hlbl_head _ _ hne hb hl
              subst heq; exact he'S
            · intro heS; exact ⟨e, heS, rfl, rfl⟩
          have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.oldAux e ⟨1, by omega⟩ true)) →
              r = .oldDigon e ⟨1, by omega⟩ ∨ r ∈ B.selLayer := by
            rintro r hr ⟨L, hL, ha⟩
            cases r with
            | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              left; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay _ _ _ => right; simp [SelRaw] at hr; exact hr
            | boardSquare _ _ _ _ => right; simp [SelRaw] at hr; exact hr
          by_cases heS : e ∈ S
          · rcases (B.selLayer_boardOut_unique hOut).1 (hexit_iff.2 heS) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
            refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hr hin with rfl | hbd
            · simp [SelRaw, heS] at hr
            · exact huniq r ⟨hbd, hin⟩
          · refine ⟨.oldDigon e ⟨1, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hr hin with rfl | hbd
            · rfl
            · exfalso
              have hf : B.exit t_last (P.buck (P.headOld e)) (.inl (false, P.lbl e)) = false :=
                Bool.eq_false_iff.2 fun h => heS (hexit_iff.1 h)
              exact (B.selLayer_boardOut_unique hOut).2 hf r hbd hin
      · -- `k = 2`: `false` by `oldFive`/`oldDigon 2`; `true` by `oldDigon 2` or `boardIn 0`
        cases d
        · have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨2, by omega⟩ false)) →
              r = .oldFive e ∨ r = .oldDigon e ⟨2, by omega⟩ := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive e' =>
              simp [rawCircArcs] at hL; subst hL
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                AuxArc.oldAux.injEq, false_or] at ha
              rcases ha with ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, h', _⟩
              · cases h'
              · cases h'
              · left; rfl
              · cases h'
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              right; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso
              have hin : P.InRaw (.boardStay t x col) (.inr (.oldAux e ⟨2, by omega⟩ false)) := ⟨L, hL, ha⟩
              rw [P.inRaw_boardStay_iff] at hin
              rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
              · have he := (P.boardIn_endpoints h1).1; simp [tailAux] at he
              · unfold boardOut at h2; rcases col with ⟨bb, jj⟩ | ⟨dd, ii⟩
                · cases bb <;> dsimp only at h2 <;>
                    (by_cases ht : t.1 + 1 = P.boardLen <;> [rw [dite_eq_left ht] at h2; rw [dite_eq_right ht] at h2])
                  · by_cases hex : ∃ e', P.buck (P.headOld e') = x ∧ P.lbl e' = jj
                    · rw [dite_eq_left hex] at h2; cases h2
                    · rw [dite_eq_right hex] at h2; cases h2
                  · cases h2
                  · cases h2
                  · cases h2
                · dsimp only at h2
                  by_cases hsub : (P.layerSub t).1 + 1 = P.subLen
                  · rw [dite_eq_left hsub] at h2; split_ifs at h2; cases h2
                  · rw [dite_eq_right hsub] at h2; cases h2
            | boardSquare t x col dd =>
              exfalso
              have hin : P.InRaw (.boardSquare t x col dd) (.inr (.oldAux e ⟨2, by omega⟩ false)) := ⟨L, hL, ha⟩
              have hno : ∀ t' x' col', P.boardIn t' x' col' ≠ some (.oldAux e ⟨2, by omega⟩ false) ∧
                  P.boardOut t' x' col' ≠ some (.oldAux e ⟨2, by omega⟩ false) := by
                intro t' x' col'
                constructor
                · intro h1; have he := (P.boardIn_endpoints h1).1; simp [tailAux] at he
                · intro h2; unfold boardOut at h2; rcases col' with ⟨bb, jj⟩ | ⟨dd', ii⟩
                  · cases bb <;> dsimp only at h2 <;>
                      (by_cases ht : t'.1 + 1 = P.boardLen <;> [rw [dite_eq_left ht] at h2; rw [dite_eq_right ht] at h2])
                    · by_cases hex : ∃ e', P.buck (P.headOld e') = x' ∧ P.lbl e' = jj
                      · rw [dite_eq_left hex] at h2; cases h2
                      · rw [dite_eq_right hex] at h2; cases h2
                    · cases h2
                    · cases h2
                    · cases h2
                  · dsimp only at h2
                    by_cases hsub : (P.layerSub t').1 + 1 = P.subLen
                    · rw [dite_eq_left hsub] at h2; split_ifs at h2; cases h2
                    · rw [dite_eq_right hsub] at h2; cases h2
              rw [P.inRaw_boardSquare_iff] at hin
              rcases hin with ⟨_, _, _, _, hbody⟩
              cases dd <;> simp only [↓reduceIte, Bool.true_eq_false] at hbody
              · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
                · exact (hno _ _ _).1 h1
                · exact (hno _ _ _).2 h2
                · exact (hno _ _ _).1 h3
                · exact (hno _ _ _).2 h4
              · rcases hbody with ⟨_, _, _, _, h1 | h2 | h3 | h4⟩
                · exact (hno _ _ _).1 h1
                · exact (hno _ _ _).2 h2
                · exact (hno _ _ _).1 h3
                · exact (hno _ _ _).2 h4
          by_cases heS : e ∈ S
          · refine ⟨.oldFive e, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · rfl
            · simp [SelRaw, heS] at hr
          · refine ⟨.oldDigon e ⟨2, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · simp [SelRaw, heS] at hr
            · rfl
        · -- `oldAux e 2 true`: `boardIn 0 (buck (tailOld e)) (inl (false, lbl e))`
          let t_first : Fin P.boardLen := ⟨0, by have := P.boardLen_ge; omega⟩
          have hIn : P.boardIn t_first (P.buck (P.tailOld e)) (.inl (false, P.lbl e)) =
              some (.oldAux e ⟨2, by omega⟩ true) := by
            unfold boardIn; dsimp only
            rw [dite_eq_left rfl]
            have hex : ∃ e' : P.E_old, P.buck (P.tailOld e') = P.buck (P.tailOld e) ∧ P.lbl e' = P.lbl e :=
              ⟨e, rfl, rfl⟩
            rw [dite_eq_left hex]
            have hspec := Classical.choose_spec hex
            have heq : Classical.choose hex = e := by
              by_contra hne; exact P.hlbl_tail _ _ hne hspec.1 hspec.2
            rw [heq]
          have hent_iff : B.entry t_first (P.buck (P.tailOld e)) (.inl (false, P.lbl e)) = true ↔ e ∈ S := by
            have hs : t_first.castSucc = 0 := Fin.ext rfl
            dsimp [BoardPlan.entry]; rw [hs, B.hprim_start_real]
            constructor
            · rintro ⟨e', he'S, hb, hl⟩
              have heq : e' = e := by by_contra hne; exact P.hlbl_tail _ _ hne hb hl
              subst heq; exact he'S
            · intro heS; exact ⟨e, heS, rfl, rfl⟩
          have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.oldAux e ⟨2, by omega⟩ true)) →
              r = .oldDigon e ⟨2, by omega⟩ ∨ r ∈ B.selLayer := by
            rintro r hr ⟨L, hL, ha⟩
            cases r with
            | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              left; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay _ _ _ => right; simp [SelRaw] at hr; exact hr
            | boardSquare _ _ _ _ => right; simp [SelRaw] at hr; exact hr
          by_cases heS : e ∈ S
          · rcases (B.selLayer_boardIn_unique hIn).1 (hent_iff.2 heS) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
            refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hr hin with rfl | hbd
            · simp [SelRaw, heS] at hr
            · exact huniq r ⟨hbd, hin⟩
          · refine ⟨.oldDigon e ⟨2, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hr hin with rfl | hbd
            · rfl
            · exfalso
              have hf : B.entry t_first (P.buck (P.tailOld e)) (.inl (false, P.lbl e)) = false :=
                Bool.eq_false_iff.2 fun h => heS (hent_iff.1 h)
              exact (B.selLayer_boardIn_unique hIn).2 hf r hbd hin
      · -- `k = 3`: `false` by `oldFive`/`oldDigon 3`; `true` by `oldDigon 3` or `oldRouterIn 0`
        cases d
        · have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨3, by omega⟩ false)) →
              r = .oldFive e ∨ r = .oldDigon e ⟨3, by omega⟩ := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive e' =>
              simp [rawCircArcs] at hL; subst hL
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                AuxArc.oldAux.injEq, false_or] at ha
              rcases ha with ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, h', _⟩ | ⟨rfl, _, _⟩
              · cases h'
              · cases h'
              · cases h'
              · left; rfl
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              right; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw =>
              exfalso
              have hin : P.InRaw (.oldTrans u s p sw) (.inr (.oldAux e ⟨3, by omega⟩ false)) := ⟨L, hL, ha⟩
              rw [P.inRaw_oldTrans_iff] at hin
              rcases hin with ⟨h1, _⟩ | ⟨_, h2⟩
              · have := (P.oldRouterIn_eq_some_iff_oldAux.1 h1).2.2.1; cases this
              · have := (P.oldRouterOut_eq_some_iff_oldAux.1 h2).2.2.1; cases this
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inr ⟨P.tailOld e, rfl⟩) (Or.inl ⟨t, x, col, rfl⟩) ⟨L, hL, ha⟩
            | boardSquare t x col dd =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inr ⟨P.tailOld e, rfl⟩) (Or.inr ⟨t, x, col, dd, rfl⟩) ⟨L, hL, ha⟩
          by_cases heS : e ∈ S
          · refine ⟨.oldFive e, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · rfl
            · simp [SelRaw, heS] at hr
          · refine ⟨.oldDigon e ⟨3, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | rfl
            · simp [SelRaw, heS] at hr
            · rfl
        · -- `oldAux e 3 true`
          have hIn : P.oldRouterIn (P.tailOld e) ⟨0, by have := P.oldPortLen_ge; omega⟩ (P.outSlot e) =
              some (.oldAux e ⟨3, by omega⟩ true) := by
            rw [P.oldRouterIn_eq_some_iff_oldAux]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hact_iff : P.outSlot e ∈ actOld (P.tailOld e)
              (⟨0, by have := P.oldPortLen_ge; omega⟩ : Fin (2 * P.hU)).castSucc ↔ e ∈ S := by
            have hs : (⟨0, by have := P.oldPortLen_ge; omega⟩ : Fin (2 * P.hU)).castSucc = 0 := Fin.ext rfl
            rw [hs]; dsimp [actOld]; rw [(hposOld_spec _).1]
            simp only [Finset.mem_image, Equiv.refl_apply, exists_eq_right, S_out, Finset.mem_filter]
            constructor
            · rintro ⟨e', ⟨he'S, ht⟩, hslot⟩
              have heq := P.houtSlot_inj e' e ht hslot; subst heq; exact he'S
            · intro heS; exact ⟨e, ⟨heS, rfl⟩, rfl⟩
          have honly : ∀ r, P.InRaw r (.inr (.oldAux e ⟨3, by omega⟩ true)) →
              r = .oldDigon e ⟨3, by omega⟩ ∨ ∃ u s p sw, r = .oldTrans u s p sw := by
            rintro r ⟨L, hL, ha⟩
            cases r with
            | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldDigon e' k' =>
              fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
              left; rw [ha]
            | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | oldTrans u s p sw => right; exact ⟨u, s, p, sw, rfl⟩
            | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
            | boardStay t x col =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inl ⟨P.tailOld e, rfl⟩) (Or.inl ⟨t, x, col, rfl⟩) ⟨L, hL, ha⟩
            | boardSquare t x col dd =>
              exfalso; exact P.not_inRaw_board_of_oldVert _ _
                (Or.inl ⟨P.tailOld e, rfl⟩) (Or.inr ⟨t, x, col, dd, rfl⟩) ⟨L, hL, ha⟩
          by_cases heS : e ∈ S
          · rcases (htrans_in _ _ _ _ hIn).1 (hact_iff.2 heS) with ⟨r₀, ⟨hr₀, _, hin₀⟩, huniq⟩
            refine ⟨r₀, ⟨hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | htr
            · simp [SelRaw, heS] at hr
            · exact huniq r ⟨hr, htr, hin⟩
          · refine ⟨.oldDigon e ⟨3, by omega⟩, ⟨by simp [SelRaw, heS], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
            rcases honly r hin with rfl | ⟨u', s', p', sw', rfl⟩
            · rfl
            · exfalso; exact (htrans_in _ _ _ _ hIn).2 (by rwa [hact_iff]) u' s' p' sw' hr hin
    | padPort x j d =>
      have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.padPort x j d)) →
          r = .padDigon x j ∨ r ∈ B.selLayer := by
        rintro r hr ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon x' j' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.padPort.injEq] at ha
          rcases ha with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> left <;> rfl
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldTrans u s p sw =>
          exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _
            (by cases d <;> exact ⟨_, rfl⟩) (by cases d <;> exact ⟨_, rfl⟩) ⟨L, hL, ha⟩
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | boardStay _ _ _ => right; simp [SelRaw] at hr; exact hr
        | boardSquare _ _ _ _ => right; simp [SelRaw] at hr; exact hr
      cases d
      · -- `padPort x j false = boardIn 0 x (inl (true, j))`
        let t0 : Fin P.boardLen := ⟨0, by have := P.boardLen_ge; omega⟩
        have hIn : P.boardIn t0 x (.inl (true, j)) = some (.padPort x j false) := by
          unfold boardIn; dsimp only; rw [dite_eq_left rfl]
        have hent_iff : B.entry t0 x (.inl (true, j)) = true ↔ j ∈ B.pad x := by
          have hs : t0.castSucc = 0 := Fin.ext rfl
          dsimp [BoardPlan.entry]; rw [hs]; exact B.hprim_start_pad x j
        by_cases hpad : j ∈ B.pad x
        · rcases (B.selLayer_boardIn_unique hIn).1 (hent_iff.2 hpad) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hpad] at hr
          · exact huniq r ⟨hbd, hin⟩
        · refine ⟨.padDigon x j, ⟨by simp [SelRaw, hpad], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso
            have hf : B.entry t0 x (.inl (true, j)) = false := Bool.eq_false_iff.2 fun h => hpad (hent_iff.1 h)
            exact (B.selLayer_boardIn_unique hIn).2 hf r hbd hin
      · -- `padPort x j true = boardOut (boardLen - 1) x (inl (true, j))`
        let tL : Fin P.boardLen := ⟨P.boardLen - 1, by have := P.boardLen_ge; omega⟩
        have hOut : P.boardOut tL x (.inl (true, j)) = some (.padPort x j true) := by
          unfold boardOut; dsimp only
          have ht : tL.1 + 1 = P.boardLen := by dsimp [tL]; have := P.boardLen_ge; omega
          rw [dite_eq_left ht]
        have hexit_iff : B.exit tL x (.inl (true, j)) = true ↔ j ∈ B.pad x := by
          have hs : tL.succ = ⟨P.boardLen, by omega⟩ := by
            apply Fin.ext; dsimp [tL]; have := P.boardLen_ge; omega
          dsimp [BoardPlan.exit]; rw [hs]; exact B.hprim_end_pad x j
        by_cases hpad : j ∈ B.pad x
        · rcases (B.selLayer_boardOut_unique hOut).1 (hexit_iff.2 hpad) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hpad] at hr
          · exact huniq r ⟨hbd, hin⟩
        · refine ⟨.padDigon x j, ⟨by simp [SelRaw, hpad], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso
            have hf : B.exit tL x (.inl (true, j)) = false := Bool.eq_false_iff.2 fun h => hpad (hexit_iff.1 h)
            exact (B.selLayer_boardOut_unique hOut).2 hf r hbd hin
    | oldMid u t p d =>
      have honly : ∀ r, P.InRaw r (.inr (.oldMid u t p d)) →
          r = .oldMidDigon u t p ∨ ∃ u' s' p' sw', r = .oldTrans u' s' p' sw' := by
        rintro r ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldMidDigon u' t' p' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.oldMid.injEq] at ha
          rcases ha with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> left <;> rfl
        | oldTrans u' s' p' sw' => right; exact ⟨u', s', p', sw', rfl⟩
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | boardStay tb xb colb =>
          exfalso; exact P.not_inRaw_board_of_oldVert _ _
            (by cases d <;> [exact Or.inl ⟨u, rfl⟩; exact Or.inr ⟨u, rfl⟩])
            (Or.inl ⟨tb, xb, colb, rfl⟩) ⟨L, hL, ha⟩
        | boardSquare tb xb colb db =>
          exfalso; exact P.not_inRaw_board_of_oldVert _ _
            (by cases d <;> [exact Or.inl ⟨u, rfl⟩; exact Or.inr ⟨u, rfl⟩])
            (Or.inr ⟨tb, xb, colb, db, rfl⟩) ⟨L, hL, ha⟩
      cases d
      · -- `oldMid u t p false = oldRouterIn u ⟨t + 1, _⟩ p`
        let s : Fin (2 * P.hU) := ⟨t.1 + 1, by omega⟩
        have hIn : P.oldRouterIn u s p = some (.oldMid u t p false) := by
          unfold oldRouterIn
          have hs0 : s.1 ≠ 0 := by dsimp [s]; omega
          rw [dite_eq_right hs0]
          exact congrArg some (congrArg (fun k => AuxArc.oldMid u k p false) (Fin.ext rfl))
        by_cases hp : p ∈ actOld u ⟨t.1 + 1, by omega⟩
        · have hp' : p ∈ actOld u s.castSucc := hp
          rcases (htrans_in u s p _ hIn).1 hp' with ⟨r₀, ⟨hr₀, _, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hin with rfl | htr
          · simp [SelRaw, hp] at hr
          · exact huniq r ⟨hr, htr, hin⟩
        · refine ⟨.oldMidDigon u t p, ⟨by simp [SelRaw, hp], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hin with rfl | ⟨u', s', p', sw', rfl⟩
          · rfl
          · exfalso; exact (htrans_in u s p _ hIn).2 hp u' s' p' sw' hr hin
      · -- `oldMid u t p true = oldRouterOut u ⟨t, _⟩ p`
        let s : Fin (2 * P.hU) := ⟨t.1, by omega⟩
        have hOut : P.oldRouterOut u s p = some (.oldMid u t p true) := by
          unfold oldRouterOut
          have hs1 : s.1 + 1 ≠ 2 * P.hU := by dsimp [s]; omega
          rw [dite_eq_right hs1]
        by_cases hp : p ∈ actOld u ⟨t.1 + 1, by omega⟩
        · have hp' : p ∈ actOld u s.succ := hp
          rcases (htrans_out u s p _ hOut).1 hp' with ⟨r₀, ⟨hr₀, _, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hin with rfl | htr
          · simp [SelRaw, hp] at hr
          · exact huniq r ⟨hr, htr, hin⟩
        · refine ⟨.oldMidDigon u t p, ⟨by simp [SelRaw, hp], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hin with rfl | ⟨u', s', p', sw', rfl⟩
          · rfl
          · exfalso; exact (htrans_out u s p _ hOut).2 hp u' s' p' sw' hr hin
    | primMid t x i d =>
      have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.primMid t x i d)) →
          r = .primMidDigon t x i ∨ r ∈ B.selLayer := by
        rintro r hr ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldTrans u s p sw =>
          exfalso; exact P.not_inRaw_oldTrans_of_newVert u s p sw _
            (by cases d <;> exact ⟨_, rfl⟩) (by cases d <;> exact ⟨_, rfl⟩) ⟨L, hL, ha⟩
        | primMidDigon t' x' i' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.primMid.injEq] at ha
          rcases ha with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> left <;> rfl
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | boardStay _ _ _ => right; simp [SelRaw] at hr; exact hr
        | boardSquare _ _ _ _ => right; simp [SelRaw] at hr; exact hr
      cases d
      · -- `primMid t x i false = boardIn ⟨t + 1, _⟩ x (inl i)`
        let t1 : Fin P.boardLen := ⟨t.1 + 1, by omega⟩
        have hIn : P.boardIn t1 x (.inl i) = some (.primMid t x i false) := by
          unfold boardIn; rcases i with ⟨bi, ji⟩
          cases bi <;> dsimp only <;>
          · have ht0 : t1.1 ≠ 0 := by dsimp [t1]; omega
            rw [dite_eq_right ht0]
            exact congrArg some (congrArg (fun k => AuxArc.primMid k x _ false) (Fin.ext rfl))
        cases hact : B.actPrim ⟨t.1 + 1, by omega⟩ x i
        · refine ⟨.primMidDigon t x i, ⟨by simp [SelRaw, hact], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso; exact (B.selLayer_boardIn_unique hIn).2 hact r hbd hin
        · rcases (B.selLayer_boardIn_unique hIn).1 hact with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hact] at hr
          · exact huniq r ⟨hbd, hin⟩
      · -- `primMid t x i true = boardOut ⟨t, _⟩ x (inl i)`
        let t0 : Fin P.boardLen := ⟨t.1, by omega⟩
        have hOut : P.boardOut t0 x (.inl i) = some (.primMid t x i true) := by
          unfold boardOut; rcases i with ⟨bi, ji⟩
          cases bi <;> dsimp only <;>
          · have ht1 : t0.1 + 1 ≠ P.boardLen := by dsimp [t0]; omega
            rw [dite_eq_right ht1]
        cases hact : B.actPrim ⟨t.1 + 1, by omega⟩ x i
        · refine ⟨.primMidDigon t x i, ⟨by simp [SelRaw, hact], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso; exact (B.selLayer_boardOut_unique hOut).2 hact r hbd hin
        · rcases (B.selLayer_boardOut_unique hOut).1 hact with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hact] at hr
          · exact huniq r ⟨hbd, hin⟩
    | bufStart s x i =>
      let t0 := P.mkLayer s ⟨0, by have := P.subLen_ge; omega⟩
      let b : P.BufCol := (!(x (cubeCoord P.hB s)), i)
      have hIn : P.boardIn t0 x (.inr b) = some (.bufStart s x i) := by
        unfold boardIn; dsimp only [t0]
        simp only [P.layerMacro_mkLayer, P.layerSub_mkLayer]
        simp [b]
      have hent : B.entry t0 x (.inr b) = true := by
        dsimp [BoardPlan.entry]
        rw [P.layerMacro_mkLayer, P.layerSub_mkLayer]
        have : (⟨0, by have := P.subLen_ge; omega⟩ : Fin P.subLen).castSucc = 0 := Fin.ext rfl
        rw [this, B.hbuf_start]
      have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.bufStart s x i)) → r ∈ B.selLayer := by
        rintro r hr ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldTrans u s' p sw =>
          exfalso; exact P.not_inRaw_oldTrans_of_newVert u s' p sw _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | boardStay _ _ _ => simp [SelRaw] at hr; exact hr
        | boardSquare _ _ _ _ => simp [SelRaw] at hr; exact hr
      rcases (B.selLayer_boardIn_unique hIn).1 hent with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
      exact ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => huniq r ⟨honly r hr hin, hin⟩⟩
    | bufEnd s x i =>
      let tL := P.mkLayer s ⟨P.subLen - 1, by have := P.subLen_ge; omega⟩
      let b : P.BufCol := (!(x (cubeCoord P.hB s)), i)
      have hOut : P.boardOut tL x (.inr b) = some (.bufEnd s x i) := by
        unfold boardOut; dsimp only [tL]
        simp only [P.layerMacro_mkLayer, P.layerSub_mkLayer]
        have hs : (P.subLen - 1) + 1 = P.subLen := by have := P.subLen_ge; omega
        rw [dite_eq_left hs]
        simp [b]
      have hexit : B.exit tL x (.inr b) = true := by
        dsimp [BoardPlan.exit]
        rw [P.layerMacro_mkLayer, P.layerSub_mkLayer]
        have : (⟨P.subLen - 1, by have := P.subLen_ge; omega⟩ : Fin P.subLen).succ =
            ⟨P.subLen, by omega⟩ := by apply Fin.ext; dsimp; have := P.subLen_ge; omega
        rw [this, B.hbuf_end]
      have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.bufEnd s x i)) → r ∈ B.selLayer := by
        rintro r hr ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldTrans u s' p sw =>
          exfalso; exact P.not_inRaw_oldTrans_of_newVert u s' p sw _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨L, hL, ha⟩
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | boardStay _ _ _ => simp [SelRaw] at hr; exact hr
        | boardSquare _ _ _ _ => simp [SelRaw] at hr; exact hr
      rcases (B.selLayer_boardOut_unique hOut).1 hexit with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
      exact ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => huniq r ⟨honly r hr hin, hin⟩⟩
    | bufMid s sub x b d =>
      have honly : ∀ r, r ∈ SelRaw → P.InRaw r (.inr (.bufMid s sub x b d)) →
          r = .bufMidDigon s sub x b ∨ r ∈ B.selLayer := by
        rintro r hr ⟨L, hL, ha⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at ha)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | oldTrans u s' p sw =>
          exfalso; exact P.not_inRaw_oldTrans_of_newVert u s' p sw _
            (by cases d <;> exact ⟨_, rfl⟩) (by cases d <;> exact ⟨_, rfl⟩) ⟨L, hL, ha⟩
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at ha
        | bufMidDigon s' sub' x' b' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.bufMid.injEq] at ha
          rcases ha with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> left <;> rfl
        | boardStay _ _ _ => right; simp [SelRaw] at hr; exact hr
        | boardSquare _ _ _ _ => right; simp [SelRaw] at hr; exact hr
      cases d
      · -- `bufMid s sub x b false = boardIn (mkLayer s ⟨sub + 1, _⟩) x (inr b)`
        let t1 := P.mkLayer s ⟨sub.1 + 1, by omega⟩
        have hIn : P.boardIn t1 x (.inr b) = some (.bufMid s sub x b false) := by
          unfold boardIn; rcases b with ⟨bd, bi⟩; dsimp only [t1]
          simp only [P.layerMacro_mkLayer, P.layerSub_mkLayer]
          have hs0 : sub.1 + 1 ≠ 0 := by omega
          rw [dite_eq_right hs0]
          exact congrArg some (congrArg (fun k => AuxArc.bufMid s k x (bd, bi) false) (Fin.ext rfl))
        have hent_eq : B.entry t1 x (.inr b) = B.actBuf s ⟨sub.1 + 1, by omega⟩ x b := by
          dsimp [BoardPlan.entry]; rw [P.layerMacro_mkLayer, P.layerSub_mkLayer]; rfl
        cases hact : B.actBuf s ⟨sub.1 + 1, by omega⟩ x b
        · refine ⟨.bufMidDigon s sub x b, ⟨by simp [SelRaw, hact], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso; exact (B.selLayer_boardIn_unique hIn).2 (hent_eq.trans hact) r hbd hin
        · rcases (B.selLayer_boardIn_unique hIn).1 (hent_eq.trans hact) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hact] at hr
          · exact huniq r ⟨hbd, hin⟩
      · -- `bufMid s sub x b true = boardOut (mkLayer s ⟨sub, _⟩) x (inr b)`
        let t0 := P.mkLayer s ⟨sub.1, by omega⟩
        have hOut : P.boardOut t0 x (.inr b) = some (.bufMid s sub x b true) := by
          unfold boardOut; rcases b with ⟨bd, bi⟩; dsimp only [t0]
          simp only [P.layerMacro_mkLayer, P.layerSub_mkLayer]
          have hs1 : sub.1 + 1 ≠ P.subLen := by omega
          rw [dite_eq_right hs1]
        have hexit_eq : B.exit t0 x (.inr b) = B.actBuf s ⟨sub.1 + 1, by omega⟩ x b := by
          dsimp [BoardPlan.exit]; rw [P.layerMacro_mkLayer, P.layerSub_mkLayer]; rfl
        cases hact : B.actBuf s ⟨sub.1 + 1, by omega⟩ x b
        · refine ⟨.bufMidDigon s sub x b, ⟨by simp [SelRaw, hact], ⟨_, rfl, by simp⟩⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · rfl
          · exfalso; exact (B.selLayer_boardOut_unique hOut).2 (hexit_eq.trans hact) r hbd hin
        · rcases (B.selLayer_boardOut_unique hOut).1 (hexit_eq.trans hact) with ⟨r₀, ⟨hr₀, hin₀⟩, huniq⟩
          refine ⟨r₀, ⟨hmem_board r₀ hr₀, hin₀⟩, fun r ⟨hr, hin⟩ => ?_⟩
          rcases honly r hr hin with rfl | hbd
          · simp [SelRaw, hact] at hr
          · exact huniq r ⟨hbd, hin⟩
  · -- Prove every old arc `e : P.E_old` is covered once iff `e ∈ S`!
    intro e
    by_cases heS : e ∈ S
    · rw [ite_eq_left heS]
      refine P.card_validCirc_filter_eq_one SelRaw (.inl e) ?_
      refine ⟨.oldFive e, ⟨by simp [SelRaw, heS], (P.inRaw_inl_iff _ _).2 rfl⟩, ?_⟩
      rintro r ⟨_, hin⟩
      exact (P.inRaw_inl_iff r e).1 hin
    · rw [ite_eq_right heS]
      refine P.card_validCirc_filter_eq_zero SelRaw (.inl e) ?_
      intro r hr hin
      have hreq := (P.inRaw_inl_iff r e).1 hin
      subst hreq
      simp [SelRaw, heS] at hr

/-- Package a `NetParams` into a `CircuitNetworkData`. -/
noncomputable def toCircuitNetworkData : CircuitNetworkData P.tailOld P.headOld where
  V_new := P.NewVert
  E_aux := P.AuxArc
  tailAux := P.tailAux
  headAux := P.headAux
  haux_new := P.haux_new
  Circ := P.ValidCirc
  circArcs := P.validCircArcs
  hcirc_len_lo := fun f => (P.validCirc_len_bounds f).1
  hcirc_len_hi := fun f => (P.validCirc_len_bounds f).2
  hcirc_nodup := P.validCirc_nodup
  hcirc_closed := fun f i => by
    have h := P.validCirc_closed f i
    dsimp only at h ⊢
    cases h1 : (P.validCircArcs f)[i] <;>
    cases h2 : (P.validCircArcs f)[(i.1 + 1) % (P.validCircArcs f).length]'(Nat.mod_lt _ (by have := (P.validCirc_len_bounds f).1; omega)) <;>
      simpa [h1, h2] using h
  hcirc_old_visits := fun f => by
    have h := P.validCirc_old_visits f
    dsimp only at h ⊢
    rcases h with ⟨e, h1, h2, h3⟩ | ⟨h1, ⟨u₀, h2⟩ | h2⟩
    · left
      refine ⟨e, h1, h2, fun i u hu => h3 i u ?_⟩
      cases hx : (P.validCircArcs f)[i] <;> simpa [hx] using hu
    · right
      refine ⟨h1, Or.inl ⟨u₀, fun i u hu => h2 i u ?_⟩⟩
      cases hx : (P.validCircArcs f)[i] <;> simpa [hx] using hu
    · right
      refine ⟨h1, Or.inr fun i u hu => h2 i u ?_⟩
      cases hx : (P.validCircArcs f)[i] <;> simpa [hx] using hu
  haux_cong := P.validCirc_aux_cong
  hpartition := P.hpartition

end NetParams

/-! ### 6. Main Exported Theorem for Lemma 5.3 (`build_circuit_network`) -/

/-- **Lemma 5.3 (`lem:list`)**: From any loopless directed multigraph `(V_old, E_old)` with max
in/out-degree `≤ Δold` and powers of two `2^hB, 2^hR, 2^hU` satisfying `Δold ≤ 2^hU` and
`(card V_old / 2^hB + 1) * Δold ≤ 2^hR`, builds a complete `CircuitNetworkData` with explicit
vertex, arc, and auxiliary-degree bounds. -/
theorem build_circuit_network
    {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old] [Fintype E_old] [DecidableEq E_old]
    (tailOld headOld : E_old → V_old)
    (hloop : ∀ e : E_old, tailOld e ≠ headOld e)
    (hB hR hU : ℕ) (hhB : 1 ≤ hB) (hhR : 1 ≤ hR) (hhU : 1 ≤ hU)
    (Δold : ℕ)
    (hΔout : ∀ u : V_old, (Finset.univ.filter fun e => tailOld e = u).card ≤ Δold)
    (hΔin : ∀ u : V_old, (Finset.univ.filter fun e => headOld e = u).card ≤ Δold)
    (hΔU : Δold ≤ 2 ^ hU)
    (hΔR : (Fintype.card V_old / 2 ^ hB + 1) * Δold ≤ 2 ^ hR) :
    ∃ net : CircuitNetworkData tailOld headOld,
      Fintype.card net.V_new = 2 ^ hB + 6 * 2 ^ hR ∧
      Fintype.card net.E_aux ≤
        8 * Fintype.card E_old +
        4 * Fintype.card V_old * hU * 2 ^ hU +
        24 * (2 * hB * (2 + 2 * (hR + 2))) * 2 ^ hB * 2 ^ hR ∧
      (∀ u : V_old,
        (Finset.univ.filter fun a : net.E_aux => net.tailAux a = Sum.inl u).card +
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = Sum.inl u).card ≤
          4 * Δold + 4 * hU * 2 ^ hU) ∧
      (∀ x : net.V_new,
        (Finset.univ.filter fun a : net.E_aux => net.tailAux a = Sum.inr x).card +
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = Sum.inr x).card ≤
          8 * 2 ^ hR +
          4 * (Fintype.card V_old / 2 ^ hB + 1) * hU * 2 ^ hU +
          24 * (2 * hB * (2 + 2 * (hR + 2))) * (2 ^ hB + 2 ^ hR)) := by
  classical
  -- 1. Balanced bucket assignment
  obtain ⟨buck, hbuck⟩ := exists_balanced_buckets (V := V_old) hB
  -- Bound outgoing/incoming edges per bucket by `2 ^ hR`
  have hbuck_out : ∀ b : CubePos hB,
      (Finset.univ.filter fun e : E_old => buck (tailOld e) = b).card ≤ 2 ^ hR := by
    intro b
    have hsum : (Finset.univ.filter fun e : E_old => buck (tailOld e) = b).card =
        ∑ u ∈ Finset.univ.filter (fun u : V_old => buck u = b),
          (Finset.univ.filter fun e : E_old => tailOld e = u).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hb : buck (tailOld e) = b
      · rw [ite_eq_left hb, Finset.sum_eq_single (tailOld e)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      · rw [ite_eq_right hb]
        exact (Finset.sum_eq_zero fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : tailOld e ≠ u := fun h => hb (h ▸ hu)
          simp [hne]).symm
    rw [hsum]
    calc ∑ u ∈ Finset.univ.filter (fun u : V_old => buck u = b),
            (Finset.univ.filter fun e : E_old => tailOld e = u).card
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : V_old => buck u = b), Δold :=
          Finset.sum_le_sum fun u _ => hΔout u
      _ = (Finset.univ.filter fun u : V_old => buck u = b).card * Δold := by simp
      _ ≤ (Fintype.card V_old / 2 ^ hB + 1) * Δold := Nat.mul_le_mul_right _ (hbuck b)
      _ ≤ 2 ^ hR := hΔR
  have hbuck_in : ∀ b : CubePos hB,
      (Finset.univ.filter fun e : E_old => buck (headOld e) = b).card ≤ 2 ^ hR := by
    intro b
    have hsum : (Finset.univ.filter fun e : E_old => buck (headOld e) = b).card =
        ∑ u ∈ Finset.univ.filter (fun u : V_old => buck u = b),
          (Finset.univ.filter fun e : E_old => headOld e = u).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hb : buck (headOld e) = b
      · rw [ite_eq_left hb, Finset.sum_eq_single (headOld e)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exfalso; exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      · rw [ite_eq_right hb]
        exact (Finset.sum_eq_zero fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : headOld e ≠ u := fun h => hb (h ▸ hu)
          simp [hne]).symm
    rw [hsum]
    calc ∑ u ∈ Finset.univ.filter (fun u : V_old => buck u = b),
            (Finset.univ.filter fun e : E_old => headOld e = u).card
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : V_old => buck u = b), Δold :=
          Finset.sum_le_sum fun u _ => hΔin u
      _ = (Finset.univ.filter fun u : V_old => buck u = b).card * Δold := by simp
      _ ≤ (Fintype.card V_old / 2 ^ hB + 1) * Δold := Nat.mul_le_mul_right _ (hbuck b)
      _ ≤ 2 ^ hR := hΔR
  -- 2. Proper `2^hR`-edge coloring of the bucket bipartite multigraph
  let eB : Fin (2 ^ hB) ≃ CubePos hB := finEquivCubePos hB
  let eR : Fin (2 ^ hR) ≃ CubePos hR := finEquivCubePos hR
  obtain ⟨lblFin, hlblL, hlblR⟩ :=
    bipartite_multigraph_edge_coloring (E := E_old) (2 ^ hB) (2 ^ hR)
      (fun e => eB.symm (buck (tailOld e)))
      (fun e => eB.symm (buck (headOld e)))
      (fun x => by
        have : (Finset.univ.filter fun e : E_old => eB.symm (buck (tailOld e)) = x) =
            (Finset.univ.filter fun e : E_old => buck (tailOld e) = eB x) := by
          ext e; simp [Equiv.symm_apply_eq]
        rw [this]; exact hbuck_out (eB x))
      (fun y => by
        have : (Finset.univ.filter fun e : E_old => eB.symm (buck (headOld e)) = y) =
            (Finset.univ.filter fun e : E_old => buck (headOld e) = eB y) := by
          ext e; simp [Equiv.symm_apply_eq]
        rw [this]; exact hbuck_in (eB y))
  let lbl : E_old → CubePos hR := fun e => eR (lblFin e)
  have hlbl_tail : ∀ e₁ e₂ : E_old, e₁ ≠ e₂ → buck (tailOld e₁) = buck (tailOld e₂) → lbl e₁ ≠ lbl e₂ := by
    intro e₁ e₂ hne hb hl
    exact hlblL e₁ e₂ hne (congrArg eB.symm hb) (eR.injective hl)
  have hlbl_head : ∀ e₁ e₂ : E_old, e₁ ≠ e₂ → buck (headOld e₁) = buck (headOld e₂) → lbl e₁ ≠ lbl e₂ := by
    intro e₁ e₂ hne hb hl
    exact hlblR e₁ e₂ hne (congrArg eB.symm hb) (eR.injective hl)
  -- 3. Injective old-vertex out-slots and in-slots
  obtain ⟨outSlot, houtSlot⟩ := exists_fiber_slot hU tailOld fun u => (hΔout u).trans hΔU
  obtain ⟨inSlot, hinSlot⟩ := exists_fiber_slot hU headOld fun u => (hΔin u).trans hΔU
  -- 4. Build `NetParams` and verify all bounds
  let P : NetParams := {
    V_old := V_old
    E_old := E_old
    tailOld := tailOld
    headOld := headOld
    hloop := hloop
    hB := hB
    hR := hR
    hU := hU
    hhB := hhB
    hhR := hhR
    hhU := hhU
    buck := buck
    lbl := lbl
    hlbl_tail := hlbl_tail
    hlbl_head := hlbl_head
    outSlot := outSlot
    inSlot := inSlot
    houtSlot_inj := houtSlot
    hinSlot_inj := hinSlot
  }
  have hΔlbl : ∀ j : CubePos hR, (Finset.univ.filter fun e : E_old => lbl e = j).card ≤ 2 ^ hB := by
    intro j
    have hinj : Set.InjOn (fun e : E_old => buck (tailOld e))
        (Finset.univ.filter fun e : E_old => lbl e = j) := by
      intro e₁ he₁ e₂ he₂ hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      by_contra hne
      exact hlbl_tail e₁ e₂ hne hb (he₁.trans he₂.symm)
    have hle := Finset.card_le_card_of_injOn (fun e : E_old => buck (tailOld e))
      (fun _ _ => Finset.mem_univ _) hinj
    simpa [CubePos] using hle
  refine ⟨P.toCircuitNetworkData, P.card_newVert, P.card_auxArc_le, ?_, ?_⟩
  · intro u
    have h1 : (Finset.univ.filter fun a : P.toCircuitNetworkData.E_aux =>
        P.toCircuitNetworkData.tailAux a = Sum.inl u).card +
      (Finset.univ.filter fun a : P.toCircuitNetworkData.E_aux =>
        P.toCircuitNetworkData.headAux a = Sum.inl u).card ≤
      2 * ((Finset.univ.filter fun e : E_old => tailOld e = u).card +
           (Finset.univ.filter fun e : E_old => headOld e = u).card) +
      4 * hU * 2 ^ hU := by
      refine le_trans (le_of_eq ?_) (le_trans (P.auxDeg_old_le u) (le_of_eq rfl))
      congr 1
    have h2 := hΔout u
    have h3 := hΔin u
    omega
  · intro x
    have h1 := P.auxDeg_new_le (Fintype.card V_old / 2 ^ hB + 1) hbuck (2 ^ hR) hbuck_out hbuck_in hΔlbl x
    refine le_trans (le_of_eq ?_) (le_trans h1 (le_of_eq rfl))
    congr 1

end TCC4.M6
