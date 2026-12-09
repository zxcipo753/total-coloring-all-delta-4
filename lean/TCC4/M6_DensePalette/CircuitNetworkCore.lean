module

public import TCC4.M6_DensePalette.FlowAndCube
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Lemma 5.3 Static Circuit Network Infrastructure (`CircuitNetworkCore`)

Defines the abstract `CircuitNetworkData` contract consumed by `PhysicalAbsorber.lean`, and
constructs the static auxiliary multigraph `T` and fixed list of circuits (`≤ 5` arcs each)
from bucket assignments, proper bucket edge-coloring, and old-vertex slot injections, proving
all static invariants (closedness, nodup, old-vertex visit discipline, congestion `≤ 5`,
and exact vertex/arc/degree bounds).
-/

namespace TCC4.M6

open scoped BigOperators

/-! ### 1. Abstract Output Structure for Lemma 5.3 -/

/-- The full static and dynamic specification of Lemma 5.3 (`lem:list`), parameterized by a
loopless directed multigraph `(V_old, E_old, tailOld, headOld)`. -/
structure CircuitNetworkData {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old]
    (tailOld headOld : E_old → V_old) where
  V_new : Type
  [finV_new : Fintype V_new]
  [decV_new : DecidableEq V_new]
  E_aux : Type
  [finE_aux : Fintype E_aux]
  [decE_aux : DecidableEq E_aux]
  tailAux : E_aux → V_old ⊕ V_new
  headAux : E_aux → V_old ⊕ V_new
  /-- Every auxiliary arc touches at least one new vertex. -/
  haux_new : ∀ a : E_aux, (∃ x, tailAux a = .inr x) ∨ (∃ x, headAux a = .inr x)
  Circ : Type
  [finCirc : Fintype Circ]
  [decCirc : DecidableEq Circ]
  circArcs : Circ → List (E_old ⊕ E_aux)
  hcirc_len_lo : ∀ f : Circ, 2 ≤ (circArcs f).length
  hcirc_len_hi : ∀ f : Circ, (circArcs f).length ≤ 5
  hcirc_nodup : ∀ f : Circ, (circArcs f).Nodup
  /-- Consecutive arcs (cyclically) share head = tail. -/
  hcirc_closed : ∀ (f : Circ) (i : Fin (circArcs f).length),
    let arcTail : E_old ⊕ E_aux → V_old ⊕ V_new
      | .inl e => .inl (tailOld e)
      | .inr a => tailAux a
    let arcHead : E_old ⊕ E_aux → V_old ⊕ V_new
      | .inl e => .inl (headOld e)
      | .inr a => headAux a
    let j : Fin (circArcs f).length :=
      ⟨(i.1 + 1) % (circArcs f).length, Nat.mod_lt _ (by have := hcirc_len_lo f; omega)⟩
    arcHead ((circArcs f)[i]) = arcTail ((circArcs f)[j])
  /-- Old-vertex visit discipline:
  - Old-arc circuits contain exactly one old arc (at index 0) and visit only its two endpoints
    (at indices 0 and 1).
  - All other circuits contain zero old arcs and visit at most one old vertex (at index 0). -/
  hcirc_old_visits : ∀ f : Circ,
    let arcTail : E_old ⊕ E_aux → V_old ⊕ V_new
      | .inl e => .inl (tailOld e)
      | .inr a => tailAux a
    (∃ e : E_old, (circArcs f).count (.inl e) = 1 ∧
      (∀ e' : E_old, .inl e' ∈ circArcs f → e' = e) ∧
      (∀ i : Fin (circArcs f).length, ∀ u : V_old,
        arcTail ((circArcs f)[i]) = .inl u →
        (i.1 = 0 ∧ u = tailOld e) ∨ (i.1 = 1 ∧ u = headOld e))) ∨
    ((∀ e : E_old, .inl e ∉ circArcs f) ∧
      ((∃ u₀ : V_old, ∀ i : Fin (circArcs f).length, ∀ u : V_old,
          arcTail ((circArcs f)[i]) = .inl u → i.1 = 0 ∧ u = u₀) ∨
       (∀ i : Fin (circArcs f).length, ∀ u : V_old, arcTail ((circArcs f)[i]) ≠ .inl u)))
  /-- Congestion bound: every auxiliary arc appears in at most `5` listed circuits. -/
  haux_cong : ∀ a : E_aux, (Finset.univ.filter fun f : Circ => .inr a ∈ circArcs f).card ≤ 5
  /-- Universal partition: every balanced selection `S ⊆ E_old` partitions `E_aux ⊔ S` into
  listed circuits. -/
  hpartition : ∀ S : Finset E_old,
    (∀ u : V_old,
      (S.filter fun e => tailOld e = u).card = (S.filter fun e => headOld e = u).card) →
    ∃ Sel : Finset Circ,
      (∀ a : E_aux, (Sel.filter fun f => .inr a ∈ circArcs f).card = 1) ∧
      (∀ e : E_old, (Sel.filter fun f => .inl e ∈ circArcs f).card = if e ∈ S then 1 else 0)

attribute [instance] CircuitNetworkData.finV_new CircuitNetworkData.decV_new
  CircuitNetworkData.finE_aux CircuitNetworkData.decE_aux
  CircuitNetworkData.finCirc CircuitNetworkData.decCirc

/-! ### 2. Concrete Layered Circuit Network Setup -/

/-- Static parameters and combinatorial inputs for constructing the circuit network. -/
structure NetParams where
  V_old : Type
  [finV_old : Fintype V_old]
  [decV_old : DecidableEq V_old]
  E_old : Type
  [finE_old : Fintype E_old]
  [decE_old : DecidableEq E_old]
  tailOld : E_old → V_old
  headOld : E_old → V_old
  hloop : ∀ e : E_old, tailOld e ≠ headOld e
  hB : ℕ
  hR : ℕ
  hU : ℕ
  hhB : 1 ≤ hB
  hhR : 1 ≤ hR
  hhU : 1 ≤ hU
  buck : V_old → CubePos hB
  lbl : E_old → CubePos hR
  hlbl_tail : ∀ e₁ e₂ : E_old, e₁ ≠ e₂ → buck (tailOld e₁) = buck (tailOld e₂) → lbl e₁ ≠ lbl e₂
  hlbl_head : ∀ e₁ e₂ : E_old, e₁ ≠ e₂ → buck (headOld e₁) = buck (headOld e₂) → lbl e₁ ≠ lbl e₂
  outSlot : E_old → CubePos hU
  inSlot : E_old → CubePos hU
  houtSlot_inj : ∀ e₁ e₂ : E_old, tailOld e₁ = tailOld e₂ → outSlot e₁ = outSlot e₂ → e₁ = e₂
  hinSlot_inj : ∀ e₁ e₂ : E_old, headOld e₁ = headOld e₂ → inSlot e₁ = inSlot e₂ → e₁ = e₂

attribute [instance] NetParams.finV_old NetParams.decV_old NetParams.finE_old NetParams.decE_old

instance instDecidableEqCubePos (h : ℕ) : DecidableEq (CubePos h) :=
  fun f g => decidable_of_iff (∀ i : Fin h, f i = g i) ⟨fun h' => funext h', fun h' i => congrFun h' i⟩

namespace NetParams

variable (P : NetParams)

/-- Primary columns: real labels (`false`) and padding labels (`true`). -/
abbrev PrimCol := Bool × CubePos P.hR

/-- Buffer columns: down-buffers (`false`) and up-buffers (`true`) per primary column. -/
abbrev BufCol := Bool × P.PrimCol

/-- All board columns (`6 * 2^hR`). -/
abbrev BoardCol := P.PrimCol ⊕ P.BufCol

/-- New vertices of `T`: buckets (`CubePos hB`) and board columns (`6 * 2^hR`). -/
abbrev NewVert := CubePos P.hB ⊕ P.BoardCol

/-- Canonical equivalence `BufCol ≃ CubePos (hR + 2)`. -/
def bufEquiv : P.BufCol ≃ CubePos (P.hR + 2) where
  toFun b := Fin.cons b.1 (Fin.cons b.2.1 b.2.2)
  invFun x := (x 0, (Fin.tail x 0, Fin.tail (Fin.tail x)))
  left_inv b := by rcases b with ⟨d, p, r⟩; simp [Fin.tail]
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [Fin.tail]
      · intro k; simp [Fin.tail]

/-- Number of sub-layers per macro-step: `2` (down + up primary moves) plus `2*(hR + 2)`
(buffer permutation restoration). -/
def subLen : ℕ := 2 + 2 * (P.hR + 2)

/-- Total number of board layers across all `2 * hB` macro-steps. -/
def boardLen : ℕ := 2 * P.hB * P.subLen

lemma subLen_ge : 8 ≤ P.subLen := by unfold subLen; have := P.hhR; omega

lemma boardLen_ge : 16 ≤ P.boardLen := by
  unfold boardLen
  have h1 := P.hhB
  have h2 := P.subLen_ge
  nlinarith

lemma oldPortLen_ge : 2 ≤ 2 * P.hU := by have := P.hhU; omega

/-- The macro-step index `s ∈ Fin (2 * hB)` of board layer `t : Fin boardLen`. -/
def layerMacro (t : Fin P.boardLen) : Fin (2 * P.hB) :=
  ⟨t.1 / P.subLen, by
    have hlt : t.1 < 2 * P.hB * P.subLen := t.isLt
    have hpos : 0 < P.subLen := by have := P.subLen_ge; omega
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩

/-- The sub-layer index `sub ∈ Fin subLen` of board layer `t : Fin boardLen`. -/
def layerSub (t : Fin P.boardLen) : Fin P.subLen :=
  ⟨t.1 % P.subLen, Nat.mod_lt t.1 (by have := P.subLen_ge; omega)⟩

/-- Construct a board layer index from `(s, sub)`. -/
def mkLayer (s : Fin (2 * P.hB)) (sub : Fin P.subLen) : Fin P.boardLen :=
  ⟨s.1 * P.subLen + sub.1, by
    have hs := s.isLt
    have hsub := sub.isLt
    have hpos : 0 < P.subLen := by have := P.subLen_ge; omega
    calc
      s.1 * P.subLen + sub.1 < s.1 * P.subLen + P.subLen := by omega
      _ = (s.1 + 1) * P.subLen := by ring
      _ ≤ 2 * P.hB * P.subLen := Nat.mul_le_mul_right _ hs⟩

lemma layerMacro_mkLayer (s : Fin (2 * P.hB)) (sub : Fin P.subLen) :
    P.layerMacro (P.mkLayer s sub) = s := by
  apply Fin.ext
  dsimp [layerMacro, mkLayer]
  have hpos : 0 < P.subLen := by have := P.subLen_ge; omega
  rw [Nat.mul_comm s.1 P.subLen, Nat.mul_add_div hpos, Nat.div_eq_of_lt sub.isLt, Nat.add_zero]

lemma layerSub_mkLayer (s : Fin (2 * P.hB)) (sub : Fin P.subLen) :
    P.layerSub (P.mkLayer s sub) = sub := by
  apply Fin.ext
  dsimp [layerSub, mkLayer]
  rw [Nat.mul_comm s.1 P.subLen, Nat.mul_add_mod, Nat.mod_eq_of_lt sub.isLt]

lemma mkLayer_layerMacro_layerSub (t : Fin P.boardLen) :
    P.mkLayer (P.layerMacro t) (P.layerSub t) = t := by
  apply Fin.ext
  dsimp [mkLayer, layerMacro, layerSub]
  have := Nat.div_add_mod t.1 P.subLen
  linarith

/-- Explicit auxiliary arc index type (7 clean constructors, zero Subtype filtering). -/
inductive AuxArc where
  | oldAux (e : P.E_old) (k : Fin 4) (dir : Bool)
  | padPort (x : CubePos P.hB) (j : CubePos P.hR) (dir : Bool)
  | oldMid (u : P.V_old) (t : Fin (2 * P.hU - 1)) (p : CubePos P.hU) (dir : Bool)
  | primMid (t : Fin (P.boardLen - 1)) (x : CubePos P.hB) (i : P.PrimCol) (dir : Bool)
  | bufStart (s : Fin (2 * P.hB)) (x : CubePos P.hB) (i : P.PrimCol)
  | bufEnd (s : Fin (2 * P.hB)) (x : CubePos P.hB) (i : P.PrimCol)
  | bufMid (s : Fin (2 * P.hB)) (sub : Fin (P.subLen - 1)) (x : CubePos P.hB)
      (b : P.BufCol) (dir : Bool)
  deriving DecidableEq

/-- Canonical Fintype equivalence for `AuxArc`. -/
def auxArcEquiv : P.AuxArc ≃
    ((P.E_old × Fin 4 × Bool) ⊕ (CubePos P.hB × CubePos P.hR × Bool)) ⊕
    ((P.V_old × Fin (2 * P.hU - 1) × CubePos P.hU × Bool) ⊕
     ((Fin (P.boardLen - 1) × CubePos P.hB × P.PrimCol × Bool) ⊕
      ((Fin (2 * P.hB) × CubePos P.hB × P.PrimCol) ⊕
       ((Fin (2 * P.hB) × CubePos P.hB × P.PrimCol) ⊕
        (Fin (2 * P.hB) × Fin (P.subLen - 1) × CubePos P.hB × P.BufCol × Bool))))) where
  toFun
    | .oldAux e k d => .inl (.inl (e, k, d))
    | .padPort x j d => .inl (.inr (x, j, d))
    | .oldMid u t p d => .inr (.inl (u, t, p, d))
    | .primMid t x i d => .inr (.inr (.inl (t, x, i, d)))
    | .bufStart s x i => .inr (.inr (.inr (.inl (s, x, i))))
    | .bufEnd s x i => .inr (.inr (.inr (.inr (.inl (s, x, i)))))
    | .bufMid s sub x b d => .inr (.inr (.inr (.inr (.inr (s, sub, x, b, d)))))
  invFun
    | .inl (.inl (e, k, d)) => .oldAux e k d
    | .inl (.inr (x, j, d)) => .padPort x j d
    | .inr (.inl (u, t, p, d)) => .oldMid u t p d
    | .inr (.inr (.inl (t, x, i, d))) => .primMid t x i d
    | .inr (.inr (.inr (.inl (s, x, i)))) => .bufStart s x i
    | .inr (.inr (.inr (.inr (.inl (s, x, i))))) => .bufEnd s x i
    | .inr (.inr (.inr (.inr (.inr (s, sub, x, b, d))))) => .bufMid s sub x b d
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _, _⟩ | (⟨_, _, _, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _, _, _⟩)))) <;> rfl

instance : Fintype P.AuxArc := Fintype.ofEquiv _ P.auxArcEquiv.symm

/-- Tail vertex of each auxiliary arc in `V_old ⊕ NewVert`. -/
def tailAux : P.AuxArc → P.V_old ⊕ P.NewVert
  | .oldAux e ⟨0, _⟩ false => .inl (P.headOld e)
  | .oldAux e ⟨0, _⟩ true => .inr (.inl (P.buck (P.headOld e)))
  | .oldAux e ⟨1, _⟩ false => .inr (.inl (P.buck (P.headOld e)))
  | .oldAux e ⟨1, _⟩ true => .inr (.inr (.inl (false, P.lbl e)))
  | .oldAux e ⟨2, _⟩ false => .inr (.inr (.inl (false, P.lbl e)))
  | .oldAux e ⟨2, _⟩ true => .inr (.inl (P.buck (P.tailOld e)))
  | .oldAux e ⟨3, _⟩ false => .inr (.inl (P.buck (P.tailOld e)))
  | .oldAux e ⟨3, _⟩ true => .inl (P.tailOld e)
  | .padPort x _ false => .inr (.inl x)
  | .padPort _ j true => .inr (.inr (.inl (true, j)))
  | .oldMid u _ _ false => .inl u
  | .oldMid u _ _ true => .inr (.inl (P.buck u))
  | .primMid _ x _ false => .inr (.inl x)
  | .primMid _ _ i true => .inr (.inr (.inl i))
  | .bufStart _ x _ => .inr (.inl x)
  | .bufEnd s x i => .inr (.inr (.inr (!(x (cubeCoord P.hB s)), i)))
  | .bufMid _ _ x _ false => .inr (.inl x)
  | .bufMid _ _ _ b true => .inr (.inr (.inr b))

/-- Head vertex of each auxiliary arc in `V_old ⊕ NewVert`. -/
def headAux : P.AuxArc → P.V_old ⊕ P.NewVert
  | .oldAux e ⟨0, _⟩ false => .inr (.inl (P.buck (P.headOld e)))
  | .oldAux e ⟨0, _⟩ true => .inl (P.headOld e)
  | .oldAux e ⟨1, _⟩ false => .inr (.inr (.inl (false, P.lbl e)))
  | .oldAux e ⟨1, _⟩ true => .inr (.inl (P.buck (P.headOld e)))
  | .oldAux e ⟨2, _⟩ false => .inr (.inl (P.buck (P.tailOld e)))
  | .oldAux e ⟨2, _⟩ true => .inr (.inr (.inl (false, P.lbl e)))
  | .oldAux e ⟨3, _⟩ false => .inl (P.tailOld e)
  | .oldAux e ⟨3, _⟩ true => .inr (.inl (P.buck (P.tailOld e)))
  | .padPort _ j false => .inr (.inr (.inl (true, j)))
  | .padPort x _ true => .inr (.inl x)
  | .oldMid u _ _ false => .inr (.inl (P.buck u))
  | .oldMid u _ _ true => .inl u
  | .primMid _ _ i false => .inr (.inr (.inl i))
  | .primMid _ x _ true => .inr (.inl x)
  | .bufStart s x i => .inr (.inr (.inr (!(x (cubeCoord P.hB s)), i)))
  | .bufEnd _ x _ => .inr (.inl x)
  | .bufMid _ _ _ b false => .inr (.inr (.inr b))
  | .bufMid _ _ x _ true => .inr (.inl x)

lemma haux_new (a : P.AuxArc) :
    (∃ x, P.tailAux a = .inr x) ∨ (∃ x, P.headAux a = .inr x) := by
  cases a with
  | oldAux e k d =>
    fin_cases k <;> cases d <;> simp [tailAux, headAux]
  | padPort x j d => cases d <;> simp [tailAux, headAux]
  | oldMid u t p d => cases d <;> simp [tailAux, headAux]
  | primMid t x i d => cases d <;> simp [tailAux, headAux]
  | bufStart s x i => simp [tailAux]
  | bufEnd s x i => simp [headAux]
  | bufMid s sub x b d => cases d <;> simp [tailAux, headAux]

/-! ### 3. Boundary Port Lookup Functions (Old-Vertex Router & Board Switchboard) -/

/-- Forward arc `u → buck u` entering layer `s` at position `p` of `u`'s router, if present. -/
noncomputable def oldRouterIn (u : P.V_old) (s : Fin (2 * P.hU)) (p : CubePos P.hU) :
    Option P.AuxArc := by
  classical
  exact if hs : s.1 = 0 then
    if h : ∃ e : P.E_old, P.tailOld e = u ∧ P.outSlot e = p then
      some (.oldAux (Classical.choose h) ⟨3, by omega⟩ true)
    else none
  else
    some (.oldMid u ⟨s.1 - 1, by omega⟩ p false)

/-- Backward arc `buck u → u` exiting layer `s` at position `p` of `u`'s router, if present. -/
noncomputable def oldRouterOut (u : P.V_old) (s : Fin (2 * P.hU)) (p : CubePos P.hU) :
    Option P.AuxArc := by
  classical
  exact if hs : s.1 + 1 = 2 * P.hU then
    if h : ∃ e : P.E_old, P.headOld e = u ∧ P.inSlot e = p then
      some (.oldAux (Classical.choose h) ⟨0, by omega⟩ true)
    else none
  else
    some (.oldMid u ⟨s.1, by omega⟩ p true)

lemma oldRouterIn_endpoints {u : P.V_old} {s : Fin (2 * P.hU)} {p : CubePos P.hU} {a : P.AuxArc}
    (h : P.oldRouterIn u s p = some a) :
    P.tailAux a = .inl u ∧ P.headAux a = .inr (.inl (P.buck u)) := by
  classical
  unfold oldRouterIn at h
  by_cases hs : s.1 = 0
  · rw [dite_eq_left hs] at h
    by_cases hex : ∃ e : P.E_old, P.tailOld e = u ∧ P.outSlot e = p
    · rw [dite_eq_left hex] at h
      injection h with ha
      subst ha
      have hspec := Classical.choose_spec hex
      simp [tailAux, headAux, hspec.1]
    · rw [dite_eq_right hex] at h; cases h
  · rw [dite_eq_right hs] at h
    injection h with ha; subst ha
    simp [tailAux, headAux]

lemma oldRouterOut_endpoints {u : P.V_old} {s : Fin (2 * P.hU)} {p : CubePos P.hU} {a : P.AuxArc}
    (h : P.oldRouterOut u s p = some a) :
    P.tailAux a = .inr (.inl (P.buck u)) ∧ P.headAux a = .inl u := by
  classical
  unfold oldRouterOut at h
  by_cases hs : s.1 + 1 = 2 * P.hU
  · rw [dite_eq_left hs] at h
    by_cases hex : ∃ e : P.E_old, P.headOld e = u ∧ P.inSlot e = p
    · rw [dite_eq_left hex] at h
      injection h with ha
      subst ha
      have hspec := Classical.choose_spec hex
      simp [tailAux, headAux, hspec.1]
    · rw [dite_eq_right hex] at h; cases h
  · rw [dite_eq_right hs] at h
    injection h with ha; subst ha
    simp [tailAux, headAux]

/-- Forward arc `x → col` entering board layer `t` at `(x, col)`, if present. -/
noncomputable def boardIn (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol) :
    Option P.AuxArc := by
  classical
  exact match col with
  | .inl (.false, j) =>
    if ht : t.1 = 0 then
      if h : ∃ e : P.E_old, P.buck (P.tailOld e) = x ∧ P.lbl e = j then
        some (.oldAux (Classical.choose h) ⟨2, by omega⟩ true)
      else none
    else
      some (.primMid ⟨t.1 - 1, by omega⟩ x (false, j) false)
  | .inl (.true, j) =>
    if ht : t.1 = 0 then some (.padPort x j false)
    else some (.primMid ⟨t.1 - 1, by omega⟩ x (true, j) false)
  | .inr (d, i) =>
    let s := P.layerMacro t
    let sub := P.layerSub t
    if hsub : sub.1 = 0 then
      if d = !(x (cubeCoord P.hB s)) then some (.bufStart s x i) else none
    else
      some (.bufMid s ⟨sub.1 - 1, by omega⟩ x (d, i) false)

/-- Backward arc `col → x` exiting board layer `t` at `(x, col)`, if present. -/
noncomputable def boardOut (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol) :
    Option P.AuxArc := by
  classical
  exact match col with
  | .inl (.false, j) =>
    if ht : t.1 + 1 = P.boardLen then
      if h : ∃ e : P.E_old, P.buck (P.headOld e) = x ∧ P.lbl e = j then
        some (.oldAux (Classical.choose h) ⟨1, by omega⟩ true)
      else none
    else
      some (.primMid ⟨t.1, by omega⟩ x (false, j) true)
  | .inl (.true, j) =>
    if ht : t.1 + 1 = P.boardLen then some (.padPort x j true)
    else some (.primMid ⟨t.1, by omega⟩ x (true, j) true)
  | .inr (d, i) =>
    let s := P.layerMacro t
    let sub := P.layerSub t
    if hsub : sub.1 + 1 = P.subLen then
      if d = !(x (cubeCoord P.hB s)) then some (.bufEnd s x i) else none
    else
      some (.bufMid s ⟨sub.1, by omega⟩ x (d, i) true)

lemma boardIn_endpoints {t : Fin P.boardLen} {x : CubePos P.hB} {col : P.BoardCol} {a : P.AuxArc}
    (h : P.boardIn t x col = some a) :
    P.tailAux a = .inr (.inl x) ∧ P.headAux a = .inr (.inr col) := by
  classical
  unfold boardIn at h
  rcases col with ⟨b, j⟩ | ⟨d, i⟩
  · cases b <;> dsimp only at h
    · by_cases ht : t.1 = 0
      · rw [dite_eq_left ht] at h
        by_cases hex : ∃ e : P.E_old, P.buck (P.tailOld e) = x ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h
          injection h with ha; subst ha
          have hspec := Classical.choose_spec hex
          simp [tailAux, headAux, hspec.1, hspec.2]
        · rw [dite_eq_right hex] at h; cases h
      · rw [dite_eq_right ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
    · by_cases ht : t.1 = 0
      · rw [dite_eq_left ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
      · rw [dite_eq_right ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
  · dsimp only at h
    by_cases hsub : (P.layerSub t).1 = 0
    · rw [dite_eq_left hsub] at h
      by_cases hd : d = !(x (cubeCoord P.hB (P.layerMacro t)))
      · rw [ite_eq_left hd] at h; injection h with ha; subst ha
        simp [tailAux, headAux, hd]
      · rw [ite_eq_right hd] at h; cases h
    · rw [dite_eq_right hsub] at h; injection h with ha; subst ha; simp [tailAux, headAux]

lemma boardOut_endpoints {t : Fin P.boardLen} {x : CubePos P.hB} {col : P.BoardCol} {a : P.AuxArc}
    (h : P.boardOut t x col = some a) :
    P.tailAux a = .inr (.inr col) ∧ P.headAux a = .inr (.inl x) := by
  classical
  unfold boardOut at h
  rcases col with ⟨b, j⟩ | ⟨d, i⟩
  · cases b <;> dsimp only at h
    · by_cases ht : t.1 + 1 = P.boardLen
      · rw [dite_eq_left ht] at h
        by_cases hex : ∃ e : P.E_old, P.buck (P.headOld e) = x ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h
          injection h with ha; subst ha
          have hspec := Classical.choose_spec hex
          simp [tailAux, headAux, hspec.1, hspec.2]
        · rw [dite_eq_right hex] at h; cases h
      · rw [dite_eq_right ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
    · by_cases ht : t.1 + 1 = P.boardLen
      · rw [dite_eq_left ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
      · rw [dite_eq_right ht] at h; injection h with ha; subst ha; simp [tailAux, headAux]
  · dsimp only at h
    by_cases hsub : (P.layerSub t).1 + 1 = P.subLen
    · rw [dite_eq_left hsub] at h
      by_cases hd : d = !(x (cubeCoord P.hB (P.layerMacro t)))
      · rw [ite_eq_left hd] at h; injection h with ha; subst ha
        simp [tailAux, headAux, hd]
      · rw [ite_eq_right hd] at h; cases h
    · rw [dite_eq_right hsub] at h; injection h with ha; subst ha; simp [tailAux, headAux]

/-- Scheduled column partner in board layer `t`:
- `sub = 0`: pairs `inl i ↔ inr (false, i)` (down-buffer),
- `sub = 1`: pairs `inl i ↔ inr (true, i)` (up-buffer),
- `sub = 2 + k`: pairs buffer `inr b ↔ inr (bufEquiv.symm (flipBit (cubeCoord (hR + 2) k) (bufEquiv b)))`.
Returns `none` for stationary-only columns. -/
def boardColPartner (t : Fin P.boardLen) (col : P.BoardCol) : Option P.BoardCol :=
  let sub := P.layerSub t
  if h0 : sub.1 = 0 then
    match col with
    | .inl i => some (.inr (false, i))
    | .inr (false, i) => some (.inl i)
    | .inr (true, _) => none
  else if h1 : sub.1 = 1 then
    match col with
    | .inl i => some (.inr (true, i))
    | .inr (true, i) => some (.inl i)
    | .inr (false, _) => none
  else
    let k : Fin (2 * (P.hR + 2)) := ⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩
    match col with
    | .inl _ => none
    | .inr b => some (.inr (P.bufEquiv.symm (flipBit (cubeCoord (P.hR + 2) k) (P.bufEquiv b))))

/-- Canonical "first column" selector for a scheduled column pair in layer `t` so each square
pair `(col₁, col₂)` is indexed once. -/
def isPrimaryColSide (t : Fin P.boardLen) (col : P.BoardCol) : Bool :=
  let sub := P.layerSub t
  if h0 : sub.1 = 0 then
    match col with | .inl _ => true | .inr _ => false
  else if h1 : sub.1 = 1 then
    match col with | .inl _ => true | .inr _ => false
  else
    let k : Fin (2 * (P.hR + 2)) := ⟨sub.1 - 2, by have := sub.isLt; unfold subLen at this; omega⟩
    match col with
    | .inl _ => false
    | .inr b => !(P.bufEquiv b (cubeCoord (P.hR + 2) k))

lemma boardColPartner_ne {t : Fin P.boardLen} {col col' : P.BoardCol}
    (h : P.boardColPartner t col = some col') : col ≠ col' := by
  unfold boardColPartner at h
  dsimp only at h
  by_cases h0 : (P.layerSub t).1 = 0
  · rw [dite_eq_left h0] at h
    rcases col with i | ⟨d, i⟩
    · injection h with hc; subst hc; simp
    · cases d
      · injection h with hc; subst hc; simp
      · cases h
  · rw [dite_eq_right h0] at h
    by_cases h1 : (P.layerSub t).1 = 1
    · rw [dite_eq_left h1] at h
      rcases col with i | ⟨d, i⟩
      · injection h with hc; subst hc; simp
      · cases d
        · cases h
        · injection h with hc; subst hc; simp
    · rw [dite_eq_right h1] at h
      rcases col with _ | b
      · cases h
      · injection h with hc; subst hc
        intro heq
        injection heq with hb
        have h2 := congrArg P.bufEquiv hb
        rw [P.bufEquiv.apply_symm_apply] at h2
        exact flipBit_ne _ _ h2.symm

/-! ### 4. Listed Circuit Index Type and Exact Arc Lists -/

/-- All prospective circuits in `D* ∪ T` (using a `CircRaw` index filtered to valid
non-empty boundary ports). -/
inductive CircRaw where
  | oldFive (e : P.E_old)
  | oldDigon (e : P.E_old) (k : Fin 4)
  | padDigon (x : CubePos P.hB) (j : CubePos P.hR)
  | oldMidDigon (u : P.V_old) (t : Fin (2 * P.hU - 1)) (p : CubePos P.hU)
  | oldTrans (u : P.V_old) (s : Fin (2 * P.hU)) (p : CubePos P.hU) (doSwap : Bool)
  | primMidDigon (t : Fin (P.boardLen - 1)) (x : CubePos P.hB) (i : P.PrimCol)
  | bufMidDigon (s : Fin (2 * P.hB)) (sub : Fin (P.subLen - 1)) (x : CubePos P.hB) (b : P.BufCol)
  | boardStay (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol)
  | boardSquare (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol) (diag : Bool)
  deriving DecidableEq

/-- Canonical Fintype equivalence for `CircRaw`. -/
def circRawEquiv : P.CircRaw ≃
    ((P.E_old ⊕ (P.E_old × Fin 4)) ⊕
     ((CubePos P.hB × CubePos P.hR) ⊕
      (P.V_old × Fin (2 * P.hU - 1) × CubePos P.hU))) ⊕
    ((P.V_old × Fin (2 * P.hU) × CubePos P.hU × Bool) ⊕
     ((Fin (P.boardLen - 1) × CubePos P.hB × P.PrimCol) ⊕
      ((Fin (2 * P.hB) × Fin (P.subLen - 1) × CubePos P.hB × P.BufCol) ⊕
       ((Fin P.boardLen × CubePos P.hB × P.BoardCol) ⊕
        (Fin P.boardLen × CubePos P.hB × P.BoardCol × Bool))))) where
  toFun
    | .oldFive e => .inl (.inl (.inl e))
    | .oldDigon e k => .inl (.inl (.inr (e, k)))
    | .padDigon x j => .inl (.inr (.inl (x, j)))
    | .oldMidDigon u t p => .inl (.inr (.inr (u, t, p)))
    | .oldTrans u s p sw => .inr (.inl (u, s, p, sw))
    | .primMidDigon t x i => .inr (.inr (.inl (t, x, i)))
    | .bufMidDigon s sub x b => .inr (.inr (.inr (.inl (s, sub, x, b))))
    | .boardStay t x col => .inr (.inr (.inr (.inr (.inl (t, x, col)))))
    | .boardSquare t x col d => .inr (.inr (.inr (.inr (.inr (t, x, col, d)))))
  invFun
    | .inl (.inl (.inl e)) => .oldFive e
    | .inl (.inl (.inr (e, k))) => .oldDigon e k
    | .inl (.inr (.inl (x, j))) => .padDigon x j
    | .inl (.inr (.inr (u, t, p))) => .oldMidDigon u t p
    | .inr (.inl (u, s, p, sw)) => .oldTrans u s p sw
    | .inr (.inr (.inl (t, x, i))) => .primMidDigon t x i
    | .inr (.inr (.inr (.inl (s, sub, x, b)))) => .bufMidDigon s sub x b
    | .inr (.inr (.inr (.inr (.inl (t, x, col))))) => .boardStay t x col
    | .inr (.inr (.inr (.inr (.inr (t, x, col, d))))) => .boardSquare t x col d
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with ((_ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _, _⟩)) |
      (⟨_, _, _, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _, _⟩)))) <;> rfl

instance : Fintype P.CircRaw := Fintype.ofEquiv _ P.circRawEquiv.symm

/-- Raw arc list (`Option (List (E_old ⊕ AuxArc))`): `none` when a boundary port is absent
or a square index is non-canonical. -/
noncomputable def rawCircArcs : P.CircRaw → Option (List (P.E_old ⊕ P.AuxArc))
  | .oldFive e =>
    some [.inl e,
          .inr (.oldAux e ⟨0, by omega⟩ false),
          .inr (.oldAux e ⟨1, by omega⟩ false),
          .inr (.oldAux e ⟨2, by omega⟩ false),
          .inr (.oldAux e ⟨3, by omega⟩ false)]
  | .oldDigon e k =>
    match k with
    | ⟨0, _⟩ => some [.inr (.oldAux e ⟨0, by omega⟩ false), .inr (.oldAux e ⟨0, by omega⟩ true)]
    | ⟨1, _⟩ => some [.inr (.oldAux e ⟨1, by omega⟩ false), .inr (.oldAux e ⟨1, by omega⟩ true)]
    | ⟨2, _⟩ => some [.inr (.oldAux e ⟨2, by omega⟩ false), .inr (.oldAux e ⟨2, by omega⟩ true)]
    | ⟨3, _⟩ => some [.inr (.oldAux e ⟨3, by omega⟩ true), .inr (.oldAux e ⟨3, by omega⟩ false)]
  | .padDigon x j =>
    some [.inr (.padPort x j false), .inr (.padPort x j true)]
  | .oldMidDigon u t p =>
    some [.inr (.oldMid u t p false), .inr (.oldMid u t p true)]
  | .oldTrans u s p doSwap =>
    let q := if doSwap then flipBit (cubeCoord P.hU s) p else p
    match P.oldRouterIn u s p, P.oldRouterOut u s q with
    | some a1, some a2 => some [.inr a1, .inr a2]
    | _, _ => none
  | .primMidDigon t x i =>
    some [.inr (.primMid t x i false), .inr (.primMid t x i true)]
  | .bufMidDigon s sub x b =>
    some [.inr (.bufMid s sub x b false), .inr (.bufMid s sub x b true)]
  | .boardStay t x col =>
    match P.boardIn t x col, P.boardOut t x col with
    | some a1, some a2 => some [.inr a1, .inr a2]
    | _, _ => none
  | .boardSquare t x col diag =>
    let c := cubeCoord P.hB (P.layerMacro t)
    if x c = false ∧ P.isPrimaryColSide t col = true then
      match P.boardColPartner t col with
      | none => none
      | some col' =>
        let y := flipBit c x
        if diag = false then
          match P.boardIn t x col, P.boardOut t y col, P.boardIn t y col', P.boardOut t x col' with
          | some a1, some a2, some a3, some a4 => some [.inr a1, .inr a2, .inr a3, .inr a4]
          | _, _, _, _ => none
        else
          match P.boardIn t y col, P.boardOut t x col, P.boardIn t x col', P.boardOut t y col' with
          | some a1, some a2, some a3, some a4 => some [.inr a1, .inr a2, .inr a3, .inr a4]
          | _, _, _, _ => none
    else none

/-- Valid listed circuits: those `CircRaw` entries with `rawCircArcs f ≠ none`. -/
noncomputable abbrev ValidCirc := {f : P.CircRaw // (P.rawCircArcs f).isSome}

/-- Arc list of a valid listed circuit. -/
noncomputable def validCircArcs (f : P.ValidCirc) : List (P.E_old ⊕ P.AuxArc) :=
  (P.rawCircArcs f.1).get f.2

lemma validCircArcs_eq_of_some {f : P.ValidCirc} {L : List (P.E_old ⊕ P.AuxArc)}
    (h : P.rawCircArcs f.1 = some L) : P.validCircArcs f = L := by
  simp only [validCircArcs, h, Option.get_some]

lemma validCirc_len_bounds (f : P.ValidCirc) :
    2 ≤ (P.validCircArcs f).length ∧ (P.validCircArcs f).length ≤ 5 := by
  rcases f with ⟨raw, hsome⟩
  have hget : ∃ L, P.rawCircArcs raw = some L := Option.isSome_iff_exists.1 hsome
  rcases hget with ⟨L, hL⟩
  rw [validCircArcs_eq_of_some P hL]
  cases raw with
  | oldFive e => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldDigon e k =>
    fin_cases k <;> (simp [rawCircArcs] at hL; rw [← hL]; simp)
  | padDigon x j => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldMidDigon u t p => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldTrans u s p sw =>
    dsimp [rawCircArcs] at hL
    cases h1 : P.oldRouterIn u s p <;> cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) <;>
      simp [h1, h2] at hL
    rw [← hL]; simp
  | primMidDigon t x i => simp [rawCircArcs] at hL; rw [← hL]; simp
  | bufMidDigon s sub x b => simp [rawCircArcs] at hL; rw [← hL]; simp
  | boardStay t x col =>
    dsimp [rawCircArcs] at hL
    cases h1 : P.boardIn t x col <;> cases h2 : P.boardOut t x col <;> simp [h1, h2] at hL
    rw [← hL]; simp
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
          cases h1 : P.boardIn t x col <;> cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col <;>
          cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' <;> cases h4 : P.boardOut t x col' <;>
            simp [h1, h2, h3, h4] at hL
          rw [← hL]; simp
        · simp only [Bool.true_eq_false, ↓reduceIte] at hL
          cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col <;> cases h2 : P.boardOut t x col <;>
          cases h3 : P.boardIn t x col' <;> cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' <;>
            simp [h1, h2, h3, h4] at hL
          rw [← hL]; simp
    · rw [ite_eq_right hcond] at hL; cases hL

/-- Helper: `boardIn` and `boardOut` never return the same auxiliary arc. -/
lemma boardIn_ne_boardOut {t₁ t₂ : Fin P.boardLen} {x₁ x₂ : CubePos P.hB}
    {col₁ col₂ : P.BoardCol} {a : P.AuxArc}
    (h1 : P.boardIn t₁ x₁ col₁ = some a) (h2 : P.boardOut t₂ x₂ col₂ = some a) : False := by
  have he1 := P.boardIn_endpoints h1
  have he2 := P.boardOut_endpoints h2
  rw [he1.1] at he2
  cases he2.1

/-- Helper: `oldRouterIn` and `oldRouterOut` never return the same auxiliary arc. -/
lemma oldRouterIn_ne_oldRouterOut {u₁ u₂ : P.V_old} {s₁ s₂ : Fin (2 * P.hU)}
    {p₁ p₂ : CubePos P.hU} {a : P.AuxArc}
    (h1 : P.oldRouterIn u₁ s₁ p₁ = some a) (h2 : P.oldRouterOut u₂ s₂ p₂ = some a) : False := by
  have he1 := P.oldRouterIn_endpoints h1
  have he2 := P.oldRouterOut_endpoints h2
  rw [he1.1] at he2
  cases he2.1

lemma validCirc_nodup (f : P.ValidCirc) : (P.validCircArcs f).Nodup := by
  rcases f with ⟨raw, hsome⟩
  rcases Option.isSome_iff_exists.1 hsome with ⟨L, hL⟩
  rw [validCircArcs_eq_of_some P hL]
  cases raw with
  | oldFive e => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldDigon e k =>
    fin_cases k <;> (simp [rawCircArcs] at hL; rw [← hL]; simp)
  | padDigon x j => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldMidDigon u t p => simp [rawCircArcs] at hL; rw [← hL]; simp
  | oldTrans u s p sw =>
    dsimp [rawCircArcs] at hL
    cases h1 : P.oldRouterIn u s p with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; rw [← hL]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true, Sum.inr.injEq]
        intro heq; subst heq; exact P.oldRouterIn_ne_oldRouterOut h1 h2
  | primMidDigon t x i => simp [rawCircArcs] at hL; rw [← hL]; simp
  | bufMidDigon s sub x b => simp [rawCircArcs] at hL; rw [← hL]; simp
  | boardStay t x col =>
    dsimp [rawCircArcs] at hL
    cases h1 : P.boardIn t x col with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.boardOut t x col with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; rw [← hL]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true, Sum.inr.injEq]
        intro heq; subst heq; exact P.boardIn_ne_boardOut h1 h2
  | boardSquare t x col d =>
    dsimp [rawCircArcs] at hL
    by_cases hcond : x (cubeCoord P.hB (P.layerMacro t)) = false ∧ P.isPrimaryColSide t col = true
    · rw [ite_eq_left hcond] at hL
      cases hp : P.boardColPartner t col with
      | none => simp [hp] at hL
      | some col' =>
        have hcol_ne : col ≠ col' := P.boardColPartner_ne hp
        simp only [hp] at hL
        cases d
        · simp only [↓reduceIte] at hL
          cases h1 : P.boardIn t x col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t x col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; rw [← hL]
                  have he1 := P.boardIn_endpoints h1
                  have he2 := P.boardOut_endpoints h2
                  have he3 := P.boardIn_endpoints h3
                  have he4 := P.boardOut_endpoints h4
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_false_eq_true, List.nodup_nil, and_true, Sum.inr.injEq, not_or]
                  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
                  · intro h; subst h; exact P.boardIn_ne_boardOut h1 h2
                  · intro h; subst h; rw [he1.2] at he3; exact hcol_ne (by injection he3.2 with h'; injection h')
                  · intro h; subst h; exact P.boardIn_ne_boardOut h1 h4
                  · intro h; subst h; exact P.boardIn_ne_boardOut h3 h2
                  · intro h; subst h; rw [he2.1] at he4; exact hcol_ne (by injection he4.1 with h'; injection h')
                  · intro h; subst h; exact P.boardIn_ne_boardOut h3 h4
        · simp only [Bool.true_eq_false, ↓reduceIte] at hL
          cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t x col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t x col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; rw [← hL]
                  have he1 := P.boardIn_endpoints h1
                  have he2 := P.boardOut_endpoints h2
                  have he3 := P.boardIn_endpoints h3
                  have he4 := P.boardOut_endpoints h4
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_false_eq_true, List.nodup_nil, and_true, Sum.inr.injEq, not_or]
                  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
                  · intro h; subst h; exact P.boardIn_ne_boardOut h1 h2
                  · intro h; subst h; rw [he1.2] at he3; exact hcol_ne (by injection he3.2 with h'; injection h')
                  · intro h; subst h; exact P.boardIn_ne_boardOut h1 h4
                  · intro h; subst h; exact P.boardIn_ne_boardOut h3 h2
                  · intro h; subst h; rw [he2.1] at he4; exact hcol_ne (by injection he4.1 with h'; injection h')
                  · intro h; subst h; exact P.boardIn_ne_boardOut h3 h4
    · rw [ite_eq_right hcond] at hL; cases hL

/-- Helper: cyclic closedness of a 2-arc digon `[a1, a2]`. -/
private lemma closed_two {α β : Type*} (t h : α → β) (a1 a2 : α)
    (h12 : h a1 = t a2) (h21 : h a2 = t a1) (i : Fin 2) :
    h ([a1, a2][i]) = t ([a1, a2][(i.1 + 1) % 2]'(by simp; omega)) := by
  fin_cases i
  · exact h12
  · exact h21

/-- Helper: cyclic closedness of a 4-arc square `[a1, a2, a3, a4]`. -/
private lemma closed_four {α β : Type*} (t h : α → β) (a1 a2 a3 a4 : α)
    (h12 : h a1 = t a2) (h23 : h a2 = t a3) (h34 : h a3 = t a4) (h41 : h a4 = t a1)
    (i : Fin 4) :
    h ([a1, a2, a3, a4][i]) = t ([a1, a2, a3, a4][(i.1 + 1) % 4]'(by simp; omega)) := by
  fin_cases i
  · exact h12
  · exact h23
  · exact h34
  · exact h41

/-- Helper: cyclic closedness of a 5-arc circuit `[a1, a2, a3, a4, a5]`. -/
private lemma closed_five {α β : Type*} (t h : α → β) (a1 a2 a3 a4 a5 : α)
    (h12 : h a1 = t a2) (h23 : h a2 = t a3) (h34 : h a3 = t a4) (h45 : h a4 = t a5)
    (h51 : h a5 = t a1) (i : Fin 5) :
    h ([a1, a2, a3, a4, a5][i]) = t ([a1, a2, a3, a4, a5][(i.1 + 1) % 5]'(by simp; omega)) := by
  fin_cases i
  · exact h12
  · exact h23
  · exact h34
  · exact h45
  · exact h51

lemma validCirc_closed (f : P.ValidCirc) (i : Fin (P.validCircArcs f).length) :
    let arcTail : P.E_old ⊕ P.AuxArc → P.V_old ⊕ P.NewVert
      | .inl e => .inl (P.tailOld e)
      | .inr a => P.tailAux a
    let arcHead : P.E_old ⊕ P.AuxArc → P.V_old ⊕ P.NewVert
      | .inl e => .inl (P.headOld e)
      | .inr a => P.headAux a
    let j : Fin (P.validCircArcs f).length :=
      ⟨(i.1 + 1) % (P.validCircArcs f).length, Nat.mod_lt _ (by have := (P.validCirc_len_bounds f).1; omega)⟩
    arcHead ((P.validCircArcs f)[i]) = arcTail ((P.validCircArcs f)[j]) := by
  intro arcTail arcHead j
  rcases f with ⟨raw, hsome⟩
  rcases Option.isSome_iff_exists.1 hsome with ⟨L, hL⟩
  have heqL : P.validCircArcs ⟨raw, hsome⟩ = L := P.validCircArcs_eq_of_some hL
  have hLpos : 0 < L.length := by
    have := (P.validCirc_len_bounds ⟨raw, hsome⟩).1; rw [heqL] at this; omega
  have hclosed_L : ∀ (k : Fin L.length),
      arcHead (L[k]) = arcTail (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ hLpos)) := by
    intro k
    cases raw with
    | oldFive e =>
      simp [rawCircArcs] at hL; subst hL
      exact closed_five arcTail arcHead _ _ _ _ _ rfl rfl rfl rfl rfl k
    | oldDigon e m =>
      fin_cases m <;> (simp [rawCircArcs] at hL; subst hL; exact closed_two arcTail arcHead _ _ rfl rfl k)
    | padDigon x m =>
      simp [rawCircArcs] at hL; subst hL; exact closed_two arcTail arcHead _ _ rfl rfl k
    | oldMidDigon u t p =>
      simp [rawCircArcs] at hL; subst hL; exact closed_two arcTail arcHead _ _ rfl rfl k
    | oldTrans u s p sw =>
      dsimp [rawCircArcs] at hL
      cases h1 : P.oldRouterIn u s p with
      | none => simp [h1] at hL
      | some a1 =>
        cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
        | none => simp [h1, h2] at hL
        | some a2 =>
          simp [h1, h2] at hL; subst hL
          have he1 := P.oldRouterIn_endpoints h1
          have he2 := P.oldRouterOut_endpoints h2
          exact closed_two arcTail arcHead (.inr a1) (.inr a2) (he1.2.trans he2.1.symm) (he2.2.trans he1.1.symm) k
    | primMidDigon t x m =>
      simp [rawCircArcs] at hL; subst hL; exact closed_two arcTail arcHead _ _ rfl rfl k
    | bufMidDigon s sub x b =>
      simp [rawCircArcs] at hL; subst hL; exact closed_two arcTail arcHead _ _ rfl rfl k
    | boardStay t x col =>
      dsimp [rawCircArcs] at hL
      cases h1 : P.boardIn t x col with
      | none => simp [h1] at hL
      | some a1 =>
        cases h2 : P.boardOut t x col with
        | none => simp [h1, h2] at hL
        | some a2 =>
          simp [h1, h2] at hL; subst hL
          have he1 := P.boardIn_endpoints h1
          have he2 := P.boardOut_endpoints h2
          exact closed_two arcTail arcHead (.inr a1) (.inr a2) (he1.2.trans he2.1.symm) (he2.2.trans he1.1.symm) k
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
            cases h1 : P.boardIn t x col with
            | none => simp [h1] at hL
            | some a1 =>
              cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
              | none => simp [h1, h2] at hL
              | some a2 =>
                cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                | none => simp [h1, h2, h3] at hL
                | some a3 =>
                  cases h4 : P.boardOut t x col' with
                  | none => simp [h1, h2, h3, h4] at hL
                  | some a4 =>
                    simp [h1, h2, h3, h4] at hL; subst hL
                    have he1 := P.boardIn_endpoints h1
                    have he2 := P.boardOut_endpoints h2
                    have he3 := P.boardIn_endpoints h3
                    have he4 := P.boardOut_endpoints h4
                    exact closed_four arcTail arcHead (.inr a1) (.inr a2) (.inr a3) (.inr a4)
                      (he1.2.trans he2.1.symm) (he2.2.trans he3.1.symm)
                      (he3.2.trans he4.1.symm) (he4.2.trans he1.1.symm) k
          · simp only [Bool.true_eq_false, ↓reduceIte] at hL
            cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
            | none => simp [h1] at hL
            | some a1 =>
              cases h2 : P.boardOut t x col with
              | none => simp [h1, h2] at hL
              | some a2 =>
                cases h3 : P.boardIn t x col' with
                | none => simp [h1, h2, h3] at hL
                | some a3 =>
                  cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                  | none => simp [h1, h2, h3, h4] at hL
                  | some a4 =>
                    simp [h1, h2, h3, h4] at hL; subst hL
                    have he1 := P.boardIn_endpoints h1
                    have he2 := P.boardOut_endpoints h2
                    have he3 := P.boardIn_endpoints h3
                    have he4 := P.boardOut_endpoints h4
                    exact closed_four arcTail arcHead (.inr a1) (.inr a2) (.inr a3) (.inr a4)
                      (he1.2.trans he2.1.symm) (he2.2.trans he3.1.symm)
                      (he3.2.trans he4.1.symm) (he4.2.trans he1.1.symm) k
      · rw [ite_eq_right hcond] at hL; cases hL
  -- Transport `hclosed_L` along `heqL`
  have h1 := hclosed_L ⟨i.1, by rw [← heqL]; exact i.isLt⟩
  simpa [heqL, j] using h1

lemma validCirc_old_visits (f : P.ValidCirc) :
    let arcTail : P.E_old ⊕ P.AuxArc → P.V_old ⊕ P.NewVert
      | .inl e => .inl (P.tailOld e)
      | .inr a => P.tailAux a
    (∃ e : P.E_old, (P.validCircArcs f).count (.inl e) = 1 ∧
      (∀ e' : P.E_old, .inl e' ∈ P.validCircArcs f → e' = e) ∧
      (∀ i : Fin (P.validCircArcs f).length, ∀ u : P.V_old,
        arcTail ((P.validCircArcs f)[i]) = .inl u →
        (i.1 = 0 ∧ u = P.tailOld e) ∨ (i.1 = 1 ∧ u = P.headOld e))) ∨
    ((∀ e : P.E_old, .inl e ∉ P.validCircArcs f) ∧
      ((∃ u₀ : P.V_old, ∀ i : Fin (P.validCircArcs f).length, ∀ u : P.V_old,
          arcTail ((P.validCircArcs f)[i]) = .inl u → i.1 = 0 ∧ u = u₀) ∨
       (∀ i : Fin (P.validCircArcs f).length, ∀ u : P.V_old, arcTail ((P.validCircArcs f)[i]) ≠ .inl u))) := by
  intro arcTail
  rcases f with ⟨raw, hsome⟩
  rcases Option.isSome_iff_exists.1 hsome with ⟨L, hL⟩
  have heqL : P.validCircArcs ⟨raw, hsome⟩ = L := P.validCircArcs_eq_of_some hL
  suffices h :
      (∃ e : P.E_old, L.count (.inl e) = 1 ∧
        (∀ e' : P.E_old, .inl e' ∈ L → e' = e) ∧
        (∀ i : Fin L.length, ∀ u : P.V_old,
          arcTail (L[i]) = .inl u →
          (i.1 = 0 ∧ u = P.tailOld e) ∨ (i.1 = 1 ∧ u = P.headOld e))) ∨
      ((∀ e : P.E_old, .inl e ∉ L) ∧
        ((∃ u₀ : P.V_old, ∀ i : Fin L.length, ∀ u : P.V_old,
            arcTail (L[i]) = .inl u → i.1 = 0 ∧ u = u₀) ∨
         (∀ i : Fin L.length, ∀ u : P.V_old, arcTail (L[i]) ≠ .inl u))) by
    have htrans : ∀ (L' : List (P.E_old ⊕ P.AuxArc)), L' = L →
        (∃ e : P.E_old, L'.count (.inl e) = 1 ∧
          (∀ e' : P.E_old, .inl e' ∈ L' → e' = e) ∧
          (∀ i : Fin L'.length, ∀ u : P.V_old,
            arcTail (L'[i]) = .inl u →
            (i.1 = 0 ∧ u = P.tailOld e) ∨ (i.1 = 1 ∧ u = P.headOld e))) ∨
        ((∀ e : P.E_old, .inl e ∉ L') ∧
          ((∃ u₀ : P.V_old, ∀ i : Fin L'.length, ∀ u : P.V_old,
              arcTail (L'[i]) = .inl u → i.1 = 0 ∧ u = u₀) ∨
           (∀ i : Fin L'.length, ∀ u : P.V_old, arcTail (L'[i]) ≠ .inl u))) := by
      intro L' h'; subst h'; exact h
    exact htrans _ heqL
  cases raw with
  | oldFive e =>
    simp [rawCircArcs] at hL; subst hL
    left
    refine ⟨e, by simp [List.count], fun e' he' => by simpa using he', ?_⟩
    intro i u hu
    fin_cases i <;> simp [arcTail, tailAux] at hu
    · left; exact ⟨rfl, hu.symm⟩
    · right; exact ⟨rfl, hu.symm⟩
  | oldDigon e k =>
    right
    fin_cases k
    · simp [rawCircArcs] at hL; subst hL
      refine ⟨by simp, Or.inl ⟨P.headOld e, fun i u hu => ?_⟩⟩
      fin_cases i <;> simp [arcTail, tailAux] at hu
      exact ⟨rfl, hu.symm⟩
    · simp [rawCircArcs] at hL; subst hL
      refine ⟨by simp, Or.inr fun i u hu => ?_⟩
      fin_cases i <;> simp [arcTail, tailAux] at hu
    · simp [rawCircArcs] at hL; subst hL
      refine ⟨by simp, Or.inr fun i u hu => ?_⟩
      fin_cases i <;> simp [arcTail, tailAux] at hu
    · simp [rawCircArcs] at hL; subst hL
      refine ⟨by simp, Or.inl ⟨P.tailOld e, fun i u hu => ?_⟩⟩
      fin_cases i <;> simp [arcTail, tailAux] at hu
      exact ⟨rfl, hu.symm⟩
  | padDigon x j =>
    right; simp [rawCircArcs] at hL; subst hL
    refine ⟨by simp, Or.inr fun i u hu => ?_⟩
    fin_cases i <;> simp [arcTail, tailAux] at hu
  | oldMidDigon u t p =>
    right; simp [rawCircArcs] at hL; subst hL
    refine ⟨by simp, Or.inl ⟨u, fun i u' hu => ?_⟩⟩
    fin_cases i <;> simp [arcTail, tailAux] at hu
    exact ⟨rfl, hu.symm⟩
  | oldTrans u s p sw =>
    right; dsimp [rawCircArcs] at hL
    cases h1 : P.oldRouterIn u s p with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; subst hL
        have he1 := P.oldRouterIn_endpoints h1
        have he2 := P.oldRouterOut_endpoints h2
        refine ⟨by simp, Or.inl ⟨u, fun i u' hu => ?_⟩⟩
        fin_cases i
        · dsimp [arcTail] at hu; rw [he1.1] at hu; injection hu with h'; exact ⟨rfl, h'.symm⟩
        · dsimp [arcTail] at hu; rw [he2.1] at hu; cases hu
  | primMidDigon t x i =>
    right; simp [rawCircArcs] at hL; subst hL
    refine ⟨by simp, Or.inr fun i' u hu => ?_⟩
    fin_cases i' <;> simp [arcTail, tailAux] at hu
  | bufMidDigon s sub x b =>
    right; simp [rawCircArcs] at hL; subst hL
    refine ⟨by simp, Or.inr fun i' u hu => ?_⟩
    fin_cases i' <;> simp [arcTail, tailAux] at hu
  | boardStay t x col =>
    right; dsimp [rawCircArcs] at hL
    cases h1 : P.boardIn t x col with
    | none => simp [h1] at hL
    | some a1 =>
      cases h2 : P.boardOut t x col with
      | none => simp [h1, h2] at hL
      | some a2 =>
        simp [h1, h2] at hL; subst hL
        have he1 := P.boardIn_endpoints h1
        have he2 := P.boardOut_endpoints h2
        refine ⟨by simp, Or.inr fun i' u hu => ?_⟩
        fin_cases i'
        · dsimp [arcTail] at hu; rw [he1.1] at hu; cases hu
        · dsimp [arcTail] at hu; rw [he2.1] at hu; cases hu
  | boardSquare t x col d =>
    right; dsimp [rawCircArcs] at hL
    by_cases hcond : x (cubeCoord P.hB (P.layerMacro t)) = false ∧ P.isPrimaryColSide t col = true
    · rw [ite_eq_left hcond] at hL
      cases hp : P.boardColPartner t col with
      | none => simp [hp] at hL
      | some col' =>
        simp only [hp] at hL
        cases d
        · simp only [↓reduceIte] at hL
          cases h1 : P.boardIn t x col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t x col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; subst hL
                  have he1 := P.boardIn_endpoints h1; have he2 := P.boardOut_endpoints h2
                  have he3 := P.boardIn_endpoints h3; have he4 := P.boardOut_endpoints h4
                  refine ⟨by simp, Or.inr fun i' u hu => ?_⟩
                  fin_cases i' <;> dsimp [arcTail] at hu
                  · rw [he1.1] at hu; cases hu
                  · rw [he2.1] at hu; cases hu
                  · rw [he3.1] at hu; cases hu
                  · rw [he4.1] at hu; cases hu
        · simp only [Bool.true_eq_false, ↓reduceIte] at hL
          cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t x col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              cases h3 : P.boardIn t x col' with
              | none => simp [h1, h2, h3] at hL
              | some a3 =>
                cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                | none => simp [h1, h2, h3, h4] at hL
                | some a4 =>
                  simp [h1, h2, h3, h4] at hL; subst hL
                  have he1 := P.boardIn_endpoints h1; have he2 := P.boardOut_endpoints h2
                  have he3 := P.boardIn_endpoints h3; have he4 := P.boardOut_endpoints h4
                  refine ⟨by simp, Or.inr fun i' u hu => ?_⟩
                  fin_cases i' <;> dsimp [arcTail] at hu
                  · rw [he1.1] at hu; cases hu
                  · rw [he2.1] at hu; cases hu
                  · rw [he3.1] at hu; cases hu
                  · rw [he4.1] at hu; cases hu
    · rw [ite_eq_right hcond] at hL; cases hL

/-! ### 5. Injectivity of Port Lookups and Congestion Bound (`≤ 5`) -/

lemma oldRouterIn_eq_some_iff_oldAux {u : P.V_old} {s : Fin (2 * P.hU)} {p : CubePos P.hU}
    {e : P.E_old} {k : Fin 4} {d : Bool} :
    P.oldRouterIn u s p = some (.oldAux e k d) ↔
      s.1 = 0 ∧ k = ⟨3, by omega⟩ ∧ d = true ∧ P.tailOld e = u ∧ P.outSlot e = p := by
  classical
  unfold oldRouterIn
  constructor
  · intro h
    by_cases hs : s.1 = 0
    · rw [dite_eq_left hs] at h
      by_cases hex : ∃ e' : P.E_old, P.tailOld e' = u ∧ P.outSlot e' = p
      · rw [dite_eq_left hex] at h
        injection h with ha
        injection ha with he hk hd
        have hspec := Classical.choose_spec hex
        rw [he] at hspec
        exact ⟨hs, hk.symm, hd.symm, hspec.1, hspec.2⟩
      · rw [dite_eq_right hex] at h; cases h
    · rw [dite_eq_right hs] at h; cases h
  · rintro ⟨hs, rfl, rfl, ht, hsl⟩
    rw [dite_eq_left hs]
    have hex : ∃ e' : P.E_old, P.tailOld e' = u ∧ P.outSlot e' = p := ⟨e, ht, hsl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e :=
      P.houtSlot_inj _ _ (hspec.1.trans ht.symm) (hspec.2.trans hsl.symm)
    rw [heq]

lemma oldRouterOut_eq_some_iff_oldAux {u : P.V_old} {s : Fin (2 * P.hU)} {p : CubePos P.hU}
    {e : P.E_old} {k : Fin 4} {d : Bool} :
    P.oldRouterOut u s p = some (.oldAux e k d) ↔
      s.1 + 1 = 2 * P.hU ∧ k = ⟨0, by omega⟩ ∧ d = true ∧ P.headOld e = u ∧ P.inSlot e = p := by
  classical
  unfold oldRouterOut
  constructor
  · intro h
    by_cases hs : s.1 + 1 = 2 * P.hU
    · rw [dite_eq_left hs] at h
      by_cases hex : ∃ e' : P.E_old, P.headOld e' = u ∧ P.inSlot e' = p
      · rw [dite_eq_left hex] at h
        injection h with ha
        injection ha with he hk hd
        have hspec := Classical.choose_spec hex
        rw [he] at hspec
        exact ⟨hs, hk.symm, hd.symm, hspec.1, hspec.2⟩
      · rw [dite_eq_right hex] at h; cases h
    · rw [dite_eq_right hs] at h; cases h
  · rintro ⟨hs, rfl, rfl, hh, hsl⟩
    rw [dite_eq_left hs]
    have hex : ∃ e' : P.E_old, P.headOld e' = u ∧ P.inSlot e' = p := ⟨e, hh, hsl⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e :=
      P.hinSlot_inj _ _ (hspec.1.trans hh.symm) (hspec.2.trans hsl.symm)
    rw [heq]

lemma oldRouterIn_inj {u₁ u₂ : P.V_old} {s₁ s₂ : Fin (2 * P.hU)} {p₁ p₂ : CubePos P.hU}
    {a : P.AuxArc} (h1 : P.oldRouterIn u₁ s₁ p₁ = some a) (h2 : P.oldRouterIn u₂ s₂ p₂ = some a) :
    u₁ = u₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  classical
  cases a with
  | oldAux e k d =>
    have r1 := P.oldRouterIn_eq_some_iff_oldAux.1 h1
    have r2 := P.oldRouterIn_eq_some_iff_oldAux.1 h2
    exact ⟨r1.2.2.2.1.symm.trans r2.2.2.2.1, Fin.ext (r1.1.trans r2.1.symm),
      r1.2.2.2.2.symm.trans r2.2.2.2.2⟩
  | oldMid u t p d =>
    unfold oldRouterIn at h1 h2
    by_cases hs1 : s₁.1 = 0
    · rw [dite_eq_left hs1] at h1
      by_cases hex : ∃ e : P.E_old, P.tailOld e = u₁ ∧ P.outSlot e = p₁
      · rw [dite_eq_left hex] at h1; cases h1
      · rw [dite_eq_right hex] at h1; cases h1
    · rw [dite_eq_right hs1] at h1
      by_cases hs2 : s₂.1 = 0
      · rw [dite_eq_left hs2] at h2
        by_cases hex : ∃ e : P.E_old, P.tailOld e = u₂ ∧ P.outSlot e = p₂
        · rw [dite_eq_left hex] at h2; cases h2
        · rw [dite_eq_right hex] at h2; cases h2
      · rw [dite_eq_right hs2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm
        injection heq with hu ht hp _
        have ht' : s₁.1 - 1 = s₂.1 - 1 := congrArg Fin.val ht
        exact ⟨hu, Fin.ext (by omega), hp⟩
  | _ =>
    unfold oldRouterIn at h1
    by_cases hs1 : s₁.1 = 0
    · rw [dite_eq_left hs1] at h1
      by_cases hex : ∃ e : P.E_old, P.tailOld e = u₁ ∧ P.outSlot e = p₁
      · rw [dite_eq_left hex] at h1; cases h1
      · rw [dite_eq_right hex] at h1; cases h1
    · rw [dite_eq_right hs1] at h1; cases h1

lemma oldRouterOut_inj {u₁ u₂ : P.V_old} {s₁ s₂ : Fin (2 * P.hU)} {p₁ p₂ : CubePos P.hU}
    {a : P.AuxArc} (h1 : P.oldRouterOut u₁ s₁ p₁ = some a) (h2 : P.oldRouterOut u₂ s₂ p₂ = some a) :
    u₁ = u₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  classical
  cases a with
  | oldAux e k d =>
    have r1 := P.oldRouterOut_eq_some_iff_oldAux.1 h1
    have r2 := P.oldRouterOut_eq_some_iff_oldAux.1 h2
    exact ⟨r1.2.2.2.1.symm.trans r2.2.2.2.1, Fin.ext (by omega),
      r1.2.2.2.2.symm.trans r2.2.2.2.2⟩
  | oldMid u t p d =>
    unfold oldRouterOut at h1 h2
    by_cases hs1 : s₁.1 + 1 = 2 * P.hU
    · rw [dite_eq_left hs1] at h1
      by_cases hex : ∃ e : P.E_old, P.headOld e = u₁ ∧ P.inSlot e = p₁
      · rw [dite_eq_left hex] at h1; cases h1
      · rw [dite_eq_right hex] at h1; cases h1
    · rw [dite_eq_right hs1] at h1
      by_cases hs2 : s₂.1 + 1 = 2 * P.hU
      · rw [dite_eq_left hs2] at h2
        by_cases hex : ∃ e : P.E_old, P.headOld e = u₂ ∧ P.inSlot e = p₂
        · rw [dite_eq_left hex] at h2; cases h2
        · rw [dite_eq_right hex] at h2; cases h2
      · rw [dite_eq_right hs2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm
        injection heq with hu ht hp _
        have ht' := congrArg Fin.val ht
        exact ⟨hu, Fin.ext ht', hp⟩
  | _ =>
    unfold oldRouterOut at h1
    by_cases hs1 : s₁.1 + 1 = 2 * P.hU
    · rw [dite_eq_left hs1] at h1
      by_cases hex : ∃ e : P.E_old, P.headOld e = u₁ ∧ P.inSlot e = p₁
      · rw [dite_eq_left hex] at h1; cases h1
      · rw [dite_eq_right hex] at h1; cases h1
    · rw [dite_eq_right hs1] at h1; cases h1

/-- Extract the unique `(t, x, col)` from `boardIn t x col = some a`. -/
lemma boardIn_inj {t₁ t₂ : Fin P.boardLen} {x₁ x₂ : CubePos P.hB}
    {col₁ col₂ : P.BoardCol} {a : P.AuxArc}
    (h1 : P.boardIn t₁ x₁ col₁ = some a) (h2 : P.boardIn t₂ x₂ col₂ = some a) :
    t₁ = t₂ ∧ x₁ = x₂ ∧ col₁ = col₂ := by
  classical
  have he1 := P.boardIn_endpoints h1
  have he2 := P.boardIn_endpoints h2
  have hx : x₁ = x₂ := by
    have := he1.1.symm.trans he2.1; injection this with h'; injection h'
  have hcol : col₁ = col₂ := by
    have := he1.2.symm.trans he2.2; injection this with h'; injection h'
  subst hx hcol
  refine ⟨?_, rfl, rfl⟩
  unfold boardIn at h1 h2
  rcases col₁ with ⟨b, j⟩ | ⟨d, i⟩
  · cases b <;> dsimp only at h1 h2
    · by_cases ht1 : t₁.1 = 0 <;> by_cases ht2 : t₂.1 = 0
      · exact Fin.ext (ht1.trans ht2.symm)
      · rw [dite_eq_left ht1] at h1; rw [dite_eq_right ht2] at h2
        by_cases hex : ∃ e : P.E_old, P.buck (P.tailOld e) = x₁ ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h1; rw [← h1] at h2; cases h2
        · rw [dite_eq_right hex] at h1; cases h1
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_left ht2] at h2
        by_cases hex : ∃ e : P.E_old, P.buck (P.tailOld e) = x₁ ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h2; rw [← h1] at h2; cases h2
        · rw [dite_eq_right hex] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_right ht2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm; injection heq with ht _ _ _
        have ht' : t₁.1 - 1 = t₂.1 - 1 := congrArg Fin.val ht
        exact Fin.ext (by omega)
    · by_cases ht1 : t₁.1 = 0 <;> by_cases ht2 : t₂.1 = 0
      · exact Fin.ext (ht1.trans ht2.symm)
      · rw [dite_eq_left ht1] at h1; rw [dite_eq_right ht2] at h2; rw [← h1] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_left ht2] at h2; rw [← h1] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_right ht2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm; injection heq with ht _ _ _
        have ht' : t₁.1 - 1 = t₂.1 - 1 := congrArg Fin.val ht
        exact Fin.ext (by omega)
  · dsimp only at h1 h2
    by_cases hs1 : (P.layerSub t₁).1 = 0 <;> by_cases hs2 : (P.layerSub t₂).1 = 0
    · rw [dite_eq_left hs1] at h1; rw [dite_eq_left hs2] at h2
      by_cases hd1 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₁)))
      · rw [ite_eq_left hd1] at h1
        by_cases hd2 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₂)))
        · rw [ite_eq_left hd2] at h2
          injection h1 with ha1; injection h2 with ha2
          have heq := ha1.trans ha2.symm; injection heq with hmac _ _
          have hsub : P.layerSub t₁ = P.layerSub t₂ := Fin.ext (hs1.trans hs2.symm)
          rw [← P.mkLayer_layerMacro_layerSub t₁, ← P.mkLayer_layerMacro_layerSub t₂, hmac, hsub]
        · rw [ite_eq_right hd2] at h2; cases h2
      · rw [ite_eq_right hd1] at h1; cases h1
    · rw [dite_eq_left hs1] at h1; rw [dite_eq_right hs2] at h2
      by_cases hd1 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₁)))
      · rw [ite_eq_left hd1] at h1; rw [← h1] at h2; cases h2
      · rw [ite_eq_right hd1] at h1; cases h1
    · rw [dite_eq_right hs1] at h1; rw [dite_eq_left hs2] at h2
      by_cases hd2 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₂)))
      · rw [ite_eq_left hd2] at h2; rw [← h1] at h2; cases h2
      · rw [ite_eq_right hd2] at h2; cases h2
    · rw [dite_eq_right hs1] at h1; rw [dite_eq_right hs2] at h2
      injection h1 with ha1; injection h2 with ha2
      have heq := ha1.trans ha2.symm; injection heq with hmac hsub _ _ _
      have hsub' : P.layerSub t₁ = P.layerSub t₂ := by
        apply Fin.ext; have hv := congrArg Fin.val hsub; dsimp at hv; omega
      rw [← P.mkLayer_layerMacro_layerSub t₁, ← P.mkLayer_layerMacro_layerSub t₂, hmac, hsub']

/-- Extract the unique `(t, x, col)` from `boardOut t x col = some a`. -/
lemma boardOut_inj {t₁ t₂ : Fin P.boardLen} {x₁ x₂ : CubePos P.hB}
    {col₁ col₂ : P.BoardCol} {a : P.AuxArc}
    (h1 : P.boardOut t₁ x₁ col₁ = some a) (h2 : P.boardOut t₂ x₂ col₂ = some a) :
    t₁ = t₂ ∧ x₁ = x₂ ∧ col₁ = col₂ := by
  classical
  have he1 := P.boardOut_endpoints h1
  have he2 := P.boardOut_endpoints h2
  have hx : x₁ = x₂ := by
    have := he1.2.symm.trans he2.2; injection this with h'; injection h'
  have hcol : col₁ = col₂ := by
    have := he1.1.symm.trans he2.1; injection this with h'; injection h'
  subst hx hcol
  refine ⟨?_, rfl, rfl⟩
  unfold boardOut at h1 h2
  rcases col₁ with ⟨b, j⟩ | ⟨d, i⟩
  · cases b <;> dsimp only at h1 h2
    · by_cases ht1 : t₁.1 + 1 = P.boardLen <;> by_cases ht2 : t₂.1 + 1 = P.boardLen
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ht1] at h1; rw [dite_eq_right ht2] at h2
        by_cases hex : ∃ e : P.E_old, P.buck (P.headOld e) = x₁ ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h1; rw [← h1] at h2; cases h2
        · rw [dite_eq_right hex] at h1; cases h1
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_left ht2] at h2
        by_cases hex : ∃ e : P.E_old, P.buck (P.headOld e) = x₁ ∧ P.lbl e = j
        · rw [dite_eq_left hex] at h2; rw [← h1] at h2; cases h2
        · rw [dite_eq_right hex] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_right ht2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm; injection heq with ht _ _ _
        have ht' := congrArg Fin.val ht
        exact Fin.ext ht'
    · by_cases ht1 : t₁.1 + 1 = P.boardLen <;> by_cases ht2 : t₂.1 + 1 = P.boardLen
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ht1] at h1; rw [dite_eq_right ht2] at h2; rw [← h1] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_left ht2] at h2; rw [← h1] at h2; cases h2
      · rw [dite_eq_right ht1] at h1; rw [dite_eq_right ht2] at h2
        injection h1 with ha1; injection h2 with ha2
        have heq := ha1.trans ha2.symm; injection heq with ht _ _ _
        have ht' := congrArg Fin.val ht
        exact Fin.ext ht'
  · dsimp only at h1 h2
    by_cases hs1 : (P.layerSub t₁).1 + 1 = P.subLen <;> by_cases hs2 : (P.layerSub t₂).1 + 1 = P.subLen
    · rw [dite_eq_left hs1] at h1; rw [dite_eq_left hs2] at h2
      by_cases hd1 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₁)))
      · rw [ite_eq_left hd1] at h1
        by_cases hd2 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₂)))
        · rw [ite_eq_left hd2] at h2
          injection h1 with ha1; injection h2 with ha2
          have heq := ha1.trans ha2.symm; injection heq with hmac _ _
          have hsub : P.layerSub t₁ = P.layerSub t₂ := Fin.ext (by omega)
          rw [← P.mkLayer_layerMacro_layerSub t₁, ← P.mkLayer_layerMacro_layerSub t₂, hmac, hsub]
        · rw [ite_eq_right hd2] at h2; cases h2
      · rw [ite_eq_right hd1] at h1; cases h1
    · rw [dite_eq_left hs1] at h1; rw [dite_eq_right hs2] at h2
      by_cases hd1 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₁)))
      · rw [ite_eq_left hd1] at h1; rw [← h1] at h2; cases h2
      · rw [ite_eq_right hd1] at h1; cases h1
    · rw [dite_eq_right hs1] at h1; rw [dite_eq_left hs2] at h2
      by_cases hd2 : d = !(x₁ (cubeCoord P.hB (P.layerMacro t₂)))
      · rw [ite_eq_left hd2] at h2; rw [← h1] at h2; cases h2
      · rw [ite_eq_right hd2] at h2; cases h2
    · rw [dite_eq_right hs1] at h1; rw [dite_eq_right hs2] at h2
      injection h1 with ha1; injection h2 with ha2
      have heq := ha1.trans ha2.symm; injection heq with hmac hsub _ _ _
      have hsubv := congrArg Fin.val hsub
      have hsub' : P.layerSub t₁ = P.layerSub t₂ := Fin.ext hsubv
      rw [← P.mkLayer_layerMacro_layerSub t₁, ← P.mkLayer_layerMacro_layerSub t₂, hmac, hsub']

lemma boardColPartner_symm {t : Fin P.boardLen} {col col' : P.BoardCol}
    (h : P.boardColPartner t col = some col') : P.boardColPartner t col' = some col := by
  unfold boardColPartner at h ⊢
  dsimp only at h ⊢
  by_cases h0 : (P.layerSub t).1 = 0
  · rw [dite_eq_left h0] at h ⊢
    rcases col with i | ⟨d, i⟩
    · injection h with hc; subst hc; rfl
    · cases d
      · injection h with hc; subst hc; rfl
      · cases h
  · rw [dite_eq_right h0] at h ⊢
    by_cases h1 : (P.layerSub t).1 = 1
    · rw [dite_eq_left h1] at h ⊢
      rcases col with i | ⟨d, i⟩
      · injection h with hc; subst hc; rfl
      · cases d
        · cases h
        · injection h with hc; subst hc; rfl
    · rw [dite_eq_right h1] at h ⊢
      rcases col with _ | b
      · cases h
      · injection h with hc; subst hc
        simp [P.bufEquiv.apply_symm_apply]

lemma isPrimaryColSide_partner_ne {t : Fin P.boardLen} {col col' : P.BoardCol}
    (h : P.boardColPartner t col = some col') :
    P.isPrimaryColSide t col' = !(P.isPrimaryColSide t col) := by
  unfold boardColPartner at h
  unfold isPrimaryColSide
  dsimp only at h ⊢
  by_cases h0 : (P.layerSub t).1 = 0
  · simp only [dite_eq_left h0] at h ⊢
    rcases col with i | ⟨d, i⟩
    · injection h with hc; subst hc; rfl
    · cases d
      · injection h with hc; subst hc; rfl
      · cases h
  · simp only [dite_eq_right h0] at h ⊢
    by_cases h1 : (P.layerSub t).1 = 1
    · simp only [dite_eq_left h1] at h ⊢
      rcases col with i | ⟨d, i⟩
      · injection h with hc; subst hc; rfl
      · cases d
        · cases h
        · injection h with hc; subst hc; rfl
    · simp only [dite_eq_right h1] at h ⊢
      rcases col with _ | b
      · cases h
      · injection h with hc; subst hc
        simp [P.bufEquiv.apply_symm_apply, flipBit]

/-- **Congestion Bound (`≤ 5`)**: Every auxiliary arc appears in at most `5` valid listed circuits. -/
lemma validCirc_aux_cong (a : P.AuxArc) :
    (Finset.univ.filter fun f : P.ValidCirc => .inr a ∈ P.validCircArcs f).card ≤ 5 := by
  classical
  -- Count over `CircRaw` instead (injection `ValidCirc → CircRaw`)
  have hle_raw :
      (Finset.univ.filter fun f : P.ValidCirc => .inr a ∈ P.validCircArcs f).card ≤
      (Finset.univ.filter fun raw : P.CircRaw =>
        ∃ L, P.rawCircArcs raw = some L ∧ .inr a ∈ L).card := by
    refine Finset.card_le_card_of_injOn (fun f => f.1) ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rcases Option.isSome_iff_exists.1 f.2 with ⟨L, hL⟩
      rw [P.validCircArcs_eq_of_some hL] at hf
      exact ⟨L, hL, hf⟩
    · intro f₁ _ f₂ _ h; exact Subtype.ext h
  refine hle_raw.trans ?_
  -- Bound each circuit family separately:
  -- (A) `oldFive` + `oldDigon` + `padDigon` + `oldMidDigon` + `primMidDigon` + `bufMidDigon` (≤ 2)
  -- (B) `oldTrans` (≤ 2)
  -- (C) `boardStay` (≤ 1)
  -- (D) `boardSquare` (≤ 2)
  -- Wait: `oldTrans` and `boardStay`/`boardSquare` are mutually exclusive by endpoint type!
  -- Actually `A ≤ 2`, and EITHER `B ≤ 2` (with `C = D = 0`) OR `C ≤ 1, D ≤ 2` (with `B = 0`) — total ≤ 5!
  let S := Finset.univ.filter fun raw : P.CircRaw => ∃ L, P.rawCircArcs raw = some L ∧ .inr a ∈ L
  let S_static := S.filter fun r => match r with
    | .oldFive _ | .oldDigon _ _ | .padDigon _ _ | .oldMidDigon _ _ _
    | .primMidDigon _ _ _ | .bufMidDigon _ _ _ _ => true
    | _ => false
  let S_trans := S.filter fun r => match r with | .oldTrans _ _ _ _ => true | _ => false
  let S_stay := S.filter fun r => match r with | .boardStay _ _ _ => true | _ => false
  let S_sq := S.filter fun r => match r with | .boardSquare _ _ _ _ => true | _ => false
  have hcov : S ⊆ S_static ∪ S_trans ∪ S_stay ∪ S_sq := by
    intro r hr
    cases r <;> simp [S_static, S_trans, S_stay, S_sq, hr]
  have h_static : S_static.card ≤ 2 := by
    -- By case analysis on `a`, exhibit a subset of size ≤ 2
    have hsub : ∃ T : Finset P.CircRaw, S_static ⊆ T ∧ T.card ≤ 2 := by
      cases a with
      | oldAux e k d =>
        refine ⟨{.oldFive e, .oldDigon e k}, ?_, Finset.card_le_two⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive e' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
            AuxArc.oldAux.injEq, false_or] at haL
          rcases haL with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
        | oldDigon e' k' =>
          fin_cases k' <;>
          · simp [rawCircArcs] at hL; subst hL
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
              AuxArc.oldAux.injEq] at haL
            rcases haL with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | padPort x j d =>
        refine ⟨{.padDigon x j}, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon x' j' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.padPort.injEq] at haL
          rcases haL with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | oldMid u t p d =>
        refine ⟨{.oldMidDigon u t p}, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon u' t' p' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.oldMid.injEq] at haL
          rcases haL with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> simp
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | primMid t x i d =>
        refine ⟨{.primMidDigon t x i}, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon t' x' i' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.primMid.injEq] at haL
          rcases haL with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> simp
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | bufStart _ _ _ =>
        refine ⟨∅, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | bufEnd _ _ _ =>
        refine ⟨∅, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon _ _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | _ => simp at hst
      | bufMid s sub x b d =>
        refine ⟨{.bufMidDigon s sub x b}, ?_, by simp⟩
        intro r hr
        simp only [S_static, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | oldFive _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldDigon _ k' => fin_cases k' <;> (simp [rawCircArcs] at hL; subst hL; simp at haL)
        | padDigon _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | oldMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | primMidDigon _ _ _ => simp [rawCircArcs] at hL; subst hL; simp at haL
        | bufMidDigon s' sub' x' b' =>
          simp [rawCircArcs] at hL; subst hL
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
            AuxArc.bufMid.injEq] at haL
          rcases haL with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> simp
        | _ => simp at hst
    rcases hsub with ⟨T, hST, hT⟩
    exact (Finset.card_le_card hST).trans hT
  have h_trans : S_trans.card ≤ 2 := by
    by_cases hne : S_trans.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      simp only [S_trans, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
      rcases hr₀ with ⟨⟨L₀, hL₀, haL₀⟩, htr₀⟩
      cases r₀ with
      | oldTrans u₀ s₀ p₀ sw₀ =>
        dsimp [rawCircArcs] at hL₀
        cases h1₀ : P.oldRouterIn u₀ s₀ p₀ with
        | none => simp [h1₀] at hL₀
        | some a1₀ =>
          cases h2₀ : P.oldRouterOut u₀ s₀ (if sw₀ then flipBit (cubeCoord P.hU s₀) p₀ else p₀) with
          | none => simp [h1₀, h2₀] at hL₀
          | some a2₀ =>
            simp [h1₀, h2₀] at hL₀; subst hL₀
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL₀
            rcases haL₀ with rfl | rfl
            · -- `a = a1₀` comes from `oldRouterIn u₀ s₀ p₀`: only `sw ∈ {false, true}`!
              refine (Finset.card_le_card (t := {.oldTrans u₀ s₀ p₀ false, .oldTrans u₀ s₀ p₀ true}) ?_).trans Finset.card_le_two
              intro r hr
              simp only [S_trans, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              rcases hr with ⟨⟨L, hL, haL⟩, htr⟩
              cases r with
              | oldTrans u s p sw =>
                dsimp [rawCircArcs] at hL
                cases h1 : P.oldRouterIn u s p with
                | none => simp [h1] at hL
                | some a1 =>
                  cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
                  | none => simp [h1, h2] at hL
                  | some a2 =>
                    simp [h1, h2] at hL; subst hL
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                    rcases haL with rfl | rfl
                    · rcases P.oldRouterIn_inj h1 h1₀ with ⟨rfl, rfl, rfl⟩
                      cases sw <;> simp
                    · exact absurd (P.oldRouterIn_ne_oldRouterOut h1₀ h2) id
              | _ => simp at htr
            · -- `a = a2₀` comes from `oldRouterOut u₀ s₀ q₀`: at most 2 predecessors `q₀` or `flipBit c q₀`!
              let q₀ := if sw₀ then flipBit (cubeCoord P.hU s₀) p₀ else p₀
              refine (Finset.card_le_card (t := {.oldTrans u₀ s₀ q₀ false, .oldTrans u₀ s₀ (flipBit (cubeCoord P.hU s₀) q₀) true}) ?_).trans Finset.card_le_two
              intro r hr
              simp only [S_trans, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              rcases hr with ⟨⟨L, hL, haL⟩, htr⟩
              cases r with
              | oldTrans u s p sw =>
                dsimp [rawCircArcs] at hL
                cases h1 : P.oldRouterIn u s p with
                | none => simp [h1] at hL
                | some a1 =>
                  cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
                  | none => simp [h1, h2] at hL
                  | some a2 =>
                    simp [h1, h2] at hL; subst hL
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                    rcases haL with rfl | rfl
                    · exact absurd (P.oldRouterIn_ne_oldRouterOut h1 h2₀) id
                    · rcases P.oldRouterOut_inj h2 h2₀ with ⟨rfl, rfl, hq⟩
                      cases sw
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hq
                        have hp : p = q₀ := hq
                        subst hp; simp
                      · simp only [↓reduceIte] at hq
                        have hp : p = flipBit (cubeCoord P.hU s) q₀ := by
                          change p = flipBit (cubeCoord P.hU s) (if sw₀ then flipBit (cubeCoord P.hU s) p₀ else p₀)
                          rw [← hq, flipBit_flipBit]
                        subst hp; simp
              | _ => simp at htr
      | _ => simp at htr₀
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have h_stay : S_stay.card ≤ 1 := by
    by_cases hne : S_stay.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      refine (Finset.card_le_card (t := {r₀}) ?_).trans (by simp)
      intro r hr
      simp only [Finset.mem_singleton]
      simp only [S_stay, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ hr
      rcases hr₀ with ⟨⟨L₀, hL₀, haL₀⟩, hst₀⟩
      rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
      cases r₀ with
      | boardStay t₀ x₀ col₀ =>
        cases r with
        | boardStay t x col =>
          dsimp [rawCircArcs] at hL₀ hL
          cases h1₀ : P.boardIn t₀ x₀ col₀ with
          | none => simp [h1₀] at hL₀
          | some a1₀ =>
            cases h2₀ : P.boardOut t₀ x₀ col₀ with
            | none => simp [h1₀, h2₀] at hL₀
            | some a2₀ =>
              simp [h1₀, h2₀] at hL₀; subst hL₀
              cases h1 : P.boardIn t x col with
              | none => simp [h1] at hL
              | some a1 =>
                cases h2 : P.boardOut t x col with
                | none => simp [h1, h2] at hL
                | some a2 =>
                  simp [h1, h2] at hL; subst hL
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL₀ haL
                  rcases haL₀ with rfl | rfl <;> rcases haL with h | h
                  · rw [← h] at h1; rcases P.boardIn_inj h1 h1₀ with ⟨rfl, rfl, rfl⟩; rfl
                  · rw [← h] at h2; exact absurd (P.boardIn_ne_boardOut h1₀ h2) id
                  · rw [← h] at h1; exact absurd (P.boardIn_ne_boardOut h1 h2₀) id
                  · rw [← h] at h2; rcases P.boardOut_inj h2 h2₀ with ⟨rfl, rfl, rfl⟩; rfl
        | _ => simp at hst
      | _ => simp at hst₀
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have h_sq : S_sq.card ≤ 1 := by
    -- In fact, ANY specific arc `a` fixes `(t, x_arc, col_arc)` uniquely AND whether `a` is `boardIn`
    -- or `boardOut`, which fixes `t`, canonical `x`, canonical `col`, AND `diag` uniquely!
    by_cases hne : S_sq.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      refine (Finset.card_le_card (t := {r₀}) ?_).trans (by simp)
      -- Helper: extract `(t_arc, x_arc, col_arc, isIn)` from any `boardSquare` containing `a`
      have hsq_extract : ∀ (t : Fin P.boardLen) (x : CubePos P.hB) (col : P.BoardCol) (d : Bool)
          (L : List (P.E_old ⊕ P.AuxArc)),
          P.rawCircArcs (.boardSquare t x col d) = some L → .inr a ∈ L →
          ∃ (tA : Fin P.boardLen) (xA : CubePos P.hB) (colA : P.BoardCol) (isIn : Bool),
            (if isIn then P.boardIn tA xA colA = some a else P.boardOut tA xA colA = some a) ∧
            t = tA ∧
            x = (if xA (cubeCoord P.hB (P.layerMacro tA)) = false then xA
                 else flipBit (cubeCoord P.hB (P.layerMacro tA)) xA) ∧
            col = (if P.isPrimaryColSide tA colA = true then colA
                   else (P.boardColPartner tA colA).getD colA) ∧
            d = (xor (xA (cubeCoord P.hB (P.layerMacro tA)))
                     (xor (!P.isPrimaryColSide tA colA) (!isIn))) := by
        intro t x col d L hL haL
        dsimp [rawCircArcs] at hL
        by_cases hcond : x (cubeCoord P.hB (P.layerMacro t)) = false ∧ P.isPrimaryColSide t col = true
        · rw [ite_eq_left hcond] at hL
          cases hp : P.boardColPartner t col with
          | none => simp [hp] at hL
          | some col' =>
            simp only [hp] at hL
            set c := cubeCoord P.hB (P.layerMacro t)
            set y := flipBit c x
            have hyc : y c = true := by simp [y, flipBit, hcond.1]
            have hpc : P.isPrimaryColSide t col' = false := by
              rw [P.isPrimaryColSide_partner_ne hp, hcond.2]; rfl
            have hpsymm : P.boardColPartner t col' = some col := P.boardColPartner_symm hp
            cases d
            · simp only [↓reduceIte] at hL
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
                      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                      rcases haL with rfl | rfl | rfl | rfl
                      · exact ⟨t, x, col, true, h1, rfl, by simp [c, hcond.1], by simp [hcond.2], by simp [c, hcond.1, hcond.2]⟩
                      · exact ⟨t, y, col, false, h2, rfl, by simp [c, y, hyc], by simp [hcond.2], by simp [c, hyc, hcond.2]⟩
                      · exact ⟨t, y, col', true, h3, rfl, by simp [c, y, hyc], by simp [hpc, hpsymm], by simp [c, hyc, hpc]⟩
                      · exact ⟨t, x, col', false, h4, rfl, by simp [c, hcond.1], by simp [hpc, hpsymm], by simp [c, hcond.1, hpc]⟩
            · simp only [Bool.true_eq_false, ↓reduceIte] at hL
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
                      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                      rcases haL with rfl | rfl | rfl | rfl
                      · exact ⟨t, y, col, true, h1, rfl, by simp [c, y, hyc], by simp [hcond.2], by simp [c, hyc, hcond.2]⟩
                      · exact ⟨t, x, col, false, h2, rfl, by simp [c, hcond.1], by simp [hcond.2], by simp [c, hcond.1, hcond.2]⟩
                      · exact ⟨t, x, col', true, h3, rfl, by simp [c, hcond.1], by simp [hpc, hpsymm], by simp [c, hcond.1, hpc]⟩
                      · exact ⟨t, y, col', false, h4, rfl, by simp [c, y, hyc], by simp [hpc, hpsymm], by simp [c, hyc, hpc]⟩
        · rw [ite_eq_right hcond] at hL; cases hL
      intro r hr
      simp only [Finset.mem_singleton]
      simp only [S_sq, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ hr
      rcases hr₀ with ⟨⟨L₀, hL₀, haL₀⟩, hsq₀⟩
      rcases hr with ⟨⟨L, hL, haL⟩, hsq⟩
      cases r₀ with
      | boardSquare t₀ x₀ col₀ d₀ =>
        cases r with
        | boardSquare t x col d =>
          obtain ⟨tA₀, xA₀, colA₀, isIn₀, hIO₀, ht₀, hx₀, hcol₀, hd₀⟩ :=
            hsq_extract t₀ x₀ col₀ d₀ L₀ hL₀ haL₀
          obtain ⟨tA, xA, colA, isIn, hIO, ht, hx, hcol, hd⟩ :=
            hsq_extract t x col d L hL haL
          have hsame : tA = tA₀ ∧ xA = xA₀ ∧ colA = colA₀ ∧ isIn = isIn₀ := by
            cases isIn <;> cases isIn₀
            · rcases P.boardOut_inj hIO hIO₀ with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
            · exact absurd (P.boardIn_ne_boardOut hIO₀ hIO) id
            · exact absurd (P.boardIn_ne_boardOut hIO hIO₀) id
            · rcases P.boardIn_inj hIO hIO₀ with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
          rcases hsame with ⟨rfl, rfl, rfl, rfl⟩
          rw [ht, ht₀, hx, hx₀, hcol, hcol₀, hd, hd₀]
        | _ => simp at hsq
      | _ => simp at hsq₀
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  -- Notice `S_trans` and `S_stay ∪ S_sq` are mutually exclusive (old-vertex arcs vs board arcs)!
  -- Even without using mutual exclusion, `2 + 2 + 1 + 1 = 6`; WITH mutual exclusion (`S_trans = ∅`
  -- or `S_stay = ∅ ∧ S_sq = ∅`), `S.card ≤ 4 ≤ 5`!
  have h_excl : S_trans = ∅ ∨ (S_stay = ∅ ∧ S_sq = ∅) := by
    by_cases ht : S_trans.Nonempty
    · right
      obtain ⟨r₀, hr₀⟩ := ht
      simp only [S_trans, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr₀
      rcases hr₀ with ⟨⟨L₀, hL₀, haL₀⟩, htr₀⟩
      have ha_old : (∃ u, P.tailAux a = .inl u) ∨ (∃ u, P.headAux a = .inl u) := by
        cases r₀ with
        | oldTrans u s p sw =>
          dsimp [rawCircArcs] at hL₀
          cases h1 : P.oldRouterIn u s p with
          | none => simp [h1] at hL₀
          | some a1 =>
            cases h2 : P.oldRouterOut u s (if sw then flipBit (cubeCoord P.hU s) p else p) with
            | none => simp [h1, h2] at hL₀
            | some a2 =>
              simp [h1, h2] at hL₀; subst hL₀
              simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL₀
              rcases haL₀ with rfl | rfl
              · exact Or.inl ⟨u, (P.oldRouterIn_endpoints h1).1⟩
              · exact Or.inr ⟨u, (P.oldRouterOut_endpoints h2).2⟩
        | _ => simp at htr₀
      have hnot_board : ∀ t x col, P.boardIn t x col ≠ some a ∧ P.boardOut t x col ≠ some a := by
        intro t x col
        constructor
        · intro h; have he := P.boardIn_endpoints h
          rcases ha_old with ⟨u, hu⟩ | ⟨u, hu⟩ <;> [rw [he.1] at hu; rw [he.2] at hu] <;> cases hu
        · intro h; have he := P.boardOut_endpoints h
          rcases ha_old with ⟨u, hu⟩ | ⟨u, hu⟩ <;> [rw [he.1] at hu; rw [he.2] at hu] <;> cases hu
      constructor
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [S_stay, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hst⟩
        cases r with
        | boardStay t x col =>
          dsimp [rawCircArcs] at hL
          cases h1 : P.boardIn t x col with
          | none => simp [h1] at hL
          | some a1 =>
            cases h2 : P.boardOut t x col with
            | none => simp [h1, h2] at hL
            | some a2 =>
              simp [h1, h2] at hL; subst hL
              simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
              rcases haL with rfl | rfl
              · exact (hnot_board t x col).1 h1
              · exact (hnot_board t x col).2 h2
        | _ => simp at hst
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [S_sq, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨L, hL, haL⟩, hsq⟩
        cases r with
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
                cases h1 : P.boardIn t x col with
                | none => simp [h1] at hL
                | some a1 =>
                  cases h2 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
                  | none => simp [h1, h2] at hL
                  | some a2 =>
                    cases h3 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                    | none => simp [h1, h2, h3] at hL
                    | some a3 =>
                      cases h4 : P.boardOut t x col' with
                      | none => simp [h1, h2, h3, h4] at hL
                      | some a4 =>
                        simp [h1, h2, h3, h4] at hL; subst hL
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                        rcases haL with rfl | rfl | rfl | rfl
                        · exact (hnot_board _ _ _).1 h1
                        · exact (hnot_board _ _ _).2 h2
                        · exact (hnot_board _ _ _).1 h3
                        · exact (hnot_board _ _ _).2 h4
              · simp only [Bool.true_eq_false, ↓reduceIte] at hL
                cases h1 : P.boardIn t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col with
                | none => simp [h1] at hL
                | some a1 =>
                  cases h2 : P.boardOut t x col with
                  | none => simp [h1, h2] at hL
                  | some a2 =>
                    cases h3 : P.boardIn t x col' with
                    | none => simp [h1, h2, h3] at hL
                    | some a3 =>
                      cases h4 : P.boardOut t (flipBit (cubeCoord P.hB (P.layerMacro t)) x) col' with
                      | none => simp [h1, h2, h3, h4] at hL
                      | some a4 =>
                        simp [h1, h2, h3, h4] at hL; subst hL
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at haL
                        rcases haL with rfl | rfl | rfl | rfl
                        · exact (hnot_board _ _ _).1 h1
                        · exact (hnot_board _ _ _).2 h2
                        · exact (hnot_board _ _ _).1 h3
                        · exact (hnot_board _ _ _).2 h4
          · rw [ite_eq_right hcond] at hL; cases hL
        | _ => simp at hsq
    · left; exact Finset.not_nonempty_iff_eq_empty.1 ht
  have hcard : S.card ≤ S_static.card + S_trans.card + S_stay.card + S_sq.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (S_static ∪ S_trans ∪ S_stay) S_sq
    have h3 := Finset.card_union_le (S_static ∪ S_trans) S_stay
    have h4 := Finset.card_union_le S_static S_trans
    omega
  change S.card ≤ 5
  rcases h_excl with h0 | ⟨h1, h2⟩
  · rw [h0, Finset.card_empty] at hcard; omega
  · rw [h1, h2, Finset.card_empty] at hcard; omega

/-! ### 6. Explicit Vertex, Arc, and Degree Bounds -/

lemma card_newVert : Fintype.card P.NewVert = 2 ^ P.hB + 6 * 2 ^ P.hR := by
  simp only [NewVert, BoardCol, PrimCol, BufCol, CubePos, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  ring

lemma card_auxArc_le :
    Fintype.card P.AuxArc ≤
      8 * Fintype.card P.E_old +
      4 * Fintype.card P.V_old * P.hU * 2 ^ P.hU +
      24 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
  rw [Fintype.card_congr P.auxArcEquiv]
  simp only [PrimCol, BufCol, CubePos, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun]
  have h1 : 2 * P.hU - 1 ≤ 2 * P.hU := Nat.sub_le _ _
  have h2 : P.boardLen - 1 ≤ P.boardLen := Nat.sub_le _ _
  have h3 : P.subLen - 1 ≤ P.subLen := Nat.sub_le _ _
  have h4 : 2 * P.hB * P.subLen = P.boardLen := rfl
  have h5 : 1 ≤ P.boardLen := by have := P.boardLen_ge; omega
  have h6 : 2 * P.hB ≤ P.boardLen := by
    have hs := P.subLen_ge
    calc 2 * P.hB = 2 * P.hB * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * P.hB * P.subLen := Nat.mul_le_mul_left _ (by omega)
  have ht1 : Fintype.card P.E_old * (4 * 2) = 8 * Fintype.card P.E_old := by ring
  have ht2 : 2 ^ P.hB * (2 ^ P.hR * 2) ≤ 2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
    calc 2 ^ P.hB * (2 ^ P.hR * 2) = 2 * 1 * 2 ^ P.hB * 2 ^ P.hR := by ring
      _ ≤ 2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by gcongr
  have ht3 : Fintype.card P.V_old * ((2 * P.hU - 1) * (2 ^ P.hU * 2)) ≤
      4 * Fintype.card P.V_old * P.hU * 2 ^ P.hU := by
    calc Fintype.card P.V_old * ((2 * P.hU - 1) * (2 ^ P.hU * 2))
        ≤ Fintype.card P.V_old * ((2 * P.hU) * (2 ^ P.hU * 2)) := by gcongr
      _ = 4 * Fintype.card P.V_old * P.hU * 2 ^ P.hU := by ring
  have ht4 : (P.boardLen - 1) * (2 ^ P.hB * (2 * 2 ^ P.hR * 2)) ≤
      4 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
    calc (P.boardLen - 1) * (2 ^ P.hB * (2 * 2 ^ P.hR * 2))
        ≤ P.boardLen * (2 ^ P.hB * (2 * 2 ^ P.hR * 2)) := by gcongr
      _ = 4 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by ring
  have ht5 : 2 * P.hB * (2 ^ P.hB * (2 * 2 ^ P.hR)) ≤
      2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
    calc 2 * P.hB * (2 ^ P.hB * (2 * 2 ^ P.hR))
        ≤ P.boardLen * (2 ^ P.hB * (2 * 2 ^ P.hR)) := by gcongr
      _ = 2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by ring
  have ht6 : 2 * P.hB * ((P.subLen - 1) * (2 ^ P.hB * (2 * (2 * 2 ^ P.hR) * 2))) ≤
      8 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
    calc 2 * P.hB * ((P.subLen - 1) * (2 ^ P.hB * (2 * (2 * 2 ^ P.hR) * 2)))
        ≤ 2 * P.hB * (P.subLen * (2 ^ P.hB * (2 * (2 * 2 ^ P.hR) * 2))) := by gcongr
      _ = 8 * (2 * P.hB * P.subLen) * 2 ^ P.hB * 2 ^ P.hR := by ring
      _ = 8 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by rw [h4]
  have hsum :
      2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR +
      4 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR +
      2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR +
      2 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR +
      8 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR ≤
      24 * P.boardLen * 2 ^ P.hB * 2 ^ P.hR := by
    set B := P.boardLen * 2 ^ P.hB * 2 ^ P.hR
    have : 2 * B + 4 * B + 2 * B + 2 * B + 8 * B ≤ 24 * B := by omega
    simpa [B, Nat.mul_assoc] using this
  omega

/-- Total auxiliary degree (in + out) of any old vertex `u : P.V_old`. -/
lemma auxDeg_old_le (u : P.V_old) :
    (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = Sum.inl u).card +
    (Finset.univ.filter fun a : P.AuxArc => P.headAux a = Sum.inl u).card ≤
      2 * ((Finset.univ.filter fun e : P.E_old => P.tailOld e = u).card +
           (Finset.univ.filter fun e : P.E_old => P.headOld e = u).card) +
      4 * P.hU * 2 ^ P.hU := by
  classical
  have hbound :
      (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = Sum.inl u ∨ P.headAux a = Sum.inl u).card ≤
        2 * ((Finset.univ.filter fun e : P.E_old => P.tailOld e = u).card +
             (Finset.univ.filter fun e : P.E_old => P.headOld e = u).card) +
        4 * P.hU * 2 ^ P.hU := by
    let A1 := ((Finset.univ.filter fun e : P.E_old => P.tailOld e = u) ×ˢ (Finset.univ : Finset Bool)).image
      fun p => AuxArc.oldAux p.1 ⟨3, by omega⟩ p.2
    let A2 := ((Finset.univ.filter fun e : P.E_old => P.headOld e = u) ×ˢ (Finset.univ : Finset Bool)).image
      fun p => AuxArc.oldAux p.1 ⟨0, by omega⟩ p.2
    let A3 := ((Finset.univ : Finset (Fin (2 * P.hU - 1))) ×ˢ
      ((Finset.univ : Finset (CubePos P.hU)) ×ˢ (Finset.univ : Finset Bool))).image
      fun q => AuxArc.oldMid u q.1 q.2.1 q.2.2
    have hsub : (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inl u ∨ P.headAux a = .inl u) ⊆
        A1 ∪ A2 ∪ A3 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases a with
      | oldAux e k d =>
        fin_cases k <;> cases d <;> simp [tailAux, headAux] at ha
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨(e, false), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨(e, true), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨(e, false), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨(e, true), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩, rfl⟩))
      | oldMid u' t p d =>
        cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(t, p, _), Finset.mem_univ _, rfl⟩)
      | padPort _ _ d => cases d <;> simp [tailAux, headAux] at ha
      | primMid _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
      | bufStart _ _ _ => simp [tailAux, headAux] at ha
      | bufEnd _ _ _ => simp [tailAux, headAux] at ha
      | bufMid _ _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
    have hA1 : A1.card ≤ (Finset.univ.filter fun e : P.E_old => P.tailOld e = u).card * 2 :=
      (Finset.card_image_le).trans (by simp)
    have hA2 : A2.card ≤ (Finset.univ.filter fun e : P.E_old => P.headOld e = u).card * 2 :=
      (Finset.card_image_le).trans (by simp)
    have hA3 : A3.card ≤ 4 * P.hU * 2 ^ P.hU := by
      refine (Finset.card_image_le).trans ?_
      simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool]
      have : 2 * P.hU - 1 ≤ 2 * P.hU := Nat.sub_le _ _
      calc (2 * P.hU - 1) * (2 ^ P.hU * 2)
          ≤ (2 * P.hU) * (2 ^ P.hU * 2) := by gcongr
        _ = 4 * P.hU * 2 ^ P.hU := by ring
    have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  -- Since no auxiliary arc has BOTH `tailAux = inl u` and `headAux = inl u` (by `haux_new`), the two filters are disjoint!
  have hdisj : Disjoint
      (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inl u)
      (Finset.univ.filter fun a : P.AuxArc => P.headAux a = .inl u) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases P.haux_new a with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [h1] at hx; cases hx
    · rw [h2] at hx; cases hx
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inl u) ∪
      (Finset.univ.filter fun a : P.AuxArc => P.headAux a = .inl u) =
      (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inl u ∨ P.headAux a = .inl u) := by
    ext a; simp
  rw [heq]; exact hbound

/-- Total auxiliary degree (in + out) of any new vertex `x : P.NewVert`. -/
lemma auxDeg_new_le (Bmax : ℕ) (hBmax : ∀ b : CubePos P.hB, (Finset.univ.filter fun u : P.V_old => P.buck u = b).card ≤ Bmax)
    (Δbuck : ℕ)
    (hΔbuck_t : ∀ b : CubePos P.hB, (Finset.univ.filter fun e : P.E_old => P.buck (P.tailOld e) = b).card ≤ Δbuck)
    (hΔbuck_h : ∀ b : CubePos P.hB, (Finset.univ.filter fun e : P.E_old => P.buck (P.headOld e) = b).card ≤ Δbuck)
    (hΔlbl : ∀ j : CubePos P.hR, (Finset.univ.filter fun e : P.E_old => P.lbl e = j).card ≤ 2 ^ P.hB)
    (x : P.NewVert) :
    (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = Sum.inr x).card +
    (Finset.univ.filter fun a : P.AuxArc => P.headAux a = Sum.inr x).card ≤
      8 * Δbuck + 4 * Bmax * P.hU * 2 ^ P.hU + 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := by
  classical
  -- Note: every auxiliary arc has `tailAux a ≠ headAux a` (never a self-loop on a new vertex,
  -- since `oldAux` / `padPort` / `primMid` / `buf*` always go between a bucket and a board col or old vert)
  -- So `card(tail = inr x) + card(head = inr x) ≤ 2 * card(tail = inr x ∨ head = inr x)`!
  -- Actually even simpler: bound `card(tail = inr x ∨ head = inr x)` and check disjointness!
  have hne_loop : ∀ a : P.AuxArc, P.tailAux a ≠ P.headAux a := by
    intro a
    cases a with
    | oldAux e k d => fin_cases k <;> cases d <;> simp [tailAux, headAux]
    | padPort _ _ d => cases d <;> simp [tailAux, headAux]
    | oldMid _ _ _ d => cases d <;> simp [tailAux, headAux]
    | primMid _ _ _ d => cases d <;> simp [tailAux, headAux]
    | bufStart _ _ _ => simp [tailAux, headAux]
    | bufEnd _ _ _ => simp [tailAux, headAux]
    | bufMid _ _ _ _ d => cases d <;> simp [tailAux, headAux]
  have hdisj : Disjoint
      (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inr x)
      (Finset.univ.filter fun a : P.AuxArc => P.headAux a = .inr x) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne_loop a (h1.trans h2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inr x) ∪
      (Finset.univ.filter fun a : P.AuxArc => P.headAux a = .inr x) =
      (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inr x ∨ P.headAux a = .inr x) := by
    ext a; simp
  rw [heq]
  have hbl_ge1 : 1 ≤ P.boardLen := by have := P.boardLen_ge; omega
  have h2hB_le : 2 * P.hB ≤ P.boardLen := by
    have := P.subLen_ge; unfold boardLen; nlinarith
  cases x with
  | inl b =>
    -- Bucket vertex `b : CubePos hB`:
    -- touches: oldAux (4 copies per tail-in-b or head-in-b), padPort (2 * 2^hR),
    -- oldMid (≤ Bmax * 4 * hU * 2^hU), primMid (≤ 4 * boardLen * 2^hR),
    -- bufStart/bufEnd (≤ 4 * 2*hB * 2^hR), bufMid (≤ 8 * boardLen * 2^hR)
    let T1' := ((Finset.univ.filter fun e : P.E_old => P.buck (P.tailOld e) = b) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).image
      fun p => AuxArc.oldAux p.1 (if p.2.1 then ⟨2, by omega⟩ else ⟨3, by omega⟩) p.2.2
    let T2' := ((Finset.univ.filter fun e : P.E_old => P.buck (P.headOld e) = b) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).image
      fun p => AuxArc.oldAux p.1 (if p.2.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩) p.2.2
    let T3 := ((Finset.univ : Finset (CubePos P.hR)) ×ˢ (Finset.univ : Finset Bool)).image
      fun p => AuxArc.padPort b p.1 p.2
    let T4 := ((Finset.univ.filter fun u : P.V_old => P.buck u = b) ×ˢ
      ((Finset.univ : Finset (Fin (2 * P.hU - 1))) ×ˢ
       ((Finset.univ : Finset (CubePos P.hU)) ×ˢ (Finset.univ : Finset Bool)))).image
      fun p => AuxArc.oldMid p.1 p.2.1 p.2.2.1 p.2.2.2
    let T5 := ((Finset.univ : Finset (Fin (P.boardLen - 1))) ×ˢ
      ((Finset.univ : Finset P.PrimCol) ×ˢ (Finset.univ : Finset Bool))).image
      fun p => AuxArc.primMid p.1 b p.2.1 p.2.2
    let T6 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ (Finset.univ : Finset P.PrimCol)).image
      fun p => AuxArc.bufStart p.1 b p.2
    let T7 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ (Finset.univ : Finset P.PrimCol)).image
      fun p => AuxArc.bufEnd p.1 b p.2
    let T8 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ
      ((Finset.univ : Finset (Fin (P.subLen - 1))) ×ˢ
       ((Finset.univ : Finset P.BufCol) ×ˢ (Finset.univ : Finset Bool)))).image
      fun p => AuxArc.bufMid p.1 p.2.1 b p.2.2.1 p.2.2.2
    have hsub : (Finset.univ.filter fun a : P.AuxArc => P.tailAux a = .inr (.inl b) ∨ P.headAux a = .inr (.inl b)) ⊆
        T1' ∪ T2' ∪ T3 ∪ T4 ∪ T5 ∪ T6 ∪ T7 ∪ T8 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases a with
      | oldAux e k d =>
        fin_cases k <;> cases d <;> simp [tailAux, headAux] at ha
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(e, true, false), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(e, true, true), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(e, false, false), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(e, false, true), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, true, false), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, true, true), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, false, false), by simp [ha], rfl⟩)))))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, false, true), by simp [ha], rfl⟩)))))))
      | padPort x j d =>
        cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, _), Finset.mem_univ _, rfl⟩))))))
      | oldMid u t p d =>
        cases d <;> simp [tailAux, headAux] at ha <;>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(u, t, p, _), by simp [ha], rfl⟩)))))
      | primMid t x i d =>
        cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(t, i, _), Finset.mem_univ _, rfl⟩))))
      | bufStart s x i =>
        simp [tailAux, headAux] at ha; subst ha
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩)))
      | bufEnd s x i =>
        simp [tailAux, headAux] at ha; subst ha
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩))
      | bufMid s sub x bf d =>
        cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, sub, bf, _), Finset.mem_univ _, rfl⟩)
    have hT1 : T1'.card ≤ 4 * Δbuck := by
      refine (Finset.card_image_le).trans ?_
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have := hΔbuck_t b; omega
    have hT2 : T2'.card ≤ 4 * Δbuck := by
      refine (Finset.card_image_le).trans ?_
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have := hΔbuck_h b; omega
    have hT3 : T3.card ≤ 2 * 2 ^ P.hR := (Finset.card_image_le).trans (by simp [CubePos]; omega)
    have hT4 : T4.card ≤ 4 * Bmax * P.hU * 2 ^ P.hU := by
      refine (Finset.card_image_le).trans ?_
      simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool]
      have hB := hBmax b
      have h1 : 2 * P.hU - 1 ≤ 2 * P.hU := Nat.sub_le _ _
      calc (Finset.univ.filter fun u : P.V_old => P.buck u = b).card * ((2 * P.hU - 1) * (2 ^ P.hU * 2))
          ≤ Bmax * ((2 * P.hU) * (2 ^ P.hU * 2)) := by gcongr
        _ = 4 * Bmax * P.hU * 2 ^ P.hU := by ring
    have hT5 : T5.card ≤ 4 * P.boardLen * 2 ^ P.hR := by
      refine (Finset.card_image_le).trans ?_
      simp only [PrimCol, CubePos, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      have h1 : P.boardLen - 1 ≤ P.boardLen := Nat.sub_le _ _
      calc (P.boardLen - 1) * (2 * 2 ^ P.hR * 2)
          ≤ P.boardLen * (2 * 2 ^ P.hR * 2) := by gcongr
        _ = 4 * P.boardLen * 2 ^ P.hR := by ring
    have hT6 : T6.card ≤ 2 * P.boardLen * 2 ^ P.hR := by
      refine (Finset.card_image_le).trans ?_
      simp only [PrimCol, CubePos, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      calc 2 * P.hB * (2 * 2 ^ P.hR)
          ≤ P.boardLen * (2 * 2 ^ P.hR) := by gcongr
        _ = 2 * P.boardLen * 2 ^ P.hR := by ring
    have hT7 : T7.card ≤ 2 * P.boardLen * 2 ^ P.hR := by
      refine (Finset.card_image_le).trans ?_
      simp only [PrimCol, CubePos, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      calc 2 * P.hB * (2 * 2 ^ P.hR)
          ≤ P.boardLen * (2 * 2 ^ P.hR) := by gcongr
        _ = 2 * P.boardLen * 2 ^ P.hR := by ring
    have hT8 : T8.card ≤ 8 * P.boardLen * 2 ^ P.hR := by
      refine (Finset.card_image_le).trans ?_
      simp only [BufCol, PrimCol, CubePos, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      have h3 : P.subLen - 1 ≤ P.subLen := Nat.sub_le _ _
      have h4 : 2 * P.hB * P.subLen = P.boardLen := rfl
      calc 2 * P.hB * ((P.subLen - 1) * (2 * (2 * 2 ^ P.hR) * 2))
          ≤ 2 * P.hB * (P.subLen * (2 * (2 * 2 ^ P.hR) * 2)) := by gcongr
        _ = 8 * (2 * P.hB * P.subLen) * 2 ^ P.hR := by ring
        _ = 8 * P.boardLen * 2 ^ P.hR := by rw [h4]
    have hT3' : T3.card ≤ 2 * P.boardLen * 2 ^ P.hR := by
      calc T3.card ≤ 2 * 1 * 2 ^ P.hR := by omega
        _ ≤ 2 * P.boardLen * 2 ^ P.hR := by gcongr
    have hU := Finset.card_le_card hsub
    have hU1 := Finset.card_union_le (T1' ∪ T2' ∪ T3 ∪ T4 ∪ T5 ∪ T6 ∪ T7) T8
    have hU2 := Finset.card_union_le (T1' ∪ T2' ∪ T3 ∪ T4 ∪ T5 ∪ T6) T7
    have hU3 := Finset.card_union_le (T1' ∪ T2' ∪ T3 ∪ T4 ∪ T5) T6
    have hU4 := Finset.card_union_le (T1' ∪ T2' ∪ T3 ∪ T4) T5
    have hU5 := Finset.card_union_le (T1' ∪ T2' ∪ T3) T4
    have hU6 := Finset.card_union_le (T1' ∪ T2') T3
    have hU7 := Finset.card_union_le T1' T2'
    have hBR : 18 * P.boardLen * 2 ^ P.hR ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := by
      have : 18 * P.boardLen * 2 ^ P.hR ≤ 24 * P.boardLen * 2 ^ P.hR := by gcongr; decide
      calc 18 * P.boardLen * 2 ^ P.hR ≤ 24 * P.boardLen * 2 ^ P.hR := this
        _ ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hsumR :
        2 * P.boardLen * 2 ^ P.hR + 4 * P.boardLen * 2 ^ P.hR +
        2 * P.boardLen * 2 ^ P.hR + 2 * P.boardLen * 2 ^ P.hR +
        8 * P.boardLen * 2 ^ P.hR = 18 * P.boardLen * 2 ^ P.hR := by ring
    omega
  | inr col =>
    -- Board column vertex `col : BoardCol`:
    cases col with
    | inl i =>
      -- Primary column `i = (isPad, j)`:
      -- touches: oldAux (4 * 2^hB if real), padPort (2 * 2^hB if pad), primMid (2 * boardLen * 2^hB)
      let U1 := ((Finset.univ.filter fun e : P.E_old => P.lbl e = i.2) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).image
        fun p => AuxArc.oldAux p.1 (if p.2.1 then ⟨1, by omega⟩ else ⟨2, by omega⟩) p.2.2
      let U2 := ((Finset.univ : Finset (CubePos P.hB)) ×ˢ (Finset.univ : Finset Bool)).image
        fun p => AuxArc.padPort p.1 i.2 p.2
      let U3 := ((Finset.univ : Finset (Fin (P.boardLen - 1))) ×ˢ
        ((Finset.univ : Finset (CubePos P.hB)) ×ˢ (Finset.univ : Finset Bool))).image
        fun p => AuxArc.primMid p.1 p.2.1 i p.2.2
      have hsub : (Finset.univ.filter fun a : P.AuxArc =>
          P.tailAux a = .inr (.inr (.inl i)) ∨ P.headAux a = .inr (.inr (.inl i))) ⊆ U1 ∪ U2 ∪ U3 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        cases a with
        | oldAux e k d =>
          fin_cases k <;> cases d <;> simp [tailAux, headAux] at ha
          · rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, true, false), by simp [ha.2], rfl⟩))
          · rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, true, true), by simp [ha.2], rfl⟩))
          · rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, false, false), by simp [ha.2], rfl⟩))
          · rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨(e, false, true), by simp [ha.2], rfl⟩))
        | padPort x j d =>
          cases d
          · simp [tailAux, headAux] at ha
            rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(x, false), Finset.mem_univ _, by simp [ha.2]⟩))
          · simp [tailAux, headAux] at ha
            rcases i with ⟨bi, ji⟩; simp only [Prod.mk.injEq] at ha
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(x, true), Finset.mem_univ _, by simp [ha.2]⟩))
        | oldMid _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
        | primMid t x i' d =>
          cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(t, x, _), Finset.mem_univ _, rfl⟩)
        | bufStart _ _ _ => simp [tailAux, headAux] at ha
        | bufEnd _ _ _ => simp [tailAux, headAux] at ha
        | bufMid _ _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
      have hU1 : U1.card ≤ 4 * P.boardLen * 2 ^ P.hB := by
        have h0 : U1.card ≤ 4 * 2 ^ P.hB := by
          refine (Finset.card_image_le).trans ?_
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
          have := hΔlbl i.2; omega
        calc U1.card ≤ 4 * 1 * 2 ^ P.hB := by omega
          _ ≤ 4 * P.boardLen * 2 ^ P.hB := by gcongr
      have hU2 : U2.card ≤ 2 * P.boardLen * 2 ^ P.hB := by
        have h0 : U2.card ≤ 2 * 2 ^ P.hB := (Finset.card_image_le).trans (by simp [CubePos]; omega)
        calc U2.card ≤ 2 * 1 * 2 ^ P.hB := by omega
          _ ≤ 2 * P.boardLen * 2 ^ P.hB := by gcongr
      have hU3 : U3.card ≤ 2 * P.boardLen * 2 ^ P.hB := by
        refine (Finset.card_image_le).trans ?_
        simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_bool]
        have h1 : P.boardLen - 1 ≤ P.boardLen := Nat.sub_le _ _
        calc (P.boardLen - 1) * (2 ^ P.hB * 2)
            ≤ P.boardLen * (2 ^ P.hB * 2) := by gcongr
          _ = 2 * P.boardLen * 2 ^ P.hB := by ring
      have hcard := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hBB : 8 * P.boardLen * 2 ^ P.hB ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := by
        calc 8 * P.boardLen * 2 ^ P.hB ≤ 24 * P.boardLen * 2 ^ P.hB := by gcongr; decide
          _ ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hsumB : 4 * P.boardLen * 2 ^ P.hB + 2 * P.boardLen * 2 ^ P.hB + 2 * P.boardLen * 2 ^ P.hB =
          8 * P.boardLen * 2 ^ P.hB := by ring
      omega
    | inr bf =>
      -- Buffer column `bf = (d, i)`:
      -- touches: bufStart (2*hB * 2^hB), bufEnd (2*hB * 2^hB), bufMid (2 * boardLen * 2^hB)
      let V1 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ (Finset.univ : Finset (CubePos P.hB))).image
        fun p => AuxArc.bufStart p.1 p.2 bf.2
      let V2 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ (Finset.univ : Finset (CubePos P.hB))).image
        fun p => AuxArc.bufEnd p.1 p.2 bf.2
      let V3 := ((Finset.univ : Finset (Fin (2 * P.hB))) ×ˢ
        ((Finset.univ : Finset (Fin (P.subLen - 1))) ×ˢ
         ((Finset.univ : Finset (CubePos P.hB)) ×ˢ (Finset.univ : Finset Bool)))).image
        fun p => AuxArc.bufMid p.1 p.2.1 p.2.2.1 bf p.2.2.2
      have hsub : (Finset.univ.filter fun a : P.AuxArc =>
          P.tailAux a = .inr (.inr (.inr bf)) ∨ P.headAux a = .inr (.inr (.inr bf))) ⊆ V1 ∪ V2 ∪ V3 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        cases a with
        | oldAux _ k d => fin_cases k <;> cases d <;> simp [tailAux, headAux] at ha
        | padPort _ _ d => cases d <;> simp [tailAux, headAux] at ha
        | oldMid _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
        | primMid _ _ _ d => cases d <;> simp [tailAux, headAux] at ha
        | bufStart s x i =>
          simp [tailAux, headAux] at ha
          rcases bf with ⟨bd, bi⟩; simp only [Prod.mk.injEq] at ha
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(s, x), Finset.mem_univ _, by simp [ha.2]⟩))
        | bufEnd s x i =>
          simp [tailAux, headAux] at ha
          rcases bf with ⟨bd, bi⟩; simp only [Prod.mk.injEq] at ha
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(s, x), Finset.mem_univ _, by simp [ha.2]⟩))
        | bufMid s sub x bf' d =>
          cases d <;> simp [tailAux, headAux] at ha <;> subst ha <;>
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, sub, x, _), Finset.mem_univ _, rfl⟩)
      have hV1 : V1.card ≤ P.boardLen * 2 ^ P.hB := by
        refine (Finset.card_image_le).trans ?_
        simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool]
        gcongr
      have hV2 : V2.card ≤ P.boardLen * 2 ^ P.hB := by
        refine (Finset.card_image_le).trans ?_
        simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool]
        gcongr
      have hV3 : V3.card ≤ 2 * P.boardLen * 2 ^ P.hB := by
        refine (Finset.card_image_le).trans ?_
        simp only [CubePos, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool]
        have h3 : P.subLen - 1 ≤ P.subLen := Nat.sub_le _ _
        have h4 : 2 * P.hB * P.subLen = P.boardLen := rfl
        calc 2 * P.hB * ((P.subLen - 1) * (2 ^ P.hB * 2))
            ≤ 2 * P.hB * (P.subLen * (2 ^ P.hB * 2)) := by gcongr
          _ = 2 * (2 * P.hB * P.subLen) * 2 ^ P.hB := by ring
          _ = 2 * P.boardLen * 2 ^ P.hB := by rw [h4]
      have hcard := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hBB : 4 * P.boardLen * 2 ^ P.hB ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := by
        calc 4 * P.boardLen * 2 ^ P.hB ≤ 24 * P.boardLen * 2 ^ P.hB := by gcongr; decide
          _ ≤ 24 * P.boardLen * (2 ^ P.hB + 2 ^ P.hR) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hsumV : P.boardLen * 2 ^ P.hB + P.boardLen * 2 ^ P.hB + 2 * P.boardLen * 2 ^ P.hB =
          4 * P.boardLen * 2 ^ P.hB := by ring
      omega

end NetParams

end TCC4.M6
