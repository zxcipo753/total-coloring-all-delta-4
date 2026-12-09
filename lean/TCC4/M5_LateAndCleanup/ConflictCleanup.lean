module

public import TCC4.Contracts

@[expose] public section

/-!
# Conflict Pseudoforest Orientation and 3-Edge / Class-1 Cleanup

Proves the conflict-pseudoforest cleanup theorem (Part (1) of `TCC4.M5Stmt` and the
exterior-cleanup primitive for Theorem 1):
given a proper `q`-edge coloring `φ`, a proper `q`-vertex coloring `f`, and incoming
load `≤ 2` everywhere, the conflict graph `H` has maximum degree `≤ 3`, every connected
component has `|E(C)| ≤ |V(C)|`, and the conflict edges can be recolored with 3 fresh
colors (or 2 fresh colors plus the omitted color `q - 1` in Class 1, avoiding `q - 1`
at every sink vertex).
-/

namespace TCC4.M5

open TCC4.SpecGate

/-! ### 1. Functional Digraph 3-Edge-Coloring Avoiding Color `0` at Sinks -/

section FunctionalDigraph

variable {N : ℕ}

/-- `k`-step iteration of a partial functional map `out : Fin N → Option (Fin N)`. -/
def outStep (out : Fin N → Option (Fin N)) : ℕ → Fin N → Option (Fin N)
  | 0, u => some u
  | k + 1, u => (out u).bind (outStep out k)

lemma outStep_zero (out : Fin N → Option (Fin N)) (u : Fin N) :
    outStep out 0 u = some u := rfl

lemma outStep_succ (out : Fin N → Option (Fin N)) (k : ℕ) (u : Fin N) :
    outStep out (k + 1) u = (out u).bind (outStep out k) := rfl

lemma outStep_one (out : Fin N → Option (Fin N)) (u : Fin N) :
    outStep out 1 u = out u := by
  cases h : out u <;> simp [outStep, h]

lemma outStep_add (out : Fin N → Option (Fin N)) (a b : ℕ) (u : Fin N) :
    outStep out (a + b) u = (outStep out a u).bind (outStep out b) := by
  induction a generalizing u with
  | zero => simp [outStep]
  | succ a ih =>
    rw [Nat.succ_add, outStep_succ, outStep_succ, Option.bind_assoc]
    congr 1
    funext v
    exact ih v

lemma outStep_succ_right (out : Fin N → Option (Fin N)) (k : ℕ) (u : Fin N) :
    outStep out (k + 1) u = (outStep out k u).bind out := by
  rw [outStep_add]
  congr 1
  funext v
  exact outStep_one out v

lemma outStep_of_some {out : Fin N → Option (Fin N)} {k : ℕ} {u v : Fin N}
    (h : out u = some v) : outStep out (k + 1) u = outStep out k v := by
  simp [outStep_succ, h]

/-- A vertex with no outgoing arc. -/
def isSink (out : Fin N → Option (Fin N)) (u : Fin N) : Prop :=
  out u = none

/-- A vertex lying on a directed cycle of `out`. -/
def isCyclic (out : Fin N → Option (Fin N)) (u : Fin N) : Prop :=
  ∃ k : ℕ, 0 < k ∧ outStep out k u = some u

/-- A base vertex is either a sink or cyclic. -/
def isBase (out : Fin N → Option (Fin N)) (u : Fin N) : Prop :=
  isSink out u ∨ isCyclic out u

lemma isCyclic_not_sink {out : Fin N → Option (Fin N)} {u : Fin N}
    (hc : isCyclic out u) : ¬ isSink out u := by
  rcases hc with ⟨k, hk, hstep⟩
  intro hs
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' =>
    rw [outStep_succ, hs] at hstep
    simp at hstep

lemma isCyclic_next {out : Fin N → Option (Fin N)} {u v : Fin N}
    (hc : isCyclic out u) (huv : out u = some v) : isCyclic out v := by
  rcases hc with ⟨k, hk, hstep⟩
  refine ⟨k, hk, ?_⟩
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' =>
    rw [outStep_of_some huv] at hstep
    rw [outStep_succ_right, hstep]
    exact huv

lemma isCyclic_of_step {out : Fin N → Option (Fin N)} {u w : Fin N} {k : ℕ}
    (hc : isCyclic out u) (h : outStep out k u = some w) : isCyclic out w := by
  induction k generalizing u with
  | zero =>
    simp only [outStep_zero, Option.some.injEq] at h
    exact h ▸ hc
  | succ k ih =>
    cases huv : out u with
    | none => exact absurd huv (isCyclic_not_sink hc)
    | some v =>
      rw [outStep_of_some huv] at h
      exact ih (isCyclic_next hc huv) h

lemma exists_reach_base (out : Fin N → Option (Fin N)) (u : Fin N) :
    ∃ k : ℕ, ∃ b : Fin N, outStep out k u = some b ∧ isBase out b := by
  classical
  by_cases hnone : ∃ k : ℕ, outStep out k u = none
  · let k0 := Nat.find hnone
    have hk0 : outStep out k0 u = none := Nat.find_spec hnone
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hkz : k0 = 0 := by omega
      rw [hkz, outStep_zero] at hk0
      simp at hk0
    have hprev_ne : outStep out (k0 - 1) u ≠ none :=
      Nat.find_min hnone (by omega : k0 - 1 < k0)
    cases hb : outStep out (k0 - 1) u with
    | none => exact absurd hb hprev_ne
    | some b =>
      refine ⟨k0 - 1, b, hb, Or.inl ?_⟩
      have hsucc : k0 = (k0 - 1) + 1 := by omega
      rw [hsucc, outStep_succ_right, hb] at hk0
      exact hk0
  · push Not at hnone
    let g : Fin (N + 1) → Fin N := fun i => (outStep out i.1 u).get (Option.isSome_iff_ne_none.2 (hnone i.1))
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have heq_step : outStep out i.1 u = outStep out j.1 u := by
      have hi := Option.some_get (Option.isSome_iff_ne_none.2 (hnone i.1))
      have hj := Option.some_get (Option.isSome_iff_ne_none.2 (hnone j.1))
      dsimp [g] at hge
      rw [← hi, ← hj, hge]
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hge.symm heq_step.symm (by omega)
    let b : Fin N := g i
    have hbi : outStep out i.1 u = some b := (Option.some_get _).symm
    have hbj : outStep out j.1 u = some b := heq_step.symm.trans hbi
    refine ⟨i.1, b, hbi, Or.inr ⟨j.1 - i.1, by omega, ?_⟩⟩
    have hsum : i.1 + (j.1 - i.1) = j.1 := by omega
    rw [← hsum, outStep_add, hbi] at hbj
    exact hbj

/-- Shortest number of `out`-steps from `u` to a base (sink or cyclic) vertex. -/
noncomputable def distToBase (out : Fin N → Option (Fin N)) (u : Fin N) : ℕ := by
  classical
  exact Nat.find (exists_reach_base out u)

lemma distToBase_eq_zero_iff (out : Fin N → Option (Fin N)) (u : Fin N) :
    distToBase out u = 0 ↔ isBase out u := by
  classical
  unfold distToBase
  constructor
  · intro h0
    obtain ⟨b, hb, hbase⟩ := Nat.find_spec (exists_reach_base out u)
    rw [h0, outStep_zero] at hb
    cases Option.some.inj hb
    exact hbase
  · intro hbase
    have hle : Nat.find (exists_reach_base out u) ≤ 0 :=
      Nat.find_min' (exists_reach_base out u) ⟨u, outStep_zero out u, hbase⟩
    omega

lemma distToBase_next_lt {out : Fin N → Option (Fin N)} {u v : Fin N}
    (hnb : ¬ isBase out u) (huv : out u = some v) :
    distToBase out v < distToBase out u := by
  classical
  have hpos : 0 < distToBase out u := by
    by_contra h0
    have hz : distToBase out u = 0 := by omega
    exact hnb ((distToBase_eq_zero_iff out u).1 hz)
  obtain ⟨b, hb, hbase⟩ := Nat.find_spec (exists_reach_base out u)
  have hsucc : distToBase out u = (distToBase out u - 1) + 1 := by omega
  have hb' : outStep out (distToBase out u - 1) v = some b := by
    have h1 : outStep out ((distToBase out u - 1) + 1) u = some b := hsucc ▸ hb
    rwa [outStep_of_some huv] at h1
  have hle : distToBase out v ≤ distToBase out u - 1 :=
    Nat.find_min' (exists_reach_base out v) ⟨b, hb', hbase⟩
  omega

/-- Period of a cyclic vertex (0 if non-cyclic). -/
noncomputable def cycLen (out : Fin N → Option (Fin N)) (u : Fin N) : ℕ := by
  classical
  exact if h : isCyclic out u then Nat.find h else 0

lemma cycLen_pos {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    0 < cycLen out u := by
  classical
  simp only [cycLen, hc, ↓reduceDIte]
  exact (Nat.find_spec hc).1

lemma outStep_cycLen {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    outStep out (cycLen out u) u = some u := by
  classical
  simp only [cycLen, hc, ↓reduceDIte]
  exact (Nat.find_spec hc).2

lemma outStep_ne_self_of_lt_cycLen {out : Fin N → Option (Fin N)} {u : Fin N}
    (hc : isCyclic out u) {k : ℕ} (hk0 : 0 < k) (hk : k < cycLen out u) :
    outStep out k u ≠ some u := by
  classical
  simp only [cycLen, hc, ↓reduceDIte] at hk
  intro heq
  exact Nat.find_min hc hk ⟨hk0, heq⟩

lemma outStep_mod_cycLen {out : Fin N → Option (Fin N)} {u : Fin N}
    (hc : isCyclic out u) (k : ℕ) :
    outStep out k u = outStep out (k % cycLen out u) u := by
  have hmul : ∀ m : ℕ, outStep out (cycLen out u * m) u = some u := by
    intro m
    induction m with
    | zero => simp [outStep_zero]
    | succ m ih =>
      rw [Nat.mul_succ, outStep_add, ih]
      exact outStep_cycLen hc
  have hdiv : cycLen out u * (k / cycLen out u) + k % cycLen out u = k := Nat.div_add_mod k _
  rw [← hdiv, outStep_add, hmul (k / cycLen out u)]
  simp [Option.bind]

lemma cycLen_ge_three {out : Fin N → Option (Fin N)}
    (hno_loop : ∀ u, out u ≠ some u)
    (hno_two : ∀ u v, out u = some v → out v ≠ some u)
    {u : Fin N} (hc : isCyclic out u) :
    3 ≤ cycLen out u := by
  have hpos := cycLen_pos hc
  have hstep := outStep_cycLen hc
  by_contra hlt
  have h12 : cycLen out u = 1 ∨ cycLen out u = 2 := by omega
  rcases h12 with h1 | h2
  · rw [h1, outStep_one] at hstep
    exact hno_loop u hstep
  · rw [h2] at hstep
    cases hv : out u with
    | none => exact isCyclic_not_sink hc hv
    | some v =>
      rw [outStep_of_some hv, outStep_one] at hstep
      exact hno_two u v hv hstep

/-- Vertices reachable from `u` along `out`. -/
noncomputable def reachSet (out : Fin N → Option (Fin N)) (u : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun w => ∃ k : ℕ, outStep out k u = some w

lemma mem_reachSet_iff {out : Fin N → Option (Fin N)} {u w : Fin N} :
    w ∈ reachSet out u ↔ ∃ k : ℕ, outStep out k u = some w := by
  classical
  simp [reachSet]

lemma self_mem_reachSet (out : Fin N → Option (Fin N)) (u : Fin N) :
    u ∈ reachSet out u :=
  mem_reachSet_iff.2 ⟨0, outStep_zero out u⟩

lemma reachSet_symm_of_cyclic {out : Fin N → Option (Fin N)} {u w : Fin N}
    (hc : isCyclic out u) (hw : w ∈ reachSet out u) :
    u ∈ reachSet out w := by
  rcases mem_reachSet_iff.1 hw with ⟨k, hk⟩
  have hmod : outStep out (k % cycLen out u) u = some w := by
    rwa [← outStep_mod_cycLen hc k]
  have hlt : k % cycLen out u < cycLen out u := Nat.mod_lt k (cycLen_pos hc)
  refine mem_reachSet_iff.2 ⟨cycLen out u - k % cycLen out u, ?_⟩
  have hsum : k % cycLen out u + (cycLen out u - k % cycLen out u) = cycLen out u := by omega
  have hstep := outStep_cycLen hc
  rw [← hsum, outStep_add, hmod] at hstep
  exact hstep

lemma reachSet_eq_of_cyclic {out : Fin N → Option (Fin N)} {u w : Fin N}
    (hc : isCyclic out u) (hw : w ∈ reachSet out u) :
    reachSet out w = reachSet out u := by
  have hcw : isCyclic out w := by
    rcases mem_reachSet_iff.1 hw with ⟨k, hk⟩
    exact isCyclic_of_step hc hk
  have huw : u ∈ reachSet out w := reachSet_symm_of_cyclic hc hw
  ext z
  simp only [mem_reachSet_iff]
  constructor
  · rintro ⟨k₂, hk₂⟩
    rcases mem_reachSet_iff.1 hw with ⟨k₁, hk₁⟩
    exact ⟨k₁ + k₂, by rw [outStep_add, hk₁]; exact hk₂⟩
  · rintro ⟨k₂, hk₂⟩
    rcases mem_reachSet_iff.1 huw with ⟨k₁, hk₁⟩
    exact ⟨k₁ + k₂, by rw [outStep_add, hk₁]; exact hk₂⟩

lemma cycLen_eq_of_mem_reachSet {out : Fin N → Option (Fin N)} {u w : Fin N}
    (hc : isCyclic out u) (hw : w ∈ reachSet out u) :
    cycLen out w = cycLen out u := by
  have hcw : isCyclic out w := by
    rcases mem_reachSet_iff.1 hw with ⟨k, hk⟩
    exact isCyclic_of_step hc hk
  have hle : ∀ a b : Fin N, isCyclic out a → b ∈ reachSet out a → cycLen out b ≤ cycLen out a := by
    intro a b hca hba
    rcases mem_reachSet_iff.1 hba with ⟨k, hk⟩
    have hcb : isCyclic out b := isCyclic_of_step hca hk
    have hstep : outStep out (cycLen out a) b = some b := by
      have h1 : outStep out (k + cycLen out a) a = outStep out (cycLen out a + k) a := by
        rw [Nat.add_comm]
      rw [outStep_add, hk] at h1
      rw [outStep_add, outStep_cycLen hca] at h1
      exact h1.trans hk
    classical
    simp only [cycLen, hcb, ↓reduceDIte]
    exact Nat.find_min' hcb ⟨cycLen_pos hca, hstep⟩
  exact le_antisymm (hle u w hc hw) (hle w u hcw (reachSet_symm_of_cyclic hc hw))

/-- Canonical minimum vertex on the cycle of `u`. -/
noncomputable def cycRoot (out : Fin N → Option (Fin N)) (u : Fin N) : Fin N :=
  (reachSet out u).min' ⟨u, self_mem_reachSet out u⟩

lemma cycRoot_mem_reachSet (out : Fin N → Option (Fin N)) (u : Fin N) :
    cycRoot out u ∈ reachSet out u :=
  Finset.min'_mem _ _

lemma cycRoot_isCyclic {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    isCyclic out (cycRoot out u) := by
  rcases mem_reachSet_iff.1 (cycRoot_mem_reachSet out u) with ⟨k, hk⟩
  exact isCyclic_of_step hc hk

lemma cycRoot_eq_of_mem_reachSet {out : Fin N → Option (Fin N)} {u w : Fin N}
    (hc : isCyclic out u) (hw : w ∈ reachSet out u) :
    cycRoot out w = cycRoot out u := by
  unfold cycRoot
  congr 1
  exact reachSet_eq_of_cyclic hc hw

lemma cycRoot_eq_next {out : Fin N → Option (Fin N)} {u v : Fin N}
    (hc : isCyclic out u) (huv : out u = some v) :
    cycRoot out v = cycRoot out u :=
  cycRoot_eq_of_mem_reachSet hc (mem_reachSet_iff.2 ⟨1, by rwa [outStep_one]⟩)

lemma exists_from_cycRoot {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    ∃ k : ℕ, outStep out k (cycRoot out u) = some u :=
  mem_reachSet_iff.1 (reachSet_symm_of_cyclic hc (cycRoot_mem_reachSet out u))

/-- Position of a cyclic vertex `u` starting from `cycRoot out u`. -/
noncomputable def cycPos (out : Fin N → Option (Fin N)) (u : Fin N) : ℕ := by
  classical
  exact if h : isCyclic out u then Nat.find (exists_from_cycRoot h) else 0

lemma outStep_cycPos {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    outStep out (cycPos out u) (cycRoot out u) = some u := by
  classical
  simp only [cycPos, hc, ↓reduceDIte]
  exact Nat.find_spec (exists_from_cycRoot hc)

lemma cycPos_lt_cycLen {out : Fin N → Option (Fin N)} {u : Fin N} (hc : isCyclic out u) :
    cycPos out u < cycLen out (cycRoot out u) := by
  classical
  have hcr := cycRoot_isCyclic hc
  have hstep := outStep_cycPos hc
  rw [outStep_mod_cycLen hcr] at hstep
  have hle : cycPos out u ≤ cycPos out u % cycLen out (cycRoot out u) := by
    have hEq : cycPos out u = Nat.find (exists_from_cycRoot hc) := by
      simp [cycPos, hc]
    rw [hEq]
    exact Nat.find_min' (exists_from_cycRoot hc) (by rw [← hEq]; exact hstep)
  exact lt_of_le_of_lt hle (Nat.mod_lt _ (cycLen_pos hcr))

lemma cycPos_unique_mod {out : Fin N → Option (Fin N)} {r u : Fin N}
    (hcr : isCyclic out r) {a b : ℕ}
    (ha : a < cycLen out r) (hb : b < cycLen out r)
    (hsa : outStep out a r = some u) (hsb : outStep out b r = some u) :
    a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hsb hsa (Ne.symm hne) (by omega)
  have hsum : a + (b - a) = b := by omega
  rw [← hsum, outStep_add, hsa] at hsb
  have hcu : isCyclic out u := isCyclic_of_step hcr hsa
  have hlen_eq : cycLen out u = cycLen out r :=
    cycLen_eq_of_mem_reachSet hcr (mem_reachSet_iff.2 ⟨a, hsa⟩)
  exact outStep_ne_self_of_lt_cycLen hcu (by omega) (by omega) hsb

lemma cycPos_next {out : Fin N → Option (Fin N)} {u v : Fin N}
    (hc : isCyclic out u) (huv : out u = some v) :
    cycPos out v = (cycPos out u + 1) % cycLen out (cycRoot out u) := by
  have hcv : isCyclic out v := isCyclic_next hc huv
  have hreq : cycRoot out v = cycRoot out u := cycRoot_eq_next hc huv
  have hcr : isCyclic out (cycRoot out u) := cycRoot_isCyclic hc
  have hv_step : outStep out (cycPos out v) (cycRoot out u) = some v := by
    rw [← hreq]; exact outStep_cycPos hcv
  have hu_step : outStep out ((cycPos out u + 1) % cycLen out (cycRoot out u)) (cycRoot out u) = some v := by
    rw [← outStep_mod_cycLen hcr, outStep_succ_right, outStep_cycPos hc]
    exact huv
  exact cycPos_unique_mod hcr (hreq ▸ cycPos_lt_cycLen hcv)
    (Nat.mod_lt _ (cycLen_pos hcr)) hv_step hu_step

lemma cyc_pred_unique {out : Fin N → Option (Fin N)} {u₁ u₂ v : Fin N}
    (hc₁ : isCyclic out u₁) (hc₂ : isCyclic out u₂)
    (h₁ : out u₁ = some v) (h₂ : out u₂ = some v) :
    u₁ = u₂ := by
  have hr₁ : cycRoot out u₁ = cycRoot out v := (cycRoot_eq_next hc₁ h₁).symm
  have hr₂ : cycRoot out u₂ = cycRoot out v := (cycRoot_eq_next hc₂ h₂).symm
  have hp₁ := cycPos_next hc₁ h₁
  have hp₂ := cycPos_next hc₂ h₂
  rw [hr₁] at hp₁
  rw [hr₂] at hp₂
  have hlt₁ : cycPos out u₁ < cycLen out (cycRoot out v) := hr₁ ▸ cycPos_lt_cycLen hc₁
  have hlt₂ : cycPos out u₂ < cycLen out (cycRoot out v) := hr₂ ▸ cycPos_lt_cycLen hc₂
  have hpos_eq : cycPos out u₁ = cycPos out u₂ := by
    have hmod : (cycPos out u₁ + 1) % cycLen out (cycRoot out v) =
        (cycPos out u₂ + 1) % cycLen out (cycRoot out v) := hp₁.symm.trans hp₂
    by_cases h1 : cycPos out u₁ + 1 = cycLen out (cycRoot out v)
    · by_cases h2 : cycPos out u₂ + 1 = cycLen out (cycRoot out v)
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · by_cases h2 : cycPos out u₂ + 1 = cycLen out (cycRoot out v)
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
  have hs₁ : outStep out (cycPos out u₁) (cycRoot out v) = some u₁ := hr₁ ▸ outStep_cycPos hc₁
  have hs₂ : outStep out (cycPos out u₁) (cycRoot out v) = some u₂ := hpos_eq ▸ hr₂ ▸ outStep_cycPos hc₂
  exact Option.some.inj (hs₁.symm.trans hs₂)

lemma exists_cyc_pred {out : Fin N → Option (Fin N)} {v : Fin N} (hc : isCyclic out v) :
    ∃ u : Fin N, isCyclic out u ∧ out u = some v := by
  have hpos := cycLen_pos hc
  have hstep := outStep_cycLen hc
  have hsplit : cycLen out v = (cycLen out v - 1) + 1 := by omega
  rw [hsplit, outStep_succ_right] at hstep
  cases hu : outStep out (cycLen out v - 1) v with
  | none => rw [hu] at hstep; simp at hstep
  | some u =>
    rw [hu] at hstep
    exact ⟨u, isCyclic_of_step hc hu, hstep⟩

/-! ### 2. Explicit 3-Color Primitives and `tailColor` -/

/-- Next color in `Fin 3`. -/
def other1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Second distinct color in `Fin 3`. -/
def other2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

/-- Unique third color in `Fin 3 \ {a, b}` whenever `a ≠ b`. -/
def thirdColor (a b : Fin 3) : Fin 3 :=
  match a, b with
  | 0, 1 => 2
  | 1, 0 => 2
  | 0, 2 => 1
  | 2, 0 => 1
  | 1, 2 => 0
  | 2, 1 => 0
  | _, _ => 0

lemma other1_ne_self (c : Fin 3) : other1 c ≠ c := by fin_cases c <;> decide
lemma other2_ne_self (c : Fin 3) : other2 c ≠ c := by fin_cases c <;> decide
lemma other1_ne_other2 (c : Fin 3) : other1 c ≠ other2 c := by fin_cases c <;> decide

lemma thirdColor_ne_left {a b : Fin 3} (hab : a ≠ b) : thirdColor a b ≠ a := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma thirdColor_ne_right {a b : Fin 3} (hab : a ≠ b) : thirdColor a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Proper 3-edge coloring of a directed cycle of length `L ≥ 3`. -/
def cycEdgeColor (L pos : ℕ) : Fin 3 :=
  if pos + 1 = L ∧ Odd L then 2
  else if Even pos then 0
  else 1

lemma cycEdgeColor_ne_next {L pos : ℕ} (hL : 3 ≤ L) (hpos : pos < L) :
    cycEdgeColor L pos ≠ cycEdgeColor L ((pos + 1) % L) := by
  unfold cycEdgeColor
  by_cases hlast : pos + 1 = L
  · rw [hlast, Nat.mod_self]
    have h0_ne : ¬ (0 + 1 = L ∧ Odd L) := by omega
    have h0_ev : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [h0_ne, ↓reduceIte, h0_ev]
    by_cases hodd : Odd L
    · simp [hodd]
    · have hevL : Even L := Nat.not_odd_iff_even.1 hodd
      have hne_ev : ¬ Even pos := by
        rcases hevL with ⟨m, hm⟩
        intro ⟨k, hk⟩
        omega
      simp [hodd, hne_ev]
  · rw [Nat.mod_eq_of_lt (by omega : pos + 1 < L)]
    have h1 : ¬ (pos + 1 = L ∧ Odd L) := fun h => hlast h.1
    simp only [h1, ↓reduceIte]
    by_cases hnext : pos + 1 + 1 = L ∧ Odd L
    · have hne_ev : ¬ Even pos := by
        rcases hnext.2 with ⟨m, hm⟩
        intro ⟨k, hk⟩
        omega
      simp [hnext, hne_ev]
    · simp only [hnext, ↓reduceIte]
      by_cases hev : Even pos
      · have hnot : ¬ Even (pos + 1) := by
          rcases hev with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
        simp [hev, hnot]
      · have hev' : Even (pos + 1) := by
          rcases Nat.not_even_iff_odd.1 hev with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        simp [hev, hev']

/-- Deterministic rank (`0` or `1`) of an incoming neighbor `u` at `v`. -/
noncomputable def inRank (out : Fin N → Option (Fin N)) (v u : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin N => out x = some v ∧ x < u).card

lemma inRank_lt_two {out : Fin N → Option (Fin N)}
    (hindeg : ∀ w, (Finset.univ.filter fun x : Fin N => out x = some w).card ≤ 2)
    {u v : Fin N} (huv : out u = some v) :
    inRank out v u < 2 := by
  classical
  unfold inRank
  have hsub : (Finset.univ.filter fun x : Fin N => out x = some v ∧ x < u) ⊂
      (Finset.univ.filter fun x : Fin N => out x = some v) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    · intro heq
      have hmem : u ∈ Finset.univ.filter (fun x : Fin N => out x = some v) := by
        simp [huv]
      rw [← heq] at hmem
      simp at hmem
  have hlt := Finset.card_lt_card hsub
  have hle := hindeg v
  omega

lemma inRank_ne_of_ne {out : Fin N → Option (Fin N)} {u₁ u₂ v : Fin N}
    (h₁ : out u₁ = some v) (h₂ : out u₂ = some v) (hne : u₁ ≠ u₂) :
    inRank out v u₁ ≠ inRank out v u₂ := by
  classical
  wlog hlt : u₁ < u₂ generalizing u₁ u₂
  · exact Ne.symm (this h₂ h₁ hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm))
  unfold inRank
  have hsub : (Finset.univ.filter fun x : Fin N => out x = some v ∧ x < u₁) ⊂
      (Finset.univ.filter fun x : Fin N => out x = some v ∧ x < u₂) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · intro heq
      have hmem : u₁ ∈ Finset.univ.filter (fun x : Fin N => out x = some v ∧ x < u₂) := by
        simp [h₁, hlt]
      rw [← heq] at hmem
      simp at hmem
  exact ne_of_lt (Finset.card_lt_card hsub)

open Classical in
/-- The color assigned to the unique outgoing arc of `u` (when `(out u).isSome`),
defined by well-founded recursion on `distToBase out u`. -/
noncomputable def tailColor (out : Fin N → Option (Fin N)) (u : Fin N) : Fin 3 :=
  if hcu : isCyclic out u then
    have _ := hcu
    cycEdgeColor (cycLen out (cycRoot out u)) (cycPos out u)
  else
    match hv : out u with
    | none => 0
    | some v =>
      if isSink out v then
        if inRank out v u = 0 then 1 else 2
      else if isCyclic out v then
        let L := cycLen out (cycRoot out v)
        let p := cycPos out v
        let c_out := cycEdgeColor L p
        let c_in := cycEdgeColor L ((p + L - 1) % L)
        thirdColor c_in c_out
      else
        let c_out := tailColor out v
        if inRank out v u = 0 then other1 c_out else other2 c_out
termination_by distToBase out u
decreasing_by
  exact distToBase_next_lt (by rintro (hs | hcu'); exact absurd (hv.symm.trans hs) (by simp); exact hcu hcu') hv

lemma tailColor_of_cyclic (out : Fin N → Option (Fin N)) {u : Fin N} (hc : isCyclic out u) :
    tailColor out u = cycEdgeColor (cycLen out (cycRoot out u)) (cycPos out u) := by
  rw [tailColor]
  simp only [hc, ↓reduceDIte]

lemma tailColor_of_to_sink (out : Fin N → Option (Fin N)) {u v : Fin N}
    (hnc : ¬ isCyclic out u) (huv : out u = some v) (hsv : isSink out v) :
    tailColor out u = if inRank out v u = 0 then 1 else 2 := by
  rw [tailColor]
  simp only [hnc, ↓reduceDIte]
  split
  · rename_i heq; rw [huv] at heq; simp at heq
  · rename_i v' heq
    have hv' : v' = v := Option.some.inj (heq.symm.trans huv)
    subst hv'
    simp [hsv]

lemma tailColor_of_to_cyclic (out : Fin N → Option (Fin N)) {u v : Fin N}
    (hnc : ¬ isCyclic out u) (huv : out u = some v) (hcv : isCyclic out v) :
    tailColor out u =
      let L := cycLen out (cycRoot out v)
      let p := cycPos out v
      thirdColor (cycEdgeColor L ((p + L - 1) % L)) (cycEdgeColor L p) := by
  have hns : ¬ isSink out v := isCyclic_not_sink hcv
  rw [tailColor]
  simp only [hnc, ↓reduceDIte]
  split
  · rename_i heq; rw [huv] at heq; simp at heq
  · rename_i v' heq
    have hv' : v' = v := Option.some.inj (heq.symm.trans huv)
    subst hv'
    simp [hns, hcv]

lemma tailColor_of_to_nonbase (out : Fin N → Option (Fin N)) {u v : Fin N}
    (hnc : ¬ isCyclic out u) (huv : out u = some v) (hnbv : ¬ isBase out v) :
    tailColor out u =
      if inRank out v u = 0 then other1 (tailColor out v) else other2 (tailColor out v) := by
  have hns : ¬ isSink out v := fun h => hnbv (Or.inl h)
  have hncv : ¬ isCyclic out v := fun h => hnbv (Or.inr h)
  rw [tailColor]
  simp only [hnc, ↓reduceDIte]
  split
  · rename_i heq; rw [huv] at heq; simp at heq
  · rename_i v' heq
    have hv' : v' = v := Option.some.inj (heq.symm.trans huv)
    subst hv'
    simp [hns, hncv]

/-- Helper: cyclic predecessor position identity. -/
lemma cycPos_pred_eq {out : Fin N → Option (Fin N)} {u v : Fin N}
    (hcu : isCyclic out u) (huv : out u = some v) :
    cycPos out u =
      (cycPos out v + cycLen out (cycRoot out v) - 1) % cycLen out (cycRoot out v) := by
  have hr : cycRoot out v = cycRoot out u := cycRoot_eq_next hcu huv
  have hpv := cycPos_next hcu huv
  rw [hr]
  have hlt := cycPos_lt_cycLen hcu
  set L := cycLen out (cycRoot out u)
  set pu := cycPos out u
  by_cases hlast : pu + 1 = L
  · rw [hlast, Nat.mod_self] at hpv
    rw [hpv, zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hpv
    rw [hpv]
    have hcalc : pu + 1 + L - 1 = pu + L := by omega
    rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

lemma tailColor_in_ne_in {out : Fin N → Option (Fin N)}
    (hno_loop : ∀ u, out u ≠ some u)
    (hno_two : ∀ u v, out u = some v → out v ≠ some u)
    (hindeg : ∀ w, (Finset.univ.filter fun x : Fin N => out x = some w).card ≤ 2)
    {u₁ u₂ v : Fin N} (h₁ : out u₁ = some v) (h₂ : out u₂ = some v) (hne : u₁ ≠ u₂) :
    tailColor out u₁ ≠ tailColor out u₂ := by
  by_cases hsv : isSink out v
  · have hnc₁ : ¬ isCyclic out u₁ := fun hc => isCyclic_not_sink (isCyclic_next hc h₁) hsv
    have hnc₂ : ¬ isCyclic out u₂ := fun hc => isCyclic_not_sink (isCyclic_next hc h₂) hsv
    rw [tailColor_of_to_sink out hnc₁ h₁ hsv, tailColor_of_to_sink out hnc₂ h₂ hsv]
    have hr1 := inRank_lt_two hindeg h₁
    have hr2 := inRank_lt_two hindeg h₂
    have hrne := inRank_ne_of_ne h₁ h₂ hne
    split_ifs <;> first | decide | omega
  · by_cases hcv : isCyclic out v
    · -- At most one of `u₁, u₂` is cyclic, and `v` has a cyclic predecessor,
      -- so with `indeg v ≤ 2`, exactly one of `u₁, u₂` is cyclic!
      obtain ⟨uc, huc_c, huc_out⟩ := exists_cyc_pred hcv
      have hmem : ∀ x, out x = some v → x = u₁ ∨ x = u₂ := by
        intro x hx
        by_contra hnot
        push Not at hnot
        have hsub : ({u₁, u₂, x} : Finset (Fin N)) ⊆
            Finset.univ.filter (fun z : Fin N => out z = some v) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u₁, u₂, x} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact hnot.2.symm
          · simp [hne, hnot.1.symm]
        have hle := Finset.card_le_card hsub
        have hind := hindeg v
        omega
      have hL3 : 3 ≤ cycLen out (cycRoot out v) :=
        cycLen_ge_three hno_loop hno_two (cycRoot_isCyclic hcv)
      have hpv_lt : cycPos out v < cycLen out (cycRoot out v) := cycPos_lt_cycLen hcv
      have hpred_ne :
          cycEdgeColor (cycLen out (cycRoot out v))
            ((cycPos out v + cycLen out (cycRoot out v) - 1) % cycLen out (cycRoot out v)) ≠
          cycEdgeColor (cycLen out (cycRoot out v)) (cycPos out v) := by
        set L := cycLen out (cycRoot out v)
        set pv := cycPos out v
        have hnext_eq : ((pv + L - 1) % L + 1) % L = pv := by
          by_cases hp0 : pv = 0
          · rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          · have hsub : pv + L - 1 = (pv - 1) + L := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : pv - 1 < L)]
            have : pv - 1 + 1 = pv := by omega
            rw [this, Nat.mod_eq_of_lt hpv_lt]
        have hne' := cycEdgeColor_ne_next hL3 (Nat.mod_lt (pv + L - 1) (by omega))
        rwa [hnext_eq] at hne'
      rcases hmem uc huc_out with rfl | rfl
      · have hnc₂ : ¬ isCyclic out u₂ := fun hc₂ => hne (cyc_pred_unique huc_c hc₂ h₁ h₂)
        rw [tailColor_of_cyclic out huc_c, tailColor_of_to_cyclic out hnc₂ h₂ hcv]
        rw [← cycRoot_eq_next huc_c h₁, cycPos_pred_eq huc_c h₁]
        exact (thirdColor_ne_left hpred_ne).symm
      · have hnc₁ : ¬ isCyclic out u₁ := fun hc₁ => hne (cyc_pred_unique hc₁ huc_c h₁ h₂)
        rw [tailColor_of_to_cyclic out hnc₁ h₁ hcv, tailColor_of_cyclic out huc_c]
        rw [← cycRoot_eq_next huc_c h₂, cycPos_pred_eq huc_c h₂]
        exact thirdColor_ne_left hpred_ne
    · have hnbv : ¬ isBase out v := fun hb => hb.elim hsv hcv
      have hnc₁ : ¬ isCyclic out u₁ := fun hc => hcv (isCyclic_next hc h₁)
      have hnc₂ : ¬ isCyclic out u₂ := fun hc => hcv (isCyclic_next hc h₂)
      rw [tailColor_of_to_nonbase out hnc₁ h₁ hnbv, tailColor_of_to_nonbase out hnc₂ h₂ hnbv]
      have hr1 := inRank_lt_two hindeg h₁
      have hr2 := inRank_lt_two hindeg h₂
      have hrne := inRank_ne_of_ne h₁ h₂ hne
      split_ifs
      · omega
      · exact other1_ne_other2 _
      · exact (other1_ne_other2 _).symm
      · omega

lemma tailColor_in_ne_out {out : Fin N → Option (Fin N)}
    (hno_loop : ∀ u, out u ≠ some u)
    (hno_two : ∀ u v, out u = some v → out v ≠ some u)
    {u v w : Fin N} (huv : out u = some v) (hvw : out v = some w) :
    tailColor out u ≠ tailColor out v := by
  by_cases hcv : isCyclic out v
  · have hL3 : 3 ≤ cycLen out (cycRoot out v) :=
      cycLen_ge_three hno_loop hno_two (cycRoot_isCyclic hcv)
    have hpv_lt : cycPos out v < cycLen out (cycRoot out v) := cycPos_lt_cycLen hcv
    have hpred_ne :
        cycEdgeColor (cycLen out (cycRoot out v))
          ((cycPos out v + cycLen out (cycRoot out v) - 1) % cycLen out (cycRoot out v)) ≠
        cycEdgeColor (cycLen out (cycRoot out v)) (cycPos out v) := by
      set L := cycLen out (cycRoot out v)
      set pv := cycPos out v
      have hnext_eq : ((pv + L - 1) % L + 1) % L = pv := by
        by_cases hp0 : pv = 0
        · rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self]
        · have hsub : pv + L - 1 = (pv - 1) + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : pv - 1 < L)]
          have : pv - 1 + 1 = pv := by omega
          rw [this, Nat.mod_eq_of_lt hpv_lt]
      have hne' := cycEdgeColor_ne_next hL3 (Nat.mod_lt (pv + L - 1) (by omega))
      rwa [hnext_eq] at hne'
    rw [tailColor_of_cyclic out hcv]
    by_cases hcu : isCyclic out u
    · rw [tailColor_of_cyclic out hcu, ← cycRoot_eq_next hcu huv, cycPos_pred_eq hcu huv]
      exact hpred_ne
    · rw [tailColor_of_to_cyclic out hcu huv hcv]
      exact thirdColor_ne_right hpred_ne
  · have hsv : ¬ isSink out v := fun hs => by unfold isSink at hs; rw [hvw] at hs; simp at hs
    have hnbv : ¬ isBase out v := fun hb => hb.elim hsv hcv
    have hncu : ¬ isCyclic out u := fun hc => hcv (isCyclic_next hc huv)
    rw [tailColor_of_to_nonbase out hncu huv hnbv]
    split_ifs
    · exact other1_ne_self _
    · exact other2_ne_self _

lemma tailColor_ne_zero_of_to_sink {out : Fin N → Option (Fin N)}
    {u v : Fin N} (huv : out u = some v) (hsv : isSink out v) :
    tailColor out u ≠ 0 := by
  have hncu : ¬ isCyclic out u := fun hc => isCyclic_not_sink (isCyclic_next hc huv) hsv
  rw [tailColor_of_to_sink out hncu huv hsv]
  split_ifs <;> decide

end FunctionalDigraph

/-! ### 3. Main Conflict Pseudoforest Cleanup Theorem -/

/-- Strong form of Conflict Pseudoforest Cleanup (Part (1) of `TCC4.M5Stmt`),
also recording that every recolored conflict edge receives a cleanup color
(i.e. `≥ q - 1` in Class 1, and `≥ q` in Class 2). -/
theorem conflict_cleanup_strong
    (N q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (f : Fin N → Fin q) (isClass1 : Bool)
    (hφ : IsProperEdgeColoring G q φ)
    (hf : IsProperVertexColoring G q f)
    (hload : ∀ w : Fin N, incomingLoad G φ f w ≤ 2)
    (hC1 : isClass1 = true → 0 < q ∧ ∀ e : G.edgeSet, (φ e).1 < q - 1) :
    let K : ℕ := if isClass1 then q + 2 else q + 3
    let fv : Fin N → Fin K := fun v => Fin.castLE (by cases isClass1 <;> simp [K]) (f v)
    let φ' : G.edgeSet → Fin K := fun e => Fin.castLE (by cases isClass1 <;> simp [K]) (φ e)
    ∃ fe : G.edgeSet → Fin K,
      IsTotalColoring G K fv fe ∧
      (∀ e : G.edgeSet, (∀ w ∈ (e : Sym2 (Fin N)), fv w ≠ φ' e) → fe e = φ' e) ∧
      (∀ e : G.edgeSet, (∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e) →
        if isClass1 then q - 1 ≤ (fe e).1 else q ≤ (fe e).1) ∧
      MaxDegreeLeThree (conflictGraph G φ' fv) ∧
      EachComponentTreeOrUnicyclic (conflictGraph G φ' fv) := by
  classical
  dsimp only
  set K : ℕ := if isClass1 then q + 2 else q + 3
  have hqK : q ≤ K := by cases isClass1 <;> simp [K]
  let fv : Fin N → Fin K := fun v => Fin.castLE hqK (f v)
  let φ' : G.edgeSet → Fin K := fun e => Fin.castLE hqK (φ e)
  let H := conflictGraph G φ' fv
  -- Define canonical outgoing conflict arc `out u`.
  let out : Fin N → Option (Fin N) := fun u =>
    if h : ∃ w : Fin N, ∃ hadj : G.Adj u w, f u = φ ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ then
      some (Classical.choose h)
    else none
  have hout_spec : ∀ u w : Fin N,
      out u = some w ↔ ∃ hadj : G.Adj u w, f u = φ ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ := by
    intro u w
    constructor
    · intro h
      dsimp only [out] at h
      split_ifs at h with hex
      have hEq : Classical.choose hex = w := Option.some.inj h
      subst hEq
      exact Classical.choose_spec hex
    · rintro ⟨hadj, heq⟩
      have hex : ∃ w' : Fin N, ∃ h' : G.Adj u w', f u = φ ⟨s(u, w'), G.mem_edgeSet.2 h'⟩ :=
        ⟨w, hadj, heq⟩
      dsimp only [out]
      simp only [hex, ↓reduceDIte]
      congr 1
      obtain ⟨h', heq'⟩ := Classical.choose_spec hex
      set w' := Classical.choose hex
      by_contra hne
      have he_ne :
          (⟨s(u, w'), G.mem_edgeSet.2 h'⟩ : G.edgeSet) ≠ ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ := by
        intro hs
        have hsym : s(u, w') = s(u, w) := congrArg Subtype.val hs
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, hww⟩ | ⟨_, hw'u⟩
        · exact hne hww
        · exact G.loopless.irrefl u (hw'u ▸ h')
      exact hφ _ _ he_ne ⟨u, Sym2.mem_mk_left u w', Sym2.mem_mk_left u w⟩ (heq'.symm.trans heq)
  have hno_loop : ∀ u, out u ≠ some u := by
    intro u h
    obtain ⟨hadj, _⟩ := (hout_spec u u).1 h
    exact G.loopless.irrefl u hadj
  have hno_two : ∀ u w, out u = some w → out w ≠ some u := by
    intro u w huw hwu
    obtain ⟨hadj, hequ⟩ := (hout_spec u w).1 huw
    obtain ⟨hadj', heqw⟩ := (hout_spec w u).1 hwu
    have he_eq : (⟨s(w, u), G.mem_edgeSet.2 hadj'⟩ : G.edgeSet) =
        ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ := Subtype.ext Sym2.eq_swap
    rw [he_eq] at heqw
    exact hf u w hadj (hequ.trans heqw.symm)
  have hindeg : ∀ w : Fin N, (Finset.univ.filter fun u : Fin N => out u = some w).card ≤ 2 := by
    intro w
    have hlw := hload w
    unfold incomingLoad at hlw
    have hcard : (Finset.univ.filter fun u : Fin N => out u = some w).card =
        (Finset.univ.filter fun u : Fin N =>
          ∃ h : G.Adj u w, f u = φ ⟨s(u, w), G.mem_edgeSet.2 h⟩).card := by
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hout_spec u w
    rw [hcard]
    convert hlw
  have hH_iff : ∀ u w : Fin N, H.Adj u w ↔ out u = some w ∨ out w = some u := by
    intro u w
    constructor
    · rintro ⟨hadj, hor⟩
      rcases hor with h1 | h2
      · left
        exact (hout_spec u w).2 ⟨hadj, Fin.castLE_injective hqK h1⟩
      · right
        have he_eq : (⟨s(w, u), G.mem_edgeSet.2 hadj.symm⟩ : G.edgeSet) =
            ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ := Subtype.ext Sym2.eq_swap
        refine (hout_spec w u).2 ⟨hadj.symm, ?_⟩
        rw [he_eq]
        exact Fin.castLE_injective hqK h2
    · rintro (huw | hwu)
      · obtain ⟨hadj, heq⟩ := (hout_spec u w).1 huw
        exact ⟨hadj, Or.inl (congrArg (Fin.castLE hqK) heq)⟩
      · obtain ⟨hadj, heq⟩ := (hout_spec w u).1 hwu
        have he_eq : (⟨s(u, w), G.mem_edgeSet.2 hadj.symm⟩ : G.edgeSet) =
            ⟨s(w, u), G.mem_edgeSet.2 hadj⟩ := Subtype.ext Sym2.eq_swap
        refine ⟨hadj.symm, Or.inr ?_⟩
        rw [he_eq]
        exact congrArg (Fin.castLE hqK) heq
  -- Map each conflict edge `e` to its unique tail vertex `edgeTail e`.
  have hex_tail : ∀ e : G.edgeSet, (∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e) →
      ∃ u : Fin N, u ∈ (e : Sym2 (Fin N)) ∧
        ∀ v : Fin N, (e : Sym2 (Fin N)) = s(u, v) → out u = some v := by
    intro e ⟨w, hw, heq⟩
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.1 hz
      simp only [Sym2.mem_iff] at hw
      rcases hw with hwx | hwy
      · subst hwx
        refine ⟨w, Sym2.mem_mk_left w y, fun v hv => ?_⟩
        rw [Sym2.eq_iff] at hv
        rcases hv with ⟨_, hvy⟩ | ⟨_, hyw⟩
        · subst hvy; exact (hout_spec w y).2 ⟨hadj, Fin.castLE_injective hqK heq⟩
        · exact absurd (hyw ▸ hadj) (G.loopless.irrefl w)
      · subst hwy
        refine ⟨w, Sym2.mem_mk_right x w, fun v hv => ?_⟩
        rw [Sym2.eq_iff] at hv
        rcases hv with ⟨hxw, _⟩ | ⟨hxv, _⟩
        · exact absurd (hxw ▸ hadj) (G.loopless.irrefl w)
        · subst hxv
          have he_eq : (⟨s(w, x), G.mem_edgeSet.2 hadj.symm⟩ : G.edgeSet) =
              ⟨s(x, w), hz⟩ := Subtype.ext Sym2.eq_swap
          refine (hout_spec w x).2 ⟨hadj.symm, ?_⟩
          rw [he_eq]
          exact Fin.castLE_injective hqK heq
  -- Map `Fin 3` cleanup colors into `Fin K`.
  let mapClean : Fin 3 → Fin K := fun c =>
    if h1 : isClass1 = true then
      have hqpos : 0 < q := (hC1 h1).1
      match c with
      | 0 => ⟨q - 1, by simp [K, h1]; omega⟩
      | 1 => ⟨q, by simp [K, h1]⟩
      | 2 => ⟨q + 1, by simp [K, h1]⟩
    else
      match c with
      | 0 => ⟨q, by simp [K, h1]⟩
      | 1 => ⟨q + 1, by simp [K, h1]⟩
      | 2 => ⟨q + 2, by simp [K, h1]⟩
  have hmapClean_inj : Function.Injective mapClean := by
    intro c₁ c₂ heq
    by_cases h1 : isClass1 = true
    · have hqpos : 0 < q := (hC1 h1).1
      fin_cases c₁ <;> fin_cases c₂ <;> simp [mapClean, h1, Fin.ext_iff] at heq ⊢ <;> omega
    · fin_cases c₁ <;> fin_cases c₂ <;> simp [mapClean, h1, Fin.ext_iff] at heq ⊢
  have hmapClean_ge : ∀ c : Fin 3, if isClass1 then q - 1 ≤ (mapClean c).1 else q ≤ (mapClean c).1 := by
    intro c
    by_cases h1 : isClass1 = true
    · have hqpos : 0 < q := (hC1 h1).1
      fin_cases c <;> simp [mapClean, h1]
      omega
    · fin_cases c <;> simp [mapClean, h1]
  have hmapClean_ne_seed : ∀ (c : Fin 3) (e : G.edgeSet), mapClean c ≠ φ' e := by
    intro c e heq
    have hval := congrArg Fin.val heq
    have hge := hmapClean_ge c
    by_cases h1 : isClass1 = true
    · have hlt := (hC1 h1).2 e
      simp only [h1, ↓reduceIte] at hge
      simp only [φ', Fin.val_castLE] at hval
      omega
    · have hlt := (φ e).2
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hge
      simp only [φ', Fin.val_castLE] at hval
      omega
  -- Define `fe`: keep non-conflict edges, recolor conflict edge `e` by `mapClean (tailColor out u)`.
  let fe : G.edgeSet → Fin K := fun e =>
    if hconf : ∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e then
      mapClean (tailColor out (Classical.choose (hex_tail e hconf)))
    else
      φ' e
  have hfe_conflict_val : ∀ (e : G.edgeSet) (u v : Fin N),
      (e : Sym2 (Fin N)) = s(u, v) → out u = some v →
      fe e = mapClean (tailColor out u) := by
    intro e u v heq_e huv
    have hconf : ∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e := by
      obtain ⟨hadj, hfu⟩ := (hout_spec u v).1 huv
      refine ⟨u, by rw [heq_e]; exact Sym2.mem_mk_left u v, ?_⟩
      have he_sub : e = ⟨s(u, v), G.mem_edgeSet.2 hadj⟩ := Subtype.ext heq_e
      rw [he_sub]
      exact congrArg (Fin.castLE hqK) hfu
    dsimp only [fe]
    simp only [hconf, ↓reduceDIte]
    congr 2
    set u' := Classical.choose (hex_tail e hconf)
    obtain ⟨hu'_mem, hu'_out⟩ := Classical.choose_spec (hex_tail e hconf)
    have hu'_mem' : u' ∈ s(u, v) := heq_e ▸ hu'_mem
    rw [Sym2.mem_iff] at hu'_mem'
    rcases hu'_mem' with hu'u | hu'v
    · exact hu'u
    · exfalso
      have hvu : out v = some u := by
        rw [← hu'v]
        exact hu'_out u (heq_e.trans Sym2.eq_swap |>.trans (by change s(v, u) = s(u', u); rw [hu'v]))
      exact hno_two u v huv hvu
  have hfe_nonconflict : ∀ e : G.edgeSet,
      (∀ w ∈ (e : Sym2 (Fin N)), fv w ≠ φ' e) → fe e = φ' e := by
    intro e hall
    have hnc : ¬ ∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e := by
      rintro ⟨w, hw, heq⟩
      exact hall w hw heq
    dsimp only [fe]
    simp only [hnc, ↓reduceDIte]
  have hfe_conflict_ge : ∀ e : G.edgeSet,
      (∃ w ∈ (e : Sym2 (Fin N)), fv w = φ' e) →
      if isClass1 then q - 1 ≤ (fe e).1 else q ≤ (fe e).1 := by
    intro e hconf
    dsimp only [fe]
    simp only [hconf, ↓reduceDIte]
    exact hmapClean_ge _
  -- Check `IsTotalColoring G K fv fe`.
  have htot : IsTotalColoring G K fv fe := by
    refine ⟨?_, ?_, ?_⟩
    · -- Proper vertex coloring
      intro u w huw heq
      exact hf u w huw (Fin.castLE_injective hqK heq)
    · -- Proper edge coloring
      intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
      by_cases hc₁ : ∃ x ∈ (e₁ : Sym2 (Fin N)), fv x = φ' e₁
      · by_cases hc₂ : ∃ x ∈ (e₂ : Sym2 (Fin N)), fv x = φ' e₂
        · -- Both conflict edges sharing `w`: extract their directed arcs and apply `tailColor`
          obtain ⟨u₁, hu₁_mem, hu₁_out⟩ := hex_tail e₁ hc₁
          obtain ⟨u₂, hu₂_mem, hu₂_out⟩ := hex_tail e₂ hc₂
          rcases e₁ with ⟨z₁, hz₁⟩
          rcases e₂ with ⟨z₂, hz₂⟩
          induction z₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction z₂ using Sym2.ind with
            | _ a₂ b₂ =>
              have hne_sym : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
              -- Identify the other endpoint of each edge relative to `w`
              have h1 : ∃ v₁, s(a₁, b₁) = s(w, v₁) := by
                rw [Sym2.mem_iff] at hw₁
                rcases hw₁ with rfl | rfl
                · exact ⟨b₁, rfl⟩
                · exact ⟨a₁, Sym2.eq_swap⟩
              have h2 : ∃ v₂, s(a₂, b₂) = s(w, v₂) := by
                rw [Sym2.mem_iff] at hw₂
                rcases hw₂ with rfl | rfl
                · exact ⟨b₂, rfl⟩
                · exact ⟨a₂, Sym2.eq_swap⟩
              rcases h1 with ⟨v₁, hv₁⟩
              rcases h2 with ⟨v₂, hv₂⟩
              have hv_ne : v₁ ≠ v₂ := fun h => hne_sym (hv₁.trans (h ▸ hv₂.symm))
              have hdir1 : out w = some v₁ ∨ out v₁ = some w := by
                dsimp only at hu₁_mem
                rw [hv₁, Sym2.mem_iff] at hu₁_mem
                rcases hu₁_mem with huw | huv
                · left; rw [← huw]; exact hu₁_out v₁ (hv₁.trans (by rw [huw]))
                · right; rw [← huv]; exact hu₁_out w (hv₁.trans Sym2.eq_swap |>.trans (by rw [huv]))
              have hdir2 : out w = some v₂ ∨ out v₂ = some w := by
                dsimp only at hu₂_mem
                rw [hv₂, Sym2.mem_iff] at hu₂_mem
                rcases hu₂_mem with huw | huv
                · left; rw [← huw]; exact hu₂_out v₂ (hv₂.trans (by rw [huw]))
                · right; rw [← huv]; exact hu₂_out w (hv₂.trans Sym2.eq_swap |>.trans (by rw [huv]))
              intro heq_fe
              rcases hdir1 with h1o | h1i <;> rcases hdir2 with h2o | h2i
              · exact hv_ne (Option.some.inj (h1o.symm.trans h2o))
              · rw [hfe_conflict_val _ w v₁ hv₁ h1o,
                    hfe_conflict_val _ v₂ w (hv₂.trans Sym2.eq_swap) h2i] at heq_fe
                exact (tailColor_in_ne_out hno_loop hno_two h2i h1o).symm (hmapClean_inj heq_fe)
              · rw [hfe_conflict_val _ v₁ w (hv₁.trans Sym2.eq_swap) h1i,
                    hfe_conflict_val _ w v₂ hv₂ h2o] at heq_fe
                exact tailColor_in_ne_out hno_loop hno_two h1i h2o (hmapClean_inj heq_fe)
              · rw [hfe_conflict_val _ v₁ w (hv₁.trans Sym2.eq_swap) h1i,
                    hfe_conflict_val _ v₂ w (hv₂.trans Sym2.eq_swap) h2i] at heq_fe
                exact tailColor_in_ne_in hno_loop hno_two hindeg h1i h2i hv_ne (hmapClean_inj heq_fe)
        · -- `e₁` conflict, `e₂` non-conflict
          rw [hfe_nonconflict e₂ (by push Not at hc₂; exact hc₂)]
          dsimp only [fe]
          simp only [hc₁, ↓reduceDIte]
          exact hmapClean_ne_seed _ e₂
      · by_cases hc₂ : ∃ x ∈ (e₂ : Sym2 (Fin N)), fv x = φ' e₂
        · -- `e₁` non-conflict, `e₂` conflict
          rw [hfe_nonconflict e₁ (by push Not at hc₁; exact hc₁)]
          dsimp only [fe]
          simp only [hc₂, ↓reduceDIte]
          exact (hmapClean_ne_seed _ e₁).symm
        · -- Both non-conflict
          rw [hfe_nonconflict e₁ (by push Not at hc₁; exact hc₁),
              hfe_nonconflict e₂ (by push Not at hc₂; exact hc₂)]
          intro heq
          exact hφ e₁ e₂ hne ⟨w, hw₁, hw₂⟩ (Fin.castLE_injective hqK heq)
    · -- Vertex-edge incidence `fv w ≠ fe e`
      intro w e hw
      by_cases hconf : ∃ x ∈ (e : Sym2 (Fin N)), fv x = φ' e
      · rcases e with ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ a b =>
          have h1 : ∃ v, s(a, b) = s(w, v) := by
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
          rcases h1 with ⟨v, hv⟩
          obtain ⟨u, hu_mem, hu_out⟩ := hex_tail ⟨s(a, b), hz⟩ hconf
          have hdir : out w = some v ∨ out v = some w := by
            dsimp only at hu_mem
            rw [hv, Sym2.mem_iff] at hu_mem
            rcases hu_mem with huw | huv
            · left; rw [← huw]; exact hu_out v (hv.trans (by rw [huw]))
            · right; rw [← huv]; exact hu_out w (hv.trans Sym2.eq_swap |>.trans (by rw [huv]))
          by_cases h1c : isClass1 = true
          · have hqpos : 0 < q := (hC1 h1c).1
            have hlt_seed := (hC1 h1c).2
            rcases hdir with hwo | hwi
            · rw [hfe_conflict_val _ w v hv hwo]
              -- Since `out w = some v`, `(f w).1 = (φ (w, v)).1 < q - 1`, whereas `mapClean _ ≥ q - 1`
              obtain ⟨hadj, hfw⟩ := (hout_spec w v).1 hwo
              have hltw : (f w).1 < q - 1 := hfw ▸ hlt_seed ⟨s(w, v), G.mem_edgeSet.2 hadj⟩
              have hge := hmapClean_ge (tailColor out w)
              simp only [h1c, ↓reduceIte] at hge
              intro heq
              have hval := congrArg Fin.val heq
              simp only [fv, Fin.val_castLE] at hval
              omega
            · rw [hfe_conflict_val _ v w (hv.trans Sym2.eq_swap) hwi]
              intro heq
              have hval := congrArg Fin.val heq
              simp only [fv, Fin.val_castLE] at hval
              by_cases hfw_eq : (f w).1 = q - 1
              · -- `f w = q - 1`, so `w` is a sink (`out w = none`)!
                have hsw : isSink out w := by
                  by_contra hns
                  cases hx : out w with
                  | none => exact hns hx
                  | some x =>
                    obtain ⟨hadj, hfwx⟩ := (hout_spec w x).1 hx
                    have hltx := hlt_seed ⟨s(w, x), G.mem_edgeSet.2 hadj⟩
                    rw [← hfwx] at hltx
                    omega
                have hne0 := tailColor_ne_zero_of_to_sink hwi hsw
                generalize hcv : tailColor out v = c at hne0 hval
                fin_cases c
                · exact hne0 rfl
                · simp [mapClean, h1c] at hval; omega
                · simp [mapClean, h1c] at hval; omega
              · have hltw : (f w).1 < q - 1 := by
                  have := (f w).2
                  omega
                have hge := hmapClean_ge (tailColor out v)
                simp only [h1c, ↓reduceIte] at hge
                omega
          · -- Class 2: all cleanup colors have value `≥ q`, while `(f w).1 < q`
            have hge := hfe_conflict_ge ⟨s(a, b), hz⟩ hconf
            simp only [h1c, Bool.false_eq_true, ↓reduceIte] at hge
            intro heq
            have hval := congrArg Fin.val heq
            simp only [fv, Fin.val_castLE] at hval
            have hltw := (f w).2
            omega
      · rw [hfe_nonconflict e (by push Not at hconf; exact hconf)]
        intro heq
        exact hconf ⟨w, hw, heq⟩
  -- Check `MaxDegreeLeThree H`.
  have hdeg3 : MaxDegreeLeThree H := by
    intro w
    have hsub : (Finset.univ.filter fun u : Fin N => H.Adj w u) ⊆
        (Finset.univ.filter fun u : Fin N => out w = some u) ∪
        (Finset.univ.filter fun u : Fin N => out u = some w) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
      exact (hH_iff w u).1 hu
    have hout_card : (Finset.univ.filter fun u : Fin N => out w = some u).card ≤ 1 := by
      cases hw : out w with
      | none => simp
      | some v =>
        have : (Finset.univ.filter fun u : Fin N => some v = some u) = {v} := by
          ext u; simp [eq_comm]
        rw [this]
        simp
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Finset.univ.filter fun u : Fin N => out w = some u)
      (Finset.univ.filter fun u : Fin N => out u = some w)
    have h3 := hindeg w
    omega
  -- Check `EachComponentTreeOrUnicyclic H`.
  have hcomp : EachComponentTreeOrUnicyclic H := by
    intro c
    -- Map every edge `e` of `H` in component `c` injectively to its unique tail vertex in `c`.
    have hedge_tail : ∀ e ∈ H.edgeFinset, ∃ u : Fin N, u ∈ e ∧
        ∀ v : Fin N, e = s(u, v) → out u = some v := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hadjH : H.Adj x y := H.mem_edgeSet.1 he
        rcases (hH_iff x y).1 hadjH with hxy | hyx
        · refine ⟨x, Sym2.mem_mk_left x y, fun v hv => ?_⟩
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨_, hvy⟩ | ⟨_, hyx'⟩
          · subst hvy; exact hxy
          · exact absurd (hyx' ▸ hxy) (hno_loop x)
        · refine ⟨y, Sym2.mem_mk_right x y, fun v hv => ?_⟩
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨hxy', _⟩ | ⟨hxv, _⟩
          · exact absurd (hxy' ▸ hyx) (hno_loop y)
          · subst hxv; exact hyx
    let tailOf : Sym2 (Fin N) → Fin N := fun e =>
      if h : e ∈ H.edgeFinset then Classical.choose (hedge_tail e h) else c.out
    refine Finset.card_le_card_of_injOn tailOf ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      dsimp only [tailOf]
      simp only [he.1, ↓reduceDIte]
      exact he.2 _ (Classical.choose_spec (hedge_tail e he.1)).1
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      dsimp only [tailOf] at heq
      simp only [he₁.1, he₂.1, ↓reduceDIte] at heq
      set u₁ := Classical.choose (hedge_tail e₁ he₁.1)
      set u₂ := Classical.choose (hedge_tail e₂ he₂.1)
      obtain ⟨hu₁_mem, hu₁_out⟩ := Classical.choose_spec (hedge_tail e₁ he₁.1)
      obtain ⟨hu₂_mem, hu₂_out⟩ := Classical.choose_spec (hedge_tail e₂ he₂.1)
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : ∃ v₁, s(a₁, b₁) = s(u₁, v₁) := by
            rw [Sym2.mem_iff] at hu₁_mem
            rcases hu₁_mem with h | h
            · exact ⟨b₁, by dsimp only [u₁]; rw [h]⟩
            · exact ⟨a₁, Sym2.eq_swap.trans (by dsimp only [u₁]; rw [h])⟩
          have h2 : ∃ v₂, s(a₂, b₂) = s(u₂, v₂) := by
            rw [Sym2.mem_iff] at hu₂_mem
            rcases hu₂_mem with h | h
            · exact ⟨b₂, by dsimp only [u₂]; rw [h]⟩
            · exact ⟨a₂, Sym2.eq_swap.trans (by dsimp only [u₂]; rw [h])⟩
          rcases h1 with ⟨v₁, hv₁⟩
          rcases h2 with ⟨v₂, hv₂⟩
          have ho₁ : out u₁ = some v₁ := hu₁_out v₁ hv₁
          have ho₂ : out u₂ = some v₂ := hu₂_out v₂ hv₂
          rw [heq] at ho₁
          have hv_eq : v₁ = v₂ := Option.some.inj (ho₁.symm.trans ho₂)
          rw [hv₁, hv₂, heq, hv_eq]
  exact ⟨fe, htot, hfe_nonconflict, hfe_conflict_ge, hdeg3, hcomp⟩

/-- Part (1) of `TCC4.M5Stmt` directly from `conflict_cleanup_strong`. -/
theorem m5_part1 :
    ∀ (N q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q) (f : Fin N → Fin q) (isClass1 : Bool),
    let K : ℕ := if isClass1 then q + 2 else q + 3
    IsProperEdgeColoring G q φ →
    IsProperVertexColoring G q f →
    (∀ w : Fin N, incomingLoad G φ f w ≤ 2) →
    (isClass1 = true → 0 < q ∧ ∀ e : G.edgeSet, (φ e).1 < q - 1) →
    ∃ fe : G.edgeSet → Fin K,
      let fv : Fin N → Fin K := fun v => Fin.castLE (by cases isClass1 <;> simp [K]) (f v)
      let φ' : G.edgeSet → Fin K := fun e => Fin.castLE (by cases isClass1 <;> simp [K]) (φ e)
      IsTotalColoring G K fv fe ∧
      (∀ e : G.edgeSet, (∀ w ∈ (e : Sym2 (Fin N)), fv w ≠ φ' e) → fe e = φ' e) ∧
      MaxDegreeLeThree (conflictGraph G φ' fv) ∧
      EachComponentTreeOrUnicyclic (conflictGraph G φ' fv) := by
  intro N q G _ φ f isClass1
  dsimp only
  intro hφ hf hload hC1
  obtain ⟨fe, htot, hkeep, _, hdeg3, hcomp⟩ :=
    conflict_cleanup_strong N q G φ f isClass1 hφ hf hload hC1
  exact ⟨fe, htot, hkeep, hdeg3, hcomp⟩

end TCC4.M5
