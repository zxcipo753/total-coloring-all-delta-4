module

public import TCC4.Contracts
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Self-Contained Resource-Based Permutation LLL and Square-Board Solver

Proves:
1. `perm_lll`: Self-contained resource-based Permutation LLL (`eq:resources`) on finite
   products of symmetric groups `∀ i : Fin k, Equiv.Perm (Fin (q i))` via the single-image
   swap injection (`swap_disjoint_bound`) and inductive resource-clique avoidance.
2. `late_board_calibration`: Numerical bounds for the `R = 1.2, Q = 25` late-row parameters.
3. `square_board_lll`: Abstract solver for `k` square boards satisfying `eq:board`.
-/

namespace TCC4.M5

open scoped BigOperators
open TCC4.SpecGate

/-! ### 1. Abstract Resource-Based Permutation LLL -/

section AbstractPermLLL
open Classical

/-- Product of symmetric groups for `k` square boards of orders `q i`. -/
abbrev PermSpace {k : ℕ} (q : Fin k → ℕ) :=
  ∀ i : Fin k, Equiv.Perm (Fin (q i))

/-- Resource universe: row `(i, .inl r)` or column `(i, .inr c)` of board `i`. -/
abbrev PermRes {k : ℕ} (q : Fin k → ℕ) :=
  (i : Fin k) × (Fin (q i) ⊕ Fin (q i))

/-- An elementary bad event prescribing at most one cell `(r, c)` on each board `i`. -/
structure PermEvent {k : ℕ} (q : Fin k → ℕ) where
  atoms : Finset ((i : Fin k) × (Fin (q i) × Fin (q i)))
  hboards : ∀ a ∈ atoms, ∀ b ∈ atoms, a.1 = b.1 → a = b
  hne : atoms.Nonempty

/-- Event `E` occurs on tuple of permutations `π`. -/
def eventHolds {k : ℕ} {q : Fin k → ℕ} (E : PermEvent q) (π : PermSpace q) : Prop :=
  ∀ a ∈ E.atoms, π a.1 a.2.1 = a.2.2

/-- Resources (rows and columns) touched by event `E`. -/
noncomputable def eventRes {k : ℕ} {q : Fin k → ℕ} (E : PermEvent q) : Finset (PermRes q) :=
  E.atoms.biUnion fun a => {⟨a.1, .inl a.2.1⟩, ⟨a.1, .inr a.2.2⟩}

/-- Denominator `∏_{a ∈ E} q_{a.1}` of event `E`. -/
def eventDenom {k : ℕ} {q : Fin k → ℕ} (E : PermEvent q) : ℕ :=
  ∏ a ∈ E.atoms, q a.1

/-- Probability `1 / ∏_{a ∈ E} q_{a.1}` of event `E`. -/
noncomputable def eventProb {k : ℕ} {q : Fin k → ℕ} (E : PermEvent q) : ℝ :=
  ((eventDenom E : ℕ) : ℝ)⁻¹

lemma eventDenom_pos {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i) (E : PermEvent q) :
    0 < eventDenom E :=
  Finset.prod_pos fun a _ => hq a.1

lemma eventRes_nonempty {k : ℕ} {q : Fin k → ℕ} (E : PermEvent q) :
    (eventRes E).Nonempty := by
  rcases E.hne with ⟨a, ha⟩
  exact ⟨⟨a.1, .inl a.2.1⟩, Finset.mem_biUnion.2 ⟨a, ha, by simp⟩⟩

lemma mem_eventRes_inl {k : ℕ} {q : Fin k → ℕ} {E : PermEvent q}
    {a : (i : Fin k) × (Fin (q i) × Fin (q i))} (ha : a ∈ E.atoms) :
    (⟨a.1, .inl a.2.1⟩ : PermRes q) ∈ eventRes E :=
  Finset.mem_biUnion.2 ⟨a, ha, by simp⟩

lemma mem_eventRes_inr {k : ℕ} {q : Fin k → ℕ} {E : PermEvent q}
    {a : (i : Fin k) × (Fin (q i) × Fin (q i))} (ha : a ∈ E.atoms) :
    (⟨a.1, .inr a.2.2⟩ : PermRes q) ∈ eventRes E :=
  Finset.mem_biUnion.2 ⟨a, ha, by simp⟩

/-- Single-image swap helper on one board `Fin m`: swapping `c` with `x` sends `π₀` (with `π₀ r = c`)
to a permutation mapping `r ↦ x`, and preserves any violation disjoint from `(r, c)`. -/
lemma swap_apply_preserves_disjoint {m : ℕ} (π₀ : Equiv.Perm (Fin m))
    {r c r' c' x : Fin m} (hrc : π₀ r = c) (hr : r' ≠ r) (hc : c' ≠ c)
    (hswap : (Equiv.swap c x * π₀) r' = c') :
    π₀ r' = c' := by
  have hy_ne_c : π₀ r' ≠ c := fun h => hr (π₀.injective (h.trans hrc.symm))
  change Equiv.swap c x (π₀ r') = c' at hswap
  by_cases hyx : π₀ r' = x
  · rw [hyx, Equiv.swap_apply_right] at hswap
    exact absurd hswap.symm hc
  · rw [Equiv.swap_apply_of_ne_of_ne hy_ne_c hyx] at hswap
    exact hswap

/-- Key swap-injection bound: for any event `E` and family `𝒟` disjoint in resources from `E`,
`#{π : E holds ∧ avoid 𝒟} * (∏_{a ∈ E} q_{a.1}) ≤ #{π : avoid 𝒟}`. -/
lemma swap_disjoint_bound {k : ℕ} {q : Fin k → ℕ} {ι : Type*} [Fintype ι]
    (ev : ι → PermEvent q) (E : PermEvent q) (𝒟 : Finset ι)
    (hdisj : ∀ idx ∈ 𝒟, Disjoint (eventRes (ev idx)) (eventRes E)) :
    (Finset.univ.filter fun π : PermSpace q =>
      eventHolds E π ∧ ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π).card * eventDenom E ≤
    (Finset.univ.filter fun π : PermSpace q =>
      ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π).card := by
  let Dom := {π : PermSpace q // eventHolds E π ∧ ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π}
  let Fiber := ∀ a : {a // a ∈ E.atoms}, Fin (q a.1.1)
  let Cod := {π : PermSpace q // ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π}
  let act : Dom × Fiber → PermSpace q := fun ⟨⟨π₀, _⟩, x⟩ i =>
    if h : ∃ a : {a // a ∈ E.atoms}, a.1.1 = i then
      let a := Classical.choose h
      have hai : a.1.1 = i := Classical.choose_spec h
      Equiv.swap (hai ▸ a.1.2.2) (hai ▸ x a) * π₀ i
    else
      π₀ i
  have hact_on : ∀ (π₀ : Dom) (x : Fiber) (a : {a // a ∈ E.atoms}),
      act (π₀, x) a.1.1 = Equiv.swap a.1.2.2 (x a) * π₀.1 a.1.1 := by
    intro π₀ x a
    have hex : ∃ a' : {a // a ∈ E.atoms}, a'.1.1 = a.1.1 := ⟨a, rfl⟩
    dsimp only [act]
    simp only [hex, ↓reduceDIte]
    have haux : ∀ (b : {a // a ∈ E.atoms}) (hb : b.1.1 = a.1.1), b = a →
        Equiv.swap (hb ▸ b.1.2.2) (hb ▸ x b) * π₀.1 a.1.1 =
        Equiv.swap a.1.2.2 (x a) * π₀.1 a.1.1 := by
      rintro b hb rfl; rfl
    exact haux (Classical.choose hex) (Classical.choose_spec hex)
      (Subtype.ext (E.hboards (Classical.choose hex).1 (Classical.choose hex).2 a.1 a.2
        (Classical.choose_spec hex)))
  have hact_off : ∀ (π₀ : Dom) (x : Fiber) (i : Fin k),
      (∀ a ∈ E.atoms, a.1 ≠ i) → act (π₀, x) i = π₀.1 i := by
    intro ⟨π₀, hπ₀⟩ x i hnone
    have hnex : ¬ ∃ a : {a // a ∈ E.atoms}, a.1.1 = i := by
      rintro ⟨⟨a, ha⟩, hai⟩
      exact hnone a ha hai
    dsimp only [act]
    simp only [hnex, ↓reduceDIte]
  have hact_cod : ∀ p : Dom × Fiber, ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) (act p) := by
    rintro ⟨π₀, x⟩ idx hidx hholds
    apply π₀.2.2 idx hidx
    intro b hb
    by_cases hex : ∃ a ∈ E.atoms, a.1 = b.1
    · rcases hex with ⟨a, ha, hab⟩
      rcases a with ⟨i, r, c⟩
      rcases b with ⟨i', r', c'⟩
      dsimp only at hab
      subst hab
      have hswap_eq : (Equiv.swap c (x ⟨⟨i, r, c⟩, ha⟩) * π₀.1 i) r' = c' := by
        have h1 := hholds ⟨i, r', c'⟩ hb
        rw [hact_on π₀ x ⟨⟨i, r, c⟩, ha⟩] at h1
        exact h1
      have hr_ne : r' ≠ r := by
        intro hrr
        have h1 : (⟨i, .inl r'⟩ : PermRes q) ∈ eventRes (ev idx) := mem_eventRes_inl hb
        have h2 : (⟨i, .inl r'⟩ : PermRes q) ∈ eventRes E := by
          rw [hrr]; exact mem_eventRes_inl ha
        exact Finset.disjoint_left.1 (hdisj idx hidx) h1 h2
      have hc_ne : c' ≠ c := by
        intro hcc
        have h1 : (⟨i, .inr c'⟩ : PermRes q) ∈ eventRes (ev idx) := mem_eventRes_inr hb
        have h2 : (⟨i, .inr c'⟩ : PermRes q) ∈ eventRes E := by
          rw [hcc]; exact mem_eventRes_inr ha
        exact Finset.disjoint_left.1 (hdisj idx hidx) h1 h2
      exact swap_apply_preserves_disjoint (π₀.1 i) (π₀.2.1 ⟨i, r, c⟩ ha) hr_ne hc_ne hswap_eq
    · push Not at hex
      have h1 := hholds b hb
      rw [hact_off π₀ x b.1 hex] at h1
      exact h1
  let ψ : Dom × Fiber → Cod := fun p => ⟨act p, hact_cod p⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨π₁, x₁⟩ ⟨π₂, x₂⟩ heq
    have hact_eq : act (π₁, x₁) = act (π₂, x₂) := congrArg Subtype.val heq
    have hx_eq : x₁ = x₂ := by
      funext a
      have hi := congrFun hact_eq a.1.1
      rw [hact_on π₁ x₁ a, hact_on π₂ x₂ a] at hi
      have hval := congrArg (fun σ : Equiv.Perm (Fin (q a.1.1)) => σ a.1.2.1) hi
      change Equiv.swap a.1.2.2 (x₁ a) (π₁.1 a.1.1 a.1.2.1) =
        Equiv.swap a.1.2.2 (x₂ a) (π₂.1 a.1.1 a.1.2.1) at hval
      rw [π₁.2.1 a.1 a.2, π₂.2.1 a.1 a.2, Equiv.swap_apply_left, Equiv.swap_apply_left] at hval
      exact hval
    subst hx_eq
    have hπ_eq : π₁ = π₂ := by
      apply Subtype.ext
      funext i
      have hi := congrFun hact_eq i
      by_cases hex : ∃ a ∈ E.atoms, a.1 = i
      · rcases hex with ⟨a, ha, hai⟩
        subst hai
        rw [hact_on π₁ x₁ ⟨a, ha⟩, hact_on π₂ x₁ ⟨a, ha⟩] at hi
        exact mul_left_cancel hi
      · push Not at hex
        rw [hact_off π₁ x₁ i hex, hact_off π₂ x₁ i hex] at hi
        exact hi
    exact Prod.ext hπ_eq rfl
  have hcard := Fintype.card_le_of_injective ψ hψ_inj
  rw [Fintype.card_prod] at hcard
  have hDom : Fintype.card Dom =
      (Finset.univ.filter fun π : PermSpace q =>
        eventHolds E π ∧ ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π).card := Fintype.card_subtype _
  have hCod : Fintype.card Cod =
      (Finset.univ.filter fun π : PermSpace q =>
        ∀ idx ∈ 𝒟, ¬ eventHolds (ev idx) π).card := Fintype.card_subtype _
  have hFiber : Fintype.card Fiber = eventDenom E := by
    dsimp only [Fiber, eventDenom]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort E.atoms (fun a => q a.1)
  rw [hDom, hCod, hFiber] at hcard
  exact hcard

/-- Probability of avoiding all events indexed by `𝒯`. -/
noncomputable def avoidProb {k : ℕ} {q : Fin k → ℕ} {ι : Type*} [Fintype ι]
    (ev : ι → PermEvent q) (𝒯 : Finset ι) : ℝ :=
  ((Finset.univ.filter fun π : PermSpace q =>
    ∀ idx ∈ 𝒯, ¬ eventHolds (ev idx) π).card : ℝ) /
    (Fintype.card (PermSpace q) : ℝ)

lemma avoidProb_nonneg {k : ℕ} {q : Fin k → ℕ} {ι : Type*} [Fintype ι]
    (ev : ι → PermEvent q) (𝒯 : Finset ι) :
    0 ≤ avoidProb ev 𝒯 := by
  unfold avoidProb
  positivity

lemma avoidProb_empty {k : ℕ} {q : Fin k → ℕ} {ι : Type*} [Fintype ι]
    (ev : ι → PermEvent q) :
    avoidProb ev (∅ : Finset ι) = 1 := by
  have : Nonempty (PermSpace q) := ⟨fun _ => Equiv.refl _⟩
  have hpos : (0 : ℝ) < (Fintype.card (PermSpace q) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  unfold avoidProb
  have hfilt : (Finset.univ.filter fun π : PermSpace q =>
      ∀ idx ∈ (∅ : Finset ι), ¬ eventHolds (ev idx) π) = Finset.univ := by
    ext π; simp
  rw [hfilt, Finset.card_univ]
  exact div_self (ne_of_gt hpos)

/-- **Self-Contained Resource-Based Permutation LLL** (`eq:resources`):
if resource factors `A j ≥ 1` satisfy `∑_{E ∋ j} Pr(E) ∏_{i ∈ R(E) \ {j}} A_i ≤ 1 - 1 / A_j`
at every resource `j`, then some permutation tuple avoids all bad events simultaneously. -/
theorem perm_lll {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    {ι : Type*} [Fintype ι]
    (ev : ι → PermEvent q)
    (A : PermRes q → ℝ)
    (hA_ge : ∀ j : PermRes q, 1 ≤ A j)
    (hres : ∀ j : PermRes q,
      ∑ idx ∈ Finset.univ.filter (fun idx : ι => j ∈ eventRes (ev idx)),
        eventProb (ev idx) * ∏ r ∈ (eventRes (ev idx)).erase j, A r ≤
      1 - (A j)⁻¹) :
    ∃ π : PermSpace q, ∀ idx : ι, ¬ eventHolds (ev idx) π := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (PermSpace q) : ℝ) := by
    have : Nonempty (PermSpace q) := ⟨fun _ => Equiv.refl _⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have hmain : ∀ n : ℕ, ∀ 𝒯 : Finset ι, 𝒯.card = n →
      0 < avoidProb ev 𝒯 ∧
      ∀ j : PermRes q,
        avoidProb ev (𝒯.filter fun idx => j ∉ eventRes (ev idx)) / A j ≤ avoidProb ev 𝒯 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro 𝒯 hcard
      have hratio : ∀ j : PermRes q,
          avoidProb ev (𝒯.filter fun idx => j ∉ eventRes (ev idx)) / A j ≤ avoidProb ev 𝒯 := by
        intro j
        set 𝒱 := 𝒯.filter fun idx => j ∉ eventRes (ev idx)
        set 𝒞 := 𝒯.filter fun idx => j ∈ eventRes (ev idx)
        by_cases hCempty : 𝒞 = ∅
        · have hVeq : 𝒱 = 𝒯 := by
            ext idx
            simp only [𝒱, Finset.mem_filter, and_iff_left_iff_imp]
            intro hmem hj
            have : idx ∈ 𝒞 := Finset.mem_filter.2 ⟨hmem, hj⟩
            rw [hCempty] at this
            simp at this
          rw [hVeq]
          exact div_le_self (avoidProb_nonneg ev 𝒯) (hA_ge j)
        · have hCne : 𝒞.Nonempty := Finset.nonempty_iff_ne_empty.2 hCempty
          have hVlt : 𝒱.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, ?_⟩
            intro heq
            rcases hCne with ⟨idx0, hidx0⟩
            have h1 : idx0 ∈ 𝒯 := (Finset.mem_filter.1 hidx0).1
            have h2 : j ∈ eventRes (ev idx0) := (Finset.mem_filter.1 hidx0).2
            rw [← heq] at h1
            exact (Finset.mem_filter.1 h1).2 h2
          have hpeel : ∀ (S : Finset (PermRes q)) (𝒲 : Finset ι),
              𝒲 ⊆ 𝒱 →
              avoidProb ev (𝒲.filter fun idx => ∀ r ∈ S, r ∉ eventRes (ev idx)) ≤
                (∏ r ∈ S, A r) * avoidProb ev 𝒲 := by
            intro S
            induction S using Finset.induction with
            | empty =>
              intro 𝒲 _
              simp
            | @insert r S' hr ihS =>
              intro 𝒲 hWsub
              set 𝒲₁ := 𝒲.filter fun idx => r ∉ eventRes (ev idx)
              have hW1_sub : 𝒲₁ ⊆ 𝒱 := Finset.Subset.trans (Finset.filter_subset _ _) hWsub
              have hfilt_eq :
                  (𝒲.filter fun idx => ∀ r' ∈ insert r S', r' ∉ eventRes (ev idx)) =
                  (𝒲₁.filter fun idx => ∀ r' ∈ S', r' ∉ eventRes (ev idx)) := by
                ext idx
                simp only [𝒲₁, Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hW, hall⟩
                  exact ⟨⟨hW, hall r (Or.inl rfl)⟩, fun r' hr' => hall r' (Or.inr hr')⟩
                · rintro ⟨⟨hW, hr0⟩, hall⟩
                  refine ⟨hW, fun r' hr' => ?_⟩
                  rcases hr' with rfl | hr'
                  · exact hr0
                  · exact hall r' hr'
              rw [hfilt_eq, Finset.prod_insert hr]
              have hstep1 := ihS 𝒲₁ hW1_sub
              have hW_lt : 𝒲.card < n := lt_of_le_of_lt (Finset.card_le_card hWsub) hVlt
              have hstep2 := (ih 𝒲.card hW_lt 𝒲 rfl).2 r
              have hAr_pos : 0 < A r := lt_of_lt_of_le zero_lt_one (hA_ge r)
              have hstep2' : avoidProb ev 𝒲₁ ≤ A r * avoidProb ev 𝒲 := by
                rwa [div_le_iff₀ hAr_pos, mul_comm] at hstep2
              have hprod_nn : 0 ≤ ∏ x ∈ S', A x :=
                Finset.prod_nonneg fun x _ => le_trans zero_le_one (hA_ge x)
              calc
                avoidProb ev (𝒲₁.filter fun idx => ∀ r' ∈ S', r' ∉ eventRes (ev idx))
                  ≤ (∏ x ∈ S', A x) * avoidProb ev 𝒲₁ := hstep1
                _ ≤ (∏ x ∈ S', A x) * (A r * avoidProb ev 𝒲) :=
                    mul_le_mul_of_nonneg_left hstep2' hprod_nn
                _ = A r * (∏ x ∈ S', A x) * avoidProb ev 𝒲 := by ring
          have hsub_union :
              (Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒱, ¬ eventHolds (ev idx) π) ⊆
              (Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒯, ¬ eventHolds (ev idx) π) ∪
              𝒞.biUnion (fun idx =>
                Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π) := by
            intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            by_cases hall : ∀ idx ∈ 𝒯, ¬ eventHolds (ev idx) π
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩)
            · push Not at hall
              rcases hall with ⟨idx, hidxT, hholds⟩
              have hj_mem : j ∈ eventRes (ev idx) := by
                by_contra hj_not
                exact hπ idx (Finset.mem_filter.2 ⟨hidxT, hj_not⟩) hholds
              refine Finset.mem_union_right _
                (Finset.mem_biUnion.2 ⟨idx, Finset.mem_filter.2 ⟨hidxT, hj_mem⟩, ?_⟩)
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hholds, hπ⟩
          have hcard_union :
              ((Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒱, ¬ eventHolds (ev idx) π).card : ℝ) ≤
              ((Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒯, ¬ eventHolds (ev idx) π).card : ℝ) +
              ∑ idx ∈ 𝒞,
                ((Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) := by
            have hnat :
                (Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒱, ¬ eventHolds (ev idx) π).card ≤
                (Finset.univ.filter fun π : PermSpace q => ∀ idx ∈ 𝒯, ¬ eventHolds (ev idx) π).card +
                ∑ idx ∈ 𝒞,
                  (Finset.univ.filter fun π : PermSpace q =>
                    eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card := by
              calc
                _ ≤ _ := Finset.card_le_card hsub_union
                _ ≤ _ + (𝒞.biUnion _).card := Finset.card_union_le _ _
                _ ≤ _ + ∑ idx ∈ 𝒞, _ := Nat.add_le_add_left Finset.card_biUnion_le _
            exact_mod_cast hnat
          have hterm : ∀ idx ∈ 𝒞,
              ((Finset.univ.filter fun π : PermSpace q =>
                eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) /
                (Fintype.card (PermSpace q) : ℝ) ≤
              eventProb (ev idx) * (∏ r ∈ (eventRes (ev idx)).erase j, A r) * avoidProb ev 𝒱 := by
            intro idx hidxC
            set 𝒟 := 𝒱.filter fun idx' => ∀ r ∈ (eventRes (ev idx)).erase j, r ∉ eventRes (ev idx')
            have hD_sub : 𝒟 ⊆ 𝒱 := Finset.filter_subset _ _
            have hD_disj : ∀ idx' ∈ 𝒟, Disjoint (eventRes (ev idx')) (eventRes (ev idx)) := by
              intro idx' hidx'
              rw [Finset.disjoint_left]
              intro r hr' hr
              by_cases hrj : r = j
              · subst hrj
                exact (Finset.mem_filter.1 (hD_sub hidx')).2 hr'
              · exact (Finset.mem_filter.1 hidx').2 r (Finset.mem_erase.2 ⟨hrj, hr⟩) hr'
            have hmono_card :
                (Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card ≤
                (Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒟, ¬ eventHolds (ev idx') π).card := by
              apply Finset.card_le_card
              intro π hπ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              exact ⟨hπ.1, fun idx' hidx' => hπ.2 idx' (hD_sub hidx')⟩
            have hswap_nat := le_trans
              (Nat.mul_le_mul_right (eventDenom (ev idx)) hmono_card)
              (swap_disjoint_bound ev (ev idx) 𝒟 hD_disj)
            have hswap_real :
                ((Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) *
                  (eventDenom (ev idx) : ℝ) ≤
                ((Finset.univ.filter fun π : PermSpace q =>
                  ∀ idx' ∈ 𝒟, ¬ eventHolds (ev idx') π).card : ℝ) := by
              exact_mod_cast hswap_nat
            have hden_pos : (0 : ℝ) < (eventDenom (ev idx) : ℝ) :=
              Nat.cast_pos.2 (eventDenom_pos hq (ev idx))
            have hdiv1 :
                ((Finset.univ.filter fun π : PermSpace q =>
                  eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) /
                  (Fintype.card (PermSpace q) : ℝ) ≤
                eventProb (ev idx) * avoidProb ev 𝒟 := by
              unfold eventProb avoidProb
              rw [inv_mul_eq_div, div_div, div_le_div_iff₀ hcard_pos (mul_pos hcard_pos hden_pos)]
              nlinarith [hswap_real, hcard_pos]
            have hpeel_D := hpeel ((eventRes (ev idx)).erase j) 𝒱 (Finset.Subset.refl _)
            have hep_nn : 0 ≤ eventProb (ev idx) := by
              unfold eventProb; positivity
            calc
              _ ≤ eventProb (ev idx) * avoidProb ev 𝒟 := hdiv1
              _ ≤ eventProb (ev idx) * ((∏ r ∈ (eventRes (ev idx)).erase j, A r) * avoidProb ev 𝒱) :=
                  mul_le_mul_of_nonneg_left hpeel_D hep_nn
              _ = eventProb (ev idx) * (∏ r ∈ (eventRes (ev idx)).erase j, A r) * avoidProb ev 𝒱 := by ring
          have hprob_union :
              avoidProb ev 𝒱 ≤ avoidProb ev 𝒯 +
                (∑ idx ∈ 𝒞, eventProb (ev idx) * ∏ r ∈ (eventRes (ev idx)).erase j, A r) *
                  avoidProb ev 𝒱 := by
            have hdiv :
                avoidProb ev 𝒱 ≤ avoidProb ev 𝒯 +
                  ∑ idx ∈ 𝒞,
                    ((Finset.univ.filter fun π : PermSpace q =>
                      eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) /
                      (Fintype.card (PermSpace q) : ℝ) := by
              unfold avoidProb
              have hsum_div :
                  (∑ idx ∈ 𝒞,
                    ((Finset.univ.filter fun π : PermSpace q =>
                      eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) /
                      (Fintype.card (PermSpace q) : ℝ)) =
                  (∑ idx ∈ 𝒞,
                    ((Finset.univ.filter fun π : PermSpace q =>
                      eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ)) /
                    (Fintype.card (PermSpace q) : ℝ) := by
                simp_rw [div_eq_mul_inv]
                rw [← Finset.sum_mul]
              rw [hsum_div, ← add_div]
              exact div_le_div_of_nonneg_right hcard_union hcard_pos.le
            have hsum_le :
                (∑ idx ∈ 𝒞,
                  ((Finset.univ.filter fun π : PermSpace q =>
                    eventHolds (ev idx) π ∧ ∀ idx' ∈ 𝒱, ¬ eventHolds (ev idx') π).card : ℝ) /
                    (Fintype.card (PermSpace q) : ℝ)) ≤
                (∑ idx ∈ 𝒞, eventProb (ev idx) * ∏ r ∈ (eventRes (ev idx)).erase j, A r) *
                  avoidProb ev 𝒱 := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum hterm
            linarith
          have hCsub : 𝒞 ⊆ Finset.univ.filter (fun idx : ι => j ∈ eventRes (ev idx)) := by
            intro idx hidx
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hidx).2⟩
          have hsum_bound :
              (∑ idx ∈ 𝒞, eventProb (ev idx) * ∏ r ∈ (eventRes (ev idx)).erase j, A r) ≤
                1 - (A j)⁻¹ := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hCsub ?_) (hres j)
            intro idx _ _
            unfold eventProb
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ => le_trans zero_le_one (hA_ge r))
          have hVnn : 0 ≤ avoidProb ev 𝒱 := avoidProb_nonneg ev 𝒱
          have hstep_final : avoidProb ev 𝒱 ≤ avoidProb ev 𝒯 + (1 - (A j)⁻¹) * avoidProb ev 𝒱 := by
            nlinarith [hprob_union, hsum_bound, hVnn]
          rw [div_eq_mul_inv]
          nlinarith [hstep_final]
      refine ⟨?_, hratio⟩
      by_cases hTempty : 𝒯 = ∅
      · rw [hTempty, avoidProb_empty]
        exact zero_lt_one
      · obtain ⟨idx0, hidx0⟩ := Finset.nonempty_iff_ne_empty.2 hTempty
        obtain ⟨j, hj⟩ := eventRes_nonempty (ev idx0)
        set 𝒱 := 𝒯.filter fun idx => j ∉ eventRes (ev idx)
        have hVlt : 𝒱.card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have h1 : idx0 ∈ 𝒯 := hidx0
          rw [← heq] at h1
          exact (Finset.mem_filter.1 h1).2 hj
        have hVpos : 0 < avoidProb ev 𝒱 := (ih 𝒱.card hVlt 𝒱 rfl).1
        have hAj_pos : 0 < A j := lt_of_lt_of_le zero_lt_one (hA_ge j)
        exact lt_of_lt_of_le (div_pos hVpos hAj_pos) (hratio j)
  have hpos_all : 0 < avoidProb ev (Finset.univ : Finset ι) :=
    (hmain (Finset.univ : Finset ι).card Finset.univ rfl).1
  unfold avoidProb at hpos_all
  have hnum_pos : (0 : ℝ) <
      ((Finset.univ.filter fun π : PermSpace q =>
        ∀ idx ∈ (Finset.univ : Finset ι), ¬ eventHolds (ev idx) π).card : ℝ) :=
    (div_pos_iff_of_pos_right hcard_pos).1 hpos_all
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hnum_pos)
  rw [Finset.mem_filter] at hπ
  exact ⟨π, fun idx => hπ.2 idx (Finset.mem_univ idx)⟩

end AbstractPermLLL

/-! ### 2. Calibration and Abstract Square-Board LLL (`R = 1.2, Q = 25`) -/

section SquareBoardLLL
open Classical

/-- Fixed constants for the `R = 1.2, Q = 25` Permutation LLL board calibration. -/
noncomputable def boardH₀ : ℝ := (1001 : ℝ) / 1000
noncomputable def boardR : ℝ := (6 : ℝ) / 5
noncomputable def boardQ : ℝ := 25
noncomputable def boardK' (p : TCC4Params) : ℝ := 7 * p.ε₀
noncomputable def boardG (p : TCC4Params) : ℝ := boardR ^ 2 * boardQ * p.ε₀ * boardH₀ ^ 2
noncomputable def boardB₀ (p : TCC4Params) : ℝ := (1 - boardG p)⁻¹
noncomputable def boardD₀ (p : TCC4Params) : ℝ :=
  2 * boardK' p * boardB₀ p * boardQ * boardH₀ * boardR
noncomputable def boards₀ (p : TCC4Params) : ℝ :=
  boardR * boardH₀ ^ 2 * (boardB₀ p ^ 2 + (boardQ + boardB₀ p) * boardD₀ p)
noncomputable def boardS₀ (p : TCC4Params) : ℝ :=
  boardR * (boards₀ p * p.ε₀ + 2 * boardH₀ * boardQ * boardK' p)

/-- Numeric inequalities for the `R = 1.2, Q = 25` Permutation LLL board calibration. -/
lemma late_board_calibration (p : TCC4Params) :
    0 < boardG p ∧ boardG p < (1 : ℝ) / 2 ∧
    1 ≤ boardB₀ p ∧ boardB₀ p ≤ (1000001 : ℝ) / 1000000 ∧
    0 < boardD₀ p ∧ boardD₀ p ≤ (5 : ℝ) / (10 : ℝ) ^ 8 ∧
    0 < boards₀ p ∧ boards₀ p ≤ (122 : ℝ) / 100 ∧
    0 < boardS₀ p ∧ boardS₀ p ≤ (5 : ℝ) / (10 : ℝ) ^ 8 ∧
    boards₀ p * p.ζ + boardH₀ * (boardB₀ p * (2 * p.ζ) + boardD₀ p) ≤ 1 - boardR⁻¹ ∧
    boardG p + boardH₀ * ((926 : ℝ) / 1000 + boardS₀ p) ≤ 1 - boardQ⁻¹ := by
  have hζ_pos := p.hζ_pos
  have hζ_le := p.hζ_le
  have hε_pos := p.ε₀_pos
  have hε_le := p.ε₀_le
  have hG_pos : 0 < boardG p := by unfold boardG boardR boardQ boardH₀; positivity
  have hG_hi : boardG p ≤ (4 : ℝ) / (10 : ℝ) ^ 9 := by
    unfold boardG boardR boardQ boardH₀
    norm_num at hε_le ⊢
    nlinarith
  have hG_lt : boardG p < (1 : ℝ) / 2 := by
    norm_num at hG_hi ⊢
    linarith
  have hB₀_ge : 1 ≤ boardB₀ p := by
    unfold boardB₀
    rw [one_le_inv₀ (by linarith)]
    linarith
  have hB₀_le : boardB₀ p ≤ (1000001 : ℝ) / 1000000 := by
    unfold boardB₀
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    norm_num at hG_hi ⊢
    linarith
  have hD₀_pos : 0 < boardD₀ p := by
    unfold boardD₀ boardK' boardQ boardH₀ boardR
    positivity
  have hD₀_le : boardD₀ p ≤ (5 : ℝ) / (10 : ℝ) ^ 8 := by
    unfold boardD₀ boardK' boardQ boardH₀ boardR
    norm_num at hε_le ⊢
    nlinarith [hB₀_le, hε_pos]
  have hs₀_pos : 0 < boards₀ p := by
    unfold boards₀ boardR boardH₀ boardQ
    positivity
  have hs₀_le : boards₀ p ≤ (122 : ℝ) / 100 := by
    unfold boards₀ boardR boardH₀ boardQ
    have hB2 : boardB₀ p ^ 2 ≤ ((1000001 : ℝ) / 1000000) ^ 2 := by nlinarith [hB₀_ge, hB₀_le]
    have hBD : (25 + boardB₀ p) * boardD₀ p ≤
        (25 + (1000001 : ℝ) / 1000000) * ((5 : ℝ) / (10 : ℝ) ^ 8) := by
      nlinarith [hB₀_ge, hB₀_le, hD₀_pos, hD₀_le]
    norm_num at hB2 hBD ⊢
    nlinarith
  have hS₀_pos : 0 < boardS₀ p := by
    unfold boardS₀ boardR boardH₀ boardQ boardK'
    positivity
  have hS₀_le : boardS₀ p ≤ (5 : ℝ) / (10 : ℝ) ^ 8 := by
    unfold boardS₀ boardR boardH₀ boardQ boardK'
    have hse : boards₀ p * p.ε₀ ≤ (122 : ℝ) / 100 * ((1 : ℝ) / (10 : ℝ) ^ 10) := by
      nlinarith [hs₀_pos, hs₀_le, hε_pos, hε_le]
    norm_num at hse hε_le ⊢
    nlinarith
  refine ⟨hG_pos, hG_lt, hB₀_ge, hB₀_le, hD₀_pos, hD₀_le, hs₀_pos, hs₀_le, hS₀_pos, hS₀_le, ?_, ?_⟩
  · unfold boardH₀ boardR
    norm_num at hζ_le hB₀_le hD₀_le hs₀_le ⊢
    nlinarith [hζ_pos, hB₀_ge, hs₀_pos, hD₀_pos]
  · unfold boardH₀ boardQ
    norm_num at hG_hi hS₀_le ⊢
    nlinarith [hS₀_pos]

/-- Index type for single forbidden cells on `k` square boards. -/
abbrev BoardCellIdx {k : ℕ} {q_b : Fin k → ℕ}
    (isForb : ∀ i : Fin k, Fin (q_b i) → Fin (q_b i) → Prop) :=
  {x : (i : Fin k) × (Fin (q_b i) × Fin (q_b i)) // isForb x.1 x.2.1 x.2.2}

/-- Index type for interblock color-equality bad events. -/
abbrev BoardEqIdx {k q : ℕ} {q_b : Fin k → ℕ}
    (colOf : ∀ i : Fin k, Fin (q_b i) ↪ Fin q)
    (isInter : ∀ i : Fin k, Fin (q_b i) → ∀ j : Fin k, Fin (q_b j) → Prop) :=
  {x : ((i₁ : Fin k) × Fin (q_b i₁) × Fin (q_b i₁)) ×
      ((i₂ : Fin k) × Fin (q_b i₂) × Fin (q_b i₂)) //
      x.1.1 < x.2.1 ∧ isInter x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧
      colOf x.1.1 x.1.2.2 = colOf x.2.1 x.2.2.2}

/-- Bad event family for `k` square boards: forbidden cells and interblock collisions. -/
def boardEv {k q : ℕ} {q_b : Fin k → ℕ}
    (colOf : ∀ i : Fin k, Fin (q_b i) ↪ Fin q)
    (isForb : ∀ i : Fin k, Fin (q_b i) → Fin (q_b i) → Prop)
    (isInter : ∀ i : Fin k, Fin (q_b i) → ∀ j : Fin k, Fin (q_b j) → Prop) :
    BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter → PermEvent q_b
  | .inl x =>
    { atoms := {x.1}
      hboards := by intro a ha b hb _; simp only [Finset.mem_singleton] at ha hb; rw [ha, hb]
      hne := Finset.singleton_nonempty _ }
  | .inr x =>
    { atoms := {x.1.1, x.1.2}
      hboards := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hne : x.1.1.1 ≠ x.1.2.1 := ne_of_lt x.2.1
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact absurd hab hne
        · exact absurd hab.symm hne
        · rfl
      hne := ⟨x.1.1, by simp⟩ }

/-- Combined resource factor `A` from row factors `Rfac` and column factors `Qfac`. -/
def boardA {k : ℕ} {q_b : Fin k → ℕ}
    (Rfac : ∀ i : Fin k, Fin (q_b i) → ℝ) (Qfac : ∀ i : Fin k, Fin (q_b i) → ℝ) :
    PermRes q_b → ℝ := fun res =>
  match res.2 with
  | .inl r => Rfac res.1 r
  | .inr cIdx => Qfac res.1 cIdx

/-- Row-resource LLL inequality for `square_board_lll`. -/
lemma square_board_lll_row
    {k q : ℕ} {q_b : Fin k → ℕ}
    (p : TCC4Params)
    (hq_pos : 0 < q)
    (hqb_inv : ∀ i, ((q_b i : ℕ) : ℝ)⁻¹ ≤ boardH₀ / (q : ℝ))
    (colOf : ∀ i : Fin k, Fin (q_b i) ↪ Fin q)
    (isForb : ∀ i : Fin k, Fin (q_b i) → Fin (q_b i) → Prop)
    (isInter : ∀ i : Fin k, Fin (q_b i) → ∀ j : Fin k, Fin (q_b j) → Prop)
    (hinter_symm : ∀ i r j r', isInter i r j r' → isInter j r' i r)
    (Rfac : ∀ i : Fin k, Fin (q_b i) → ℝ)
    (Qfac : ∀ i : Fin k, Fin (q_b i) → ℝ)
    (Qpad : Fin k → Fin q → ℝ)
    (hR_bounds : ∀ i r, 1 ≤ Rfac i r ∧ Rfac i r ≤ boardR)
    (hQ_bounds : ∀ i cIdx, boardB₀ p ≤ Qfac i cIdx ∧ Qfac i cIdx ≤ boardQ)
    (hsum_Q_sub : ∀ i, ∑ cIdx : Fin (q_b i), (Qfac i cIdx - boardB₀ p) ≤ boardD₀ p * (q : ℝ))
    (hQpad_at : ∀ j cIdx, Qpad j (colOf j cIdx) = Qfac j cIdx)
    (hQpad_bounds : ∀ j c, boardB₀ p ≤ Qpad j c ∧ Qpad j c ≤ boardQ)
    (hQpad_pair : ∀ i j, ∑ c : Fin q, Qpad i c * Qpad j c ≤
      (q : ℝ) * (boardB₀ p ^ 2 + (boardQ + boardB₀ p) * boardD₀ p))
    (i : Fin k) (r : Fin (q_b i))
    (hRfac_inv : 1 - (Rfac i r)⁻¹ =
      boards₀ p * ((Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) / (q : ℝ) +
      boardH₀ * min
        (boardQ * ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) / (q : ℝ))
        (boardB₀ p * ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) / (q : ℝ) + boardD₀ p)) :
    ∑ idx ∈ Finset.univ.filter
        (fun idx : BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter =>
          (⟨i, .inl r⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter idx)),
      eventProb (boardEv colOf isForb isInter idx) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter idx)).erase ⟨i, .inl r⟩, boardA Rfac Qfac r' ≤
    1 - (boardA Rfac Qfac ⟨i, .inl r⟩)⁻¹ := by
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
  have hH₀_pos : (0 : ℝ) < boardH₀ := by unfold boardH₀; norm_num
  have hR_pos : (0 : ℝ) < boardR := by unfold boardR; norm_num
  have hB₀_ge : 1 ≤ boardB₀ p := (late_board_calibration p).2.2.1
  let fRow := (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card
  let eRow := (Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card
  change _ ≤ 1 - (Rfac i r)⁻¹
  rw [hRfac_inv]
  let S_all := Finset.univ.filter (fun idx : BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter =>
    (⟨i, .inl r⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter idx))
  let S_cell := Finset.univ.filter (fun x : BoardCellIdx isForb =>
    (⟨i, .inl r⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter (.inl x)))
  let S_eq := Finset.univ.filter (fun x : BoardEqIdx colOf isInter =>
    (⟨i, .inl r⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter (.inr x)))
  have hsplit : ∑ idx ∈ S_all, eventProb (boardEv colOf isForb isInter idx) *
      ∏ r' ∈ (eventRes (boardEv colOf isForb isInter idx)).erase ⟨i, .inl r⟩, boardA Rfac Qfac r' =
      (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r') +
      (∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r') := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [hsplit]
  have hcell_bound :
      (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r') ≤
      boardH₀ * min (boardQ * (fRow : ℝ) / (q : ℝ)) (boardB₀ p * (fRow : ℝ) / (q : ℝ) + boardD₀ p) := by
    have hsum_eq :
        (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r') =
        ((q_b i : ℝ)⁻¹) * ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), Qfac i cIdx := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun cIdx hc => (⟨⟨i, r, cIdx⟩, (Finset.mem_filter.1 hc).2⟩ : BoardCellIdx isForb)) ?_ ?_ ?_ ?_
      · intro cIdx _
        simp [S_cell, eventRes, boardEv]
      · intro c₁ _ c₂ _ heq
        exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val heq)).2)).2
      · intro x hx
        have hmem := (Finset.mem_filter.1 hx).2
        simp only [eventRes, boardEv, Finset.singleton_biUnion, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases x with ⟨⟨i', r', c'⟩, hforb⟩
        have hi' : i = i' := by rcases hmem with h | h <;> exact congrArg Sigma.fst h
        subst i'
        have hr' : r = r' := by
          rcases hmem with h | h
          · exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2)
          · cases eq_of_heq (Sigma.mk.inj h).2
        subst r'
        exact ⟨c', Finset.mem_filter.2 ⟨Finset.mem_univ _, hforb⟩, rfl⟩
      · intro cIdx hc
        have herase : (eventRes (boardEv colOf isForb isInter (.inl ⟨⟨i, r, cIdx⟩, (Finset.mem_filter.1 hc).2⟩))).erase ⟨i, .inl r⟩ =
            {⟨i, .inr cIdx⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.singleton_biUnion, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hne, h1 | h2⟩; exact absurd h1 hne; exact h2
          · rintro rfl
            exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inr rfl⟩
        rw [herase, Finset.prod_singleton]
        simp [eventProb, eventDenom, boardEv, boardA]
    rw [hsum_eq]
    have hsum_nn : 0 ≤ ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), Qfac i cIdx :=
      Finset.sum_nonneg fun cIdx _ => le_trans zero_le_one (le_trans hB₀_ge (hQ_bounds i cIdx).1)
    refine le_trans (mul_le_mul_of_nonneg_right (hqb_inv i) hsum_nn) ?_
    rw [mul_min_of_nonneg _ _ hH₀_pos.le, le_min_iff]
    constructor
    · have h1 : ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), Qfac i cIdx ≤
          (fRow : ℝ) * boardQ := by
        calc
          _ ≤ ∑ _cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), boardQ :=
              Finset.sum_le_sum fun cIdx _ => (hQ_bounds i cIdx).2
          _ = (fRow : ℝ) * boardQ := by simp [fRow]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hH₀_pos.le hq_real_pos.le)
      linarith [show boardH₀ / (q : ℝ) * ((fRow : ℝ) * boardQ) = boardH₀ * (boardQ * (fRow : ℝ) / (q : ℝ)) by ring]
    · have h1 : ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), Qfac i cIdx ≤
          boardB₀ p * (fRow : ℝ) + boardD₀ p * (q : ℝ) := by
        have hdecomp :
            ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), Qfac i cIdx =
            (∑ _cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), boardB₀ p) +
            (∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), (Qfac i cIdx - boardB₀ p)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro cIdx _; ring
        rw [hdecomp]
        have hsub : ∑ cIdx ∈ Finset.univ.filter (fun cIdx : Fin (q_b i) => isForb i r cIdx), (Qfac i cIdx - boardB₀ p) ≤
            ∑ cIdx : Fin (q_b i), (Qfac i cIdx - boardB₀ p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun cIdx _ _ => sub_nonneg.2 (hQ_bounds i cIdx).1)
        have hQsum := hsum_Q_sub i
        simp only [Finset.sum_const, nsmul_eq_mul]
        change (fRow : ℝ) * boardB₀ p + _ ≤ _
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hH₀_pos.le hq_real_pos.le)
      have hrew : boardH₀ / (q : ℝ) * (boardB₀ p * (fRow : ℝ) + boardD₀ p * (q : ℝ)) =
          boardH₀ * (boardB₀ p * (fRow : ℝ) / (q : ℝ) + boardD₀ p) := by field_simp [ne_of_gt hq_real_pos]
      linarith
  have heq_bound :
      (∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r') ≤
      boards₀ p * (eRow : ℝ) / (q : ℝ) := by
    let Nbrs := Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2
    let toPair : BoardEqIdx colOf isInter → ((j : Fin k) × Fin (q_b j)) × Fin q := fun x =>
      if x.1.1.1 = i then (⟨x.1.2.1, x.1.2.2.1⟩, colOf x.1.1.1 x.1.1.2.2)
      else (⟨x.1.1.1, x.1.1.2.1⟩, colOf x.1.2.1 x.1.2.2.2)
    have hSeq_cases : ∀ x ∈ S_eq,
        (i = x.1.1.1 ∧ HEq r x.1.1.2.1) ∨ (i = x.1.2.1 ∧ HEq r x.1.2.2.1) := by
      intro x hx
      have hmem := (Finset.mem_filter.1 hx).2
      simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with (h1 | h2) | (h3 | h4)
      · left; refine ⟨congrArg Sigma.fst h1, ?_⟩
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₁ := congrArg Sigma.fst h1; subst i₁
        have hr : r = r₁ := Sum.inl.inj (eq_of_heq (Sigma.mk.inj h1).2); subst r₁
        exact HEq.rfl
      · exfalso
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₁ := congrArg Sigma.fst h2; subst i₁
        cases eq_of_heq (Sigma.mk.inj h2).2
      · right; refine ⟨congrArg Sigma.fst h3, ?_⟩
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₂ := congrArg Sigma.fst h3; subst i₂
        have hr : r = r₂ := Sum.inl.inj (eq_of_heq (Sigma.mk.inj h3).2); subst r₂
        exact HEq.rfl
      · exfalso
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₂ := congrArg Sigma.fst h4; subst i₂
        cases eq_of_heq (Sigma.mk.inj h4).2
    have htoPair_mem : ∀ x ∈ S_eq, toPair x ∈ Nbrs ×ˢ (Finset.univ : Finset (Fin q)) := by
      intro x hx
      rcases hSeq_cases x hx with ⟨hi1, hr1⟩ | ⟨hi2, hr2⟩
      · rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi1 hr1; subst i₁; have hr1' := eq_of_heq hr1; subst r₁
        simp only [toPair, ↓reduceIte, Finset.mem_product, Nbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true]
        exact hinter
      · rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi2 hr2; subst i₂; have hr2' := eq_of_heq hr2; subst r₂
        have hne1 : i₁ ≠ i := ne_of_lt hlt
        simp only [toPair, hne1, ↓reduceIte, Finset.mem_product, Nbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true]
        exact hinter_symm i₁ r₁ i r hinter
    have htoPair_inj : Set.InjOn toPair (S_eq : Set (BoardEqIdx colOf isInter)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe] at hx₁ hx₂
      rcases hSeq_cases x₁ hx₁ with ⟨h1a, h1r⟩ | ⟨h1b, h1r⟩ <;>
      rcases hSeq_cases x₂ hx₂ with ⟨h2a, h2r⟩ | ⟨h2b, h2r⟩
      · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, hcol1⟩
        rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, hcol2⟩
        dsimp only at h1a h1r h2a h2r
        subst i₁; subst i₂; have h1r' := eq_of_heq h1r; subst r₁; have h2r' := eq_of_heq h2r; subst r₂
        simp only [toPair, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hjs, hc12⟩
        have hj : j₁ = j₂ := congrArg Sigma.fst hjs; subst j₂
        have hs : s₁ = s₂ := eq_of_heq (Sigma.mk.inj hjs).2; subst s₂
        have hc : c₁ = c₂ := (colOf i).injective hc12; subst c₂
        have hd : d₁ = d₂ := (colOf j₁).injective (hcol1.symm.trans hcol2); subst d₂; rfl
      · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, _⟩
        rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, _⟩
        dsimp only at h1a h2b; subst i₁; subst j₂
        have hne2 : i₂ ≠ i := ne_of_lt hlt2
        simp only [toPair, ↓reduceIte, hne2, Prod.mk.injEq] at heq
        have hj : j₁ = i₂ := congrArg Sigma.fst heq.1; subst i₂
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl i)
      · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, _⟩
        rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, _⟩
        dsimp only at h1b h2a; subst j₁; subst i₂
        have hne1 : i₁ ≠ i := ne_of_lt hlt1
        simp only [toPair, hne1, ↓reduceIte, Prod.mk.injEq] at heq
        have hj : i₁ = j₂ := congrArg Sigma.fst heq.1; subst j₂
        exact absurd (lt_trans hlt2 hlt1) (lt_irrefl i)
      · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, hcol1⟩
        rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, hcol2⟩
        dsimp only at h1b h1r h2b h2r
        subst j₁; subst j₂; have h1r' := eq_of_heq h1r; subst s₁; have h2r' := eq_of_heq h2r; subst s₂
        have hne1 : i₁ ≠ i := ne_of_lt hlt1
        have hne2 : i₂ ≠ i := ne_of_lt hlt2
        simp only [toPair, hne1, hne2, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hjs, hd12⟩
        have hi12 : i₁ = i₂ := congrArg Sigma.fst hjs; subst i₂
        have hr12 : r₁ = r₂ := eq_of_heq (Sigma.mk.inj hjs).2; subst r₂
        have hd : d₁ = d₂ := (colOf i).injective hd12; subst d₂
        have hc : c₁ = c₂ := (colOf i₁).injective (hcol1.trans hcol2.symm); subst c₂; rfl
    have hterm_le : ∀ x ∈ S_eq,
        eventProb (boardEv colOf isForb isInter (.inr x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r' ≤
        (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR * Qpad i (toPair x).2 * Qpad (toPair x).1.1 (toPair x).2 := by
      intro x hx
      rcases hSeq_cases x hx with ⟨hi1, hr1⟩ | ⟨hi2, hr2⟩
      · rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi1 hr1; subst i₁; have hr1' := eq_of_heq hr1; subst r₁
        dsimp only at hlt hinter hcol
        have hne : i ≠ j := ne_of_lt hlt
        have hne_pair : (⟨i, (r, c₁)⟩ : (b : Fin k) × (Fin (q_b b) × Fin (q_b b))) ≠ ⟨j, (r₂, c₂)⟩ :=
          fun h => hne (congrArg Sigma.fst h)
        have hpr : eventProb (boardEv colOf isForb isInter (.inr ⟨⟨⟨i, r, c₁⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩)) ≤
            boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by
          unfold eventProb eventDenom boardEv
          simp only [Finset.prod_pair hne_pair, Nat.cast_mul, mul_inv]
          have h2nn : 0 ≤ boardH₀ / (q : ℝ) := by positivity
          calc
            _ ≤ (boardH₀ / (q : ℝ)) * (boardH₀ / (q : ℝ)) := mul_le_mul (hqb_inv i) (hqb_inv j) (by positivity) h2nn
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by ring
        have her :
            (eventRes (boardEv colOf isForb isInter (.inr ⟨⟨⟨i, r, c₁⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩))).erase ⟨i, .inl r⟩ =
            {⟨i, .inr c₁⟩, ⟨j, .inl r₂⟩, ⟨j, .inr c₂⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_erase,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, (h1 | h2) | (h3 | h4)⟩
            · exact absurd h1 hz
            · exact Or.inl h2
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h4)
          · rintro (rfl | rfl | rfl)
            · exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inl (Or.inr rfl)⟩
            · exact ⟨fun h => hne.symm (congrArg Sigma.fst h), Or.inr (Or.inl rfl)⟩
            · exact ⟨fun h => hne.symm (congrArg Sigma.fst h), Or.inr (Or.inr rfl)⟩
        rw [her, Finset.prod_insert, Finset.prod_pair]
        · change eventProb _ * (Qfac i c₁ * (Rfac j r₂ * Qfac j c₂)) ≤ _
          simp only [toPair, ↓reduceIte]
          have hq2 : Qpad j (colOf i c₁) = Qfac j c₂ := by rw [hcol, hQpad_at j c₂]
          rw [hQpad_at i c₁, hq2]
          have hQ1nn : 0 ≤ Qfac i c₁ := le_trans zero_le_one (le_trans hB₀_ge (hQ_bounds i c₁).1)
          have hQ2nn : 0 ≤ Qfac j c₂ := le_trans zero_le_one (le_trans hB₀_ge (hQ_bounds j c₂).1)
          have hRnn : 0 ≤ Rfac j r₂ := le_trans zero_le_one (hR_bounds j r₂).1
          have h1 : Qfac i c₁ * (Rfac j r₂ * Qfac j c₂) ≤ boardR * Qfac i c₁ * Qfac j c₂ := by
            calc
              Qfac i c₁ * (Rfac j r₂ * Qfac j c₂) = Rfac j r₂ * (Qfac i c₁ * Qfac j c₂) := by ring
              _ ≤ boardR * (Qfac i c₁ * Qfac j c₂) :=
                  mul_le_mul_of_nonneg_right (hR_bounds j r₂).2 (mul_nonneg hQ1nn hQ2nn)
              _ = boardR * Qfac i c₁ * Qfac j c₂ := by ring
          calc
            _ ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (Qfac i c₁ * (Rfac j r₂ * Qfac j c₂)) :=
                mul_le_mul_of_nonneg_right hpr (by positivity)
            _ ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR * Qfac i c₁ * Qfac j c₂) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) * boardR * Qfac i c₁ * Qfac j c₂ := by ring
        · intro h; cases eq_of_heq (Sigma.mk.inj h).2
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hne (congrArg Sigma.fst h), fun h => hne (congrArg Sigma.fst h)⟩
      · rcases x with ⟨⟨⟨j, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi2 hr2; subst i₂; have hr2' := eq_of_heq hr2; subst r₂
        dsimp only at hlt hinter hcol
        have hne : j ≠ i := ne_of_lt hlt
        have hne_pair : (⟨j, (r₁, c₁)⟩ : (b : Fin k) × (Fin (q_b b) × Fin (q_b b))) ≠ ⟨i, (r, c₂)⟩ :=
          fun h => hne (congrArg Sigma.fst h)
        have hpr : eventProb (boardEv colOf isForb isInter (.inr ⟨⟨⟨j, r₁, c₁⟩, ⟨i, r, c₂⟩⟩, hlt, hinter, hcol⟩)) ≤
            boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by
          unfold eventProb eventDenom boardEv
          simp only [Finset.prod_pair hne_pair, Nat.cast_mul, mul_inv]
          have h2nn : 0 ≤ boardH₀ / (q : ℝ) := by positivity
          calc
            _ ≤ (boardH₀ / (q : ℝ)) * (boardH₀ / (q : ℝ)) := mul_le_mul (hqb_inv j) (hqb_inv i) (by positivity) h2nn
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by ring
        have her :
            (eventRes (boardEv colOf isForb isInter (.inr ⟨⟨⟨j, r₁, c₁⟩, ⟨i, r, c₂⟩⟩, hlt, hinter, hcol⟩))).erase ⟨i, .inl r⟩ =
            {⟨j, .inl r₁⟩, ⟨j, .inr c₁⟩, ⟨i, .inr c₂⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_erase,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, (h1 | h2) | (h3 | h4)⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd h3 hz
            · exact Or.inr (Or.inr h4)
          · rintro (rfl | rfl | rfl)
            · exact ⟨fun h => hne (congrArg Sigma.fst h), Or.inl (Or.inl rfl)⟩
            · exact ⟨fun h => hne (congrArg Sigma.fst h), Or.inl (Or.inr rfl)⟩
            · exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inr (Or.inr rfl)⟩
        rw [her, Finset.prod_insert, Finset.prod_pair]
        · change eventProb _ * (Rfac j r₁ * (Qfac j c₁ * Qfac i c₂)) ≤ _
          simp only [toPair, hne, ↓reduceIte]
          have hq2 : Qpad j (colOf i c₂) = Qfac j c₁ := by rw [← hcol, hQpad_at j c₁]
          rw [hQpad_at i c₂, hq2]
          have hQ1nn : 0 ≤ Qfac j c₁ := le_trans zero_le_one (le_trans hB₀_ge (hQ_bounds j c₁).1)
          have hQ2nn : 0 ≤ Qfac i c₂ := le_trans zero_le_one (le_trans hB₀_ge (hQ_bounds i c₂).1)
          have hRnn : 0 ≤ Rfac j r₁ := le_trans zero_le_one (hR_bounds j r₁).1
          have h1 : Rfac j r₁ * (Qfac j c₁ * Qfac i c₂) ≤ boardR * Qfac i c₂ * Qfac j c₁ := by
            calc
              Rfac j r₁ * (Qfac j c₁ * Qfac i c₂) ≤ boardR * (Qfac j c₁ * Qfac i c₂) :=
                  mul_le_mul_of_nonneg_right (hR_bounds j r₁).2 (mul_nonneg hQ1nn hQ2nn)
              _ = boardR * Qfac i c₂ * Qfac j c₁ := by ring
          calc
            _ ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (Rfac j r₁ * (Qfac j c₁ * Qfac i c₂)) :=
                mul_le_mul_of_nonneg_right hpr (by positivity)
            _ ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR * Qfac i c₂ * Qfac j c₁) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) * boardR * Qfac i c₂ * Qfac j c₁ := by ring
        · intro h; exact hne (congrArg Sigma.fst h)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2),
            fun h => hne (congrArg Sigma.fst h)⟩
    let g : ((j : Fin k) × Fin (q_b j)) × Fin q → ℝ := fun pr =>
      (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR * Qpad i pr.2 * Qpad pr.1.1 pr.2
    have himg : ∑ pr ∈ S_eq.image toPair, g pr = ∑ x ∈ S_eq, g (toPair x) :=
      Finset.sum_image (fun x hx y hy h => htoPair_inj hx hy h)
    calc
      ∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inl r⟩, boardA Rfac Qfac r'
        ≤ ∑ x ∈ S_eq, g (toPair x) := Finset.sum_le_sum hterm_le
      _ = ∑ pr ∈ S_eq.image toPair, g pr := himg.symm
      _ ≤ ∑ pr ∈ Nbrs ×ˢ (Finset.univ : Finset (Fin q)), g pr := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro pr hpr
              rcases Finset.mem_image.1 hpr with ⟨x, hx, rfl⟩
              exact htoPair_mem x hx
            · intro pr _ _
              dsimp only [g]
              have h1 : 0 ≤ Qpad i pr.2 := le_trans zero_le_one (le_trans hB₀_ge (hQpad_bounds i pr.2).1)
              have h2 : 0 ≤ Qpad pr.1.1 pr.2 := le_trans zero_le_one (le_trans hB₀_ge (hQpad_bounds pr.1.1 pr.2).1)
              positivity
      _ = (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR *
            ∑ jr ∈ Nbrs, ∑ c : Fin q, Qpad i c * Qpad jr.1 c := by
            dsimp only [g]
            rw [Finset.sum_product, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro jr _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro c _; ring
      _ ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR *
            ∑ _jr ∈ Nbrs, ((q : ℝ) * (boardB₀ p ^ 2 + (boardQ + boardB₀ p) * boardD₀ p)) := by
            have hcoeff : 0 ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR := by positivity
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jr _ => hQpad_pair i jr.1) hcoeff
      _ = boards₀ p * (eRow : ℝ) / (q : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            unfold boards₀
            change (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * boardR *
                ((eRow : ℝ) * ((q : ℝ) * (boardB₀ p ^ 2 + (boardQ + boardB₀ p) * boardD₀ p))) = _
            field_simp [ne_of_gt hq_real_pos]
  linarith

/-- Column-resource LLL inequality for `square_board_lll`. -/
lemma square_board_lll_col
    {k q : ℕ} {q_b : Fin k → ℕ}
    (p : TCC4Params)
    (hq_pos : 0 < q)
    (hqb_pos : ∀ i, 0 < q_b i)
    (hqb_inv : ∀ i, ((q_b i : ℕ) : ℝ)⁻¹ ≤ boardH₀ / (q : ℝ))
    (colOf : ∀ i : Fin k, Fin (q_b i) ↪ Fin q)
    (isForb : ∀ i : Fin k, Fin (q_b i) → Fin (q_b i) → Prop)
    (isInter : ∀ i : Fin k, Fin (q_b i) → ∀ j : Fin k, Fin (q_b j) → Prop)
    (hinter_symm : ∀ i r j r', isInter i r j r' → isInter j r' i r)
    (hsum_eRow_le : ∀ i,
      ∑ r : Fin (q_b i),
        ((Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        p.ε₀ * ((q : ℝ) ^ 2))
    (Rfac : ∀ i : Fin k, Fin (q_b i) → ℝ)
    (Qfac : ∀ i : Fin k, Fin (q_b i) → ℝ)
    (hR_bounds : ∀ i r, 1 ≤ Rfac i r ∧ Rfac i r ≤ boardR)
    (hQ_bounds : ∀ i cIdx, boardB₀ p ≤ Qfac i cIdx ∧ Qfac i cIdx ≤ boardQ)
    (hsum_R_sub : ∀ i, ∑ r : Fin (q_b i), (Rfac i r - 1) ≤ boardS₀ p * (q : ℝ))
    (i : Fin k) (cIdx : Fin (q_b i))
    (hQfac_inv : 1 - (Qfac i cIdx)⁻¹ =
      boardG p + boardH₀ * min
        (boardR * ((Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card : ℝ) / (q : ℝ))
        (((Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card : ℝ) / (q : ℝ) + boardS₀ p)) :
    ∑ idx ∈ Finset.univ.filter
        (fun idx : BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter =>
          (⟨i, .inr cIdx⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter idx)),
      eventProb (boardEv colOf isForb isInter idx) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter idx)).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r' ≤
    1 - (boardA Rfac Qfac ⟨i, .inr cIdx⟩)⁻¹ := by
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
  have hH₀_pos : (0 : ℝ) < boardH₀ := by unfold boardH₀; norm_num
  have hR_pos : (0 : ℝ) < boardR := by unfold boardR; norm_num
  have hQ_pos : (0 : ℝ) < boardQ := by unfold boardQ; norm_num
  have hB₀_ge : 1 ≤ boardB₀ p := (late_board_calibration p).2.2.1
  let fCol := (Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card
  let eRow (r : Fin (q_b i)) :=
    (Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card
  change _ ≤ 1 - (Qfac i cIdx)⁻¹
  rw [hQfac_inv]
  let S_all := Finset.univ.filter (fun idx : BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter =>
    (⟨i, .inr cIdx⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter idx))
  let S_cell := Finset.univ.filter (fun x : BoardCellIdx isForb =>
    (⟨i, .inr cIdx⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter (.inl x)))
  let S_eq := Finset.univ.filter (fun x : BoardEqIdx colOf isInter =>
    (⟨i, .inr cIdx⟩ : PermRes q_b) ∈ eventRes (boardEv colOf isForb isInter (.inr x)))
  have hsplit : ∑ idx ∈ S_all, eventProb (boardEv colOf isForb isInter idx) *
      ∏ r' ∈ (eventRes (boardEv colOf isForb isInter idx)).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r' =
      (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r') +
      (∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r') := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [hsplit]
  have hcell_bound :
      (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r') ≤
      boardH₀ * min (boardR * (fCol : ℝ) / (q : ℝ)) ((fCol : ℝ) / (q : ℝ) + boardS₀ p) := by
    have hsum_eq :
        (∑ x ∈ S_cell, eventProb (boardEv colOf isForb isInter (.inl x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inl x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r') =
        ((q_b i : ℝ)⁻¹) * ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), Rfac i r := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun r hr => (⟨⟨i, r, cIdx⟩, (Finset.mem_filter.1 hr).2⟩ : BoardCellIdx isForb)) ?_ ?_ ?_ ?_
      · intro r _
        simp [S_cell, eventRes, boardEv]
      · intro r₁ _ r₂ _ heq
        exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val heq)).2)).1
      · intro x hx
        have hmem := (Finset.mem_filter.1 hx).2
        simp only [eventRes, boardEv, Finset.singleton_biUnion, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases x with ⟨⟨i', r', c'⟩, hforb⟩
        have hi' : i = i' := by rcases hmem with h | h <;> exact congrArg Sigma.fst h
        subst i'
        have hc' : cIdx = c' := by
          rcases hmem with h | h
          · cases eq_of_heq (Sigma.mk.inj h).2
          · exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)
        subst c'
        exact ⟨r', Finset.mem_filter.2 ⟨Finset.mem_univ _, hforb⟩, rfl⟩
      · intro r hr
        have herase : (eventRes (boardEv colOf isForb isInter (.inl ⟨⟨i, r, cIdx⟩, (Finset.mem_filter.1 hr).2⟩))).erase ⟨i, .inr cIdx⟩ =
            {⟨i, .inl r⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.singleton_biUnion, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hne, h1 | h2⟩; exact h1; exact absurd h2 hne
          · rintro rfl
            exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inl rfl⟩
        rw [herase, Finset.prod_singleton]
        simp [eventProb, eventDenom, boardEv, boardA]
    rw [hsum_eq]
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), Rfac i r :=
      Finset.sum_nonneg fun r _ => le_trans zero_le_one (hR_bounds i r).1
    refine le_trans (mul_le_mul_of_nonneg_right (hqb_inv i) hsum_nn) ?_
    rw [mul_min_of_nonneg _ _ hH₀_pos.le, le_min_iff]
    constructor
    · have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), Rfac i r ≤
          (fCol : ℝ) * boardR := by
        calc
          _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), boardR :=
              Finset.sum_le_sum fun r _ => (hR_bounds i r).2
          _ = (fCol : ℝ) * boardR := by simp [fCol]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hH₀_pos.le hq_real_pos.le)
      linarith [show boardH₀ / (q : ℝ) * ((fCol : ℝ) * boardR) = boardH₀ * (boardR * (fCol : ℝ) / (q : ℝ)) by ring]
    · have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), Rfac i r ≤
          (fCol : ℝ) + boardS₀ p * (q : ℝ) := by
        have hdecomp :
            ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), Rfac i r =
            (∑ _r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), (1 : ℝ)) +
            (∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), (Rfac i r - 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
        rw [hdecomp]
        have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin (q_b i) => isForb i r cIdx), (Rfac i r - 1) ≤
            ∑ r : Fin (q_b i), (Rfac i r - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun r _ _ => sub_nonneg.2 (hR_bounds i r).1)
        have hRsum := hsum_R_sub i
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        change (fCol : ℝ) + _ ≤ _
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hH₀_pos.le hq_real_pos.le)
      have hrew : boardH₀ / (q : ℝ) * ((fCol : ℝ) + boardS₀ p * (q : ℝ)) =
          boardH₀ * ((fCol : ℝ) / (q : ℝ) + boardS₀ p) := by field_simp [ne_of_gt hq_real_pos]
      linarith
  have heq_bound :
      (∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
        ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r') ≤
      boardG p := by
    have hSeq_cases : ∀ x ∈ S_eq,
        (i = x.1.1.1 ∧ HEq cIdx x.1.1.2.2) ∨ (i = x.1.2.1 ∧ HEq cIdx x.1.2.2.2) := by
      intro x hx
      have hmem := (Finset.mem_filter.1 hx).2
      simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with (h1 | h2) | (h3 | h4)
      · exfalso
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₁ := congrArg Sigma.fst h1; subst i₁
        cases eq_of_heq (Sigma.mk.inj h1).2
      · left; refine ⟨congrArg Sigma.fst h2, ?_⟩
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₁ := congrArg Sigma.fst h2; subst i₁
        have hc : cIdx = c₁ := Sum.inr.inj (eq_of_heq (Sigma.mk.inj h2).2); subst c₁
        exact HEq.rfl
      · exfalso
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₂ := congrArg Sigma.fst h3; subst i₂
        cases eq_of_heq (Sigma.mk.inj h3).2
      · right; refine ⟨congrArg Sigma.fst h4, ?_⟩
        rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, _⟩
        have hi : i = i₂ := congrArg Sigma.fst h4; subst i₂
        have hc : cIdx = c₂ := Sum.inr.inj (eq_of_heq (Sigma.mk.inj h4).2); subst c₂
        exact HEq.rfl
    have hSeq_card : (S_eq.card : ℝ) ≤ p.ε₀ * ((q : ℝ) ^ 2) := by
      let InterPairs := Finset.univ.filter fun pr : Fin (q_b i) × ((j : Fin k) × Fin (q_b j)) =>
        isInter i pr.1 pr.2.1 pr.2.2
      have hcard_inter : InterPairs.card = ∑ r : Fin (q_b i), eRow r := by
        dsimp only [InterPairs, eRow]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        congr 1; funext r
        rw [Finset.card_filter]
      let toEdge : BoardEqIdx colOf isInter → Fin (q_b i) × ((j : Fin k) × Fin (q_b j)) := fun x =>
        if h1 : x.1.1.1 = i then (h1 ▸ x.1.1.2.1, ⟨x.1.2.1, x.1.2.2.1⟩)
        else if h2 : x.1.2.1 = i then (h2 ▸ x.1.2.2.1, ⟨x.1.1.1, x.1.1.2.1⟩)
        else (⟨0, hqb_pos i⟩, ⟨i, ⟨0, hqb_pos i⟩⟩)
      have hle_nat : S_eq.card ≤ InterPairs.card := by
        refine Finset.card_le_card_of_injOn toEdge ?_ ?_
        · intro x hx
          rw [Finset.mem_coe] at hx
          rcases hSeq_cases x hx with ⟨hi1, hc1⟩ | ⟨hi2, hc2⟩
          · rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
            dsimp only at hi1 hc1; subst i₁; have hc1' := eq_of_heq hc1; subst c₁
            dsimp only [toEdge]
            simp only [↓reduceDIte, Finset.mem_coe, InterPairs, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact hinter
          · rcases x with ⟨⟨⟨j, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
            dsimp only at hi2 hc2; subst i₂; have hc2' := eq_of_heq hc2; subst c₂
            have hne : j ≠ i := ne_of_lt hlt
            dsimp only [toEdge]
            simp only [hne, ↓reduceDIte, Finset.mem_coe, InterPairs, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact hinter_symm j r₁ i r₂ hinter
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe] at hx₁ hx₂
          rcases hSeq_cases x₁ hx₁ with ⟨h1a, h1c⟩ | ⟨h1b, h1c⟩ <;>
          rcases hSeq_cases x₂ hx₂ with ⟨h2a, h2c⟩ | ⟨h2b, h2c⟩
          · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, hcol1⟩
            rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, hcol2⟩
            dsimp only at h1a h1c h2a h2c
            subst i₁; subst i₂; have h1c' := eq_of_heq h1c; subst c₁; have h2c' := eq_of_heq h2c; subst c₂
            dsimp only [toEdge] at heq
            simp only [↓reduceDIte, Prod.mk.injEq] at heq
            rcases heq with ⟨hr12, hjs⟩
            subst r₂
            have hj : j₁ = j₂ := congrArg Sigma.fst hjs; subst j₂
            have hs : s₁ = s₂ := eq_of_heq (Sigma.mk.inj hjs).2; subst s₂
            have hd : d₁ = d₂ := (colOf j₁).injective (hcol1.symm.trans hcol2); subst d₂; rfl
          · rcases x₁ with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j₁, s₁, d₁⟩⟩, hlt1, _, _⟩
            rcases x₂ with ⟨⟨⟨j₂, s₂, d₂⟩, ⟨i₂, r₂, c₂⟩⟩, hlt2, _, _⟩
            dsimp only at h1a h2b; subst i₁; subst i₂
            have hne2 : j₂ ≠ i := ne_of_lt hlt2
            dsimp only [toEdge] at heq
            simp only [↓reduceDIte, hne2, Prod.mk.injEq] at heq
            have hj : j₁ = j₂ := congrArg Sigma.fst heq.2; subst j₂
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl i)
          · rcases x₁ with ⟨⟨⟨j₁, s₁, d₁⟩, ⟨i₁, r₁, c₁⟩⟩, hlt1, _, _⟩
            rcases x₂ with ⟨⟨⟨i₂, r₂, c₂⟩, ⟨j₂, s₂, d₂⟩⟩, hlt2, _, _⟩
            dsimp only at h1b h2a; subst i₁; subst i₂
            have hne1 : j₁ ≠ i := ne_of_lt hlt1
            dsimp only [toEdge] at heq
            simp only [hne1, ↓reduceDIte, Prod.mk.injEq] at heq
            have hj : j₁ = j₂ := congrArg Sigma.fst heq.2; subst j₂
            exact absurd (lt_trans hlt2 hlt1) (lt_irrefl i)
          · rcases x₁ with ⟨⟨⟨j₁, s₁, d₁⟩, ⟨i₁, r₁, c₁⟩⟩, hlt1, _, hcol1⟩
            rcases x₂ with ⟨⟨⟨j₂, s₂, d₂⟩, ⟨i₂, r₂, c₂⟩⟩, hlt2, _, hcol2⟩
            dsimp only at h1b h1c h2b h2c
            subst i₁; subst i₂; have h1c' := eq_of_heq h1c; subst c₁; have h2c' := eq_of_heq h2c; subst c₂
            have hne1 : j₁ ≠ i := ne_of_lt hlt1
            have hne2 : j₂ ≠ i := ne_of_lt hlt2
            dsimp only [toEdge] at heq
            simp only [hne1, hne2, ↓reduceDIte, Prod.mk.injEq] at heq
            rcases heq with ⟨hr12, hjs⟩
            subst r₂
            have hj : j₁ = j₂ := congrArg Sigma.fst hjs; subst j₂
            have hs : s₁ = s₂ := eq_of_heq (Sigma.mk.inj hjs).2; subst s₂
            have hd : d₁ = d₂ := (colOf j₁).injective (hcol1.trans hcol2.symm); subst d₂; rfl
      rw [hcard_inter] at hle_nat
      exact le_trans (by exact_mod_cast hle_nat) (hsum_eRow_le i)
    have hterm_col : ∀ x ∈ S_eq,
        eventProb (boardEv colOf isForb isInter (.inr x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r' ≤
        (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR ^ 2 * boardQ) := by
      intro x hx
      rcases hSeq_cases x hx with ⟨hi1, hc1⟩ | ⟨hi2, hc2⟩
      · rcases x with ⟨⟨⟨i₁, r₁, c₁⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi1 hc1; subst i₁; have hc1' := eq_of_heq hc1; subst c₁
        have hne : i ≠ j := ne_of_lt hlt
        have hne_pair : (⟨i, (r₁, cIdx)⟩ : (b : Fin k) × (Fin (q_b b) × Fin (q_b b))) ≠ ⟨j, (r₂, c₂)⟩ :=
          fun h => hne (congrArg Sigma.fst h)
        have hpr : eventProb (boardEv colOf isForb isInter (.inr ⟨⟨⟨i, r₁, cIdx⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩)) ≤
            boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by
          unfold eventProb eventDenom boardEv
          simp only [Finset.prod_pair hne_pair, Nat.cast_mul, mul_inv]
          have h2nn : 0 ≤ boardH₀ / (q : ℝ) := by positivity
          calc
            _ ≤ (boardH₀ / (q : ℝ)) * (boardH₀ / (q : ℝ)) := mul_le_mul (hqb_inv i) (hqb_inv j) (by positivity) h2nn
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by ring
        have her :
            (eventRes (boardEv colOf isForb isInter (.inr ⟨⟨⟨i, r₁, cIdx⟩, ⟨j, r₂, c₂⟩⟩, hlt, hinter, hcol⟩))).erase ⟨i, .inr cIdx⟩ =
            {⟨i, .inl r₁⟩, ⟨j, .inl r₂⟩, ⟨j, .inr c₂⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_erase,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, (h1 | h2) | (h3 | h4)⟩
            · exact Or.inl h1
            · exact absurd h2 hz
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h4)
          · rintro (rfl | rfl | rfl)
            · exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inl (Or.inl rfl)⟩
            · exact ⟨fun h => hne.symm (congrArg Sigma.fst h), Or.inr (Or.inl rfl)⟩
            · exact ⟨fun h => hne.symm (congrArg Sigma.fst h), Or.inr (Or.inr rfl)⟩
        rw [her, Finset.prod_insert, Finset.prod_pair]
        · change eventProb _ * (Rfac i r₁ * (Rfac j r₂ * Qfac j c₂)) ≤ _
          have hR1 := hR_bounds i r₁; have hR2 := hR_bounds j r₂; have hQ2 := hQ_bounds j c₂
          have hR1nn : 0 ≤ Rfac i r₁ := le_trans zero_le_one hR1.1
          have hR2nn : 0 ≤ Rfac j r₂ := le_trans zero_le_one hR2.1
          have hQ2nn : 0 ≤ Qfac j c₂ := le_trans zero_le_one (le_trans hB₀_ge hQ2.1)
          have hprod_le : Rfac i r₁ * (Rfac j r₂ * Qfac j c₂) ≤ boardR ^ 2 * boardQ := by
            have hstep1 := mul_le_mul hR2.2 hQ2.2 hQ2nn hR_pos.le
            have hstep2 := mul_le_mul hR1.2 hstep1 (mul_nonneg hR2nn hQ2nn) hR_pos.le
            linarith
          exact mul_le_mul hpr hprod_le (by positivity) (by positivity)
        · intro h; cases eq_of_heq (Sigma.mk.inj h).2
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hne (congrArg Sigma.fst h), fun h => hne (congrArg Sigma.fst h)⟩
      · rcases x with ⟨⟨⟨j, r₁, c₁⟩, ⟨i₂, r₂, c₂⟩⟩, hlt, hinter, hcol⟩
        dsimp only at hi2 hc2; subst i₂; have hc2' := eq_of_heq hc2; subst c₂
        have hne : j ≠ i := ne_of_lt hlt
        have hne_pair : (⟨j, (r₁, c₁)⟩ : (b : Fin k) × (Fin (q_b b) × Fin (q_b b))) ≠ ⟨i, (r₂, cIdx)⟩ :=
          fun h => hne (congrArg Sigma.fst h)
        have hpr : eventProb (boardEv colOf isForb isInter (.inr ⟨⟨⟨j, r₁, c₁⟩, ⟨i, r₂, cIdx⟩⟩, hlt, hinter, hcol⟩)) ≤
            boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by
          unfold eventProb eventDenom boardEv
          simp only [Finset.prod_pair hne_pair, Nat.cast_mul, mul_inv]
          have h2nn : 0 ≤ boardH₀ / (q : ℝ) := by positivity
          calc
            _ ≤ (boardH₀ / (q : ℝ)) * (boardH₀ / (q : ℝ)) := mul_le_mul (hqb_inv j) (hqb_inv i) (by positivity) h2nn
            _ = boardH₀ ^ 2 / ((q : ℝ) ^ 2) := by ring
        have her :
            (eventRes (boardEv colOf isForb isInter (.inr ⟨⟨⟨j, r₁, c₁⟩, ⟨i, r₂, cIdx⟩⟩, hlt, hinter, hcol⟩))).erase ⟨i, .inr cIdx⟩ =
            {⟨j, .inl r₁⟩, ⟨j, .inr c₁⟩, ⟨i, .inl r₂⟩} := by
          ext z
          simp only [eventRes, boardEv, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.mem_erase,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, (h1 | h2) | (h3 | h4)⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
            · exact absurd h4 hz
          · rintro (rfl | rfl | rfl)
            · exact ⟨fun h => hne (congrArg Sigma.fst h), Or.inl (Or.inl rfl)⟩
            · exact ⟨fun h => hne (congrArg Sigma.fst h), Or.inl (Or.inr rfl)⟩
            · exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2), Or.inr (Or.inl rfl)⟩
        rw [her, Finset.prod_insert, Finset.prod_pair]
        · change eventProb _ * (Rfac j r₁ * (Qfac j c₁ * Rfac i r₂)) ≤ _
          have hR1 := hR_bounds j r₁; have hR2 := hR_bounds i r₂; have hQ1 := hQ_bounds j c₁
          have hR1nn : 0 ≤ Rfac j r₁ := le_trans zero_le_one hR1.1
          have hR2nn : 0 ≤ Rfac i r₂ := le_trans zero_le_one hR2.1
          have hQ1nn : 0 ≤ Qfac j c₁ := le_trans zero_le_one (le_trans hB₀_ge hQ1.1)
          have hprod_le : Rfac j r₁ * (Qfac j c₁ * Rfac i r₂) ≤ boardR ^ 2 * boardQ := by
            have hstep1 := mul_le_mul hQ1.2 hR2.2 hR2nn hQ_pos.le
            have hstep2 := mul_le_mul hR1.2 hstep1 (mul_nonneg hQ1nn hR2nn) hR_pos.le
            linarith
          exact mul_le_mul hpr hprod_le (by positivity) (by positivity)
        · intro h; exact hne (congrArg Sigma.fst h)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(fun h => by cases eq_of_heq (Sigma.mk.inj h).2),
            fun h => hne (congrArg Sigma.fst h)⟩
    calc
      ∑ x ∈ S_eq, eventProb (boardEv colOf isForb isInter (.inr x)) *
          ∏ r' ∈ (eventRes (boardEv colOf isForb isInter (.inr x))).erase ⟨i, .inr cIdx⟩, boardA Rfac Qfac r'
        ≤ ∑ _x ∈ S_eq, (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR ^ 2 * boardQ) := Finset.sum_le_sum hterm_col
      _ = (S_eq.card : ℝ) * ((boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR ^ 2 * boardQ)) := by simp
      _ ≤ (p.ε₀ * ((q : ℝ) ^ 2)) * ((boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR ^ 2 * boardQ)) := by
            have hcoeff : 0 ≤ (boardH₀ ^ 2 / ((q : ℝ) ^ 2)) * (boardR ^ 2 * boardQ) := by positivity
            exact mul_le_mul_of_nonneg_right hSeq_card hcoeff
      _ = boardG p := by
            unfold boardG
            field_simp [ne_of_gt hq_real_pos]
  linarith

/-- **Abstract Square-Board Permutation LLL** (`eq:board` + `R = 1.2, Q = 25`):
given `k` square boards of orders `q_b i ≥ q / 1.001` with column labels `colOf i : Fin (q_b i) ↪ Fin q`,
forbidden cell predicates `isForb`, and symmetric interblock adjacency `isInter` satisfying the
five bounds of `eq:board`, there exists `π : PermSpace q_b` avoiding every forbidden cell and
every interblock color collision. -/
theorem square_board_lll
    {k q : ℕ} {q_b : Fin k → ℕ}
    (p : TCC4Params)
    (hq_pos : 0 < q)
    (hqb_ge : ∀ i : Fin k, (q : ℝ) / ((1001 : ℝ) / 1000) ≤ (q_b i : ℝ))
    (colOf : ∀ i : Fin k, Fin (q_b i) ↪ Fin q)
    (isForb : ∀ i : Fin k, Fin (q_b i) → Fin (q_b i) → Prop)
    (isInter : ∀ i : Fin k, Fin (q_b i) → ∀ j : Fin k, Fin (q_b j) → Prop)
    (hinter_ne : ∀ i r j r', isInter i r j r' → i ≠ j)
    (hinter_symm : ∀ i r j r', isInter i r j r' → isInter j r' i r)
    (heRow_le : ∀ i r,
      ((Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        p.ζ * (q : ℝ))
    (hfRow_add_eRow_le : ∀ i r,
      ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) +
      ((Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        2 * p.ζ * (q : ℝ))
    (hfCol_le : ∀ i cIdx,
      ((Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card : ℝ) ≤
        (926 : ℝ) / 1000 * (q : ℝ))
    (hsum_eRow_le : ∀ i,
      ∑ r : Fin (q_b i),
        ((Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        p.ε₀ * ((q : ℝ) ^ 2))
    (hsum_fRow_le : ∀ i,
      ∑ r : Fin (q_b i),
        ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) ≤
        2 * (7 * p.ε₀) * ((q : ℝ) ^ 2)) :
    ∃ π : PermSpace q_b,
      (∀ i r, ¬ isForb i r (π i r)) ∧
      (∀ i₁ r₁ i₂ r₂, isInter i₁ r₁ i₂ r₂ → colOf i₁ (π i₁ r₁) ≠ colOf i₂ (π i₂ r₂)) := by
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
  set H₀ : ℝ := boardH₀
  have hH₀_eq : H₀ = (1001 : ℝ) / 1000 := rfl
  have hH₀_pos : (0 : ℝ) < H₀ := by rw [hH₀_eq]; norm_num
  have hqb_pos : ∀ i, 0 < q_b i := fun i =>
    Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hq_real_pos hH₀_pos) (by rw [hH₀_eq]; exact hqb_ge i))
  have hqb_inv : ∀ i, ((q_b i : ℕ) : ℝ)⁻¹ ≤ H₀ / (q : ℝ) := by
    intro i
    have hpos : (0 : ℝ) < (q_b i : ℝ) := Nat.cast_pos.2 (hqb_pos i)
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hq_real_pos]
    have h1 : (q : ℝ) / H₀ ≤ (q_b i : ℝ) := by rw [hH₀_eq]; exact hqb_ge i
    rw [div_le_iff₀ hH₀_pos] at h1
    linarith
  let fRow (i : Fin k) (r : Fin (q_b i)) : ℕ :=
    (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card
  let fCol (i : Fin k) (cIdx : Fin (q_b i)) : ℕ :=
    (Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card
  let eRow (i : Fin k) (r : Fin (q_b i)) : ℕ :=
    (Finset.univ.filter fun jr : (j : Fin k) × Fin (q_b j) => isInter i r jr.1 jr.2).card
  have hsum_fRow_eq_fCol : ∀ i,
      ∑ r : Fin (q_b i), (fRow i r : ℝ) = ∑ cIdx : Fin (q_b i), (fCol i cIdx : ℝ) := by
    intro i
    have hnat : ∑ r : Fin (q_b i), fRow i r = ∑ cIdx : Fin (q_b i), fCol i cIdx := by
      dsimp only [fRow, fCol]
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  set R : ℝ := boardR
  set Q : ℝ := boardQ
  set K' : ℝ := boardK' p
  set Gc : ℝ := boardG p
  set B₀ : ℝ := boardB₀ p
  set D₀ : ℝ := boardD₀ p
  set s₀ : ℝ := boards₀ p
  set S₀ : ℝ := boardS₀ p
  have hR_eq : R = (6 : ℝ) / 5 := rfl
  have hQ_eq : Q = 25 := rfl
  obtain ⟨hG_pos, hG_lt, hB₀_ge, hB₀_le, hD₀_pos, hD₀_le, hs₀_pos, hs₀_le, hS₀_pos, hS₀_le,
    hrow_cal, hcol_cal⟩ := late_board_calibration p
  let rhsRow (i : Fin k) (r : Fin (q_b i)) : ℝ :=
    s₀ * (eRow i r : ℝ) / (q : ℝ) +
    H₀ * min (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀)
  let rhsCol (i : Fin k) (cIdx : Fin (q_b i)) : ℝ :=
    Gc + H₀ * min (R * (fCol i cIdx : ℝ) / (q : ℝ)) ((fCol i cIdx : ℝ) / (q : ℝ) + S₀)
  have hrhsRow_nn : ∀ i r, 0 ≤ rhsRow i r := by
    intro i r
    dsimp only [rhsRow]
    have h1 : 0 ≤ s₀ * (eRow i r : ℝ) / (q : ℝ) := by positivity
    have h2 : 0 ≤ Q * (fRow i r : ℝ) / (q : ℝ) := by positivity
    have h3 : 0 ≤ B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀ := by positivity
    have h4 : 0 ≤ min (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀) :=
      le_min h2 h3
    positivity
  have hrhsRow_le : ∀ i r, rhsRow i r ≤ 1 - R⁻¹ := by
    intro i r
    dsimp only [rhsRow]
    have hmin : min (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀) ≤
        B₀ * ((fRow i r : ℝ) / (q : ℝ)) + D₀ := by
      calc
        min (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀)
          ≤ B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀ := min_le_right _ _
        _ = B₀ * ((fRow i r : ℝ) / (q : ℝ)) + D₀ := by ring
    have he_div : (eRow i r : ℝ) / (q : ℝ) ≤ p.ζ := (div_le_iff₀ hq_real_pos).2 (heRow_le i r)
    have hf_div : (fRow i r : ℝ) / (q : ℝ) ≤ 2 * p.ζ := by
      rw [div_le_iff₀ hq_real_pos]
      have h1 := hfRow_add_eRow_le i r
      have h2 : (0 : ℝ) ≤ (eRow i r : ℝ) := Nat.cast_nonneg _
      linarith
    have hstep1 : H₀ * min (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀) ≤
        H₀ * (B₀ * ((fRow i r : ℝ) / (q : ℝ)) + D₀) := mul_le_mul_of_nonneg_left hmin hH₀_pos.le
    have hstep2 : s₀ * ((eRow i r : ℝ) / (q : ℝ)) ≤ s₀ * p.ζ :=
      mul_le_mul_of_nonneg_left he_div hs₀_pos.le
    have hstep3 : H₀ * (B₀ * ((fRow i r : ℝ) / (q : ℝ)) + D₀) ≤ H₀ * (B₀ * (2 * p.ζ) + D₀) := by
      apply mul_le_mul_of_nonneg_left _ hH₀_pos.le
      have hBnn : 0 ≤ B₀ := le_trans zero_le_one hB₀_ge
      linarith [mul_le_mul_of_nonneg_left hf_div hBnn]
    have hrew : s₀ * (eRow i r : ℝ) / (q : ℝ) = s₀ * ((eRow i r : ℝ) / (q : ℝ)) := by ring
    rw [hrew]
    linarith [hstep1, hstep2, hstep3, hrow_cal]
  have hrhsCol_ge : ∀ i cIdx, Gc ≤ rhsCol i cIdx := by
    intro i cIdx
    dsimp only [rhsCol]
    have hRnn : (0 : ℝ) ≤ R := by rw [hR_eq]; norm_num
    have h1 : 0 ≤ R * (fCol i cIdx : ℝ) / (q : ℝ) := by positivity
    have h2 : 0 ≤ (fCol i cIdx : ℝ) / (q : ℝ) + S₀ := by positivity
    have h3 : 0 ≤ min (R * (fCol i cIdx : ℝ) / (q : ℝ)) ((fCol i cIdx : ℝ) / (q : ℝ) + S₀) :=
      le_min h1 h2
    nlinarith [hH₀_pos]
  have hrhsCol_le : ∀ i cIdx, rhsCol i cIdx ≤ 1 - Q⁻¹ := by
    intro i cIdx
    dsimp only [rhsCol]
    have hmin : min (R * (fCol i cIdx : ℝ) / (q : ℝ)) ((fCol i cIdx : ℝ) / (q : ℝ) + S₀) ≤
        (fCol i cIdx : ℝ) / (q : ℝ) + S₀ := min_le_right _ _
    have hf_div : (fCol i cIdx : ℝ) / (q : ℝ) ≤ (926 : ℝ) / 1000 :=
      (div_le_iff₀ hq_real_pos).2 (hfCol_le i cIdx)
    calc
      Gc + H₀ * min _ _
        ≤ Gc + H₀ * ((fCol i cIdx : ℝ) / (q : ℝ) + S₀) := by nlinarith [hmin, hH₀_pos]
      _ ≤ Gc + H₀ * ((926 : ℝ) / 1000 + S₀) := by nlinarith [hf_div, hH₀_pos]
      _ ≤ 1 - Q⁻¹ := hcol_cal
  let Rfac (i : Fin k) (r : Fin (q_b i)) : ℝ := (1 - rhsRow i r)⁻¹
  let Qfac (i : Fin k) (cIdx : Fin (q_b i)) : ℝ := (1 - rhsCol i cIdx)⁻¹
  let A : PermRes q_b → ℝ := boardA Rfac Qfac
  have hR_pos : (0 : ℝ) < R := by rw [hR_eq]; norm_num
  have hQ_pos : (0 : ℝ) < Q := by rw [hQ_eq]; norm_num
  have hR_bounds : ∀ i r, 1 ≤ Rfac i r ∧ Rfac i r ≤ R := by
    intro i r
    have hnn := hrhsRow_nn i r
    have hle := hrhsRow_le i r
    have hRinv : (0 : ℝ) < R⁻¹ := inv_pos.2 hR_pos
    have hden : 0 < 1 - rhsRow i r := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [Rfac]; rw [one_le_inv₀ hden]; linarith
    · dsimp only [Rfac]; rw [inv_le_iff_one_le_mul₀ hden]
      have h1 : R⁻¹ ≤ 1 - rhsRow i r := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hR_pos.le
      rw [inv_mul_cancel₀ (ne_of_gt hR_pos)] at h2
      linarith
  have hQ_bounds : ∀ i cIdx, B₀ ≤ Qfac i cIdx ∧ Qfac i cIdx ≤ Q := by
    intro i cIdx
    have hge := hrhsCol_ge i cIdx
    have hle := hrhsCol_le i cIdx
    have hQinv : (0 : ℝ) < Q⁻¹ := inv_pos.2 hQ_pos
    have hden : 0 < 1 - rhsCol i cIdx := by linarith
    refine ⟨?_, ?_⟩
    · change (1 - Gc)⁻¹ ≤ (1 - rhsCol i cIdx)⁻¹
      exact inv_anti₀ hden (by linarith)
    · dsimp only [Qfac]; rw [inv_le_iff_one_le_mul₀ hden]
      have h1 : Q⁻¹ ≤ 1 - rhsCol i cIdx := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hQ_pos.le
      rw [inv_mul_cancel₀ (ne_of_gt hQ_pos)] at h2
      linarith
  have hA_ge_one : ∀ res : PermRes q_b, 1 ≤ A res := by
    rintro ⟨i, r | cIdx⟩
    · exact (hR_bounds i r).1
    · exact le_trans hB₀_ge (hQ_bounds i cIdx).1
  have hsum_R_sub : ∀ i, ∑ r : Fin (q_b i), (Rfac i r - 1) ≤ S₀ * (q : ℝ) := by
    intro i
    have hpt : ∀ r : Fin (q_b i),
        Rfac i r - 1 ≤ R * (s₀ * (eRow i r : ℝ) / (q : ℝ) + H₀ * (Q * (fRow i r : ℝ) / (q : ℝ))) := by
      intro r
      have hR_le := (hR_bounds i r).2
      have hden_pos : 0 < 1 - rhsRow i r := by
        have := hrhsRow_le i r; have := inv_pos.2 hR_pos; linarith
      have hid : Rfac i r - 1 = Rfac i r * rhsRow i r := by
        dsimp only [Rfac]; field_simp [ne_of_gt hden_pos]; ring
      have hrhs_le : rhsRow i r ≤ s₀ * (eRow i r : ℝ) / (q : ℝ) + H₀ * (Q * (fRow i r : ℝ) / (q : ℝ)) := by
        dsimp only [rhsRow]
        nlinarith [min_le_left (Q * (fRow i r : ℝ) / (q : ℝ)) (B₀ * (fRow i r : ℝ) / (q : ℝ) + D₀), hH₀_pos]
      calc
        Rfac i r - 1 = Rfac i r * rhsRow i r := hid
        _ ≤ R * rhsRow i r := mul_le_mul_of_nonneg_right hR_le (hrhsRow_nn i r)
        _ ≤ R * _ := mul_le_mul_of_nonneg_left hrhs_le hR_pos.le
    calc
      ∑ r : Fin (q_b i), (Rfac i r - 1)
        ≤ ∑ r : Fin (q_b i), R * (s₀ * (eRow i r : ℝ) / (q : ℝ) + H₀ * (Q * (fRow i r : ℝ) / (q : ℝ))) :=
            Finset.sum_le_sum fun r _ => hpt r
      _ = R * (s₀ * (∑ r : Fin (q_b i), (eRow i r : ℝ)) / (q : ℝ) +
               H₀ * Q * (∑ r : Fin (q_b i), (fRow i r : ℝ)) / (q : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            have h1 : ∑ r : Fin (q_b i), s₀ * (eRow i r : ℝ) / (q : ℝ) =
                s₀ * (∑ r : Fin (q_b i), (eRow i r : ℝ)) / (q : ℝ) := by
              simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.mul_sum]
            have h2 : ∑ r : Fin (q_b i), H₀ * (Q * (fRow i r : ℝ) / (q : ℝ)) =
                H₀ * Q * (∑ r : Fin (q_b i), (fRow i r : ℝ)) / (q : ℝ) := by
              have hstep : ∀ r : Fin (q_b i), H₀ * (Q * (fRow i r : ℝ) / (q : ℝ)) =
                  (H₀ * Q) * (fRow i r : ℝ) * (q : ℝ)⁻¹ := fun r => by ring
              simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]
            rw [h1, h2]
      _ ≤ R * (s₀ * (p.ε₀ * ((q : ℝ) ^ 2)) / (q : ℝ) +
               H₀ * Q * (2 * K' * ((q : ℝ) ^ 2)) / (q : ℝ)) := by
            have he := hsum_eRow_le i
            have hf : ∑ r : Fin (q_b i), (fRow i r : ℝ) ≤ 2 * K' * ((q : ℝ) ^ 2) := hsum_fRow_le i
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hR_pos.le
            · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hs₀_pos.le) hq_real_pos.le
            · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (mul_nonneg hH₀_pos.le hQ_pos.le)) hq_real_pos.le
      _ = S₀ * (q : ℝ) := by
            change R * (s₀ * (p.ε₀ * ((q : ℝ) ^ 2)) / (q : ℝ) + H₀ * Q * (2 * K' * ((q : ℝ) ^ 2)) / (q : ℝ)) =
              R * (s₀ * p.ε₀ + 2 * H₀ * Q * K') * (q : ℝ)
            field_simp [ne_of_gt hq_real_pos]
  have hsum_Q_sub : ∀ i, ∑ cIdx : Fin (q_b i), (Qfac i cIdx - B₀) ≤ D₀ * (q : ℝ) := by
    intro i
    have hpt : ∀ cIdx : Fin (q_b i),
        Qfac i cIdx - B₀ ≤ B₀ * Q * H₀ * R * (fCol i cIdx : ℝ) / (q : ℝ) := by
      intro cIdx
      have hQ_le := (hQ_bounds i cIdx).2
      have hden_pos : 0 < 1 - rhsCol i cIdx := by
        have := hrhsCol_le i cIdx; have := inv_pos.2 hQ_pos; linarith
      have h1G_pos : 0 < 1 - Gc := by linarith
      have hid : Qfac i cIdx - B₀ = B₀ * Qfac i cIdx * (rhsCol i cIdx - Gc) := by
        change (1 - rhsCol i cIdx)⁻¹ - (1 - Gc)⁻¹ = (1 - Gc)⁻¹ * (1 - rhsCol i cIdx)⁻¹ * (rhsCol i cIdx - Gc)
        field_simp [ne_of_gt hden_pos, ne_of_gt h1G_pos]; ring
      have hdiff_le : rhsCol i cIdx - Gc ≤ H₀ * (R * (fCol i cIdx : ℝ) / (q : ℝ)) := by
        dsimp only [rhsCol]
        nlinarith [min_le_left (R * (fCol i cIdx : ℝ) / (q : ℝ)) ((fCol i cIdx : ℝ) / (q : ℝ) + S₀), hH₀_pos]
      have hdiff_nn : 0 ≤ rhsCol i cIdx - Gc := sub_nonneg.2 (hrhsCol_ge i cIdx)
      have hBQ_le : B₀ * Qfac i cIdx ≤ B₀ * Q := mul_le_mul_of_nonneg_left hQ_le (le_trans zero_le_one hB₀_ge)
      have hBQ_nn : 0 ≤ B₀ * Q := mul_nonneg (le_trans zero_le_one hB₀_ge) hQ_pos.le
      calc
        Qfac i cIdx - B₀ = B₀ * Qfac i cIdx * (rhsCol i cIdx - Gc) := hid
        _ ≤ (B₀ * Q) * (rhsCol i cIdx - Gc) := mul_le_mul_of_nonneg_right hBQ_le hdiff_nn
        _ ≤ (B₀ * Q) * (H₀ * (R * (fCol i cIdx : ℝ) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_le hBQ_nn
        _ = B₀ * Q * H₀ * R * (fCol i cIdx : ℝ) / (q : ℝ) := by ring
    calc
      ∑ cIdx : Fin (q_b i), (Qfac i cIdx - B₀)
        ≤ ∑ cIdx : Fin (q_b i), B₀ * Q * H₀ * R * (fCol i cIdx : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum fun cIdx _ => hpt cIdx
      _ = B₀ * Q * H₀ * R * (∑ cIdx : Fin (q_b i), (fCol i cIdx : ℝ)) / (q : ℝ) := by
            simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ B₀ * Q * H₀ * R * (2 * K' * ((q : ℝ) ^ 2)) / (q : ℝ) := by
            have hf : ∑ cIdx : Fin (q_b i), (fCol i cIdx : ℝ) ≤ 2 * K' * ((q : ℝ) ^ 2) := by
              rw [← hsum_fRow_eq_fCol i]; exact hsum_fRow_le i
            have hcoeff : 0 ≤ B₀ * Q * H₀ * R :=
              mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one hB₀_ge) hQ_pos.le) hH₀_pos.le) hR_pos.le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hcoeff) hq_real_pos.le
      _ = D₀ * (q : ℝ) := by
            change B₀ * Q * H₀ * R * (2 * K' * ((q : ℝ) ^ 2)) / (q : ℝ) =
              2 * K' * B₀ * Q * H₀ * R * (q : ℝ)
            field_simp [ne_of_gt hq_real_pos]
  -- Padded column factor `Qpad j c` on all `c : Fin q`.
  let Qpad (j : Fin k) (c : Fin q) : ℝ :=
    if h : ∃ cIdx : Fin (q_b j), colOf j cIdx = c then Qfac j (Classical.choose h) else B₀
  have hQpad_at : ∀ (j : Fin k) (cIdx : Fin (q_b j)), Qpad j (colOf j cIdx) = Qfac j cIdx := by
    intro j cIdx
    have hex : ∃ c' : Fin (q_b j), colOf j c' = colOf j cIdx := ⟨cIdx, rfl⟩
    dsimp only [Qpad]
    simp only [hex, ↓reduceDIte]
    congr 1
    exact (colOf j).injective (Classical.choose_spec hex)
  have hQpad_bounds : ∀ j c, B₀ ≤ Qpad j c ∧ Qpad j c ≤ Q := by
    intro j c
    dsimp only [Qpad]
    split_ifs with h
    · exact hQ_bounds j _
    · exact ⟨le_rfl, by rw [hQ_eq]; linarith [hB₀_le]⟩
  have hQpad_sum_sub : ∀ j, ∑ c : Fin q, (Qpad j c - B₀) ≤ D₀ * (q : ℝ) := by
    intro j
    have heq_sum : ∑ c : Fin q, (Qpad j c - B₀) = ∑ cIdx : Fin (q_b j), (Qfac j cIdx - B₀) := by
      have h1 : ∑ c : Fin q, (Qpad j c - B₀) =
          ∑ c ∈ Finset.univ.image (colOf j), (Qpad j c - B₀) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro c _ hnot
        have hnex : ¬ ∃ cIdx : Fin (q_b j), colOf j cIdx = c := by
          rintro ⟨cIdx, rfl⟩
          exact hnot (Finset.mem_image.2 ⟨cIdx, Finset.mem_univ _, rfl⟩)
        dsimp only [Qpad]
        simp only [hnex, ↓reduceDIte, sub_self]
      rw [h1, Finset.sum_image (fun a _ b _ h => (colOf j).injective h)]
      apply Finset.sum_congr rfl
      intro cIdx _
      rw [hQpad_at j cIdx]
    rw [heq_sum]
    exact hsum_Q_sub j
  have hQpad_pair : ∀ i j, ∑ c : Fin q, Qpad i c * Qpad j c ≤
      (q : ℝ) * (B₀ ^ 2 + (Q + B₀) * D₀) := by
    intro i j
    have hpt : ∀ c : Fin q,
        Qpad i c * Qpad j c ≤ B₀ ^ 2 + B₀ * (Qpad i c - B₀) + Q * (Qpad j c - B₀) := by
      intro c
      have h1 := hQpad_bounds i c
      have h2 := hQpad_bounds j c
      have hid : Qpad i c * Qpad j c =
          B₀ ^ 2 + B₀ * (Qpad i c - B₀) + Qpad i c * (Qpad j c - B₀) := by ring
      rw [hid]
      nlinarith [h1.2, sub_nonneg.2 h2.1]
    calc
      ∑ c : Fin q, Qpad i c * Qpad j c
        ≤ ∑ c : Fin q, (B₀ ^ 2 + B₀ * (Qpad i c - B₀) + Q * (Qpad j c - B₀)) :=
            Finset.sum_le_sum fun c _ => hpt c
      _ = (q : ℝ) * B₀ ^ 2 + B₀ * ∑ c : Fin q, (Qpad i c - B₀) +
          Q * ∑ c : Fin q, (Qpad j c - B₀) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (q : ℝ) * B₀ ^ 2 + B₀ * (D₀ * (q : ℝ)) + Q * (D₀ * (q : ℝ)) := by
            have hBi := hQpad_sum_sub i
            have hBj := hQpad_sum_sub j
            have hBnn : 0 ≤ B₀ := le_trans zero_le_one hB₀_ge
            have hQnn : (0 : ℝ) ≤ Q := hQ_pos.le
            nlinarith
      _ = (q : ℝ) * (B₀ ^ 2 + (Q + B₀) * D₀) := by ring
  -- Verify the resource LLL condition `eq:resources` for every row and column.
  have hlll_cond : ∀ res : PermRes q_b,
      ∑ idx ∈ Finset.univ.filter
          (fun idx : BoardCellIdx isForb ⊕ BoardEqIdx colOf isInter =>
            res ∈ eventRes (boardEv colOf isForb isInter idx)),
        eventProb (boardEv colOf isForb isInter idx) *
          ∏ r ∈ (eventRes (boardEv colOf isForb isInter idx)).erase res, A r ≤
      1 - (A res)⁻¹ := by
    rintro ⟨i, r | cIdx⟩
    · exact square_board_lll_row p hq_pos hqb_inv colOf isForb isInter hinter_symm
        Rfac Qfac Qpad hR_bounds hQ_bounds hsum_Q_sub hQpad_at hQpad_bounds hQpad_pair i r
        (by dsimp only [Rfac, rhsRow, fRow, eRow]; rw [inv_inv]; ring)
    · exact square_board_lll_col p hq_pos hqb_pos hqb_inv colOf isForb isInter hinter_symm
        hsum_eRow_le Rfac Qfac hR_bounds hQ_bounds hsum_R_sub i cIdx
        (by dsimp only [Qfac, rhsCol, fCol]; rw [inv_inv]; ring)
  obtain ⟨π, hπ⟩ := perm_lll hqb_pos (boardEv colOf isForb isInter) A hA_ge_one hlll_cond
  refine ⟨π, ?_, ?_⟩
  · intro i r hforb
    apply hπ (.inl ⟨⟨i, r, π i r⟩, hforb⟩)
    intro a ha
    simp only [boardEv, Finset.mem_singleton] at ha
    rw [ha]
  · intro i₁ r₁ i₂ r₂ hinter hcol
    have hne := hinter_ne i₁ r₁ i₂ r₂ hinter
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hπ (.inr ⟨(⟨i₁, r₁, π i₁ r₁⟩, ⟨i₂, r₂, π i₂ r₂⟩), hlt, hinter, hcol⟩)
      intro a ha
      simp only [boardEv, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl
    · apply hπ (.inr ⟨(⟨i₂, r₂, π i₂ r₂⟩, ⟨i₁, r₁, π i₁ r₁⟩), hgt, hinter_symm i₁ r₁ i₂ r₂ hinter, hcol.symm⟩)
      intro a ha
      simp only [boardEv, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl

end SquareBoardLLL

end TCC4.M5
