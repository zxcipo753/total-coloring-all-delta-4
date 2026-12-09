module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cube Routing and Bipartite Multigraph Coloring for `M6` (`DensePalette`)

Provides the self-contained combinatorial routing primitives for Lemma 5.2 and Lemma 5.3:
1. `exists_balanced_two_coloring_bipartite`: every finite simple bipartite graph with even
   degrees admits an edge 2-coloring with equal color counts at every vertex.
2. `cube_route_sets` & `cube_route_perm` (Lemma 5.2): Benes/binary-cube coordinate schedule
   routing `r`-sets of distinct labels (and permutations / partial bijections) on `2^h` positions.
3. `bipartite_multigraph_edge_coloring`: Kőnig/Hall proper `r`-edge coloring of any bipartite
   multigraph of maximum degree `≤ r`.
-/

namespace TCC4.M6

open scoped BigOperators

/-! ### 1. Balanced 2-Coloring of Even-Degree Simple Bipartite Graphs -/

section BipartiteSplitting

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [Fintype V] in
private lemma exists_other_u {E : Finset (U × V)}
    (hV : ∀ v : V, Even (E.filter fun e => e.2 = v).card)
    {u : U} {v : V} (huv : (u, v) ∈ E) :
    ∃ u' : U, (u', v) ∈ E ∧ u' ≠ u := by
  have hmem : (u, v) ∈ E.filter fun e => e.2 = v := Finset.mem_filter.2 ⟨huv, rfl⟩
  have hpos : 0 < (E.filter fun e => e.2 = v).card := Finset.card_pos.2 ⟨(u, v), hmem⟩
  rcases hV v with ⟨k, hk⟩
  have hlt : 1 < (E.filter fun e => e.2 = v).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, h12⟩ := Finset.one_lt_card.1 hlt
  have hex : ∃ e' ∈ E.filter (fun e => e.2 = v), e' ≠ (u, v) := by
    by_cases h1 : e₁ = (u, v)
    · exact ⟨e₂, he₂, fun h2 => h12 (h1.trans h2.symm)⟩
    · exact ⟨e₁, he₁, h1⟩
  rcases hex with ⟨e', he', hne⟩
  rw [Finset.mem_filter] at he'
  refine ⟨e'.1, ?_, ?_⟩
  · have hpair : (e'.1, v) = e' := Prod.ext rfl he'.2.symm
    rw [hpair]; exact he'.1
  · intro heq
    apply hne
    exact Prod.ext heq he'.2

omit [Fintype U] [Fintype V] in
private lemma exists_other_v {E : Finset (U × V)}
    (hU : ∀ u : U, Even (E.filter fun e => e.1 = u).card)
    {u : U} {v : V} (huv : (u, v) ∈ E) :
    ∃ v' : V, (u, v') ∈ E ∧ v' ≠ v := by
  have hmem : (u, v) ∈ E.filter fun e => e.1 = u := Finset.mem_filter.2 ⟨huv, rfl⟩
  have hpos : 0 < (E.filter fun e => e.1 = u).card := Finset.card_pos.2 ⟨(u, v), hmem⟩
  rcases hU u with ⟨k, hk⟩
  have hlt : 1 < (E.filter fun e => e.1 = u).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, h12⟩ := Finset.one_lt_card.1 hlt
  have hex : ∃ e' ∈ E.filter (fun e => e.1 = u), e' ≠ (u, v) := by
    by_cases h1 : e₁ = (u, v)
    · exact ⟨e₂, he₂, fun h2 => h12 (h1.trans h2.symm)⟩
    · exact ⟨e₁, he₁, h1⟩
  rcases hex with ⟨e', he', hne⟩
  rw [Finset.mem_filter] at he'
  refine ⟨e'.2, ?_, ?_⟩
  · have hpair : (u, e'.2) = e' := Prod.ext he'.2.symm rfl
    rw [hpair]; exact he'.1
  · intro heq
    apply hne
    exact Prod.ext he'.2 heq

omit [Fintype V] in
/-- Every nonempty even-degree simple bipartite graph contains two disjoint nonempty edge sets
`C₀, C₁` with equal degrees at every vertex (an alternating even simple cycle). -/
private lemma exists_nonempty_balanced_bipartite_sub {E : Finset (U × V)}
    (hne : E.Nonempty)
    (hU : ∀ u : U, Even (E.filter fun e => e.1 = u).card)
    (hV : ∀ v : V, Even (E.filter fun e => e.2 = v).card) :
    ∃ C₀ C₁ : Finset (U × V),
      C₀ ⊆ E ∧ C₁ ⊆ E ∧ Disjoint C₀ C₁ ∧ C₀.Nonempty ∧
      (∀ u : U, (C₀.filter fun e => e.1 = u).card = (C₁.filter fun e => e.1 = u).card) ∧
      (∀ v : V, (C₀.filter fun e => e.2 = v).card = (C₁.filter fun e => e.2 = v).card) := by
  classical
  -- Build an infinite alternating walk `seq n = (u_n, v_n) ∈ E`
  let step : {e : U × V // e ∈ E} → {e : U × V // e ∈ E} := fun ⟨⟨u, v⟩, huv⟩ =>
    let hu' := exists_other_u hV huv
    let u' := Classical.choose hu'
    let hu'_mem : (u', v) ∈ E := (Classical.choose_spec hu').1
    let hv' := exists_other_v hU hu'_mem
    ⟨(u', Classical.choose hv'), (Classical.choose_spec hv').1⟩
  obtain ⟨e₀, he₀⟩ := hne
  let seq : ℕ → {e : U × V // e ∈ E} := fun n => step^[n] ⟨e₀, he₀⟩
  let u : ℕ → U := fun n => (seq n).1.1
  let v : ℕ → V := fun n => (seq n).1.2
  have huv_mem : ∀ n, (u n, v n) ∈ E := fun n => (seq n).2
  have hcross_mem : ∀ n, (u (n + 1), v n) ∈ E := by
    intro n
    have hstep : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨e₀, he₀⟩
    dsimp only [u, v]
    rw [hstep]
    rcases seq n with ⟨⟨un, vn⟩, hmem⟩
    exact (Classical.choose_spec (exists_other_u hV hmem)).1
  have hu_ne : ∀ n, u (n + 1) ≠ u n := by
    intro n
    have hstep : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨e₀, he₀⟩
    dsimp only [u]
    rw [hstep]
    rcases seq n with ⟨⟨un, vn⟩, hmem⟩
    exact (Classical.choose_spec (exists_other_u hV hmem)).2
  have hv_ne : ∀ n, v (n + 1) ≠ v n := by
    intro n
    have hstep : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨e₀, he₀⟩
    dsimp only [v]
    rw [hstep]
    rcases seq n with ⟨⟨un, vn⟩, hmem⟩
    exact (Classical.choose_spec (exists_other_v hU (Classical.choose_spec (exists_other_u hV hmem)).1)).2
  -- Pigeonhole gives a repeat distance `L ≥ 1`
  have hex_rep : ∃ L : ℕ, 0 < L ∧ ∃ a : ℕ, u a = u (a + L) ∨ v a = v (a + L) := by
    have hnot_inj : ¬ Function.Injective (fun k : Fin (Fintype.card U + 1) => u k.1) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      simp at hle
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hij, hne_ij⟩
    have hne_val : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · refine ⟨j.1 - i.1, by omega, i.1, Or.inl ?_⟩
      rwa [Nat.add_sub_cancel' hlt.le]
    · refine ⟨i.1 - j.1, by omega, j.1, Or.inl ?_⟩
      rw [Nat.add_sub_cancel' hgt.le]
      exact hij.symm
  let L := Nat.find hex_rep
  have hL_spec := Nat.find_spec hex_rep
  have hL_pos : 0 < L := hL_spec.1
  have hL_min : ∀ d, 0 < d → d < L → ∀ k, u k ≠ u (k + d) ∧ v k ≠ v (k + d) := by
    intro d hd hdl k
    have hnot := Nat.find_min hex_rep hdl
    push Not at hnot
    exact hnot hd k
  rcases hL_spec.2 with ⟨a, hua | hva⟩
  · -- Case 1: `u a = u (a + L)`
    have hu_inj : ∀ i < L, ∀ j < L, u (a + i) = u (a + j) → i = j := by
      intro i hi j hj heq
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have := (hL_min (j - i) (by omega) (by omega) (a + i)).1
        rw [show a + i + (j - i) = a + j by omega] at this
        exact this heq
      · have := (hL_min (i - j) (by omega) (by omega) (a + j)).1
        rw [show a + j + (i - j) = a + i by omega] at this
        exact this heq.symm
    have hv_inj : ∀ i < L, ∀ j < L, v (a + i) = v (a + j) → i = j := by
      intro i hi j hj heq
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have := (hL_min (j - i) (by omega) (by omega) (a + i)).2
        rw [show a + i + (j - i) = a + j by omega] at this
        exact this heq
      · have := (hL_min (i - j) (by omega) (by omega) (a + j)).2
        rw [show a + j + (i - j) = a + i by omega] at this
        exact this heq.symm
    let C₀ : Finset (U × V) := (Finset.range L).image fun i => (u (a + i), v (a + i))
    let C₁ : Finset (U × V) := (Finset.range L).image fun i => (u (a + i + 1), v (a + i))
    refine ⟨C₀, C₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
      exact huv_mem (a + i)
    · intro e he
      rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
      exact hcross_mem (a + i)
    · rw [Finset.disjoint_left]
      intro e h0 h1
      rcases Finset.mem_image.1 h0 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 h1 with ⟨j, hj, heq⟩
      have hvi : v (a + j) = v (a + i) := (Prod.mk.inj heq).2
      have hij : j = i := hv_inj j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) hvi
      subst hij
      exact hu_ne (a + j) (Prod.mk.inj heq).1
    · exact ⟨(u a, v a), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hL_pos, by simp⟩⟩
    · intro x
      -- Both filter cards equal `1` if `x ∈ {u(a+i) : i < L}` and `0` otherwise
      have hbi :
          (C₀.filter fun e => e.1 = x).card = (C₁.filter fun e => e.1 = x).card := by
        refine Finset.card_bij
          (fun e _ =>
            if h : ∃ i < L, u (a + i) = e.1 then
              let i := Classical.choose h
              let j := if i = 0 then L - 1 else i - 1
              (u (a + j + 1), v (a + j))
            else e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at he
          rcases he with ⟨⟨i, hi, rfl⟩, hx⟩
          have hex : ∃ k < L, u (a + k) = u (a + i) := ⟨i, hi, rfl⟩
          simp only [dite_eq_left, hex, Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range]
          have hspec := Classical.choose_spec hex
          have hk : Classical.choose hex = i := hu_inj _ hspec.1 i hi hspec.2
          rw [hk]
          split_ifs with hi0
          · refine ⟨⟨L - 1, by omega, rfl⟩, ?_⟩
            rw [show a + (L - 1) + 1 = a + L by omega, ← hua]
            rw [hi0, Nat.add_zero] at hx
            exact hx
          · refine ⟨⟨i - 1, by omega, rfl⟩, ?_⟩
            rw [show a + (i - 1) + 1 = a + i by omega]
            exact hx
        · intro e₁ h1 e₂ h2 _
          simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at h1 h2
          rcases h1 with ⟨⟨i₁, hi₁, rfl⟩, hx₁⟩
          rcases h2 with ⟨⟨i₂, hi₂, rfl⟩, hx₂⟩
          have heq_i : i₁ = i₂ := hu_inj i₁ hi₁ i₂ hi₂ (hx₁.trans hx₂.symm)
          rw [heq_i]
        · intro e he
          simp only [Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range] at he
          rcases he with ⟨⟨j, hj, rfl⟩, hx⟩
          let i := if j + 1 = L then 0 else j + 1
          have hi : i < L := by dsimp [i]; split_ifs <;> omega
          have hui : u (a + i) = u (a + j + 1) := by
            dsimp [i]
            split_ifs with hjL
            · rw [Nat.add_zero, show a + j + 1 = a + L by omega, hua]
            · rw [show a + (j + 1) = a + j + 1 by omega]
          refine ⟨(u (a + i), v (a + i)), ?_, ?_⟩
          · simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range]
            exact ⟨⟨i, hi, rfl⟩, hui.trans hx⟩
          · have hex : ∃ k < L, u (a + k) = u (a + i) := ⟨i, hi, rfl⟩
            simp only [dite_eq_left, hex]
            have hspec := Classical.choose_spec hex
            have hk : Classical.choose hex = i := hu_inj _ hspec.1 i hi hspec.2
            rw [hk]
            have hj_eq : (if i = 0 then L - 1 else i - 1) = j := by
              by_cases hjL : j + 1 = L
              · simp only [i, hjL, ↓reduceIte]; omega
              · simp only [i, hjL, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  Nat.add_sub_cancel]
            rw [hj_eq]
      exact hbi
    · intro y
      refine Finset.card_bij
        (fun e _ =>
          if h : ∃ i < L, v (a + i) = e.2 then
            (u (a + Classical.choose h + 1), v (a + Classical.choose h))
          else e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨i, hi, rfl⟩, hy⟩
        have hex : ∃ k < L, v (a + k) = v (a + i) := ⟨i, hi, rfl⟩
        simp only [dite_eq_left, hex, Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range]
        have hspec := Classical.choose_spec hex
        have hk : Classical.choose hex = i := hv_inj _ hspec.1 i hi hspec.2
        rw [hk]
        exact ⟨⟨i, hi, rfl⟩, hy⟩
      · intro e₁ h1 e₂ h2 _
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨⟨i₁, hi₁, rfl⟩, hy₁⟩
        rcases h2 with ⟨⟨i₂, hi₂, rfl⟩, hy₂⟩
        have heq_i : i₁ = i₂ := hv_inj i₁ hi₁ i₂ hi₂ (hy₁.trans hy₂.symm)
        rw [heq_i]
      · intro e he
        simp only [Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨i, hi, rfl⟩, hy⟩
        refine ⟨(u (a + i), v (a + i)), ?_, ?_⟩
        · simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range]
          exact ⟨⟨i, hi, rfl⟩, hy⟩
        · have hex : ∃ k < L, v (a + k) = v (a + i) := ⟨i, hi, rfl⟩
          simp only [dite_eq_left, hex]
          have hspec := Classical.choose_spec hex
          have hk : Classical.choose hex = i := hv_inj _ hspec.1 i hi hspec.2
          rw [hk]
  · -- Case 2: `v a = v (a + L)`
    have hu_inj : ∀ i < L, ∀ j < L, u (a + i + 1) = u (a + j + 1) → i = j := by
      intro i hi j hj heq
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have := (hL_min (j - i) (by omega) (by omega) (a + i + 1)).1
        rw [show a + i + 1 + (j - i) = a + j + 1 by omega] at this
        exact this heq
      · have := (hL_min (i - j) (by omega) (by omega) (a + j + 1)).1
        rw [show a + j + 1 + (i - j) = a + i + 1 by omega] at this
        exact this heq.symm
    have hv_inj : ∀ i < L, ∀ j < L, v (a + i) = v (a + j) → i = j := by
      intro i hi j hj heq
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have := (hL_min (j - i) (by omega) (by omega) (a + i)).2
        rw [show a + i + (j - i) = a + j by omega] at this
        exact this heq
      · have := (hL_min (i - j) (by omega) (by omega) (a + j)).2
        rw [show a + j + (i - j) = a + i by omega] at this
        exact this heq.symm
    let C₀ : Finset (U × V) := (Finset.range L).image fun i => (u (a + i + 1), v (a + i))
    let C₁ : Finset (U × V) := (Finset.range L).image fun i => (u (a + i + 1), v (a + i + 1))
    refine ⟨C₀, C₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
      exact hcross_mem (a + i)
    · intro e he
      rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
      exact huv_mem (a + i + 1)
    · rw [Finset.disjoint_left]
      intro e h0 h1
      rcases Finset.mem_image.1 h0 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 h1 with ⟨j, hj, heq⟩
      have hui : u (a + j + 1) = u (a + i + 1) := (Prod.mk.inj heq).1
      have hij : j = i := hu_inj j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) hui
      subst hij
      exact hv_ne (a + j) (Prod.mk.inj heq).2
    · exact ⟨(u (a + 1), v a), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hL_pos, by simp⟩⟩
    · intro x
      refine Finset.card_bij
        (fun e _ =>
          if h : ∃ i < L, u (a + i + 1) = e.1 then
            (u (a + Classical.choose h + 1), v (a + Classical.choose h + 1))
          else e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨i, hi, rfl⟩, hx⟩
        have hex : ∃ k < L, u (a + k + 1) = u (a + i + 1) := ⟨i, hi, rfl⟩
        simp only [dite_eq_left, hex, Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range]
        have hspec := Classical.choose_spec hex
        have hk : Classical.choose hex = i := hu_inj _ hspec.1 i hi hspec.2
        rw [hk]
        exact ⟨⟨i, hi, rfl⟩, hx⟩
      · intro e₁ h1 e₂ h2 _
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨⟨i₁, hi₁, rfl⟩, hx₁⟩
        rcases h2 with ⟨⟨i₂, hi₂, rfl⟩, hx₂⟩
        have heq_i : i₁ = i₂ := hu_inj i₁ hi₁ i₂ hi₂ (hx₁.trans hx₂.symm)
        rw [heq_i]
      · intro e he
        simp only [Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨i, hi, rfl⟩, hx⟩
        refine ⟨(u (a + i + 1), v (a + i)), ?_, ?_⟩
        · simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range]
          exact ⟨⟨i, hi, rfl⟩, hx⟩
        · have hex : ∃ k < L, u (a + k + 1) = u (a + i + 1) := ⟨i, hi, rfl⟩
          simp only [dite_eq_left, hex]
          have hspec := Classical.choose_spec hex
          have hk : Classical.choose hex = i := hu_inj _ hspec.1 i hi hspec.2
          rw [hk]
    · intro y
      refine Finset.card_bij
        (fun e _ =>
          if h : ∃ i < L, v (a + i) = e.2 then
            let i := Classical.choose h
            let j := if i = 0 then L - 1 else i - 1
            (u (a + j + 1), v (a + j + 1))
          else e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨i, hi, rfl⟩, hy⟩
        have hex : ∃ k < L, v (a + k) = v (a + i) := ⟨i, hi, rfl⟩
        simp only [dite_eq_left, hex, Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range]
        have hspec := Classical.choose_spec hex
        have hk : Classical.choose hex = i := hv_inj _ hspec.1 i hi hspec.2
        rw [hk]
        split_ifs with hi0
        · refine ⟨⟨L - 1, by omega, rfl⟩, ?_⟩
          rw [show a + (L - 1) + 1 = a + L by omega, ← hva]
          rw [hi0, Nat.add_zero] at hy
          exact hy
        · refine ⟨⟨i - 1, by omega, rfl⟩, ?_⟩
          rw [show a + (i - 1) + 1 = a + i by omega]
          exact hy
      · intro e₁ h1 e₂ h2 _
        simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨⟨i₁, hi₁, rfl⟩, hy₁⟩
        rcases h2 with ⟨⟨i₂, hi₂, rfl⟩, hy₂⟩
        have heq_i : i₁ = i₂ := hv_inj i₁ hi₁ i₂ hi₂ (hy₁.trans hy₂.symm)
        rw [heq_i]
      · intro e he
        simp only [Finset.mem_filter, C₁, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨⟨j, hj, rfl⟩, hy⟩
        let i := if j + 1 = L then 0 else j + 1
        have hi : i < L := by dsimp [i]; split_ifs <;> omega
        have hvi : v (a + i) = v (a + j + 1) := by
          dsimp [i]
          split_ifs with hjL
          · rw [Nat.add_zero, show a + j + 1 = a + L by omega, hva]
          · rw [show a + (j + 1) = a + j + 1 by omega]
        refine ⟨(u (a + i + 1), v (a + i)), ?_, ?_⟩
        · simp only [Finset.mem_filter, C₀, Finset.mem_image, Finset.mem_range]
          exact ⟨⟨i, hi, rfl⟩, hvi.trans hy⟩
        · have hex : ∃ k < L, v (a + k) = v (a + i) := ⟨i, hi, rfl⟩
          simp only [dite_eq_left, hex]
          have hspec := Classical.choose_spec hex
          have hk : Classical.choose hex = i := hv_inj _ hspec.1 i hi hspec.2
          rw [hk]
          have hj_eq : (if i = 0 then L - 1 else i - 1) = j := by
            by_cases hjL : j + 1 = L
            · simp only [i, hjL, ↓reduceIte]; omega
            · simp only [i, hjL, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel]
          rw [hj_eq]

omit [Fintype V] in
/-- **Balanced 2-Coloring of Even-Degree Simple Bipartite Graphs**:
Every finite simple bipartite graph with even degrees at every vertex admits a 2-coloring
of its edges with equal `false` and `true` counts at every vertex. -/
theorem exists_balanced_two_coloring_bipartite (E : Finset (U × V))
    (hU : ∀ u : U, Even (E.filter fun e => e.1 = u).card)
    (hV : ∀ v : V, Even (E.filter fun e => e.2 = v).card) :
    ∃ col : U × V → Bool,
      (∀ u : U,
        (E.filter fun e => e.1 = u ∧ col e = false).card =
        (E.filter fun e => e.1 = u ∧ col e = true).card) ∧
      (∀ v : V,
        (E.filter fun e => e.2 = v ∧ col e = false).card =
        (E.filter fun e => e.2 = v ∧ col e = true).card) := by
  classical
  have hstrong : ∀ n : ℕ, ∀ F : Finset (U × V), F.card ≤ n →
      (∀ u : U, Even (F.filter fun e => e.1 = u).card) →
      (∀ v : V, Even (F.filter fun e => e.2 = v).card) →
      ∃ col : U × V → Bool,
        (∀ u : U,
          (F.filter fun e => e.1 = u ∧ col e = false).card =
          (F.filter fun e => e.1 = u ∧ col e = true).card) ∧
        (∀ v : V,
          (F.filter fun e => e.2 = v ∧ col e = false).card =
          (F.filter fun e => e.2 = v ∧ col e = true).card) := by
    intro n
    induction n with
    | zero =>
      intro F hF _ _
      have hFe : F = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hF)
      subst hFe
      exact ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩
    | succ n ih =>
      intro F hF hFU hFV
      by_cases hne : F.Nonempty
      · obtain ⟨C₀, C₁, hC₀F, hC₁F, hdisjC, hC₀ne, hCU, hCV⟩ :=
          exists_nonempty_balanced_bipartite_sub hne hFU hFV
        let F' := F \ (C₀ ∪ C₁)
        have hC_sub : C₀ ∪ C₁ ⊆ F := Finset.union_subset hC₀F hC₁F
        have hC_pos : 0 < (C₀ ∪ C₁).card := Finset.card_pos.2 (hC₀ne.mono Finset.subset_union_left)
        have hF'_card : F'.card ≤ n := by
          have h1 : F'.card + (C₀ ∪ C₁).card = F.card := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset hC_sub]
          omega
        have hF'_disj : Disjoint F' (C₀ ∪ C₁) := Finset.sdiff_disjoint
        have hF'_union : F' ∪ (C₀ ∪ C₁) = F := Finset.sdiff_union_of_subset hC_sub
        have hF'U : ∀ u : U, Even (F'.filter fun e => e.1 = u).card := by
          intro u
          have h1 : (F.filter fun e => e.1 = u).card =
              (F'.filter fun e => e.1 = u).card +
              (C₀.filter fun e => e.1 = u).card + (C₁.filter fun e => e.1 = u).card := by
            rw [← hF'_union, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hF'_disj), Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjC)]
            omega
          rcases hFU u with ⟨k, hk⟩
          refine ⟨k - (C₀.filter fun e => e.1 = u).card, ?_⟩
          have := hCU u
          omega
        have hF'V : ∀ v : V, Even (F'.filter fun e => e.2 = v).card := by
          intro v
          have h1 : (F.filter fun e => e.2 = v).card =
              (F'.filter fun e => e.2 = v).card +
              (C₀.filter fun e => e.2 = v).card + (C₁.filter fun e => e.2 = v).card := by
            rw [← hF'_union, Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hF'_disj), Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjC)]
            omega
          rcases hFV v with ⟨k, hk⟩
          refine ⟨k - (C₀.filter fun e => e.2 = v).card, ?_⟩
          have := hCV v
          omega
        obtain ⟨col', hcol'U, hcol'V⟩ := ih F' hF'_card hF'U hF'V
        let col : U × V → Bool := fun e =>
          if e ∈ C₀ then false else if e ∈ C₁ then true else col' e
        refine ⟨col, ?_, ?_⟩
        · intro u
          have hf0 : (F.filter fun e => e.1 = u ∧ col e = false) =
              (F'.filter fun e => e.1 = u ∧ col' e = false) ∪ (C₀.filter fun e => e.1 = u) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union, col, F', Finset.mem_sdiff]
            by_cases h0 : e ∈ C₀
            · have h1 : e ∉ C₁ := Finset.disjoint_left.1 hdisjC h0
              simp [h0, h1, hC₀F h0]
            · by_cases h1 : e ∈ C₁
              · simp [h0, h1]
              · simp [h0, h1]
          have hf1 : (F.filter fun e => e.1 = u ∧ col e = true) =
              (F'.filter fun e => e.1 = u ∧ col' e = true) ∪ (C₁.filter fun e => e.1 = u) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union, col, F', Finset.mem_sdiff]
            by_cases h0 : e ∈ C₀
            · have h1 : e ∉ C₁ := Finset.disjoint_left.1 hdisjC h0
              simp [h0, h1]
            · by_cases h1 : e ∈ C₁
              · simp [h0, h1, hC₁F h1]
              · simp [h0, h1]
          have hd0 : Disjoint (F'.filter fun e => e.1 = u ∧ col' e = false)
              (C₀.filter fun e => e.1 = u) :=
            (Finset.disjoint_of_subset_right Finset.subset_union_left hF'_disj).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hd1 : Disjoint (F'.filter fun e => e.1 = u ∧ col' e = true)
              (C₁.filter fun e => e.1 = u) :=
            (Finset.disjoint_of_subset_right Finset.subset_union_right hF'_disj).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [hf0, hf1, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
            hcol'U u, hCU u]
        · intro v
          have hf0 : (F.filter fun e => e.2 = v ∧ col e = false) =
              (F'.filter fun e => e.2 = v ∧ col' e = false) ∪ (C₀.filter fun e => e.2 = v) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union, col, F', Finset.mem_sdiff]
            by_cases h0 : e ∈ C₀
            · have h1 : e ∉ C₁ := Finset.disjoint_left.1 hdisjC h0
              simp [h0, h1, hC₀F h0]
            · by_cases h1 : e ∈ C₁
              · simp [h0, h1]
              · simp [h0, h1]
          have hf1 : (F.filter fun e => e.2 = v ∧ col e = true) =
              (F'.filter fun e => e.2 = v ∧ col' e = true) ∪ (C₁.filter fun e => e.2 = v) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_union, col, F', Finset.mem_sdiff]
            by_cases h0 : e ∈ C₀
            · have h1 : e ∉ C₁ := Finset.disjoint_left.1 hdisjC h0
              simp [h0, h1]
            · by_cases h1 : e ∈ C₁
              · simp [h0, h1, hC₁F h1]
              · simp [h0, h1]
          have hd0 : Disjoint (F'.filter fun e => e.2 = v ∧ col' e = false)
              (C₀.filter fun e => e.2 = v) :=
            (Finset.disjoint_of_subset_right Finset.subset_union_left hF'_disj).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hd1 : Disjoint (F'.filter fun e => e.2 = v ∧ col' e = true)
              (C₁.filter fun e => e.2 = v) :=
            (Finset.disjoint_of_subset_right Finset.subset_union_right hF'_disj).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [hf0, hf1, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
            hcol'V v, hCV v]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩
  exact hstrong E.card E le_rfl hU hV

end BipartiteSplitting

/-! ### 2. Lemma 5.2: Binary Cube Routing (Sets and Permutations) -/

section CubeRouting

/-- Binary cube positions of dimension `h` (`2^h` positions). -/
abbrev CubePos (h : ℕ) := Fin h → Bool

/-- Flip coordinate `c` of a binary cube position. -/
def flipBit {h : ℕ} (c : Fin h) (x : CubePos h) : CubePos h :=
  Function.update x c (!x c)

@[simp]
lemma flipBit_flipBit {h : ℕ} (c : Fin h) (x : CubePos h) :
    flipBit c (flipBit c x) = x := by
  ext i
  by_cases hi : i = c
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

lemma flipBit_ne {h : ℕ} (c : Fin h) (x : CubePos h) : flipBit c x ≠ x := by
  intro heq
  have h := congrFun heq c
  simp [flipBit] at h

/-- Coordinate schedule `0, 1, ..., h-1, h-1, ..., 1, 0` of length `2 * h`. -/
def cubeCoord (h : ℕ) (t : Fin (2 * h)) : Fin h :=
  if ht : t.1 < h then ⟨t.1, ht⟩ else ⟨2 * h - 1 - t.1, by omega⟩

/-- One valid set-redistribution step along coordinate `c`: every matched pair `{x, flipBit c x}`
preserves combined label multiplicities, and all sets keep size `r`. -/
def IsValidSetStep {h : ℕ} {L : Type*} [DecidableEq L] (c : Fin h) (r : ℕ)
    (A A' : CubePos h → Finset L) : Prop :=
  (∀ x, (A' x).card = r) ∧
  (∀ x (ℓ : L),
    (if ℓ ∈ A x then (1 : ℕ) else 0) + (if ℓ ∈ A (flipBit c x) then 1 else 0) =
    (if ℓ ∈ A' x then 1 else 0) + (if ℓ ∈ A' (flipBit c x) then 1 else 0))

private lemma split_cube_step {h : ℕ} {L : Type*} [Fintype L] [DecidableEq L] (r : ℕ)
    (A B : CubePos (h + 1) → Finset L)
    (hA : ∀ x, (A x).card = r) (hB : ∀ x, (B x).card = r)
    (hcnt : ∀ ℓ : L,
      (Finset.univ.filter fun x => ℓ ∈ A x).card =
      (Finset.univ.filter fun x => ℓ ∈ B x).card) :
    ∃ A' B' : CubePos (h + 1) → Finset L,
      IsValidSetStep (0 : Fin (h + 1)) r A A' ∧
      (∀ x, (B' x).card = r) ∧
      IsValidSetStep (0 : Fin (h + 1)) r B' B ∧
      (∀ (b : Bool) (ℓ : L),
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ A' (Fin.cons b y)).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ B' (Fin.cons b y)).card) := by
  classical
  let inBoth : CubePos h → Finset L := fun y =>
    A (Fin.cons false y) ∩ A (Fin.cons true y)
  let inOnce : CubePos h → Finset L := fun y =>
    symmDiff (A (Fin.cons false y)) (A (Fin.cons true y))
  let outBoth : CubePos h → Finset L := fun y =>
    B (Fin.cons false y) ∩ B (Fin.cons true y)
  let outOnce : CubePos h → Finset L := fun y =>
    symmDiff (B (Fin.cons false y)) (B (Fin.cons true y))
  have hin_card : ∀ y, (inOnce y).card + 2 * (inBoth y).card = 2 * r := by
    intro y
    have hdisj : Disjoint (inOnce y) (inBoth y) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [inOnce, inBoth, Finset.mem_symmDiff, Finset.mem_inter] at h1 h2
      tauto
    have hunion : inOnce y ∪ inBoth y = A (Fin.cons false y) ∪ A (Fin.cons true y) := by
      ext ℓ
      simp only [inOnce, inBoth, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h1
    have h2 := Finset.card_union_add_card_inter (A (Fin.cons false y)) (A (Fin.cons true y))
    rw [hA, hA] at h2
    dsimp only [inBoth] at h1 ⊢
    omega
  have hout_card : ∀ y, (outOnce y).card + 2 * (outBoth y).card = 2 * r := by
    intro y
    have hdisj : Disjoint (outOnce y) (outBoth y) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [outOnce, outBoth, Finset.mem_symmDiff, Finset.mem_inter] at h1 h2
      tauto
    have hunion : outOnce y ∪ outBoth y = B (Fin.cons false y) ∪ B (Fin.cons true y) := by
      ext ℓ
      simp only [outOnce, outBoth, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
      tauto
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h1
    have h2 := Finset.card_union_add_card_inter (B (Fin.cons false y)) (B (Fin.cons true y))
    rw [hB, hB] at h2
    dsimp only [outBoth] at h1 ⊢
    omega
  -- Express global count of `ℓ` in terms of `inOnce`, `inBoth` (and similarly for `B`)
  let hcons_equiv : (Bool × CubePos h) ≃ CubePos (h + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨b, y⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail] }
  have hglobal_A : ∀ ℓ : L,
      (Finset.univ.filter fun x => ℓ ∈ A x).card =
      (Finset.univ.filter fun y => ℓ ∈ inOnce y).card +
      2 * (Finset.univ.filter fun y => ℓ ∈ inBoth y).card := by
    intro ℓ
    have h1 : (Finset.univ.filter fun x => ℓ ∈ A x).card =
        ∑ y : CubePos h,
          ((if ℓ ∈ A (Fin.cons false y) then 1 else 0) +
           (if ℓ ∈ A (Fin.cons true y) then 1 else 0)) := by
      rw [Finset.card_filter]
      rw [← Fintype.sum_equiv hcons_equiv
        (fun p => if ℓ ∈ A (Fin.cons p.1 p.2) then (1 : ℕ) else 0)
        (fun x => if ℓ ∈ A x then (1 : ℕ) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool, add_comm]
    rw [h1, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : ℓ ∈ A (Fin.cons false y) <;> by_cases h1 : ℓ ∈ A (Fin.cons true y) <;>
      simp [inOnce, inBoth, Finset.mem_symmDiff, h0, h1]
  have hglobal_B : ∀ ℓ : L,
      (Finset.univ.filter fun x => ℓ ∈ B x).card =
      (Finset.univ.filter fun y => ℓ ∈ outOnce y).card +
      2 * (Finset.univ.filter fun y => ℓ ∈ outBoth y).card := by
    intro ℓ
    have h1 : (Finset.univ.filter fun x => ℓ ∈ B x).card =
        ∑ y : CubePos h,
          ((if ℓ ∈ B (Fin.cons false y) then 1 else 0) +
           (if ℓ ∈ B (Fin.cons true y) then 1 else 0)) := by
      rw [Finset.card_filter]
      rw [← Fintype.sum_equiv hcons_equiv
        (fun p => if ℓ ∈ B (Fin.cons p.1 p.2) then (1 : ℕ) else 0)
        (fun x => if ℓ ∈ B x then (1 : ℕ) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool, add_comm]
    rw [h1, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : ℓ ∈ B (Fin.cons false y) <;> by_cases h1 : ℓ ∈ B (Fin.cons true y) <;>
      simp [outOnce, outBoth, Finset.mem_symmDiff, h0, h1]
  -- Form the even-degree simple bipartite graph on `(Bool × CubePos h)` × `L`
  let E : Finset ((Bool × CubePos h) × L) :=
    Finset.univ.filter fun e => if e.1.1 = false then e.2 ∈ inOnce e.1.2 else e.2 ∈ outOnce e.1.2
  have hEU : ∀ p : Bool × CubePos h, Even (E.filter fun e => e.1 = p).card := by
    rintro ⟨b, y⟩
    have hcard : (E.filter fun e => e.1 = (b, y)).card =
        if b = false then (inOnce y).card else (outOnce y).card := by
      cases b
      · refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he; simp only [Finset.mem_filter, E, Finset.mem_univ, true_and] at he
          rcases he with ⟨hmem, hp⟩; rw [hp] at hmem; simpa using hmem
        · intro e₁ h1 e₂ h2 h2eq
          simp only [Finset.mem_filter] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) h2eq
        · intro ℓ hℓ; refine ⟨((false, y), ℓ), ?_, rfl⟩
          simp [E, hℓ]
      · refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he; simp only [Finset.mem_filter, E, Finset.mem_univ, true_and] at he
          rcases he with ⟨hmem, hp⟩; rw [hp] at hmem; simpa using hmem
        · intro e₁ h1 e₂ h2 h2eq
          simp only [Finset.mem_filter] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) h2eq
        · intro ℓ hℓ; refine ⟨((true, y), ℓ), ?_, rfl⟩
          simp [E, hℓ]
    rw [hcard]
    cases b
    · simp only [↓reduceIte]; have := hin_card y; exact ⟨r - (inBoth y).card, by omega⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]; have := hout_card y; exact ⟨r - (outBoth y).card, by omega⟩
  have hEL : ∀ ℓ : L, Even (E.filter fun e => e.2 = ℓ).card := by
    intro ℓ
    have hcard : (E.filter fun e => e.2 = ℓ).card =
        (Finset.univ.filter fun y => ℓ ∈ inOnce y).card +
        (Finset.univ.filter fun y => ℓ ∈ outOnce y).card := by
      have hcard_E : (E.filter fun e => e.2 = ℓ).card =
          ∑ e : (Bool × CubePos h) × L, (if e ∈ E ∧ e.2 = ℓ then (1 : ℕ) else 0) := by
        rw [Finset.card_filter]
        exact (Finset.sum_congr rfl fun e he => by simp [he]).trans
          (Finset.sum_subset (Finset.subset_univ E) (fun e _ hne => by simp [hne]))
      have heq : ∑ e : (Bool × CubePos h) × L, (if e ∈ E ∧ e.2 = ℓ then (1 : ℕ) else 0) =
          ∑ p : Bool × CubePos h, if (p, ℓ) ∈ E then (1 : ℕ) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single ℓ]
        · simp
        · intro ℓ' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ ℓ) h
      rw [hcard_E, heq, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool, add_comm]
      simp [E]
    rw [hcard]
    have h1 := hglobal_A ℓ
    have h2 := hglobal_B ℓ
    have h3 := hcnt ℓ
    refine ⟨((Finset.univ.filter fun y => ℓ ∈ inOnce y).card +
        (Finset.univ.filter fun y => ℓ ∈ outOnce y).card) / 2, ?_⟩
    omega
  obtain ⟨col, hcolU, hcolL⟩ := exists_balanced_two_coloring_bipartite E hEU hEL
  -- Define `A'` and `B'` (note the flipped color convention on `B'`!)
  let A' : CubePos (h + 1) → Finset L := fun x =>
    let y := Fin.tail x
    inBoth y ∪ (inOnce y).filter fun ℓ => col ((false, y), ℓ) = x 0
  let B' : CubePos (h + 1) → Finset L := fun x =>
    let y := Fin.tail x
    outBoth y ∪ (outOnce y).filter fun ℓ => col ((true, y), ℓ) = !(x 0)
  have hcol_in : ∀ y : CubePos h,
      ((inOnce y).filter fun ℓ => col ((false, y), ℓ) = false).card =
      ((inOnce y).filter fun ℓ => col ((false, y), ℓ) = true).card := by
    intro y
    have hbij_c : ∀ bb : Bool, ((inOnce y).filter fun ℓ => col ((false, y), ℓ) = bb).card =
        (E.filter fun e => e.1 = (false, y) ∧ col e = bb).card := by
      intro bb
      refine Finset.card_bij (fun ℓ _ => ((false, y), ℓ)) ?_ ?_ ?_
      · intro ℓ hℓ; simp only [Finset.mem_filter] at hℓ ⊢
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hℓ.1⟩, trivial, hℓ.2⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro e he; simp only [Finset.mem_filter, E, Finset.mem_univ, true_and] at he
        rcases he with ⟨hm, hp, hc⟩
        have heq_e : ((false, y), e.2) = e := Prod.ext hp.symm rfl
        rw [hp] at hm
        refine ⟨e.2, Finset.mem_filter.2 ⟨by simpa using hm, by rwa [heq_e]⟩, heq_e⟩
    rw [hbij_c false, hbij_c true, hcolU (false, y)]
  have hcol_out : ∀ y : CubePos h,
      ((outOnce y).filter fun ℓ => col ((true, y), ℓ) = false).card =
      ((outOnce y).filter fun ℓ => col ((true, y), ℓ) = true).card := by
    intro y
    have hbij_c : ∀ bb : Bool, ((outOnce y).filter fun ℓ => col ((true, y), ℓ) = bb).card =
        (E.filter fun e => e.1 = (true, y) ∧ col e = bb).card := by
      intro bb
      refine Finset.card_bij (fun ℓ _ => ((true, y), ℓ)) ?_ ?_ ?_
      · intro ℓ hℓ; simp only [Finset.mem_filter] at hℓ ⊢
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hℓ.1⟩, trivial, hℓ.2⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      · intro e he; simp only [Finset.mem_filter, E, Finset.mem_univ, true_and] at he
        rcases he with ⟨hm, hp, hc⟩
        have heq_e : ((true, y), e.2) = e := Prod.ext hp.symm rfl
        rw [hp] at hm
        refine ⟨e.2, Finset.mem_filter.2 ⟨by simpa using hm, by rwa [heq_e]⟩, heq_e⟩
    rw [hbij_c false, hbij_c true, hcolU (true, y)]
  have htail_flip : ∀ x : CubePos (h + 1), Fin.tail (flipBit (0 : Fin (h + 1)) x) = Fin.tail x := by
    intro x; ext i; simp [Fin.tail, flipBit]
  have hcons_tail : ∀ x : CubePos (h + 1), Fin.cons (x 0) (Fin.tail x) = x := by
    intro x; ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  have hcons_flip : ∀ x : CubePos (h + 1), Fin.cons (!(x 0)) (Fin.tail x) = flipBit 0 x := by
    intro x; ext i; refine Fin.cases (by simp [flipBit]) (fun j => by simp [Fin.tail, flipBit]) i
  refine ⟨A', B', ?_, ?_, ?_, ?_⟩
  · -- `IsValidSetStep 0 r A A'`
    refine ⟨?_, ?_⟩
    · intro x
      have hdisj : Disjoint (inBoth (Fin.tail x))
          ((inOnce (Fin.tail x)).filter fun ℓ => col ((false, Fin.tail x), ℓ) = x 0) := by
        rw [Finset.disjoint_left]
        intro ℓ h1 h2
        simp only [inBoth, inOnce, Finset.mem_inter, Finset.mem_filter, Finset.mem_symmDiff] at h1 h2
        tauto
      rw [Finset.card_union_of_disjoint hdisj]
      have hsum : ((inOnce (Fin.tail x)).filter fun ℓ => col ((false, Fin.tail x), ℓ) = false).card +
          ((inOnce (Fin.tail x)).filter fun ℓ => col ((false, Fin.tail x), ℓ) = true).card =
          (inOnce (Fin.tail x)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ℓ; simp only [Finset.mem_union, Finset.mem_filter]
          cases col ((false, Fin.tail x), ℓ) <;> simp
        · rw [Finset.disjoint_left]; intro ℓ h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
      have heq := hcol_in (Fin.tail x)
      have hc := hin_card (Fin.tail x)
      cases hx0 : x 0 <;> omega
    · intro x ℓ
      have h0 : x = Fin.cons (x 0) (Fin.tail x) := (hcons_tail x).symm
      have h1 : flipBit 0 x = Fin.cons (!(x 0)) (Fin.tail x) := (hcons_flip x).symm
      have hLHS :
          (if ℓ ∈ A x then (1 : ℕ) else 0) + (if ℓ ∈ A (flipBit 0 x) then 1 else 0) =
          (if ℓ ∈ A (Fin.cons (x 0) (Fin.tail x)) then (1 : ℕ) else 0) +
          (if ℓ ∈ A (Fin.cons (!(x 0)) (Fin.tail x)) then 1 else 0) := by
        rw [← h0, ← h1]
      rw [hLHS]
      have hfx0 : flipBit (0 : Fin (h + 1)) x 0 = !(x 0) := by simp [flipBit]
      simp only [A', htail_flip, hfx0]
      rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
        simp only [hx0, Bool.not_false, Bool.not_true] <;>
        by_cases hL : ℓ ∈ A (Fin.cons false (Fin.tail x)) <;>
        by_cases hR : ℓ ∈ A (Fin.cons true (Fin.tail x)) <;>
        by_cases hc : col ((false, Fin.tail x), ℓ) = false <;>
        simp [inBoth, inOnce, Finset.mem_symmDiff, hL, hR, hc]
  · -- `∀ x, (B' x).card = r`
    intro x
    have hdisj : Disjoint (outBoth (Fin.tail x))
        ((outOnce (Fin.tail x)).filter fun ℓ => col ((true, Fin.tail x), ℓ) = !(x 0)) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [outBoth, outOnce, Finset.mem_inter, Finset.mem_filter, Finset.mem_symmDiff] at h1 h2
      tauto
    rw [Finset.card_union_of_disjoint hdisj]
    have hsum : ((outOnce (Fin.tail x)).filter fun ℓ => col ((true, Fin.tail x), ℓ) = false).card +
        ((outOnce (Fin.tail x)).filter fun ℓ => col ((true, Fin.tail x), ℓ) = true).card =
        (outOnce (Fin.tail x)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ℓ; simp only [Finset.mem_union, Finset.mem_filter]
        cases col ((true, Fin.tail x), ℓ) <;> simp
      · rw [Finset.disjoint_left]; intro ℓ h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
    have heq := hcol_out (Fin.tail x)
    have hc := hout_card (Fin.tail x)
    cases hx0 : x 0 <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  · -- `IsValidSetStep 0 r B' B`
    refine ⟨hB, ?_⟩
    intro x ℓ
    have h0 : x = Fin.cons (x 0) (Fin.tail x) := (hcons_tail x).symm
    have h1 : flipBit 0 x = Fin.cons (!(x 0)) (Fin.tail x) := (hcons_flip x).symm
    have hRHS :
        (if ℓ ∈ B x then (1 : ℕ) else 0) + (if ℓ ∈ B (flipBit 0 x) then 1 else 0) =
        (if ℓ ∈ B (Fin.cons (x 0) (Fin.tail x)) then (1 : ℕ) else 0) +
        (if ℓ ∈ B (Fin.cons (!(x 0)) (Fin.tail x)) then 1 else 0) := by
      rw [← h0, ← h1]
    rw [hRHS]
    have hfx0 : flipBit (0 : Fin (h + 1)) x 0 = !(x 0) := by simp [flipBit]
    simp only [B', htail_flip, hfx0]
    rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
      simp only [hx0, Bool.not_false, Bool.not_true] <;>
      by_cases hL : ℓ ∈ B (Fin.cons false (Fin.tail x)) <;>
      by_cases hR : ℓ ∈ B (Fin.cons true (Fin.tail x)) <;>
      by_cases hc : col ((true, Fin.tail x), ℓ) = false <;>
      simp [outBoth, outOnce, Finset.mem_symmDiff, hL, hR, hc]
  · -- Global label counts match inside each half `b : Bool`!
    intro b ℓ
    have hA'c : (Finset.univ.filter fun y : CubePos h => ℓ ∈ A' (Fin.cons b y)).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inBoth y).card +
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inOnce y ∧ col ((false, y), ℓ) = b).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext y
        simp [A', Fin.tail_cons]
      · rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter, inBoth, inOnce, Finset.mem_inter, Finset.mem_symmDiff] at h1 h2
        tauto
    have hB'c : (Finset.univ.filter fun y : CubePos h => ℓ ∈ B' (Fin.cons b y)).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outBoth y).card +
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outOnce y ∧ col ((true, y), ℓ) = !b).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext y
        simp [B', Fin.tail_cons]
      · rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter, outBoth, outOnce, Finset.mem_inter, Finset.mem_symmDiff] at h1 h2
        tauto
    -- Extract color balance at `ℓ` from `hcolL ℓ`
    have hL_split : ∀ bb : Bool,
        (E.filter fun e => e.2 = ℓ ∧ col e = bb).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inOnce y ∧ col ((false, y), ℓ) = bb).card +
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outOnce y ∧ col ((true, y), ℓ) = bb).card := by
      intro bb
      have hcard_E : (E.filter fun e => e.2 = ℓ ∧ col e = bb).card =
          ∑ e : (Bool × CubePos h) × L, (if e ∈ E ∧ e.2 = ℓ ∧ col e = bb then (1 : ℕ) else 0) := by
        rw [Finset.card_filter]
        exact (Finset.sum_congr rfl fun e he => by simp [he]).trans
          (Finset.sum_subset (Finset.subset_univ E) (fun e _ hne => by simp [hne]))
      have heq : ∑ e : (Bool × CubePos h) × L, (if e ∈ E ∧ e.2 = ℓ ∧ col e = bb then (1 : ℕ) else 0) =
          ∑ p : Bool × CubePos h, if (p, ℓ) ∈ E ∧ col (p, ℓ) = bb then (1 : ℕ) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single ℓ]
        · simp
        · intro ℓ' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ ℓ) h
      rw [hcard_E, heq, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool, add_comm]
      simp [E]
    have hbal := hcolL ℓ
    rw [hL_split false, hL_split true] at hbal
    have hin_tot :
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inOnce y ∧ col ((false, y), ℓ) = false).card +
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inOnce y ∧ col ((false, y), ℓ) = true).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ inOnce y).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases col ((false, y), ℓ) <;> simp
      · rw [Finset.disjoint_left]; intro y h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
    have hout_tot :
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outOnce y ∧ col ((true, y), ℓ) = false).card +
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outOnce y ∧ col ((true, y), ℓ) = true).card =
        (Finset.univ.filter fun y : CubePos h => ℓ ∈ outOnce y).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases col ((true, y), ℓ) <;> simp
      · rw [Finset.disjoint_left]; intro y h1 h2; simp at h1 h2; rw [h1.2] at h2; cases h2.2
    have hgA := hglobal_A ℓ
    have hgB := hglobal_B ℓ
    have hgc := hcnt ℓ
    rw [hA'c, hB'c]
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- **Lemma 5.2 (Cube Set Routing)**: On `2^h` binary cube positions, the coordinate schedule
`0, 1, ..., h-1, h-1, ..., 1, 0` routes any state of `r`-sets of distinct labels to any target
state with the same global label counts. -/
theorem cube_route_sets {L : Type*} [Fintype L] [DecidableEq L] :
    ∀ (h r : ℕ) (A B : CubePos h → Finset L),
      (∀ x, (A x).card = r) → (∀ x, (B x).card = r) →
      (∀ ℓ : L,
        (Finset.univ.filter fun x => ℓ ∈ A x).card =
        (Finset.univ.filter fun x => ℓ ∈ B x).card) →
      ∃ state : Fin (2 * h + 1) → CubePos h → Finset L,
        state 0 = A ∧
        state ⟨2 * h, by omega⟩ = B ∧
        (∀ t x, (state t x).card = r) ∧
        (∀ t : Fin (2 * h),
          IsValidSetStep (cubeCoord h t) r (state t.castSucc) (state t.succ)) := by
  intro h
  induction h with
  | zero =>
    intro r A B hA _ hcnt
    have hAB : A = B := by
      funext x
      have hx_uniq : ∀ y : CubePos 0, y = x := fun y => funext fun i => i.elim0
      ext ℓ
      have h := hcnt ℓ
      have hL : (Finset.univ.filter fun y : CubePos 0 => ℓ ∈ A y).card = if ℓ ∈ A x then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_eq_single x]
        · intro y _ hne; exact absurd (hx_uniq y) hne
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hR : (Finset.univ.filter fun y : CubePos 0 => ℓ ∈ B y).card = if ℓ ∈ B x then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_eq_single x]
        · intro y _ hne; exact absurd (hx_uniq y) hne
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hL, hR] at h
      by_cases h1 : ℓ ∈ A x <;> by_cases h2 : ℓ ∈ B x <;> simp [h1, h2] at h ⊢
    refine ⟨fun _ => A, rfl, hAB, fun _ => hA, fun t => t.elim0⟩
  | succ h ih =>
    intro r A B hA hB hcnt
    obtain ⟨A', B', hstep_in, hB'_card_all, hstep_out, hcnt_half⟩ :=
      split_cube_step r A B hA hB hcnt
    obtain ⟨stF, hstF0, hstFend, hstFcard, hstFstep⟩ :=
      ih r (fun y => A' (Fin.cons false y)) (fun y => B' (Fin.cons false y))
        (fun y => hstep_in.1 (Fin.cons false y))
        (fun y => hB'_card_all (Fin.cons false y))
        (hcnt_half false)
    obtain ⟨stT, hstT0, hstTend, hstTcard, hstTstep⟩ :=
      ih r (fun y => A' (Fin.cons true y)) (fun y => B' (Fin.cons true y))
        (fun y => hstep_in.1 (Fin.cons true y))
        (fun y => hB'_card_all (Fin.cons true y))
        (hcnt_half true)
    let stMid : Fin (2 * h + 1) → CubePos (h + 1) → Finset L := fun t x =>
      if x 0 = false then stF t (Fin.tail x) else stT t (Fin.tail x)
    let state : Fin (2 * (h + 1) + 1) → CubePos (h + 1) → Finset L := fun t =>
      if h0 : t.1 = 0 then A
      else if hlast : t.1 = 2 * (h + 1) then B
      else stMid ⟨t.1 - 1, by omega⟩
    have hcons_tail : ∀ x : CubePos (h + 1), Fin.cons (x 0) (Fin.tail x) = x := by
      intro x; ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
    have hstMid0 : stMid 0 = A' := by
      funext x
      dsimp only [stMid]
      cases hx : x 0
      · simp only [hstF0, ↓reduceIte]
        have : Fin.cons false (Fin.tail x) = x := by rw [← hx]; exact hcons_tail x
        rw [this]
      · simp only [hstT0, reduceCtorEq, ↓reduceIte]
        have : Fin.cons true (Fin.tail x) = x := by rw [← hx]; exact hcons_tail x
        rw [this]
    have hstMidEnd : stMid ⟨2 * h, by omega⟩ = B' := by
      funext x
      dsimp only [stMid]
      cases hx : x 0
      · simp only [hstFend, ↓reduceIte]
        have : Fin.cons false (Fin.tail x) = x := by rw [← hx]; exact hcons_tail x
        rw [this]
      · simp only [hstTend, reduceCtorEq, ↓reduceIte]
        have : Fin.cons true (Fin.tail x) = x := by rw [← hx]; exact hcons_tail x
        rw [this]
    have hflip_succ : ∀ (c : Fin h) (x : CubePos (h + 1)),
        (flipBit c.succ x) 0 = x 0 ∧ Fin.tail (flipBit c.succ x) = flipBit c (Fin.tail x) := by
      intro c x
      constructor
      · exact Function.update_of_ne (Fin.succ_ne_zero c).symm (!x c.succ) x
      · ext i
        by_cases hi : i = c
        · subst hi; simp [Fin.tail, flipBit]
        · have hne : i.succ ≠ c.succ := fun h' => hi (Fin.succ_injective _ h')
          simp [Fin.tail, flipBit, hi, hne]
    refine ⟨state, ?_, ?_, ?_, ?_⟩
    · simp [state]
    · dsimp only [state]
      rw [dite_eq_right (by omega), dite_eq_left rfl]
    · intro t x
      dsimp only [state]
      split_ifs with h0 hlast
      · exact hA x
      · exact hB x
      · dsimp only [stMid]
        split_ifs
        · exact hstFcard _ _
        · exact hstTcard _ _
    · intro t
      have ht_lt : t.1 < 2 * (h + 1) := t.isLt
      have ht_cs : t.castSucc.1 = t.1 := rfl
      have ht_sc : t.succ.1 = t.1 + 1 := rfl
      by_cases ht0 : t.1 = 0
      · have hc0 : cubeCoord (h + 1) t = 0 := by
          apply Fin.ext; dsimp [cubeCoord]; rw [dite_eq_left (by omega)]; exact ht0
        rw [hc0]
        have hL : state t.castSucc = A := by
          dsimp only [state]; rw [dite_eq_left (by omega)]
        have hR : state t.succ = A' := by
          dsimp only [state]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have hz : (⟨t.succ.1 - 1, by omega⟩ : Fin (2 * h + 1)) = 0 := by
            apply Fin.ext; dsimp; omega
          rw [hz, hstMid0]
        rw [hL, hR]
        exact hstep_in
      · by_cases htlast : t.1 = 2 * h + 1
        · have hcl : cubeCoord (h + 1) t = 0 := by
            apply Fin.ext; unfold cubeCoord
            rw [dite_eq_right (by omega)]; dsimp; omega
          rw [hcl]
          have hL : state t.castSucc = B' := by
            dsimp only [state]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            have hend : (⟨t.castSucc.1 - 1, by omega⟩ : Fin (2 * h + 1)) = ⟨2 * h, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [hend, hstMidEnd]
          have hR : state t.succ = B := by
            dsimp only [state]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          rw [hL, hR]
          exact hstep_out
        · let t' : Fin (2 * h) := ⟨t.1 - 1, by omega⟩
          have hc_eq : cubeCoord (h + 1) t = (cubeCoord h t').succ := by
            apply Fin.ext
            unfold cubeCoord
            by_cases hlt : t.1 < h + 1
            · rw [dite_eq_left hlt, dite_eq_left (by dsimp [t']; omega)]
              dsimp [t']; omega
            · rw [dite_eq_right hlt, dite_eq_right (by dsimp [t']; omega)]
              dsimp [t']; omega
          rw [hc_eq]
          have hL : state t.castSucc = stMid t'.castSucc := by
            dsimp only [state]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1
          have hR : state t.succ = stMid t'.succ := by
            dsimp only [state]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1; apply Fin.ext; dsimp [t']; omega
          rw [hL, hR]
          refine ⟨?_, ?_⟩
          · intro x; dsimp only [stMid]; split_ifs
            · exact hstFcard _ _
            · exact hstTcard _ _
          · intro x ℓ
            have hf := hflip_succ (cubeCoord h t') x
            dsimp only [stMid]
            by_cases hx0 : x 0 = false
            · have hfx0 : (flipBit (cubeCoord h t').succ x) 0 = false := hf.1.trans hx0
              simp only [hx0, hfx0, ↓reduceIte, hf.2]
              exact (hstFstep t').2 (Fin.tail x) ℓ
            · have hfx0 : (flipBit (cubeCoord h t').succ x) 0 ≠ false := by rw [hf.1]; exact hx0
              simp only [hx0, hfx0, hf.2]
              exact (hstTstep t').2 (Fin.tail x) ℓ

/-- **Lemma 5.2 (Permutation Routing)**: Any permutation `π` of `CubePos h` is realized by
`2 * h` layers of optional coordinate swaps along `cubeCoord h`. -/
theorem cube_route_perm (h : ℕ) (π : Equiv.Perm (CubePos h)) :
    ∃ (pos : Fin (2 * h + 1) → Equiv.Perm (CubePos h)),
      pos 0 = Equiv.refl _ ∧
      pos ⟨2 * h, by omega⟩ = π ∧
      ∀ (t : Fin (2 * h)) (x : CubePos h),
        pos t.succ x = pos t.castSucc x ∨
        pos t.succ x = flipBit (cubeCoord h t) (pos t.castSucc x) := by
  classical
  -- Track where each token `x` is via singleton sets: `A y = {y}`, `B y = {π.symm y}`
  let A : CubePos h → Finset (CubePos h) := fun y => {y}
  let B : CubePos h → Finset (CubePos h) := fun y => {π.symm y}
  have hcnt : ∀ ℓ : CubePos h,
      (Finset.univ.filter fun y => ℓ ∈ A y).card =
      (Finset.univ.filter fun y => ℓ ∈ B y).card := by
    intro ℓ
    have hL : (Finset.univ.filter fun y : CubePos h => ℓ ∈ A y) = {ℓ} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_singleton, eq_comm]
    have hR : (Finset.univ.filter fun y : CubePos h => ℓ ∈ B y) = {π ℓ} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Finset.mem_singleton]
      exact ⟨fun h => (Equiv.symm_apply_eq π).1 h.symm, fun h => ((Equiv.symm_apply_eq π).2 h).symm⟩
    rw [hL, hR]; simp
  obtain ⟨state, hst0, hstEnd, hstCard, hstStep⟩ :=
    cube_route_sets h 1 A B (fun _ => Finset.card_singleton _) (fun _ => Finset.card_singleton _) hcnt
  -- At every step `t`, every `state t y` is a singleton `{invPos t y}`, and `invPos t` is bijective
  have hex_elem : ∀ (t : Fin (2 * h + 1)) (y : CubePos h), ∃ a, state t y = {a} :=
    fun t y => Finset.card_eq_one.1 (hstCard t y)
  let invPos : Fin (2 * h + 1) → CubePos h → CubePos h := fun t y =>
    Classical.choose (hex_elem t y)
  have hstate_eq : ∀ t y, state t y = {invPos t y} := fun t y =>
    Classical.choose_spec (hex_elem t y)
  have hstep_pair : ∀ (t : Fin (2 * h)) (y : CubePos h),
      (invPos t.succ y = invPos t.castSucc y ∧
       invPos t.succ (flipBit (cubeCoord h t) y) = invPos t.castSucc (flipBit (cubeCoord h t) y)) ∨
      (invPos t.succ y = invPos t.castSucc (flipBit (cubeCoord h t) y) ∧
       invPos t.succ (flipBit (cubeCoord h t) y) = invPos t.castSucc y) := by
    intro t y
    set c := cubeCoord h t
    have h1 := (hstStep t).2 y (invPos t.castSucc y)
    have h2 := (hstStep t).2 y (invPos t.castSucc (flipBit c y))
    change (if invPos t.castSucc y ∈ state t.castSucc y then 1 else 0) +
        (if invPos t.castSucc y ∈ state t.castSucc (flipBit c y) then 1 else 0) =
        (if invPos t.castSucc y ∈ state t.succ y then 1 else 0) +
        (if invPos t.castSucc y ∈ state t.succ (flipBit c y) then 1 else 0) at h1
    change (if invPos t.castSucc (flipBit c y) ∈ state t.castSucc y then 1 else 0) +
        (if invPos t.castSucc (flipBit c y) ∈ state t.castSucc (flipBit c y) then 1 else 0) =
        (if invPos t.castSucc (flipBit c y) ∈ state t.succ y then 1 else 0) +
        (if invPos t.castSucc (flipBit c y) ∈ state t.succ (flipBit c y) then 1 else 0) at h2
    rw [hstate_eq, hstate_eq, hstate_eq, hstate_eq] at h1 h2
    simp only [Finset.mem_singleton] at h1 h2
    by_cases heq : invPos t.castSucc y = invPos t.castSucc (flipBit c y)
    · rw [← heq] at h1 ⊢
      have hA1 : invPos t.castSucc y = invPos t.succ y := by
        by_contra hne
        have h1' : 2 = (if invPos t.castSucc y = invPos t.succ (flipBit c y) then 1 else 0) := by
          simpa [hne] using h1
        by_cases h2' : invPos t.castSucc y = invPos t.succ (flipBit c y) <;> simp [h2'] at h1'
      have hA2 : invPos t.castSucc y = invPos t.succ (flipBit c y) := by
        by_contra hne
        have h1' : 2 = (if invPos t.castSucc y = invPos t.succ y then 1 else 0) := by
          simpa [hne] using h1
        by_cases h2' : invPos t.castSucc y = invPos t.succ y <;> simp [h2'] at h1'
      exact Or.inl ⟨hA1.symm, hA2.symm⟩
    · have hne' : invPos t.castSucc (flipBit c y) ≠ invPos t.castSucc y := Ne.symm heq
      have h1' : 1 = (if invPos t.castSucc y = invPos t.succ y then 1 else 0) +
          (if invPos t.castSucc y = invPos t.succ (flipBit c y) then 1 else 0) := by
        simpa [heq] using h1
      have h2' : 1 = (if invPos t.castSucc (flipBit c y) = invPos t.succ y then 1 else 0) +
          (if invPos t.castSucc (flipBit c y) = invPos t.succ (flipBit c y) then 1 else 0) := by
        simpa [hne'] using h2
      by_cases hs1 : invPos t.castSucc y = invPos t.succ y
      · have hs2 : invPos t.castSucc (flipBit c y) = invPos t.succ (flipBit c y) := by
          by_contra hne2
          have hne1 : invPos t.castSucc (flipBit c y) ≠ invPos t.succ y := by rw [← hs1]; exact hne'
          simp [hne1, hne2] at h2'
        exact Or.inl ⟨hs1.symm, hs2.symm⟩
      · have hs1' : invPos t.castSucc y = invPos t.succ (flipBit c y) := by
          by_contra hne2; simp [hs1, hne2] at h1'
        have hs2 : invPos t.castSucc (flipBit c y) = invPos t.succ y := by
          by_contra hne1
          have hne2 : invPos t.castSucc (flipBit c y) ≠ invPos t.succ (flipBit c y) := by
            rw [← hs1']; exact hne'
          simp [hne1, hne2] at h2'
        exact Or.inr ⟨hs2.symm, hs1'.symm⟩
  have hbij : ∀ t : Fin (2 * h + 1), Function.Bijective (invPos t) := by
    intro t
    have hrec : ∀ k (hk : k ≤ 2 * h), Function.Bijective (invPos ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hid : invPos 0 = id := by
          funext y
          have h := congrFun hst0 y
          rw [hstate_eq] at h
          exact Finset.singleton_injective h
        rw [show (⟨0, by omega⟩ : Fin (2 * h + 1)) = 0 from rfl, hid]
        exact Function.bijective_id
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let t' : Fin (2 * h) := ⟨k, by omega⟩
        have hsurj : Function.Surjective (invPos t'.succ) := by
          intro a
          obtain ⟨y, hy⟩ := hprev.2 a
          rcases hstep_pair t' y with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨y, h1.trans hy⟩
          · exact ⟨flipBit (cubeCoord h t') y, h2.trans hy⟩
        exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
    exact hrec t.1 (by omega)
  let pos : Fin (2 * h + 1) → Equiv.Perm (CubePos h) := fun t =>
    (Equiv.ofBijective (invPos t) (hbij t)).symm
  refine ⟨pos, ?_, ?_, ?_⟩
  · refine Equiv.ext fun x => ?_
    have h0 : invPos 0 x = x := by
      have h := congrFun hst0 x; rw [hstate_eq] at h; exact Finset.singleton_injective h
    exact (Equiv.symm_apply_eq (Equiv.ofBijective (invPos 0) (hbij 0))).2 h0.symm
  · refine Equiv.ext fun x => ?_
    have hend : invPos ⟨2 * h, by omega⟩ (π x) = x := by
      have h := congrFun hstEnd (π x); rw [hstate_eq] at h
      have h1 := Finset.singleton_injective h
      simpa [B] using h1
    exact (Equiv.symm_apply_eq (Equiv.ofBijective (invPos ⟨2 * h, by omega⟩) (hbij _))).2 hend.symm
  · intro t x
    let y := pos t.castSucc x
    have hy : invPos t.castSucc y = x := (Equiv.ofBijective _ (hbij t.castSucc)).apply_symm_apply x
    rcases hstep_pair t y with ⟨h1, _⟩ | ⟨_, h2⟩
    · left
      exact (Equiv.symm_apply_eq _).2 (by dsimp [y]; rw [h1, hy])
    · right
      exact (Equiv.symm_apply_eq _).2 (by dsimp [y]; rw [h2, hy])

/-- Extend a bijection between equal-size subsets of `CubePos h` to a full permutation. -/
lemma exists_perm_extending_subset_bij {h : ℕ} (S T : Finset (CubePos h))
    (hcard : S.card = T.card) (f : {x // x ∈ S} ≃ {y // y ∈ T}) :
    ∃ π : Equiv.Perm (CubePos h), ∀ (x : CubePos h) (hx : x ∈ S), π x = (f ⟨x, hx⟩).1 := by
  classical
  have hcomp_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    have h1 : (Finset.univ \ S).card + S.card = (Finset.univ : Finset (CubePos h)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ S)]
    have h2 : (Finset.univ \ T).card + T.card = (Finset.univ : Finset (CubePos h)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ T)]
    omega
  have hcomp_eq : Fintype.card {x : CubePos h // x ∉ S} = Fintype.card {y : CubePos h // y ∉ T} := by
    simp only [Fintype.card_subtype]
    simpa [Finset.sdiff_eq_filter] using hcomp_card
  let g : {x : CubePos h // x ∉ S} ≃ {y : CubePos h // y ∉ T} := Fintype.equivOfCardEq hcomp_eq
  let toFun : CubePos h → CubePos h := fun x =>
    if hx : x ∈ S then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
  let invFun : CubePos h → CubePos h := fun y =>
    if hy : y ∈ T then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro x
    dsimp only [toFun, invFun]
    by_cases hx : x ∈ S
    · rw [dite_eq_left hx, dite_eq_left (f ⟨x, hx⟩).2]; simp
    · rw [dite_eq_right hx, dite_eq_right (g ⟨x, hx⟩).2]; simp
  · intro y
    dsimp only [toFun, invFun]
    by_cases hy : y ∈ T
    · rw [dite_eq_left hy, dite_eq_left (f.symm ⟨y, hy⟩).2]; simp
    · rw [dite_eq_right hy, dite_eq_right (g.symm ⟨y, hy⟩).2]; simp
  · intro x hx
    change toFun x = (f ⟨x, hx⟩).1
    dsimp only [toFun]
    rw [dite_eq_left hx]

end CubeRouting

/-! ### 3. Kőnig / Hall Proper Edge Coloring of Bipartite Multigraphs -/

section BipartiteMultigraphColoring

/-- Every `r`-regular bipartite multigraph on `Fin N × Fin N` (represented by multiplicity matrix
`M : Fin N → Fin N → ℕ`) admits a decomposition into `r` perfect matchings. -/
private lemma regular_bipartite_multigraph_decomp (N : ℕ) :
    ∀ (r : ℕ) (M : Fin N → Fin N → ℕ),
      (∀ x : Fin N, ∑ y : Fin N, M x y = r) →
      (∀ y : Fin N, ∑ x : Fin N, M x y = r) →
      ∃ σ : Fin r → Equiv.Perm (Fin N),
        ∀ x y : Fin N,
          (Finset.univ.filter fun c : Fin r => σ c x = y).card = M x y := by
  intro r
  induction r with
  | zero =>
    intro M hL _
    refine ⟨fun c => c.elim0, ?_⟩
    intro x y
    have h0 : M x y = 0 := by
      have hle : M x y ≤ ∑ y' : Fin N, M x y' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
      rw [hL x] at hle
      omega
    simp [h0]
  | succ r ih =>
    intro M hL hR
    classical
    -- Hall's condition for `t x = {y | 0 < M x y}`
    let t : Fin N → Finset (Fin N) := fun x => Finset.univ.filter fun y => 0 < M x y
    have hHall : ∀ s : Finset (Fin N), s.card ≤ (s.biUnion t).card := by
      intro s
      have h1 : s.card * (r + 1) = ∑ x ∈ s, ∑ y ∈ s.biUnion t, M x y := by
        calc
          s.card * (r + 1) = ∑ _x ∈ s, (r + 1) := by simp
          _ = ∑ x ∈ s, ∑ y : Fin N, M x y := Finset.sum_congr rfl fun x _ => (hL x).symm
          _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, M x y := by
            refine Finset.sum_congr rfl fun x hx => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
            by_contra hpos
            have hgt : 0 < M x y := Nat.pos_of_ne_zero hpos
            exact hny (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ y, hgt⟩⟩)
      have h2 : ∑ x ∈ s, ∑ y ∈ s.biUnion t, M x y ≤ (s.biUnion t).card * (r + 1) := by
        rw [Finset.sum_comm]
        calc
          ∑ y ∈ s.biUnion t, ∑ x ∈ s, M x y ≤ ∑ y ∈ s.biUnion t, ∑ x : Fin N, M x y :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ∑ _y ∈ s.biUnion t, (r + 1) := Finset.sum_congr rfl fun y _ => hR y
          _ = (s.biUnion t).card * (r + 1) := by simp
      have h3 : s.card * (r + 1) ≤ (s.biUnion t).card * (r + 1) := h1 ▸ h2
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos r)
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hHall
    have hfbij : Function.Bijective f := ⟨hfinj, Finite.injective_iff_surjective.1 hfinj⟩
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective f hfbij
    have hMpos : ∀ x : Fin N, 0 < M x (π x) := fun x => (Finset.mem_filter.1 (hfmem x)).2
    let M' : Fin N → Fin N → ℕ := fun x y => if π x = y then M x y - 1 else M x y
    have hL' : ∀ x : Fin N, ∑ y : Fin N, M' x y = r := by
      intro x
      have hsum : ∑ y : Fin N, M' x y + 1 = ∑ y : Fin N, M x y := by
        rw [← Finset.add_sum_erase _ (fun y => M' x y) (Finset.mem_univ (π x)),
            ← Finset.add_sum_erase _ (fun y => M x y) (Finset.mem_univ (π x))]
        have htail : ∑ y ∈ Finset.univ.erase (π x), M' x y =
            ∑ y ∈ Finset.univ.erase (π x), M x y := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : π x ≠ y := (Finset.mem_erase.1 hy).1.symm
          simp [M', hne]
        rw [htail]
        simp only [M', ↓reduceIte]
        have := hMpos x
        omega
      rw [hL x] at hsum; omega
    have hR' : ∀ y : Fin N, ∑ x : Fin N, M' x y = r := by
      intro y
      have hsum : ∑ x : Fin N, M' x y + 1 = ∑ x : Fin N, M x y := by
        rw [← Finset.add_sum_erase _ (fun x => M x y) (Finset.mem_univ (π.symm y)),
            ← Finset.add_sum_erase _ (fun x => M' x y) (Finset.mem_univ (π.symm y))]
        have htail : ∑ x ∈ Finset.univ.erase (π.symm y), M' x y =
            ∑ x ∈ Finset.univ.erase (π.symm y), M x y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : π x ≠ y := fun h =>
            (Finset.mem_erase.1 hx).1 (by rw [← h]; simp)
          simp [M', hne]
        rw [htail]
        simp only [M', Equiv.apply_symm_apply, ↓reduceIte]
        have hpos := hMpos (π.symm y)
        rw [Equiv.apply_symm_apply] at hpos
        omega
      rw [hR y] at hsum; omega
    obtain ⟨σ', hσ'⟩ := ih M' hL' hR'
    let σ : Fin (r + 1) → Equiv.Perm (Fin N) := Fin.snoc σ' π
    refine ⟨σ, ?_⟩
    intro x y
    have hsplit : (Finset.univ.filter fun c : Fin (r + 1) => σ c x = y).card =
        (Finset.univ.filter fun c : Fin r => σ' c x = y).card + (if π x = y then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp [σ]
    rw [hsplit, hσ' x y]
    dsimp only [M']
    by_cases hxy : π x = y
    · subst hxy
      have := hMpos x
      simp only [↓reduceIte]
      omega
    · simp [hxy]

/-- Padding a bipartite multigraph of max degree `≤ r` up to an `r`-regular bipartite multigraph. -/
private lemma pad_bipartite_multigraph_to_regular (N r : ℕ) (M : Fin N → Fin N → ℕ)
    (hL : ∀ x : Fin N, ∑ y : Fin N, M x y ≤ r)
    (hR : ∀ y : Fin N, ∑ x : Fin N, M x y ≤ r) :
    ∃ M' : Fin N → Fin N → ℕ,
      (∀ x y, M x y ≤ M' x y) ∧
      (∀ x : Fin N, ∑ y : Fin N, M' x y = r) ∧
      (∀ y : Fin N, ∑ x : Fin N, M' x y = r) := by
  -- Induction on total deficit `∑ x, (r - ∑ y, M x y)`
  have hstrong : ∀ D : ℕ, ∀ A : Fin N → Fin N → ℕ,
      (∀ x, ∑ y, A x y ≤ r) → (∀ y, ∑ x, A x y ≤ r) →
      (∑ x : Fin N, (r - ∑ y : Fin N, A x y)) ≤ D →
      ∃ A' : Fin N → Fin N → ℕ,
        (∀ x y, A x y ≤ A' x y) ∧
        (∀ x, ∑ y, A' x y = r) ∧ (∀ y, ∑ x, A' x y = r) := by
    intro D
    induction D with
    | zero =>
      intro A hAL hAR hD
      have hL_eq : ∀ x : Fin N, ∑ y : Fin N, A x y = r := by
        intro x
        have h0 : r - ∑ y : Fin N, A x y = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hD)
        have := hAL x
        omega
      have hR_eq : ∀ y : Fin N, ∑ x : Fin N, A x y = r := by
        have hsum_eq : ∑ y : Fin N, ∑ x : Fin N, A x y = ∑ _y : Fin N, r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => hL_eq x
        intro y
        by_contra hne
        have hlt : ∑ x : Fin N, A x y < r := lt_of_le_of_ne (hAR y) hne
        have hstrict := Finset.sum_lt_sum (fun y' _ => hAR y') ⟨y, Finset.mem_univ y, hlt⟩
        omega
      exact ⟨A, fun _ _ => le_rfl, hL_eq, hR_eq⟩
    | succ D ih =>
      intro A hAL hAR hD
      by_cases hall : ∀ x : Fin N, ∑ y : Fin N, A x y = r
      · have h0 : ∑ x : Fin N, (r - ∑ y : Fin N, A x y) ≤ D := by
          have : ∑ x : Fin N, (r - ∑ y : Fin N, A x y) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hall x]; simp
          omega
        exact ih A hAL hAR h0
      · push Not at hall
        rcases hall with ⟨x₀, hx₀⟩
        have hx₀_lt : ∑ y : Fin N, A x₀ y < r := lt_of_le_of_ne (hAL x₀) hx₀
        -- Also there exists `y₀` with `∑ x, A x y₀ < r` since total sums agree
        have hex_y : ∃ y₀ : Fin N, ∑ x : Fin N, A x y₀ < r := by
          by_contra hall_y
          push Not at hall_y
          have hsumL : ∑ x : Fin N, ∑ y : Fin N, A x y < ∑ _x : Fin N, r :=
            Finset.sum_lt_sum (fun x _ => hAL x) ⟨x₀, Finset.mem_univ x₀, hx₀_lt⟩
          have hsumR : ∑ _y : Fin N, r ≤ ∑ y : Fin N, ∑ x : Fin N, A x y :=
            Finset.sum_le_sum fun y _ => hall_y y
          rw [Finset.sum_comm] at hsumR
          omega
        rcases hex_y with ⟨y₀, hy₀_lt⟩
        let A₁ : Fin N → Fin N → ℕ := fun x y => if x = x₀ ∧ y = y₀ then A x y + 1 else A x y
        have hA₁L : ∀ x, ∑ y, A₁ x y ≤ r := by
          intro x
          by_cases hx : x = x₀
          · subst hx
            have hsum : ∑ y : Fin N, A₁ x y = ∑ y : Fin N, A x y + 1 := by
              rw [← Finset.add_sum_erase _ (fun y => A₁ x y) (Finset.mem_univ y₀),
                  ← Finset.add_sum_erase _ (fun y => A x y) (Finset.mem_univ y₀)]
              have htail : ∑ y ∈ Finset.univ.erase y₀, A₁ x y =
                  ∑ y ∈ Finset.univ.erase y₀, A x y :=
                Finset.sum_congr rfl fun y hy => by simp [A₁, (Finset.mem_erase.1 hy).1]
              rw [htail]; simp [A₁]; omega
            rw [hsum]; omega
          · have hsum : ∑ y : Fin N, A₁ x y = ∑ y : Fin N, A x y :=
              Finset.sum_congr rfl fun y _ => by simp [A₁, hx]
            rw [hsum]; exact hAL x
        have hA₁R : ∀ y, ∑ x, A₁ x y ≤ r := by
          intro y
          by_cases hy : y = y₀
          · subst hy
            have hsum : ∑ x : Fin N, A₁ x y = ∑ x : Fin N, A x y + 1 := by
              rw [← Finset.add_sum_erase _ (fun x => A x y) (Finset.mem_univ x₀),
                  ← Finset.add_sum_erase _ (fun x => A₁ x y) (Finset.mem_univ x₀)]
              have htail : ∑ x ∈ Finset.univ.erase x₀, A₁ x y =
                  ∑ x ∈ Finset.univ.erase x₀, A x y :=
                Finset.sum_congr rfl fun x hx => by simp [A₁, (Finset.mem_erase.1 hx).1]
              rw [htail]; simp [A₁]; omega
            rw [hsum]; omega
          · have hsum : ∑ x : Fin N, A₁ x y = ∑ x : Fin N, A x y :=
              Finset.sum_congr rfl fun x _ => by simp [A₁, hy]
            rw [hsum]; exact hAR y
        have hD₁ : ∑ x : Fin N, (r - ∑ y : Fin N, A₁ x y) ≤ D := by
          have hdec : ∑ x : Fin N, (r - ∑ y : Fin N, A₁ x y) + 1 =
              ∑ x : Fin N, (r - ∑ y : Fin N, A x y) := by
            rw [← Finset.add_sum_erase _ (fun x => r - ∑ y, A₁ x y) (Finset.mem_univ x₀),
                ← Finset.add_sum_erase _ (fun x => r - ∑ y, A x y) (Finset.mem_univ x₀)]
            have htail : ∑ x ∈ Finset.univ.erase x₀, (r - ∑ y, A₁ x y) =
                ∑ x ∈ Finset.univ.erase x₀, (r - ∑ y, A x y) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hne : x ≠ x₀ := (Finset.mem_erase.1 hx).1
              have hs : ∑ y : Fin N, A₁ x y = ∑ y : Fin N, A x y :=
                Finset.sum_congr rfl fun y _ => by simp [A₁, hne]
              rw [hs]
            rw [htail]
            have hx0_sum : ∑ y : Fin N, A₁ x₀ y = ∑ y : Fin N, A x₀ y + 1 := by
              rw [← Finset.add_sum_erase _ (fun y => A₁ x₀ y) (Finset.mem_univ y₀),
                  ← Finset.add_sum_erase _ (fun y => A x₀ y) (Finset.mem_univ y₀)]
              have ht : ∑ y ∈ Finset.univ.erase y₀, A₁ x₀ y = ∑ y ∈ Finset.univ.erase y₀, A x₀ y :=
                Finset.sum_congr rfl fun y hy => by simp [A₁, (Finset.mem_erase.1 hy).1]
              rw [ht]; simp [A₁]; omega
            rw [hx0_sum]; omega
          omega
        obtain ⟨A', hle', hL', hR'⟩ := ih A₁ hA₁L hA₁R hD₁
        refine ⟨A', fun x y => le_trans ?_ (hle' x y), hL', hR'⟩
        dsimp only [A₁]; split_ifs <;> omega
  exact hstrong _ M hL hR le_rfl

/-- **Proper `r`-Edge Coloring of Bipartite Multigraphs**:
Any finite arc family `E` between `Fin N` and `Fin N` with max left/right degree `≤ r`
admits a proper `Fin r`-coloring. -/
theorem bipartite_multigraph_edge_coloring {E : Type*} [Fintype E] [DecidableEq E]
    (N r : ℕ) (leftB rightB : E → Fin N)
    (hL : ∀ x : Fin N, (Finset.univ.filter fun e : E => leftB e = x).card ≤ r)
    (hR : ∀ y : Fin N, (Finset.univ.filter fun e : E => rightB e = y).card ≤ r) :
    ∃ lbl : E → Fin r,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → leftB e₁ = leftB e₂ → lbl e₁ ≠ lbl e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → rightB e₁ = rightB e₂ → lbl e₁ ≠ lbl e₂) := by
  classical
  let M : Fin N → Fin N → ℕ := fun x y =>
    (Finset.univ.filter fun e : E => leftB e = x ∧ rightB e = y).card
  have hML : ∀ x : Fin N, ∑ y : Fin N, M x y ≤ r := by
    intro x
    have hsum : ∑ y : Fin N, M x y = (Finset.univ.filter fun e : E => leftB e = x).card := by
      simp only [M, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (rightB e)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; exact hL x
  have hMR : ∀ y : Fin N, ∑ x : Fin N, M x y ≤ r := by
    intro y
    have hsum : ∑ x : Fin N, M x y = (Finset.univ.filter fun e : E => rightB e = y).card := by
      simp only [M, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (leftB e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; exact hR y
  obtain ⟨M', hMM', hM'L, hM'R⟩ := pad_bipartite_multigraph_to_regular N r M hML hMR
  obtain ⟨σ, hσ⟩ := regular_bipartite_multigraph_decomp N r M' hM'L hM'R
  -- For each pair `(x, y)`, inject the `M x y` edges into the `M' x y` colors `c` with `σ c x = y`
  have hinj_pair : ∀ x y : Fin N,
      ∃ g : {e : E // leftB e = x ∧ rightB e = y} → {c : Fin r // σ c x = y},
        Function.Injective g := by
    intro x y
    have hcard : Fintype.card {e : E // leftB e = x ∧ rightB e = y} ≤
        Fintype.card {c : Fin r // σ c x = y} := by
      simp only [Fintype.card_subtype]
      rw [hσ x y]
      exact hMM' x y
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨f, f.injective⟩
  let gpair : ∀ x y : Fin N, {e : E // leftB e = x ∧ rightB e = y} → {c : Fin r // σ c x = y} :=
    fun x y => Classical.choose (hinj_pair x y)
  have hgpair_inj : ∀ x y, Function.Injective (gpair x y) :=
    fun x y => Classical.choose_spec (hinj_pair x y)
  let lbl : E → Fin r := fun e => (gpair (leftB e) (rightB e) ⟨e, rfl, rfl⟩).1
  have hσ_lbl : ∀ e : E, σ (lbl e) (leftB e) = rightB e := fun e =>
    (gpair (leftB e) (rightB e) ⟨e, rfl, rfl⟩).2
  have hgpair_congr : ∀ {x₁ y₁ x₂ y₂ : Fin N} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : E)
      (h1 : leftB e = x₁ ∧ rightB e = y₁) (h2 : leftB e = x₂ ∧ rightB e = y₂),
      (gpair x₁ y₁ ⟨e, h1⟩).1 = (gpair x₂ y₂ ⟨e, h2⟩).1 := by
    rintro x₁ y₁ _ _ rfl rfl e h1 h2; rfl
  refine ⟨lbl, ?_, ?_⟩
  · intro e₁ e₂ hne hL_eq hcol
    have hR_eq : rightB e₁ = rightB e₂ := by
      rw [← hσ_lbl e₁, ← hσ_lbl e₂, hcol, hL_eq]
    have heq_sub :
        (⟨e₁, rfl, rfl⟩ : {e : E // leftB e = leftB e₁ ∧ rightB e = rightB e₁}) =
        ⟨e₂, hL_eq.symm, hR_eq.symm⟩ := by
      apply hgpair_inj (leftB e₁) (rightB e₁)
      apply Subtype.ext
      change lbl e₁ = (gpair (leftB e₁) (rightB e₁) ⟨e₂, hL_eq.symm, hR_eq.symm⟩).1
      rw [hcol]
      exact hgpair_congr hL_eq.symm hR_eq.symm e₂ ⟨rfl, rfl⟩ ⟨hL_eq.symm, hR_eq.symm⟩
    exact hne (congrArg Subtype.val heq_sub)
  · intro e₁ e₂ hne hR_eq hcol
    have hL_eq : leftB e₁ = leftB e₂ := by
      apply (σ (lbl e₁)).injective
      rw [hσ_lbl e₁, hcol, hσ_lbl e₂, hR_eq]
    have heq_sub :
        (⟨e₁, rfl, rfl⟩ : {e : E // leftB e = leftB e₁ ∧ rightB e = rightB e₁}) =
        ⟨e₂, hL_eq.symm, hR_eq.symm⟩ := by
      apply hgpair_inj (leftB e₁) (rightB e₁)
      apply Subtype.ext
      change lbl e₁ = (gpair (leftB e₁) (rightB e₁) ⟨e₂, hL_eq.symm, hR_eq.symm⟩).1
      rw [hcol]
      exact hgpair_congr hL_eq.symm hR_eq.symm e₂ ⟨rfl, rfl⟩ ⟨hL_eq.symm, hR_eq.symm⟩
    exact hne (congrArg Subtype.val heq_sub)

end BipartiteMultigraphColoring

end TCC4.M6

