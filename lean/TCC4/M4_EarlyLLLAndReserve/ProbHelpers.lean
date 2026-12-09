module

public import TCC4.Contracts
public import TCC4.M4_EarlyLLLAndReserve.ParamBounds
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Probabilistic Helpers for `M4` (`EarlyLLLAndReserve`)

Provides self-contained finite-probability lemmas on top of `TCC4.ProbTools`:
1. Uniform permutation draws (`permUniform n`), first-hit choice (`firstInPerm`),
   and ordered `h`-menus (`menuOfPerm`) with exact uniformity, exact marginal `h / n`,
   and without-replacement avoidance bound `(1 - |L| / n) ^ h`.
2. Polynomial moments `E[(∑ X_i)^k] ≤ k! * e^2 * (1 + M)^k` for sums of mutually
   independent `[0, 1]`-valued variables.
3. Weighted discrete Jensen inequality `(∑ w_i z_i)^k ≤ W^(k-1) ∑ w_i z_i^k`.
4. `localConc_det_V_tail` and `localConc_graph_deletion_tail`: clean wrappers around
   `LocalConcentrationStmt` (for same-stage pair sums, early collisions, and static
   prefix mark counts).
5. `chernoff_upper_add_le`: additive-deviation Chernoff wrapper.
-/

namespace TCC4.M4

open scoped BigOperators
open TCC4 TCC4.ProbTools

/-! ### 1. Uniform Permutations, First-Hit Uniformity, and Ordered `h`-Menus -/

/-- Uniform distribution on `Equiv.Perm (Fin n)`. -/
noncomputable def permUniform (n : ℕ) : FinDist (Equiv.Perm (Fin n)) :=
  FinDist.uniform (Equiv.Perm (Fin n))

lemma permUniform_probOf_eq_card_div {n : ℕ} (A : Set (Equiv.Perm (Fin n))) :
    (permUniform n).probOf A =
      by
        classical
        exact ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => π ∈ A).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  classical
  unfold permUniform FinDist.probOf FinDist.uniform
  rw [div_eq_mul_inv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma permUniform_probOf_comp_equiv {n : ℕ} (e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (A : Set (Equiv.Perm (Fin n))) :
    (permUniform n).probOf (e ⁻¹' A) = (permUniform n).probOf A := by
  classical
  unfold permUniform FinDist.probOf FinDist.uniform
  exact Fintype.sum_equiv e (fun π => if e π ∈ A then (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ else 0)
    (fun π => if π ∈ A then (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ else 0)
    (fun _ => rfl)

lemma exists_idx_in_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    {L : Finset (Fin n)} (hL : L.Nonempty) :
    ∃ k : ℕ, ∃ hk : k < n, π ⟨k, hk⟩ ∈ L := by
  rcases hL with ⟨c, hc⟩
  exact ⟨(π.symm c).1, (π.symm c).2, by simp [hc]⟩

/-- The first index in `Fin n` whose image under `π` belongs to a nonempty `L : Finset (Fin n)`. -/
noncomputable def firstIdxInPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) : ℕ := by
  classical
  exact Nat.find (exists_idx_in_perm π hL)

lemma firstIdxInPerm_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) :
    ∃ hk : firstIdxInPerm π L hL < n, π ⟨firstIdxInPerm π L hL, hk⟩ ∈ L := by
  classical
  unfold firstIdxInPerm
  exact Nat.find_spec (exists_idx_in_perm π hL)

lemma firstIdxInPerm_min {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) {k : ℕ} (hk : k < n) (hmem : π ⟨k, hk⟩ ∈ L) :
    firstIdxInPerm π L hL ≤ k := by
  classical
  unfold firstIdxInPerm
  exact Nat.find_min' (exists_idx_in_perm π hL) ⟨hk, hmem⟩

/-- The first element of `L` in the ordering `π 0, π 1, ..., π (n - 1)`. -/
noncomputable def firstInPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) : Fin n :=
  π ⟨firstIdxInPerm π L hL, (firstIdxInPerm_spec π L hL).1⟩

lemma firstInPerm_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) : firstInPerm π L hL ∈ L :=
  (firstIdxInPerm_spec π L hL).2

lemma firstInPerm_mul_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (L : Finset (Fin n))
    (hL : L.Nonempty) {c₁ c₂ : Fin n} (hc₁ : c₁ ∈ L) (hc₂ : c₂ ∈ L) :
    firstInPerm (Equiv.swap c₁ c₂ * π) L hL =
      Equiv.swap c₁ c₂ (firstInPerm π L hL) := by
  have hmem_iff : ∀ x : Fin n, Equiv.swap c₁ c₂ x ∈ L ↔ x ∈ L := by
    intro x
    by_cases h1 : x = c₁
    · subst h1; simp [hc₁, hc₂]
    · by_cases h2 : x = c₂
      · subst h2; simp [hc₁, hc₂]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hidx_eq : firstIdxInPerm (Equiv.swap c₁ c₂ * π) L hL = firstIdxInPerm π L hL := by
    apply le_antisymm
    · apply firstIdxInPerm_min
      change Equiv.swap c₁ c₂ (π ⟨firstIdxInPerm π L hL, (firstIdxInPerm_spec π L hL).1⟩) ∈ L
      rw [hmem_iff]
      exact (firstIdxInPerm_spec π L hL).2
    · apply firstIdxInPerm_min
      have hs := (firstIdxInPerm_spec (Equiv.swap c₁ c₂ * π) L hL).2
      change Equiv.swap c₁ c₂ (π ⟨_, _⟩) ∈ L at hs
      exact (hmem_iff _).1 hs
  unfold firstInPerm
  change Equiv.swap c₁ c₂ (π ⟨firstIdxInPerm (Equiv.swap c₁ c₂ * π) L hL, _⟩) =
    Equiv.swap c₁ c₂ (π ⟨firstIdxInPerm π L hL, _⟩)
  congr 2
  simp [hidx_eq]

/-- Under a uniform random permutation, `firstInPerm π L hL` is exact uniform on `L`. -/
lemma firstInPerm_probOf_eq {n : ℕ} (L : Finset (Fin n)) (hL : L.Nonempty)
    {c : Fin n} (hc : c ∈ L) :
    (permUniform n).probOf {π | firstInPerm π L hL = c} = (L.card : ℝ)⁻¹ := by
  have heq_prob : ∀ c' ∈ L,
      (permUniform n).probOf {π | firstInPerm π L hL = c'} =
        (permUniform n).probOf {π | firstInPerm π L hL = c} := by
    intro c' hc'
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      Equiv.mulLeft (Equiv.swap c' c)
    have hpre : e ⁻¹' {π | firstInPerm π L hL = c} = {π | firstInPerm π L hL = c'} := by
      ext π
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, Equiv.coe_mulLeft]
      rw [firstInPerm_mul_swap π L hL hc' hc]
      constructor
      · intro h
        have h2 := congrArg (Equiv.swap c' c) h
        simpa using h2
      · intro h
        rw [h, Equiv.swap_apply_left]
    rw [← hpre]
    exact permUniform_probOf_comp_equiv e _
  have hsum : ∑ c' ∈ L, (permUniform n).probOf {π | firstInPerm π L hL = c'} = 1 := by
    classical
    trans (permUniform n).expect (fun π => ∑ c' ∈ L, FinDist.ind {π' | firstInPerm π' L hL = c'} π)
    · rw [(permUniform n).expect_sum]
      refine Finset.sum_congr rfl fun c' _ => ((permUniform n).expect_ind _).symm
    · have hone : ∀ π : Equiv.Perm (Fin n),
          (∑ c' ∈ L, FinDist.ind {π' | firstInPerm π' L hL = c'} π) = 1 := by
        intro π
        rw [Finset.sum_eq_single (firstInPerm π L hL)]
        · simp
        · intro b _ hb
          simp [hb.symm]
        · intro hnot
          exact absurd (firstInPerm_mem π L hL) hnot
      simp_rw [hone]
      exact (permUniform n).expect_const 1
  have hconst : ∑ c' ∈ L, (permUniform n).probOf {π | firstInPerm π L hL = c'} =
      (L.card : ℝ) * (permUniform n).probOf {π | firstInPerm π L hL = c} := by
    rw [Finset.sum_congr rfl heq_prob, Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

lemma firstInPerm_probOf_notMem {n : ℕ} (L : Finset (Fin n)) (hL : L.Nonempty)
    {c : Fin n} (hc : c ∉ L) :
    (permUniform n).probOf {π | firstInPerm π L hL = c} = 0 := by
  have hempty : {π : Equiv.Perm (Fin n) | firstInPerm π L hL = c} = ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hc (h ▸ firstInPerm_mem π L hL)
  rw [hempty, FinDist.probOf_empty]

lemma firstInPerm_probOf_le {n : ℕ} (L : Finset (Fin n)) (hL : L.Nonempty) (c : Fin n) :
    (permUniform n).probOf {π | firstInPerm π L hL = c} ≤ (L.card : ℝ)⁻¹ := by
  by_cases hc : c ∈ L
  · rw [firstInPerm_probOf_eq L hL hc]
  · rw [firstInPerm_probOf_notMem L hL hc]
    positivity

lemma firstInPerm_expect_eq {n : ℕ} (L : Finset (Fin n)) (hL : L.Nonempty) (f : Fin n → ℝ) :
    (permUniform n).expect (fun π => f (firstInPerm π L hL)) =
      (L.card : ℝ)⁻¹ * ∑ c ∈ L, f c := by
  classical
  have hdecomp : ∀ π : Equiv.Perm (Fin n),
      f (firstInPerm π L hL) =
        ∑ c ∈ L, f c * FinDist.ind {π' | firstInPerm π' L hL = c} π := by
    intro π
    rw [Finset.sum_eq_single (firstInPerm π L hL)]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hnot
      exact absurd (firstInPerm_mem π L hL) hnot
  simp_rw [hdecomp]
  rw [(permUniform n).expect_sum]
  calc
    ∑ c ∈ L, (permUniform n).expect (fun π => f c * FinDist.ind {π' | firstInPerm π' L hL = c} π)
        = ∑ c ∈ L, f c * (permUniform n).probOf {π' | firstInPerm π' L hL = c} := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [(permUniform n).expect_const_mul, (permUniform n).expect_ind]
    _ = ∑ c ∈ L, f c * (L.card : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [firstInPerm_probOf_eq L hL hc]
    _ = (L.card : ℝ)⁻¹ * ∑ c ∈ L, f c := by
      rw [← Finset.sum_mul, mul_comm]

/-- Ordered `h`-menu of a permutation `π`: its first `h` entries `{π 0, ..., π (h - 1)}`. -/
def menuOfPerm {n : ℕ} (h : ℕ) (hh : h ≤ n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin h)).image (fun k => π ⟨k.1, lt_of_lt_of_le k.2 hh⟩)

lemma menuOfPerm_card {n : ℕ} (h : ℕ) (hh : h ≤ n) (π : Equiv.Perm (Fin n)) :
    (menuOfPerm h hh π).card = h := by
  unfold menuOfPerm
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 : (⟨a.1, lt_of_lt_of_le a.2 hh⟩ : Fin n) = ⟨b.1, lt_of_lt_of_le b.2 hh⟩ :=
      π.injective hab
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)

lemma firstInPerm_notMem_menuOfPerm_iff {n : ℕ} {h : ℕ} (hh : h ≤ n)
    (π : Equiv.Perm (Fin n)) (L : Finset (Fin n)) (hL : L.Nonempty) :
    firstInPerm π L hL ∉ menuOfPerm h hh π ↔ Disjoint (menuOfPerm h hh π) L := by
  constructor
  · intro hnot
    rw [Finset.disjoint_left]
    intro c hcM hcL
    rcases Finset.mem_image.1 hcM with ⟨k, _, rfl⟩
    have hmin : firstIdxInPerm π L hL ≤ k.1 := firstIdxInPerm_min π L hL _ hcL
    have hlt : firstIdxInPerm π L hL < h := lt_of_le_of_lt hmin k.2
    apply hnot
    refine Finset.mem_image.2 ⟨⟨firstIdxInPerm π L hL, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro hdisj hmem
    exact Finset.disjoint_left.1 hdisj hmem (firstInPerm_mem π L hL)

lemma menuOfPerm_mem_probOf {n : ℕ} (hn : 0 < n) {h : ℕ} (hh : h ≤ n) (c : Fin n) :
    (permUniform n).probOf {π | c ∈ menuOfPerm h hh π} = (h : ℝ) / (n : ℝ) := by
  have heq_prob : ∀ c' : Fin n,
      (permUniform n).probOf {π | c' ∈ menuOfPerm h hh π} =
        (permUniform n).probOf {π | c ∈ menuOfPerm h hh π} := by
    intro c'
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft (Equiv.swap c' c)
    have hpre : e ⁻¹' {π | c ∈ menuOfPerm h hh π} = {π | c' ∈ menuOfPerm h hh π} := by
      ext π
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, Equiv.coe_mulLeft, menuOfPerm,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hk' : Equiv.swap c' c (π ⟨k.1, lt_of_lt_of_le k.2 hh⟩) = c := hk
        have h2 := congrArg (Equiv.swap c' c) hk'
        simpa using h2
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        show Equiv.swap c' c (π ⟨k.1, lt_of_lt_of_le k.2 hh⟩) = c
        rw [hk, Equiv.swap_apply_left]
    rw [← hpre]
    exact permUniform_probOf_comp_equiv e _
  have hsum : ∑ c' : Fin n, (permUniform n).probOf {π | c' ∈ menuOfPerm h hh π} = (h : ℝ) := by
    classical
    trans (permUniform n).expect (fun π => ∑ c' : Fin n, FinDist.ind {π' | c' ∈ menuOfPerm h hh π'} π)
    · rw [(permUniform n).expect_sum]
      refine Finset.sum_congr rfl fun c' _ => ((permUniform n).expect_ind _).symm
    · have hcard : ∀ π : Equiv.Perm (Fin n),
          (∑ c' : Fin n, FinDist.ind {π' | c' ∈ menuOfPerm h hh π'} π) = (h : ℝ) := by
        intro π
        have h1 : (∑ c' : Fin n, FinDist.ind {π' | c' ∈ menuOfPerm h hh π'} π) =
            ((Finset.univ.filter fun c' : Fin n => c' ∈ menuOfPerm h hh π).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          by_cases hc' : c' ∈ menuOfPerm h hh π <;> simp [hc']
        rw [h1]
        have hfilt : (Finset.univ.filter fun c' : Fin n => c' ∈ menuOfPerm h hh π) =
            menuOfPerm h hh π := by
          ext c'; simp
        rw [hfilt, menuOfPerm_card]
      simp_rw [hcard]
      exact (permUniform n).expect_const (h : ℝ)
  have hconst : ∑ c' : Fin n, (permUniform n).probOf {π | c' ∈ menuOfPerm h hh π} =
      (n : ℝ) * (permUniform n).probOf {π | c ∈ menuOfPerm h hh π} := by
    rw [Finset.sum_congr rfl (fun c' _ => heq_prob c'), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [eq_div_iff hn_pos.ne', mul_comm]
  exact hsum

/-- Without-replacement avoidance bound:
`Pr(Disjoint (menuOfPerm h hh π) L) ≤ (1 - |L| / n) ^ h`. -/
lemma menuOfPerm_disjoint_probOf_le {n : ℕ} (hn : 0 < n) (L : Finset (Fin n)) :
    ∀ (h : ℕ) (hh : h ≤ n),
      (permUniform n).probOf {π | Disjoint (menuOfPerm h hh π) L} ≤
        (1 - (L.card : ℝ) / (n : ℝ)) ^ h := by
  intro h
  induction h with
  | zero =>
    intro hh
    simp [(permUniform n).probOf_le_one]
  | succ k ih =>
    intro hkn
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hih := ih hkn'
    classical
    let A : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => Disjoint (menuOfPerm k hkn' π) L
    let B : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => Disjoint (menuOfPerm (k + 1) hkn π) L
    have hB_eq : B = A.filter (fun π => π ⟨k, hkn⟩ ∉ L) := by
      ext π
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases Finset.mem_image.1 hc with ⟨j, _, rfl⟩
          exact h (Finset.mem_image.2 ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, Finset.mem_univ _, rfl⟩)
        · exact h (Finset.mem_image.2 ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, rfl⟩)
      · rintro ⟨hA, hk⟩ c hc
        rcases Finset.mem_image.1 hc with ⟨j, _, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 j.2 with hlt | heq
        · exact hA (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        · have hj : (⟨j.1, lt_of_lt_of_le j.2 hkn⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext heq
          rw [hj]; exact hk
    let pref : Equiv.Perm (Fin n) → (Fin k → Fin n) :=
      fun π j => π ⟨j.1, lt_of_lt_of_le j.2 hkn'⟩
    have hfiber : ∀ f : Fin k → Fin n,
        let F := A.filter (fun π => pref π = f)
        (F.filter (fun π => π ⟨k, hkn⟩ ∉ L)).card * (n - k) ≤ F.card * (n - k - L.card) := by
      intro f
      let F := A.filter (fun π => pref π = f)
      change (F.filter (fun π => π ⟨k, hkn⟩ ∉ L)).card * (n - k) ≤ F.card * (n - k - L.card)
      rcases F.eq_empty_or_nonempty with hF | ⟨π₀, hπ₀⟩
      · rw [hF]; simp
      · have hπ₀A : π₀ ∈ A := (Finset.mem_filter.1 hπ₀).1
        have hπ₀f : pref π₀ = f := (Finset.mem_filter.1 hπ₀).2
        let imf : Finset (Fin n) := Finset.univ.image f
        have himf_eq : imf = menuOfPerm k hkn' π₀ := by
          ext c
          simp only [imf, menuOfPerm, Finset.mem_image, Finset.mem_univ, true_and, ← hπ₀f, pref]
        have himf_card : imf.card = k := by rw [himf_eq, menuOfPerm_card]
        have hdisj_imf : Disjoint imf L := by
          rw [himf_eq]
          exact (Finset.mem_filter.1 hπ₀A).2
        let Rem : Finset (Fin n) := Finset.univ \ imf
        have hRem_card : Rem.card = n - k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himf_card]
        have hL_sub_Rem : L ⊆ Rem := by
          intro c hc
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ c, fun hm => Finset.disjoint_left.1 hdisj_imf hm hc⟩
        have hRem_sdiff_L : (Rem \ L).card = n - k - L.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hL_sub_Rem, hRem_card]
        have hmem_Rem : ∀ π ∈ F, π ⟨k, hkn⟩ ∈ Rem := by
          intro π hπ
          have hpf : pref π = f := (Finset.mem_filter.1 hπ).2
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hm
          rcases Finset.mem_image.1 hm with ⟨j, _, hj⟩
          rw [← hpf] at hj
          have hinj := π.injective hj
          have hval := congrArg Fin.val hinj
          dsimp [pref] at hval
          omega
        have hsame : ∀ c₁ ∈ Rem, ∀ c₂ ∈ Rem,
            (F.filter (fun π => π ⟨k, hkn⟩ = c₁)).card =
              (F.filter (fun π => π ⟨k, hkn⟩ = c₂)).card := by
          intro c₁ hc₁ c₂ hc₂
          have hswap_fix : ∀ j : Fin k, Equiv.swap c₁ c₂ (f j) = f j := by
            intro j
            have hne1 : f j ≠ c₁ := fun h =>
              (Finset.mem_sdiff.1 hc₁).2 (h ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
            have hne2 : f j ≠ c₂ := fun h =>
              (Finset.mem_sdiff.1 hc₂).2 (h ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          have hpreserve : ∀ π ∈ F, Equiv.swap c₁ c₂ * π ∈ F := by
            intro π hπ
            rw [Finset.mem_filter] at hπ ⊢
            rcases hπ with ⟨_, hπf⟩
            have hpref_new : pref (Equiv.swap c₁ c₂ * π) = f := by
              funext j
              show Equiv.swap c₁ c₂ (pref π j) = f j
              rw [hπf, hswap_fix j]
            refine ⟨?_, hpref_new⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hmeq : menuOfPerm k hkn' (Equiv.swap c₁ c₂ * π) = imf := by
              ext x
              simp only [menuOfPerm, imf, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, rfl⟩; exact ⟨j, (congrFun hpref_new j).symm⟩
              · rintro ⟨j, rfl⟩; exact ⟨j, congrFun hpref_new j⟩
            rw [hmeq]
            exact hdisj_imf
          refine Finset.card_bij (fun π _ => Equiv.swap c₁ c₂ * π) ?_ ?_ ?_
          · intro π hπ
            rw [Finset.mem_filter] at hπ ⊢
            refine ⟨hpreserve π hπ.1, ?_⟩
            show Equiv.swap c₁ c₂ (π ⟨k, hkn⟩) = c₂
            rw [hπ.2, Equiv.swap_apply_left]
          · intro π₁ _ π₂ _ h
            exact (Equiv.mulLeft (Equiv.swap c₁ c₂)).injective h
          · intro π' hπ'
            rw [Finset.mem_filter] at hπ'
            refine ⟨Equiv.swap c₁ c₂ * π', ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨hpreserve π' hπ'.1, ?_⟩
              show Equiv.swap c₁ c₂ (π' ⟨k, hkn⟩) = c₁
              rw [hπ'.2, Equiv.swap_apply_right]
            · apply Equiv.Perm.ext
              intro x
              show Equiv.swap c₁ c₂ (Equiv.swap c₁ c₂ (π' x)) = π' x
              simp
        let c₀ : Fin n := π₀ ⟨k, hkn⟩
        have hc₀ : c₀ ∈ Rem := hmem_Rem π₀ hπ₀
        let m : ℕ := (F.filter (fun π => π ⟨k, hkn⟩ = c₀)).card
        have hF_card : F.card = Rem.card * m := by
          have hfw := Finset.card_eq_sum_card_fiberwise (s := F) (t := Rem)
            (f := fun π => π ⟨k, hkn⟩) (fun π hπ => Finset.mem_coe.2 (hmem_Rem π (Finset.mem_coe.1 hπ)))
          rw [hfw]
          calc
            ∑ c ∈ Rem, (F.filter fun π => π ⟨k, hkn⟩ = c).card
                = ∑ _c ∈ Rem, m := Finset.sum_congr rfl fun c hc => hsame c hc c₀ hc₀
            _ = Rem.card * m := by rw [Finset.sum_const, smul_eq_mul]
        have hFnotL_card : (F.filter (fun π => π ⟨k, hkn⟩ ∉ L)).card = (Rem \ L).card * m := by
          have hfw := Finset.card_eq_sum_card_fiberwise
            (s := F.filter (fun π => π ⟨k, hkn⟩ ∉ L)) (t := Rem \ L)
            (f := fun π => π ⟨k, hkn⟩) (fun π hπ => by
              have hπ' := Finset.mem_filter.1 (Finset.mem_coe.1 hπ)
              exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hmem_Rem π hπ'.1, hπ'.2⟩))
          rw [hfw]
          calc
            ∑ c ∈ Rem \ L, ((F.filter fun π => π ⟨k, hkn⟩ ∉ L).filter fun π => π ⟨k, hkn⟩ = c).card
                = ∑ c ∈ Rem \ L, (F.filter fun π => π ⟨k, hkn⟩ = c).card := by
              refine Finset.sum_congr rfl fun c hc => ?_
              congr 1
              ext π
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ (Finset.mem_sdiff.1 hc).2⟩, h2⟩
            _ = ∑ _c ∈ Rem \ L, m :=
              Finset.sum_congr rfl fun c hc => hsame c (Finset.sdiff_subset hc) c₀ hc₀
            _ = (Rem \ L).card * m := by rw [Finset.sum_const, smul_eq_mul]
        rw [hFnotL_card, hF_card, hRem_sdiff_L, hRem_card]
        exact le_of_eq (by ring)
    have hBA_nat : B.card * (n - k) ≤ A.card * (n - k - L.card) := by
      have hB_sum : B.card =
          ∑ f : Fin k → Fin n, ((A.filter fun π => pref π = f).filter fun π => π ⟨k, hkn⟩ ∉ L).card := by
        rw [hB_eq]
        have hfw := Finset.card_eq_sum_card_fiberwise
          (s := A.filter fun π => π ⟨k, hkn⟩ ∉ L) (t := (Finset.univ : Finset (Fin k → Fin n)))
          (f := pref) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
        rw [hfw]
        refine Finset.sum_congr rfl fun f _ => ?_
        congr 1; ext π; simp only [Finset.mem_filter]; tauto
      have hA_sum : A.card = ∑ f : Fin k → Fin n, (A.filter fun π => pref π = f).card := by
        exact Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
          (f := pref) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [hB_sum, hA_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun f _ => hfiber f
    have hcardP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.2 Fintype.card_pos
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : 0 < n - k := Nat.sub_pos_of_lt hkn
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hfrac_le : ((n - k - L.card : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 - (L.card : ℝ) / (n : ℝ) := by
      by_cases hLle : L.card ≤ n - k
      · rw [Nat.cast_sub hLle, Nat.cast_sub hkn']
        rw [div_le_iff₀ (by rw [Nat.cast_sub hkn'] at hnk_pos; exact hnk_pos)]
        have h1 : (1 - (L.card : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)) =
            (n : ℝ) - (k : ℝ) - (L.card : ℝ) + (L.card : ℝ) * (k : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [h1]
        have hnn : 0 ≤ (L.card : ℝ) * (k : ℝ) / (n : ℝ) := by positivity
        linarith
      · have h0 : n - k - L.card = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hLle)
        rw [h0, Nat.cast_zero, zero_div]
        have hL_le_n : (L.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show L.card ≤ n by simpa using Finset.card_le_univ L)
        have : (L.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hL_le_n
        linarith
    have hprobB : (permUniform n).probOf {π | Disjoint (menuOfPerm (k + 1) hkn π) L} =
        (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      simpa [B] using permUniform_probOf_eq_card_div {π : Equiv.Perm (Fin n) | Disjoint (menuOfPerm (k + 1) hkn π) L}
    have hprobA : (permUniform n).probOf {π | Disjoint (menuOfPerm k hkn' π) L} =
        (A.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      simpa [A] using permUniform_probOf_eq_card_div {π : Equiv.Perm (Fin n) | Disjoint (menuOfPerm k hkn' π) L}
    rw [hprobB, pow_succ]
    rw [hprobA] at hih
    have hBA_r : (B.card : ℝ) * ((n - k : ℕ) : ℝ) ≤ (A.card : ℝ) * ((n - k - L.card : ℕ) : ℝ) := by
      exact_mod_cast hBA_nat
    have hBA_div : (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        ((A.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          (((n - k - L.card : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hcardP_pos (mul_pos hcardP_pos hnk_pos)]
      nlinarith
    have h1L_nn : 0 ≤ 1 - (L.card : ℝ) / (n : ℝ) := by
      have hL_le_n : (L.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show L.card ≤ n by simpa using Finset.card_le_univ L)
      have : (L.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hL_le_n
      linarith
    calc
      (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
          ≤ ((A.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
              (((n - k - L.card : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) := hBA_div
      _ ≤ ((A.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            (1 - (L.card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ ≤ (1 - (L.card : ℝ) / (n : ℝ)) ^ k * (1 - (L.card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hih h1L_nn

/-! ### 2. Polynomial Moments of Independent `[0, 1]` Sums & Weighted Jensen -/

private lemma exp_mul_le_linear_unit {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1 - y by linarith) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm] at hconv
  linarith

/-- MGF upper bound for mutually independent `[0, 1]`-valued variables. -/
lemma expect_exp_mul_sum_le {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤
      Real.exp ((Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i)) := by
  have hexp_prod :
      (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) =
        fun ω => ∏ i ∈ s, Real.exp (t * X i ω) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp_prod, hind (fun _ x => Real.exp (t * x))]
  calc
    ∏ i ∈ s, μ.expect (fun ω => Real.exp (t * X i ω))
        ≤ ∏ i ∈ s, Real.exp ((Real.exp t - 1) * μ.expect (X i)) := by
      refine Finset.prod_le_prod₀
        (fun i _ => μ.expect_nonneg fun ω => (Real.exp_pos _).le)
        fun i hi => ?_
      calc
        μ.expect (fun ω => Real.exp (t * X i ω))
            ≤ μ.expect (fun ω => 1 + (Real.exp t - 1) * X i ω) :=
          μ.expect_mono fun ω => exp_mul_le_linear_unit (h0 i hi ω) (h1 i hi ω) t
        _ = (Real.exp t - 1) * μ.expect (X i) + 1 := by
          rw [μ.expect_add, μ.expect_const, μ.expect_const_mul]; ring
        _ ≤ Real.exp ((Real.exp t - 1) * μ.expect (X i)) := Real.add_one_le_exp _
    _ = Real.exp ((Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i)) := by
      rw [← Real.exp_sum, Finset.mul_sum]

/-- Polynomial `k`-th moment bound for any sum of mutually independent `[0, 1]`-valued variables:
`E[(∑ X_i)^k] ≤ k! * e^2 * (1 + M)^k` whenever `∑ E[X_i] ≤ M` (`M ≥ 0`). -/
theorem indep_sum_pow_moment_le {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (k : ℕ) :
    μ.expect (fun ω => (∑ i ∈ s, X i ω) ^ k) ≤
      (k.factorial : ℝ) * Real.exp 2 * (1 + M) ^ k := by
  let t : ℝ := (1 + M)⁻¹
  have h1M_pos : 0 < 1 + M := by linarith
  have ht_pos : 0 < t := inv_pos.2 h1M_pos
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hexpt_le : Real.exp t - 1 ≤ 2 * t := by
    have hconv := exp_mul_le_linear_unit ht_pos.le ht_le1 1
    simp only [one_mul] at hconv
    have he := exp_one_lt_272
    nlinarith
  have hexpt_nn : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hmgf : μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤ Real.exp 2 := by
    calc
      μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω))
          ≤ Real.exp ((Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i)) :=
        expect_exp_mul_sum_le μ s hind h0 h1 t
      _ ≤ Real.exp ((Real.exp t - 1) * M) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hM hexpt_nn)
      _ ≤ Real.exp (2 * t * M) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hexpt_le hM0)
      _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.2
        have htm : t * M ≤ 1 := by
          dsimp [t]
          rw [inv_mul_le_iff₀ h1M_pos]
          linarith
        linarith
  have hpt : ∀ ω, (t * ∑ i ∈ s, X i ω) ^ k ≤ (k.factorial : ℝ) * Real.exp (t * ∑ i ∈ s, X i ω) := by
    intro ω
    exact pow_div_exp_le_factorial k (mul_nonneg ht_pos.le (Finset.sum_nonneg fun i hi => h0 i hi ω))
  have hexp_tk :
      t ^ k * μ.expect (fun ω => (∑ i ∈ s, X i ω) ^ k) ≤ (k.factorial : ℝ) * Real.exp 2 := by
    calc
      t ^ k * μ.expect (fun ω => (∑ i ∈ s, X i ω) ^ k)
          = μ.expect (fun ω => (t * ∑ i ∈ s, X i ω) ^ k) := by
        rw [← μ.expect_const_mul]
        congr 1; ext ω; rw [mul_pow]
      _ ≤ μ.expect (fun ω => (k.factorial : ℝ) * Real.exp (t * ∑ i ∈ s, X i ω)) :=
        μ.expect_mono hpt
      _ = (k.factorial : ℝ) * μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) :=
        μ.expect_const_mul _ _
      _ ≤ (k.factorial : ℝ) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left hmgf (Nat.cast_nonneg _)
  calc
    μ.expect (fun ω => (∑ i ∈ s, X i ω) ^ k)
        = (1 + M) ^ k * (t ^ k * μ.expect (fun ω => (∑ i ∈ s, X i ω) ^ k)) := by
      dsimp [t]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1M_pos.ne', one_pow, one_mul]
    _ ≤ (1 + M) ^ k * ((k.factorial : ℝ) * Real.exp 2) :=
      mul_le_mul_of_nonneg_left hexp_tk (pow_nonneg h1M_pos.le k)
    _ = (k.factorial : ℝ) * Real.exp 2 * (1 + M) ^ k := by ring

/-- Weighted discrete Jensen inequality for `x ↦ x ^ k` (`k ≥ 1`):
`(∑ w_i z_i) ^ k ≤ W ^ (k - 1) * ∑ w_i z_i ^ k` whenever `w_i, z_i ≥ 0` and `∑ w_i ≤ W`. -/
lemma weighted_sum_pow_le {κ : Type*} (s : Finset κ) (w z : κ → ℝ) {W : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hW : ∑ i ∈ s, w i ≤ W) :
    (∑ i ∈ s, w i * z i) ^ k ≤ W ^ (k - 1) * ∑ i ∈ s, w i * (z i) ^ k := by
  let S : ℝ := ∑ i ∈ s, w i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hw
  have hW_nn : 0 ≤ W := hS_nn.trans hW
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hw0 : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm (by
        have hle := Finset.single_le_sum hw hi
        linarith) (hw i hi)
    have hLHS : ∑ i ∈ s, w i * z i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
    rw [hLHS, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hW_nn _)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hz i hi) k))
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow k
    have hnorm := hconv.map_sum_le (t := s) (w := fun i => w i / S) (p := z)
      (fun i hi => div_nonneg (hw i hi) hS_pos.le)
      (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
      (fun i hi => hz i hi)
    simp only [smul_eq_mul] at hnorm
    have hL : (∑ i ∈ s, w i / S * z i) ^ k = (∑ i ∈ s, w i * z i) ^ k / S ^ k := by
      have : ∑ i ∈ s, w i / S * z i = (∑ i ∈ s, w i * z i) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, div_pow]
    have hR : ∑ i ∈ s, w i / S * (z i) ^ k = (∑ i ∈ s, w i * (z i) ^ k) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR] at hnorm
    have hSk_pos : 0 < S ^ k := pow_pos hS_pos k
    have hSk_eq : S ^ k = S ^ (k - 1) * S := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have h1 : (∑ i ∈ s, w i * z i) ^ k ≤ S ^ (k - 1) * ∑ i ∈ s, w i * (z i) ^ k := by
      rw [div_le_div_iff₀ hSk_pos hS_pos] at hnorm
      have h2 : (∑ i ∈ s, w i * z i) ^ k * S ≤ (S ^ (k - 1) * ∑ i ∈ s, w i * (z i) ^ k) * S := by
        calc
          (∑ i ∈ s, w i * z i) ^ k * S ≤ (∑ i ∈ s, w i * (z i) ^ k) * S ^ k := hnorm
          _ = (∑ i ∈ s, w i * (z i) ^ k) * (S ^ (k - 1) * S) := by rw [hSk_eq]
          _ = (S ^ (k - 1) * ∑ i ∈ s, w i * (z i) ^ k) * S := by ring
      exact le_of_mul_le_mul_right h2 hS_pos
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_pos.le hW (k - 1))
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hz i hi) k)))

/-! ### 3. Additive Chernoff Wrapper & Local Concentration Wrappers -/

/-- Additive-deviation upper Chernoff bound for mutually independent `[0, 1]`-valued variables:
if `∑ E[X_i] ≤ M` (`0 ≤ M`) and `0 < Δ`, then
`Pr(∑ X_i ≥ M + Δ) ≤ exp(- Δ^2 / (2 * M + Δ))`. -/
theorem chernoff_upper_add_le {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M Δ : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hΔ : 0 < Δ) :
    μ.probOf {ω | M + Δ ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (- Δ ^ 2 / (2 * M + Δ)) := by
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hsum_le : μ.expect (fun ω => ∑ i ∈ s, X i ω) ≤ 0 := by
      rw [μ.expect_sum]; exact hM
    have hmk := probOf_ge_le_expect_div μ (fun ω => ∑ i ∈ s, X i ω)
      (fun ω => Finset.sum_nonneg fun i hi => h0 i hi ω) hΔ
    have hzero : μ.probOf {ω | 0 + Δ ≤ ∑ i ∈ s, X i ω} ≤ 0 := by
      simpa using hmk.trans (div_nonpos_of_nonpos_of_nonneg hsum_le hΔ.le)
    exact hzero.trans (Real.exp_pos _).le
  · let δ : ℝ := Δ / M
    have hδ0 : 0 ≤ δ := div_nonneg hΔ.le hM_pos.le
    have hch := chernoff_upper_le μ s hind h0 h1 hM hM0 hδ0
    have hthr : (1 + δ) * M = M + Δ := by
      dsimp [δ]; field_simp [hM_pos.ne']
    have hexp : -(δ ^ 2 / (2 + δ)) * M = -Δ ^ 2 / (2 * M + Δ) := by
      dsimp [δ]
      have hden : 2 * M + Δ ≠ 0 := by linarith
      have hden2 : 2 + Δ / M ≠ 0 := by positivity
      field_simp [hM_pos.ne', hden, hden2]
    rwa [hthr, hexp] at hch

/-- Deterministic-`V` local concentration tail from `LocalConcentrationStmt`. -/
theorem localConc_det_V_tail (hLoc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (Y : (∀ i, α i) → ℝ)
        (Ydel : ι → (∀ i, α i) → ℝ)
        {Vmax tdev : ℝ},
        (∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        (∀ ω, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ Vmax) →
        0 ≤ Vmax → 0 < tdev →
        (prodDist ν).probOf {ω | tdev ≤ |Y ω - (prodDist ν).expect Y|} ≤
          Cp * Vmax ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp, hL⟩ := hLoc m
  refine ⟨Cp, hCp, fun {ι} _ _ {α} _ ν Y Ydel Vmax tdev hdel hV hV0 ht => ?_⟩
  let μ := prodDist ν
  let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
  let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
  have hmom := hL ν Y Ydel hdel
  have hEV : μ.expect (fun ω => (V ω) ^ (2 ^ m)) ≤ Vmax ^ (2 ^ m) := by
    calc
      μ.expect (fun ω => (V ω) ^ (2 ^ m)) ≤ μ.expect (fun _ => Vmax ^ (2 ^ m)) :=
        μ.expect_mono fun ω => pow_le_pow_left₀
          (Finset.sum_nonneg fun i _ => sq_nonneg _) (hV ω) (2 ^ m)
      _ = Vmax ^ (2 ^ m) := μ.expect_const _
  have hsub : {ω | tdev ≤ |Z ω|} ⊆ {ω | tdev ^ (2 ^ (m + 1)) ≤ |Z ω| ^ (2 ^ (m + 1))} :=
    fun ω hω => pow_le_pow_left₀ ht.le hω _
  have hmk := probOf_ge_le_expect_div μ (fun ω => |Z ω| ^ (2 ^ (m + 1)))
    (fun ω => pow_nonneg (abs_nonneg _) _) (pow_pos ht (2 ^ (m + 1)))
  calc
    μ.probOf {ω | tdev ≤ |Z ω|} ≤ μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1))) / tdev ^ (2 ^ (m + 1)) :=
      (μ.probOf_mono hsub).trans hmk
    _ ≤ (Cp * μ.expect (fun ω => (V ω) ^ (2 ^ m))) / tdev ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right hmom (pow_pos ht _).le
    _ ≤ (Cp * Vmax ^ (2 ^ m)) / tdev ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEV hCp.le) (pow_pos ht _).le

/-- Dependent assignment on a two-element subset `{i₁, i₂}`. -/
private def pairAssign {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {i₁ i₂ : ι} (a₁ : α i₁) (a₂ : α i₂)
    (k : {k // k ∈ ({i₁, i₂} : Finset ι)}) : α k.1 :=
  if h1 : k.1 = i₁ then h1.symm ▸ a₁
  else if h2 : k.1 = i₂ then h2.symm ▸ a₂
  else False.elim (by
    have hk := k.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    tauto)

private lemma pairAssign_left {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {i₁ i₂ : ι} (a₁ : α i₁) (a₂ : α i₂) :
    pairAssign a₁ a₂ ⟨i₁, by simp⟩ = a₁ := by
  simp [pairAssign]

private lemma pairAssign_right {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (a₁ : α i₁) (a₂ : α i₂) :
    pairAssign a₁ a₂ ⟨i₂, by simp⟩ = a₂ := by
  simp [pairAssign, hne.symm]

/-- Two-coordinate splitting helper for `prodDist`: factor out coordinates `i₁` and `i₂` (`i₁ ≠ i₂`). -/
private lemma prodDist_expect_split_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ν : ∀ i, FinDist (α i)) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (X : (∀ i, α i) → ℝ) :
    (prodDist ν).expect X =
      ∑ a₁ : α i₁, (ν i₁).prob a₁ *
        ∑ a₂ : α i₂, (ν i₂).prob a₂ *
          (prodDist (fun j : {j // j ∉ ({i₁, i₂} : Finset ι)} => ν j.1)).expect
            (fun y => X (combine ({i₁, i₂} : Finset ι) (pairAssign a₁ a₂) y)) := by
  let S : Finset ι := {i₁, i₂}
  rw [prodDist_expect_fubini (S := S) ν X]
  let pairEquiv : ((k : {k // k ∈ S}) → α k.1) ≃ α i₁ × α i₂ :=
    { toFun := fun x => (x ⟨i₁, by simp [S]⟩, x ⟨i₂, by simp [S]⟩)
      invFun := fun p => pairAssign p.1 p.2
      left_inv := fun x => by
        funext k
        rcases k with ⟨v, hv⟩
        by_cases h1 : v = i₁
        · subst h1; exact pairAssign_left _ _
        · have h2 : v = i₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            tauto
          subst h2; exact pairAssign_right hne _ _
      right_inv := fun p => by
        ext
        · exact pairAssign_left p.1 p.2
        · exact pairAssign_right hne p.1 p.2 }
  rw [Fintype.sum_equiv pairEquiv _ (fun p =>
      (ν i₁).prob p.1 * (ν i₂).prob p.2 *
        (prodDist (fun j : {j // j ∉ S} => ν j.1)).expect
          (fun y => X (combine S (pairAssign p.1 p.2) y))) (fun x => by
      have hprob : (prodDist (fun k : {k // k ∈ S} => ν k.1)).prob x =
          (ν i₁).prob (x ⟨i₁, by simp [S]⟩) * (ν i₂).prob (x ⟨i₂, by simp [S]⟩) := by
        rw [prodDist_prob]
        have huniv : (Finset.univ : Finset {k // k ∈ S}) =
            {⟨i₁, by simp [S]⟩, ⟨i₂, by simp [S]⟩} := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
            true_iff]
          have hk := k.2
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk
        rw [huniv, Finset.prod_pair (by intro h; exact hne (congrArg Subtype.val h))]
      have hsymm : pairAssign (pairEquiv x).1 (pairEquiv x).2 = x := pairEquiv.left_inv x
      rw [hprob, hsymm]
      rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => by ring

/-- Moment bound for `Z_j = 2 + 2 ∑_{i ≠ j} 1_{rel(i, j)} * deg(i)` under pairwise symmetric
coordinate relations with uniform row mean `≤ M`. -/
private lemma rel_second_neighborhood_moment_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ν : ∀ i, FinDist (α i))
    (relPair : ∀ i j : ι, α i → α j → Prop)
    (hrel_symm : ∀ i j a b, relPair i j a b ↔ relPair j i b a)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hrow : ∀ (i : ι) (a : α i),
      ∑ j ∈ Finset.univ.erase i, (ν j).probOf {b | relPair i j a b} ≤ M)
    (p : ℕ) (hp : 1 ≤ p) (j : ι) :
    let deg : ι → (∀ k, α k) → ℝ := fun i ω =>
      ∑ k ∈ Finset.univ.erase i, FinDist.ind {ω' | relPair i k (ω' i) (ω' k)} ω
    let Z : (∀ k, α k) → ℝ := fun ω =>
      2 + 2 * ∑ i ∈ Finset.univ.erase j,
        FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * deg i ω
    (prodDist ν).expect (fun ω => (Z ω) ^ p) ≤
      (4 ^ p * (1 + ((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p)) * (1 + M) ^ (2 * p + 1) := by
  classical
  intro deg Z
  let A : (∀ k, α k) → ℝ := fun ω =>
    ∑ i ∈ Finset.univ.erase j, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω
  let S : (∀ k, α k) → ℝ := fun ω =>
    ∑ i ∈ Finset.univ.erase j,
      FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * deg i ω
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun i _ => mul_nonneg (FinDist.ind_nonneg _ _)
      (Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _)
  have hZ_pow : ∀ ω, (Z ω) ^ p ≤ 4 ^ p + 4 ^ p * (S ω) ^ p := by
    intro ω
    have hZeq : Z ω = 2 * (1 + S ω) := by dsimp [Z, S]; ring
    rw [hZeq, mul_pow]
    have hadd : (1 + S ω) ^ p ≤ 2 ^ p * (1 + (S ω) ^ p) := by
      have hmax : 1 + S ω ≤ 2 * max 1 (S ω) := by
        have h1 : (1 : ℝ) ≤ max 1 (S ω) := le_max_left _ _
        have h2 : S ω ≤ max 1 (S ω) := le_max_right _ _
        linarith
      calc
        (1 + S ω) ^ p ≤ (2 * max 1 (S ω)) ^ p :=
          pow_le_pow_left₀ (by linarith [hS_nn ω]) hmax p
        _ = 2 ^ p * (max 1 (S ω)) ^ p := mul_pow _ _ _
        _ ≤ 2 ^ p * (1 + (S ω) ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total 1 (S ω) with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (hS_nn ω) p]
    calc
      2 ^ p * (1 + S ω) ^ p ≤ 2 ^ p * (2 ^ p * (1 + (S ω) ^ p)) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = 4 ^ p + 4 ^ p * (S ω) ^ p := by
        have h24 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = 4 ^ p := by rw [← mul_pow]; norm_num
        calc
          (2 : ℝ) ^ p * (2 ^ p * (1 + (S ω) ^ p)) = (2 ^ p * 2 ^ p) * (1 + (S ω) ^ p) := by ring
          _ = 4 ^ p * (1 + (S ω) ^ p) := by rw [h24]
          _ = 4 ^ p + 4 ^ p * (S ω) ^ p := by ring
  have hSp_le : ∀ ω, (S ω) ^ p ≤
      ∑ i ∈ Finset.univ.erase j,
        FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω *
          ((A ω) ^ (p - 1) * (deg i ω) ^ p) := by
    intro ω
    have hjens := weighted_sum_pow_le (Finset.univ.erase j)
      (fun i => FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω)
      (fun i => deg i ω) (W := A ω) hp
      (fun i _ => FinDist.ind_nonneg _ _)
      (fun i _ => Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _)
      le_rfl
    calc
      (S ω) ^ p ≤ (A ω) ^ (p - 1) *
          ∑ i ∈ Finset.univ.erase j,
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * (deg i ω) ^ p := hjens
      _ = ∑ i ∈ Finset.univ.erase j,
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω *
              ((A ω) ^ (p - 1) * (deg i ω) ^ p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i ∈ Finset.univ.erase j,
      (prodDist ν).expect (fun ω =>
        FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * ((A ω) ^ (p - 1) * (deg i ω) ^ p)) ≤
      (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)} *
        (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) := by
    intro i hi
    have hij : j ≠ i := (Finset.mem_erase.1 hi).1.symm
    let Sij : Finset ι := {j, i}
    let Arest : (∀ k, α k) → ℝ := fun ω =>
      ∑ k ∈ (Finset.univ.erase j).erase i, FinDist.ind {ω' | relPair k j (ω' k) (ω' j)} ω
    let Brest : (∀ k, α k) → ℝ := fun ω =>
      ∑ k ∈ (Finset.univ.erase i).erase j, FinDist.ind {ω' | relPair i k (ω' i) (ω' k)} ω
    have hA_le : ∀ ω, A ω ≤ 1 + Arest ω := by
      intro ω
      have hsplit := Finset.add_sum_erase (Finset.univ.erase j)
        (fun k => FinDist.ind {ω' | relPair k j (ω' k) (ω' j)} ω) hi
      dsimp [A, Arest]
      linarith [FinDist.ind_le_one {ω' : ∀ k, α k | relPair i j (ω' i) (ω' j)} ω]
    have hB_le : ∀ ω, deg i ω ≤ 1 + Brest ω := by
      intro ω
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩
      have hsplit := Finset.add_sum_erase (Finset.univ.erase i)
        (fun k => FinDist.ind {ω' | relPair i k (ω' i) (ω' k)} ω) hj_mem
      dsimp [deg, Brest]
      linarith [FinDist.ind_le_one {ω' : ∀ k, α k | relPair i j (ω' i) (ω' j)} ω]
    have hArest_nn : ∀ ω, 0 ≤ Arest ω := fun ω =>
      Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _
    have hBrest_nn : ∀ ω, 0 ≤ Brest ω := fun ω =>
      Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _
    let C_inner : ℝ := ((2 * p).factorial : ℝ) * Real.exp 2 * (1 + M) ^ (2 * p)
    have h1C : (1 : ℝ) ≤ C_inner := by
      dsimp [C_inner]
      have hfac : (1 : ℝ) ≤ ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * p)
      have hexp : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h1M : (1 : ℝ) ≤ (1 + M) ^ (2 * p) := one_le_pow₀ (by linarith)
      nlinarith [mul_le_mul hfac hexp zero_le_one (by linarith)]
    have hpt_tight : ∀ ω,
        (A ω) ^ (p - 1) * (deg i ω) ^ p ≤
          (4 ^ p / 4) * (2 + (Arest ω) ^ (2 * p) + (Brest ω) ^ (2 * p)) := by
      intro ω
      have h1 : (A ω) ^ (p - 1) ≤ (1 + Arest ω) ^ p := by
        have hA1 : (A ω) ^ (p - 1) ≤ (1 + Arest ω) ^ (p - 1) :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _) (hA_le ω) _
        exact hA1.trans (pow_le_pow_right₀ (by linarith [hArest_nn ω]) (Nat.sub_le p 1))
      have h2 : (deg i ω) ^ p ≤ (1 + Brest ω) ^ p :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _) (hB_le ω) _
      have hamgm : (1 + Arest ω) ^ p * (1 + Brest ω) ^ p ≤
          ((1 + Arest ω) ^ (2 * p) + (1 + Brest ω) ^ (2 * p)) / 2 := by
        have hsq : 0 ≤ ((1 + Arest ω) ^ p - (1 + Brest ω) ^ p) ^ 2 := sq_nonneg _
        have h2pA : (1 + Arest ω) ^ (2 * p) = ((1 + Arest ω) ^ p) ^ 2 := by rw [mul_comm, pow_mul]
        have h2pB : (1 + Brest ω) ^ (2 * p) = ((1 + Brest ω) ^ p) ^ 2 := by rw [mul_comm, pow_mul]
        nlinarith
      have hpow2 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (2 * p) ≤ (4 ^ p / 2) * (1 + x ^ (2 * p)) := by
        intro x hx
        have hconv := (convexOn_pow (2 * p)).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) hx
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have h24 : (2 : ℝ) ^ (2 * p) = 4 ^ p := by rw [pow_mul]; norm_num
        have hrew : (1 / 2 * 1 + 1 / 2 * x) ^ (2 * p) = (1 + x) ^ (2 * p) / 4 ^ p := by
          rw [← h24, ← div_pow]; congr 1; ring
        rw [hrew] at hconv
        have h4p_pos : (0 : ℝ) < 4 ^ p := by positivity
        rw [div_le_iff₀ h4p_pos] at hconv
        rw [one_pow] at hconv
        linarith
      have h1_nn : 0 ≤ (1 + Arest ω) ^ p := pow_nonneg (by linarith [hArest_nn ω]) _
      have h2_nn : 0 ≤ (deg i ω) ^ p := pow_nonneg (Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _) _
      have hprod_le := (mul_le_mul h1 h2 h2_nn h1_nn).trans hamgm
      have hA4 := hpow2 (Arest ω) (hArest_nn ω)
      have hB4 := hpow2 (Brest ω) (hBrest_nn ω)
      linarith
    have hinner_tight : ∀ (aj : α j) (ai : α i),
        let μrest := prodDist (fun k : {k // k ∉ Sij} => ν k.1)
        μrest.expect (fun y =>
          (4 ^ p / 4) * (2 + (Arest (combine Sij (pairAssign aj ai) y)) ^ (2 * p) +
            (Brest (combine Sij (pairAssign aj ai) y)) ^ (2 * p))) ≤ 4 ^ p * C_inner := by
      intro aj ai μrest
      let K : Finset {k // k ∉ Sij} := Finset.univ
      let XA : {k // k ∉ Sij} → ((k : {k // k ∉ Sij}) → α k.1) → ℝ :=
        fun k y => FinDist.ind {b : α k.1 | relPair k.1 j b aj} (y k)
      let XB : {k // k ∉ Sij} → ((k : {k // k ∉ Sij}) → α k.1) → ℝ :=
        fun k y => FinDist.ind {b : α k.1 | relPair i k.1 ai b} (y k)
      have hA_eq : ∀ y, Arest (combine Sij (pairAssign aj ai) y) = ∑ k ∈ K, XA k y := by
        intro y
        dsimp [Arest, K, XA]
        refine Finset.sum_bij (fun k hk => ⟨k, by
            simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            exact ⟨hk.2.1, hk.1⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _
          refine ⟨k.1, ?_, Subtype.ext rfl⟩
          have hk := k.2
          simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact Finset.mem_erase.2 ⟨hk.2, Finset.mem_erase.2 ⟨hk.1, Finset.mem_univ _⟩⟩
        · intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          have hki : k ≠ i := (Finset.mem_erase.1 hk).1
          have hnot : k ∉ Sij := by simp [Sij, hkj, hki]
          have hc_k : combine Sij (pairAssign aj ai) y k = y ⟨k, hnot⟩ := by simp [combine, hnot]
          have hc_j : combine Sij (pairAssign aj ai) y j = aj := by
            have hjS : j ∈ Sij := by simp [Sij]
            simp [combine, hjS, pairAssign_left]
          simp only [FinDist.ind, Set.mem_ofPred_eq, hc_k, hc_j]
      have hB_eq : ∀ y, Brest (combine Sij (pairAssign aj ai) y) = ∑ k ∈ K, XB k y := by
        intro y
        dsimp [Brest, K, XB]
        refine Finset.sum_bij (fun k hk => ⟨k, by
            simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            exact ⟨hk.1, hk.2.1⟩⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro k _
          refine ⟨k.1, ?_, Subtype.ext rfl⟩
          have hk := k.2
          simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact Finset.mem_erase.2 ⟨hk.1, Finset.mem_erase.2 ⟨hk.2, Finset.mem_univ _⟩⟩
        · intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          have hnot : k ∉ Sij := by simp [Sij, hkj, hki]
          have hc_k : combine Sij (pairAssign aj ai) y k = y ⟨k, hnot⟩ := by simp [combine, hnot]
          have hc_i : combine Sij (pairAssign aj ai) y i = ai := by
            have hiS : i ∈ Sij := by simp [Sij]
            simp [combine, hiS, pairAssign_right hij]
          simp only [FinDist.ind, Set.mem_ofPred_eq, hc_k, hc_i]
      have hsumA_le : ∑ k ∈ K, μrest.expect (XA k) ≤ M := by
        calc
          ∑ k ∈ K, μrest.expect (XA k)
              = ∑ k ∈ K, (ν k.1).probOf {b : α k.1 | relPair j k.1 aj b} := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [XA, μrest]
            rw [prodDist_expect_coord, FinDist.expect_ind]
            exact FinDist.probOf_congr _ fun b => hrel_symm k.1 j b aj
          _ ≤ ∑ k ∈ Finset.univ.erase j, (ν k).probOf {b : α k | relPair j k aj b} := by
            have h := Finset.sum_le_sum_of_subset_of_nonneg (s := K.image Subtype.val)
              (t := Finset.univ.erase j) (f := fun k => (ν k).probOf {b : α k | relPair j k aj b})
              (by
                intro k hk
                rcases Finset.mem_image.1 hk with ⟨k', _, rfl⟩
                have hk2 := k'.2
                simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or] at hk2
                exact Finset.mem_erase.2 ⟨hk2.1, Finset.mem_univ _⟩)
              (fun k _ _ => (ν k).probOf_nonneg _)
            rwa [Finset.sum_image (fun a _ b _ h => Subtype.ext h)] at h
          _ ≤ M := hrow j aj
      have hsumB_le : ∑ k ∈ K, μrest.expect (XB k) ≤ M := by
        calc
          ∑ k ∈ K, μrest.expect (XB k)
              = ∑ k ∈ K, (ν k.1).probOf {b : α k.1 | relPair i k.1 ai b} := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [XB, μrest]
            rw [prodDist_expect_coord, FinDist.expect_ind]
          _ ≤ ∑ k ∈ Finset.univ.erase i, (ν k).probOf {b : α k | relPair i k ai b} := by
            have h := Finset.sum_le_sum_of_subset_of_nonneg (s := K.image Subtype.val)
              (t := Finset.univ.erase i) (f := fun k => (ν k).probOf {b : α k | relPair i k ai b})
              (by
                intro k hk
                rcases Finset.mem_image.1 hk with ⟨k', _, rfl⟩
                have hk2 := k'.2
                simp only [Sij, Finset.mem_insert, Finset.mem_singleton, not_or] at hk2
                exact Finset.mem_erase.2 ⟨hk2.2, Finset.mem_univ _⟩)
              (fun k _ _ => (ν k).probOf_nonneg _)
            rwa [Finset.sum_image (fun a _ b _ h => Subtype.ext h)] at h
          _ ≤ M := hrow i ai
      have hmA := indep_sum_pow_moment_le μrest K
        (MutuallyIndepVars.of_coords (fun k : {k // k ∉ Sij} => ν k.1) K
          (fun k b => FinDist.ind {b' : α k.1 | relPair k.1 j b' aj} b))
        (fun k _ y => FinDist.ind_nonneg _ _) (fun k _ y => FinDist.ind_le_one _ _)
        hsumA_le hM0 (2 * p)
      have hmB := indep_sum_pow_moment_le μrest K
        (MutuallyIndepVars.of_coords (fun k : {k // k ∉ Sij} => ν k.1) K
          (fun k b => FinDist.ind {b' : α k.1 | relPair i k.1 ai b'} b))
        (fun k _ y => FinDist.ind_nonneg _ _) (fun k _ y => FinDist.ind_le_one _ _)
        hsumB_le hM0 (2 * p)
      rw [μrest.expect_const_mul, μrest.expect_add, μrest.expect_add, μrest.expect_const]
      simp_rw [hA_eq, hB_eq]
      have h4p : (0 : ℝ) ≤ 4 ^ p := by positivity
      nlinarith
    calc
      (prodDist ν).expect (fun ω =>
          FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * ((A ω) ^ (p - 1) * (deg i ω) ^ p))
          ≤ (prodDist ν).expect (fun ω =>
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω *
              ((4 ^ p / 4) * (2 + (Arest ω) ^ (2 * p) + (Brest ω) ^ (2 * p)))) :=
        (prodDist ν).expect_mono fun ω =>
          mul_le_mul_of_nonneg_left (hpt_tight ω) (FinDist.ind_nonneg _ _)
      _ ≤ (prodDist ν).expect (fun ω =>
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * (4 ^ p * C_inner)) := by
        rw [prodDist_expect_split_two ν hij, prodDist_expect_split_two ν hij]
        refine Finset.sum_le_sum fun aj _ => mul_le_mul_of_nonneg_left ?_ ((ν j).nonneg aj)
        refine Finset.sum_le_sum fun ai _ => mul_le_mul_of_nonneg_left ?_ ((ν i).nonneg ai)
        have hind_const : ∀ y,
            FinDist.ind {ω' : ∀ k, α k | relPair i j (ω' i) (ω' j)}
                (combine ({j, i} : Finset ι) (pairAssign aj ai) y) =
              FinDist.ind {q : α i × α j | relPair i j q.1 q.2} (ai, aj) := by
          intro y
          have hc_i : combine ({j, i} : Finset ι) (pairAssign aj ai) y i = ai := by
            have hiS : i ∈ ({j, i} : Finset ι) := by simp
            simp [combine, hiS, pairAssign_right hij]
          have hc_j : combine ({j, i} : Finset ι) (pairAssign aj ai) y j = aj := by
            have hjS : j ∈ ({j, i} : Finset ι) := by simp
            simp [combine, hjS, pairAssign_left]
          unfold FinDist.ind
          have hmem : combine ({j, i} : Finset ι) (pairAssign aj ai) y ∈
                {ω' : ∀ k, α k | relPair i j (ω' i) (ω' j)} ↔
              (ai, aj) ∈ {q : α i × α j | relPair i j q.1 q.2} := by
            show relPair i j (combine ({j, i} : Finset ι) (pairAssign aj ai) y i)
              (combine ({j, i} : Finset ι) (pairAssign aj ai) y j) ↔ relPair i j ai aj
            rw [hc_i, hc_j]
          by_cases hrel : (ai, aj) ∈ {q : α i × α j | relPair i j q.1 q.2}
          · simp [hrel, hmem.2 hrel]
          · simp [hrel, mt hmem.1 hrel]
        simp_rw [hind_const]
        rw [FinDist.expect_const_mul, FinDist.expect_const_mul, FinDist.expect_const]
        have hht := hinner_tight aj ai
        dsimp only [Sij] at hht
        rw [FinDist.expect_const_mul] at hht
        exact mul_le_mul_of_nonneg_left hht (FinDist.ind_nonneg _ _)
      _ = (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)} *
            (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) := by
        rw [(prodDist ν).expect_mul_const, (prodDist ν).expect_ind]
        dsimp [C_inner]; ring
  have hsum_prob : ∑ i ∈ Finset.univ.erase j,
      (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)} ≤ M := by
    have hsplit_one : ∀ i ∈ Finset.univ.erase j,
        (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)} =
          ∑ aj : α j, (ν j).prob aj * (ν i).probOf {b | relPair j i aj b} := by
      intro i hi
      have hij : j ≠ i := (Finset.mem_erase.1 hi).1.symm
      rw [← (prodDist ν).expect_ind, prodDist_expect_split_two ν hij]
      refine Finset.sum_congr rfl fun aj _ => ?_
      congr 1
      rw [← (ν i).expect_ind]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ai _ => ?_
      congr 1
      have hconst : ∀ y,
          FinDist.ind {ω : ∀ k, α k | relPair i j (ω i) (ω j)}
              (combine ({j, i} : Finset ι) (pairAssign aj ai) y) =
            FinDist.ind {b : α i | relPair j i aj b} ai := by
        intro y
        have hc_i : combine ({j, i} : Finset ι) (pairAssign aj ai) y i = ai := by
          have hiS : i ∈ ({j, i} : Finset ι) := by simp
          simp [combine, hiS, pairAssign_right hij]
        have hc_j : combine ({j, i} : Finset ι) (pairAssign aj ai) y j = aj := by
          have hjS : j ∈ ({j, i} : Finset ι) := by simp
          simp [combine, hjS, pairAssign_left]
        have hiff := hrel_symm i j ai aj
        unfold FinDist.ind
        have hmem : combine ({j, i} : Finset ι) (pairAssign aj ai) y ∈
              {ω : ∀ k, α k | relPair i j (ω i) (ω j)} ↔
            ai ∈ {b : α i | relPair j i aj b} := by
          show relPair i j (combine ({j, i} : Finset ι) (pairAssign aj ai) y i)
            (combine ({j, i} : Finset ι) (pairAssign aj ai) y j) ↔ relPair j i aj ai
          rw [hc_i, hc_j, hiff]
        by_cases hrel : ai ∈ {b : α i | relPair j i aj b}
        · simp [hrel, hmem.2 hrel]
        · simp [hrel, mt hmem.1 hrel]
      simp_rw [hconst]
      exact FinDist.expect_const _ _
    rw [Finset.sum_congr rfl hsplit_one, Finset.sum_comm]
    calc
      ∑ aj : α j, ∑ i ∈ Finset.univ.erase j, (ν j).prob aj * (ν i).probOf {b | relPair j i aj b}
          = ∑ aj : α j, (ν j).prob aj *
              ∑ i ∈ Finset.univ.erase j, (ν i).probOf {b | relPair j i aj b} := by
        refine Finset.sum_congr rfl fun aj _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ aj : α j, (ν j).prob aj * M :=
        Finset.sum_le_sum fun aj _ => mul_le_mul_of_nonneg_left (hrow j aj) ((ν j).nonneg aj)
      _ = M := by rw [← Finset.sum_mul, (ν j).sum_eq_one, one_mul]
  have hESp : (prodDist ν).expect (fun ω => (S ω) ^ p) ≤
      (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p) * (1 + M) ^ (2 * p + 1) := by
    calc
      (prodDist ν).expect (fun ω => (S ω) ^ p)
          ≤ (prodDist ν).expect (fun ω => ∑ i ∈ Finset.univ.erase j,
              FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * ((A ω) ^ (p - 1) * (deg i ω) ^ p)) :=
        (prodDist ν).expect_mono hSp_le
      _ = ∑ i ∈ Finset.univ.erase j, (prodDist ν).expect (fun ω =>
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * ((A ω) ^ (p - 1) * (deg i ω) ^ p)) :=
        (prodDist ν).expect_sum _ _
      _ ≤ ∑ i ∈ Finset.univ.erase j,
            (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)} *
              (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) :=
        Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.univ.erase j, (prodDist ν).probOf {ω | relPair i j (ω i) (ω j)}) *
            (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ M * (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) :=
        mul_le_mul_of_nonneg_right hsum_prob (by positivity)
      _ ≤ (1 + M) * (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p * (1 + M) ^ (2 * p)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p) * (1 + M) ^ (2 * p + 1) := by
        rw [pow_succ]; ring
  calc
    (prodDist ν).expect (fun ω => (Z ω) ^ p)
        ≤ (prodDist ν).expect (fun ω => 4 ^ p + 4 ^ p * (S ω) ^ p) :=
      (prodDist ν).expect_mono hZ_pow
    _ = 4 ^ p + 4 ^ p * (prodDist ν).expect (fun ω => (S ω) ^ p) := by
      rw [(prodDist ν).expect_add, (prodDist ν).expect_const, (prodDist ν).expect_const_mul]
    _ ≤ 4 ^ p * (1 + M) ^ (2 * p + 1) +
          4 ^ p * ((((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p) * (1 + M) ^ (2 * p + 1)) := by
      have h1M : (1 : ℝ) ≤ (1 + M) ^ (2 * p + 1) := one_le_pow₀ (by linarith)
      have h1 : (4 : ℝ) ^ p ≤ 4 ^ p * (1 + M) ^ (2 * p + 1) := by
        simpa using mul_le_mul_of_nonneg_left h1M (by positivity : (0 : ℝ) ≤ 4 ^ p)
      have h2 := mul_le_mul_of_nonneg_left hESp (by positivity : (0 : ℝ) ≤ 4 ^ p)
      linarith
    _ = (4 ^ p * (1 + ((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p)) * (1 + M) ^ (2 * p + 1) := by
      ring

open Classical in
/-- Unified local-concentration tail via `LocalConcentrationStmt` + Cauchy-Schwarz + Jensen
for any weighted count `Y` whose deletion oscillation at coordinate `i` is bounded by
`w i + ∑_{j ∈ S, relPair i j} w j` with symmetric pairwise relation `relPair` of uniform row mean `≤ M`. -/
theorem localConc_graph_deletion_tail (hLoc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cmom : ℝ, 0 < Cmom ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι) (w : ι → ℝ)
        (Y : (∀ i, α i) → ℝ) (Ydel : ι → (∀ i, α i) → ℝ)
        (relPair : ∀ i j : ι, α i → α j → Prop)
        {W M tdev : ℝ},
        (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) →
        ∑ i ∈ S, w i ≤ W → 0 ≤ W → 0 ≤ M → 0 < tdev →
        (∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        (∀ i j a b, relPair i j a b ↔ relPair j i b a) →
        (∀ (i : ι) (a : α i),
          ∑ j ∈ Finset.univ.erase i, (ν j).probOf {b | relPair i j a b} ≤ M) →
        (∀ (i : ι) (ω : ∀ k, α k),
          |Y ω - Ydel i ω| ≤
            (if i ∈ S then w i else 0) +
              ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) →
        (prodDist ν).probOf {ω | tdev ≤ |Y ω - (prodDist ν).expect Y|} ≤
          Cmom * (W * (1 + M) ^ 3) ^ (2 ^ m) / tdev ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp, hL⟩ := hLoc m
  let p : ℕ := 2 ^ m
  have hp1 : 1 ≤ p := Nat.one_le_pow m 2 (by norm_num)
  let C_inner : ℝ := 4 ^ p * (1 + ((2 * p).factorial : ℝ) * Real.exp 2 * 4 ^ p)
  refine ⟨Cp * C_inner, mul_pos hCp (by positivity), fun {ι} _ _ {α} _ ν S w Y Ydel relPair W M tdev
      hw hW hW0 hM0 ht hdel hsymm hrow hosc => ?_⟩
  let μ := prodDist ν
  let deg : ι → (∀ k, α k) → ℝ := fun i ω =>
    ∑ k ∈ Finset.univ.erase i, FinDist.ind {ω' | relPair i k (ω' i) (ω' k)} ω
  let Z : ι → (∀ k, α k) → ℝ := fun j ω =>
    2 + 2 * ∑ i ∈ Finset.univ.erase j,
      FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * deg i ω
  have hV_le : ∀ ω, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ ∑ j ∈ S, w j * Z j ω := by
    intro ω
    have hstep1 : ∀ i : ι, (Y ω - Ydel i ω) ^ 2 ≤
        2 * (if i ∈ S then w i else 0) +
        2 * deg i ω * ∑ j ∈ S.erase i,
          if relPair i j (ω i) (ω j) then w j else 0 := by
      intro i
      have ha : 0 ≤ (if i ∈ S then w i else 0) := by
        split_ifs with hi <;> [exact (hw i hi).1; exact le_rfl]
      have ha1 : (if i ∈ S then w i else 0) ≤ 1 := by
        split_ifs with hi <;> [exact (hw i hi).2; exact zero_le_one]
      have hsq : (Y ω - Ydel i ω) ^ 2 ≤
          2 * (if i ∈ S then w i else 0) ^ 2 +
          2 * (∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) ^ 2 := by
        have h0 := hosc i ω
        have h1 : (Y ω - Ydel i ω) ^ 2 = |Y ω - Ydel i ω| ^ 2 := (sq_abs _).symm
        rw [h1]
        have h2 : |Y ω - Ydel i ω| ^ 2 ≤
            ((if i ∈ S then w i else 0) +
              ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h0 2
        nlinarith [sq_nonneg ((if i ∈ S then w i else 0) -
          ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0)]
      have hcs : (∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) ^ 2 ≤
          deg i ω * ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0 := by
        have hjens := weighted_sum_pow_le (S.erase i)
          (fun j => FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω)
          (fun j => w j) (W := deg i ω) (k := 2) (by decide)
          (fun j _ => FinDist.ind_nonneg _ _)
          (fun j hj => (hw j (Finset.mem_of_mem_erase hj)).1)
          (by
            dsimp [deg]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase i (Finset.subset_univ S))
              (fun k _ _ => FinDist.ind_nonneg _ _))
        have hL : (∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) =
            ∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : relPair i j (ω i) (ω j) <;> simp [FinDist.ind, h]
        have hR : ∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * (w j) ^ 2 ≤
            ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h0j := (hw j (Finset.mem_of_mem_erase hj)).1
          have h1j := (hw j (Finset.mem_of_mem_erase hj)).2
          by_cases h : relPair i j (ω i) (ω j)
          · simp only [FinDist.ind, Set.mem_ofPred_eq, h, ↓reduceIte, one_mul]
            nlinarith
          · simp [FinDist.ind, h]
        have hdeg_nn : 0 ≤ deg i ω := Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _
        have hjens' : (∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * w j) ^ 2 ≤
            deg i ω * ∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * w j ^ 2 := by
          simpa using hjens
        calc
          (∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) ^ 2
              = (∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * w j) ^ 2 := by
            rw [hL]
          _ ≤ deg i ω * ∑ j ∈ S.erase i, FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * w j ^ 2 :=
            hjens'
          _ ≤ deg i ω * ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0 :=
            mul_le_mul_of_nonneg_left hR hdeg_nn
      have ha_sq : (if i ∈ S then w i else 0) ^ 2 ≤ (if i ∈ S then w i else 0) := by nlinarith
      linarith
    calc
      ∑ i : ι, (Y ω - Ydel i ω) ^ 2
          ≤ ∑ i : ι, (2 * (if i ∈ S then w i else 0) +
              2 * deg i ω * ∑ j ∈ S.erase i, if relPair i j (ω i) (ω j) then w j else 0) :=
        Finset.sum_le_sum fun i _ => hstep1 i
      _ = 2 * ∑ j ∈ S, w j +
          2 * ∑ i : ι, ∑ j ∈ S.erase i,
            (if relPair i j (ω i) (ω j) then w j * deg i ω else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      _ = ∑ j ∈ S, w j * Z j ω := by
        have hswap :
            ∑ i : ι, ∑ j ∈ S.erase i, (if relPair i j (ω i) (ω j) then w j * deg i ω else 0) =
            ∑ j ∈ S, w j * ∑ i ∈ Finset.univ.erase j,
              FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * deg i ω := by
          have h1 : ∀ i : ι,
              ∑ j ∈ S.erase i, (if relPair i j (ω i) (ω j) then w j * deg i ω else 0) =
                ∑ j ∈ S, if i ≠ j ∧ relPair i j (ω i) (ω j) then w j * deg i ω else 0 := by
            intro i
            have hfeq : (S.erase i).filter (fun j => relPair i j (ω i) (ω j)) =
                S.filter (fun j => i ≠ j ∧ relPair i j (ω i) (ω j)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_erase]
              tauto
            rw [← Finset.sum_filter, hfeq, Finset.sum_filter]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          have h2 : ∑ i : ι, (if i ≠ j ∧ relPair i j (ω i) (ω j) then w j * deg i ω else 0) =
              ∑ i ∈ Finset.univ.erase j,
                if relPair i j (ω i) (ω j) then w j * deg i ω else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            congr 1; ext i; simp
          rw [h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : relPair i j (ω i) (ω j) <;> simp [FinDist.ind, h]
        rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [Z]; ring
  have hEVp : μ.expect (fun ω => (∑ i : ι, (Y ω - Ydel i ω) ^ 2) ^ p) ≤
      C_inner * (W * (1 + M) ^ 3) ^ p := by
    have hpt_Vp : ∀ ω, (∑ i : ι, (Y ω - Ydel i ω) ^ 2) ^ p ≤
        W ^ (p - 1) * ∑ j ∈ S, w j * (Z j ω) ^ p := by
      intro ω
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) (hV_le ω) p
      have hZ_nn : ∀ j ∈ S, 0 ≤ Z j ω := fun j _ => by
        dsimp [Z]
        have : 0 ≤ ∑ i ∈ Finset.univ.erase j,
            FinDist.ind {ω' | relPair i j (ω' i) (ω' j)} ω * deg i ω :=
          Finset.sum_nonneg fun i _ => mul_nonneg (FinDist.ind_nonneg _ _)
            (Finset.sum_nonneg fun k _ => FinDist.ind_nonneg _ _)
        linarith
      exact h1.trans (weighted_sum_pow_le S w (fun j => Z j ω) hp1
        (fun j hj => (hw j hj).1) hZ_nn hW)
    calc
      μ.expect (fun ω => (∑ i : ι, (Y ω - Ydel i ω) ^ 2) ^ p)
          ≤ μ.expect (fun ω => W ^ (p - 1) * ∑ j ∈ S, w j * (Z j ω) ^ p) :=
        μ.expect_mono hpt_Vp
      _ = W ^ (p - 1) * ∑ j ∈ S, w j * μ.expect (fun ω => (Z j ω) ^ p) := by
        rw [μ.expect_const_mul, μ.expect_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => μ.expect_const_mul _ _
      _ ≤ W ^ (p - 1) * ∑ j ∈ S, w j * (C_inner * (1 + M) ^ (2 * p + 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (pow_nonneg hW0 _)
        exact mul_le_mul_of_nonneg_left
          (rel_second_neighborhood_moment_le ν relPair hsymm hM0 hrow p hp1 j) (hw j hj).1
      _ = W ^ (p - 1) * (∑ j ∈ S, w j) * (C_inner * (1 + M) ^ (2 * p + 1)) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ W ^ (p - 1) * W * (C_inner * (1 + M) ^ (2 * p + 1)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW (pow_nonneg hW0 _)) (by positivity)
      _ = C_inner * W ^ p * (1 + M) ^ (2 * p + 1) := by
        have hWp : W ^ (p - 1) * W = W ^ p := by
          have : p = (p - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
        rw [hWp]; ring
      _ ≤ C_inner * (W * (1 + M) ^ 3) ^ p := by
        rw [mul_pow, ← pow_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by omega : 2 * p + 1 ≤ 3 * p)
  have hmom := hL ν Y Ydel hdel
  have hsub : {ω | tdev ≤ |Y ω - μ.expect Y|} ⊆
      {ω | tdev ^ (2 ^ (m + 1)) ≤ |Y ω - μ.expect Y| ^ (2 ^ (m + 1))} :=
    fun ω hω => pow_le_pow_left₀ ht.le hω _
  have hmk := probOf_ge_le_expect_div μ (fun ω => |Y ω - μ.expect Y| ^ (2 ^ (m + 1)))
    (fun ω => pow_nonneg (abs_nonneg _) _) (pow_pos ht (2 ^ (m + 1)))
  calc
    μ.probOf {ω | tdev ≤ |Y ω - μ.expect Y|}
        ≤ μ.expect (fun ω => |Y ω - μ.expect Y| ^ (2 ^ (m + 1))) / tdev ^ (2 ^ (m + 1)) :=
      (μ.probOf_mono hsub).trans hmk
    _ ≤ (Cp * μ.expect (fun ω => (∑ i : ι, (Y ω - Ydel i ω) ^ 2) ^ p)) / tdev ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right hmom (pow_pos ht _).le
    _ ≤ (Cp * (C_inner * (W * (1 + M) ^ 3) ^ p)) / tdev ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEVp hCp.le) (pow_pos ht _).le
    _ = (Cp * C_inner) * (W * (1 + M) ^ 3) ^ p / tdev ^ (2 ^ (m + 1)) := by ring

end TCC4.M4
