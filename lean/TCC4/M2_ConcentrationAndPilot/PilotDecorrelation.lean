module

public import TCC4.M2_ConcentrationAndPilot.PilotSavings
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Conditional Pilot Load Decorrelation (Quantitative Lemma 4.1)

Proves an explicit quantitative form of Lemma 4.1 (Section 4 of the manuscript):
for every real or virtual head `h` and target local event `A` (`c ∈ L_rem(v)` or `u ∈ V_rem`),
the initial occupancy bit `JBit h` (`Pr(JBit h = true) = γ`) is decorrelated from `A` with
explicit rate `O((log q)^4 / q)`:
1. General finite-product total-variation subadditivity and two-projection factorization:
   for two events depending on disjoint-value projections `proj (A₁ z) (ω z)` and
   `proj (A₂ z) (ω z)` on `OfferSpace s`,
   `|Pr(E₁ ∩ E₂) - Pr(E₁) * Pr(E₂)| ≤ ∑_z (2 * p₁₂(z) + 2 * p₁(z) * p₂(z))`.
2. Elementary Bonferroni inequalities with depth `2 * Nat.clog 2 s.q + 1` (so the truncation
   remainder is `≤ (2 γ)^(2 clog₂ q + 1) ≤ 1 / q`).
3. Explicit covariance bounds:
   - `|Cov(realHit w, inVrem u)| ≤ 20 / n`
   - `|Cov(realHit w, c ∈ LremSet v)| ≤ 20 * (log q)^4 / n` when `targetHead v c = .inl w`
   - Reduction from `JBit` to `realHit` (with exact covariance `0` on virtual heads).
4. Summed expectation deviation bounds for Step-1 `htails_W` and `htails_U`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4 TCC4.ProbTools

section ProductTV

/-- L1 distance `∑ |μ(x) - ν(x)|` between two finite distributions on `α`. -/
def l1Dist {α : Type*} [Fintype α] (μ ν : FinDist α) : ℝ :=
  ∑ x : α, |μ.prob x - ν.prob x|

lemma l1Dist_nonneg {α : Type*} [Fintype α] (μ ν : FinDist α) : 0 ≤ l1Dist μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Total-variation bound: `|μ.probOf E - ν.probOf E| ≤ (1 / 2) * l1Dist μ ν`. -/
lemma abs_probOf_sub_le_half_l1Dist {α : Type*} [Fintype α]
    (μ ν : FinDist α) (E : Set α) :
    |μ.probOf E - ν.probOf E| ≤ (1 / 2 : ℝ) * l1Dist μ ν := by
  classical
  have h1 : |μ.probOf E - ν.probOf E| ≤ ∑ x : α, if x ∈ E then |μ.prob x - ν.prob x| else 0 := by
    have hdiff : μ.probOf E - ν.probOf E = ∑ x : α, if x ∈ E then μ.prob x - ν.prob x else 0 := by
      unfold FinDist.probOf
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : x ∈ E <;> simp [hx]
  have h2 : |μ.probOf E - ν.probOf E| ≤ ∑ x : α, if x ∉ E then |μ.prob x - ν.prob x| else 0 := by
    have hcomp : μ.probOf E - ν.probOf E = -(μ.probOf Eᶜ - ν.probOf Eᶜ) := by
      have hμ := μ.probOf_compl E
      have hν := ν.probOf_compl E
      linarith
    rw [hcomp, abs_neg]
    have hdiff : μ.probOf Eᶜ - ν.probOf Eᶜ = ∑ x : α, if x ∉ E then μ.prob x - ν.prob x else 0 := by
      unfold FinDist.probOf
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : x ∈ E <;> simp [hx]
  have hsum : (∑ x : α, if x ∈ E then |μ.prob x - ν.prob x| else 0) +
      (∑ x : α, if x ∉ E then |μ.prob x - ν.prob x| else 0) = l1Dist μ ν := by
    rw [← Finset.sum_add_distrib]
    unfold l1Dist
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ E <;> simp [hx]
  linarith

/-- Product L1 subadditivity: `l1Dist (prodDist μ) (prodDist ν) ≤ ∑ i, l1Dist (μ i) (ν i)`. -/
lemma l1Dist_prodDist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (μ ν : ∀ i, FinDist (γ i)) :
    l1Dist (prodDist μ) (prodDist ν) ≤ ∑ i : ι, l1Dist (μ i) (ν i) := by
  have hind : ∀ s : Finset ι,
      (∑ z : ∀ i, γ i,
        (∏ i ∈ sᶜ, (μ i).prob (z i)) * |∏ i ∈ s, (μ i).prob (z i) - ∏ i ∈ s, (ν i).prob (z i)|) ≤
      ∑ i ∈ s, l1Dist (μ i) (ν i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      have hpt : ∀ z : ∀ i, γ i,
          (∏ i ∈ (insert j s)ᶜ, (μ i).prob (z i)) *
            |∏ i ∈ insert j s, (μ i).prob (z i) - ∏ i ∈ insert j s, (ν i).prob (z i)| ≤
          |(μ j).prob (z j) - (ν j).prob (z j)| * (∏ i ∈ Finset.univ.erase j, (μ i).prob (z i)) +
          (ν j).prob (z j) * (∏ i ∈ (insert j s)ᶜ, (μ i).prob (z i)) *
            |∏ i ∈ s, (μ i).prob (z i) - ∏ i ∈ s, (ν i).prob (z i)| := by
        intro z
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        set a := (μ j).prob (z j)
        set b := (ν j).prob (z j)
        set c := ∏ i ∈ s, (μ i).prob (z i)
        set d := ∏ i ∈ s, (ν i).prob (z i)
        set r := ∏ i ∈ (insert j s)ᶜ, (μ i).prob (z i)
        have hr_nn : 0 ≤ r := Finset.prod_nonneg fun i _ => (μ i).nonneg (z i)
        have hc_nn : 0 ≤ c := Finset.prod_nonneg fun i _ => (μ i).nonneg (z i)
        have hb_nn : 0 ≤ b := (ν j).nonneg (z j)
        have htri : |a * c - b * d| ≤ |a - b| * c + b * |c - d| := by
          have hdecomp : a * c - b * d = (a - b) * c + b * (c - d) := by ring
          rw [hdecomp]
          calc
            |(a - b) * c + b * (c - d)| ≤ |(a - b) * c| + |b * (c - d)| := abs_add_le _ _
            _ = |a - b| * |c| + |b| * |c - d| := by rw [abs_mul, abs_mul]
            _ = |a - b| * c + b * |c - d| := by rw [abs_of_nonneg hc_nn, abs_of_nonneg hb_nn]
        have hrc : r * c = ∏ i ∈ Finset.univ.erase j, (μ i).prob (z i) := by
          have hdisj : Disjoint (insert j s)ᶜ s := by
            rw [Finset.disjoint_left]
            intro i hi his
            have := Finset.mem_compl.1 hi
            exact this (Finset.mem_insert_of_mem his)
          have hunion : (insert j s)ᶜ ∪ s = Finset.univ.erase j := by
            ext i
            simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_insert, not_or,
              Finset.mem_erase, Finset.mem_univ, and_true]
            by_cases his : i ∈ s
            · exact ⟨fun _ => fun hij => hj (hij ▸ his), fun _ => Or.inr his⟩
            · exact ⟨fun h => h.elim And.left (fun h => absurd h his), fun hne => Or.inl ⟨hne, his⟩⟩
          dsimp [r, c]
          rw [← Finset.prod_union hdisj, hunion]
        calc
          r * |a * c - b * d| ≤ r * (|a - b| * c + b * |c - d|) :=
            mul_le_mul_of_nonneg_left htri hr_nn
          _ = |a - b| * (r * c) + b * r * |c - d| := by ring
          _ = |a - b| * (∏ i ∈ Finset.univ.erase j, (μ i).prob (z i)) + b * r * |c - d| := by
            rw [hrc]
      have hsum_split := (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z).trans_eq
        (Finset.sum_add_distrib)
      -- Evaluate first sum by splitting off coordinate `j`.
      have hsum1 :
          (∑ z : ∀ i, γ i,
            |(μ j).prob (z j) - (ν j).prob (z j)| * (∏ i ∈ Finset.univ.erase j, (μ i).prob (z i))) =
          l1Dist (μ j) (ν j) := by
        let e := (Equiv.piSplitAt j γ).symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ x : γ j,
            (∑ y : (∀ i : {i // i ≠ j}, γ i.1),
              |(μ j).prob (e (x, y) j) - (ν j).prob (e (x, y) j)| *
                ∏ i ∈ Finset.univ.erase j, (μ i).prob (e (x, y) i)) =
            |(μ j).prob x - (ν j).prob x| := by
          intro x
          have hterm : ∀ y : (∀ i : {i // i ≠ j}, γ i.1),
              |(μ j).prob (e (x, y) j) - (ν j).prob (e (x, y) j)| *
                (∏ i ∈ Finset.univ.erase j, (μ i).prob (e (x, y) i)) =
              |(μ j).prob x - (ν j).prob x| *
                (∏ i : {i // i ≠ j}, (μ i.1).prob (y i)) := by
            intro y
            have hej : e (x, y) j = x := by simp [e]
            rw [hej]
            congr 1
            rw [← Finset.prod_attach (Finset.univ.erase j)]
            refine Fintype.prod_equiv
              (Equiv.subtypeEquivRight fun i => by simp)
              _ _ fun i => ?_
            have hne : i.1 ≠ j := (Finset.mem_erase.1 i.2).1
            have hei : e (x, y) i.1 = y ⟨i.1, hne⟩ := by
              simp [e, Equiv.piSplitAt_symm_apply, hne]
            rw [hei]
            rfl
          simp_rw [hterm, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun (i : {i // i ≠ j}) (a : γ i.1) => (μ i.1).prob a)]
          have h1 : (∏ i : {i // i ≠ j}, ∑ a : γ i.1, (μ i.1).prob a) = 1 :=
            Finset.prod_eq_one fun i _ => (μ i.1).sum_eq_one
          rw [h1, mul_one]
        simp_rw [hinner]
        rfl
      -- Evaluate second sum: replace `(ν j).prob (z j)` by `(μ j).prob (z j)` since neither other factor reads `z j`.
      have hsum2 :
          (∑ z : ∀ i, γ i,
            (ν j).prob (z j) * (∏ i ∈ (insert j s)ᶜ, (μ i).prob (z i)) *
              |∏ i ∈ s, (μ i).prob (z i) - ∏ i ∈ s, (ν i).prob (z i)|) =
          (∑ z : ∀ i, γ i,
            (∏ i ∈ sᶜ, (μ i).prob (z i)) *
              |∏ i ∈ s, (μ i).prob (z i) - ∏ i ∈ s, (ν i).prob (z i)|) := by
        let e := (Equiv.piSplitAt j γ).symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hsc : sᶜ = insert j (insert j s)ᶜ := by
          ext i
          simp only [Finset.mem_compl, Finset.mem_insert, not_or]
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp [hij]
        have hjnot : j ∉ (insert j s)ᶜ := by simp
        let tailVal : ℝ :=
          (∏ i ∈ (insert j s)ᶜ, (μ i).prob (e (Classical.choice (μ j).nonempty, y) i)) *
          |∏ i ∈ s, (μ i).prob (e (Classical.choice (μ j).nonempty, y) i) -
            ∏ i ∈ s, (ν i).prob (e (Classical.choice (μ j).nonempty, y) i)|
        have hindep : ∀ x : γ j,
            (∏ i ∈ (insert j s)ᶜ, (μ i).prob (e (x, y) i)) *
              |∏ i ∈ s, (μ i).prob (e (x, y) i) - ∏ i ∈ s, (ν i).prob (e (x, y) i)| = tailVal := by
          intro x
          have h1 : ∀ i ∈ (insert j s)ᶜ, e (x, y) i = e (Classical.choice (μ j).nonempty, y) i := by
            intro i hi
            have hne : i ≠ j := fun h => hjnot (h ▸ hi)
            simp [e, Equiv.piSplitAt_symm_apply, hne]
          have h2 : ∀ i ∈ s, e (x, y) i = e (Classical.choice (μ j).nonempty, y) i := by
            intro i hi
            have hne : i ≠ j := fun h => hj (h ▸ hi)
            simp [e, Equiv.piSplitAt_symm_apply, hne]
          dsimp [tailVal]
          congr 1
          · exact Finset.prod_congr rfl fun i hi => by rw [h1 i hi]
          · congr 1
            exact congrArg₂ (· - ·)
              (Finset.prod_congr rfl fun i hi => by rw [h2 i hi])
              (Finset.prod_congr rfl fun i hi => by rw [h2 i hi])
        have hL : (∑ x : γ j, (ν j).prob (e (x, y) j) *
            (∏ i ∈ (insert j s)ᶜ, (μ i).prob (e (x, y) i)) *
              |∏ i ∈ s, (μ i).prob (e (x, y) i) - ∏ i ∈ s, (ν i).prob (e (x, y) i)|) = tailVal := by
          calc
            _ = ∑ x : γ j, (ν j).prob x * tailVal :=
              Finset.sum_congr rfl fun x _ => by
                have hej : e (x, y) j = x := by simp [e]
                rw [hej, mul_assoc, hindep x]
            _ = (∑ x : γ j, (ν j).prob x) * tailVal := (Finset.sum_mul _ _ _).symm
            _ = tailVal := by rw [(ν j).sum_eq_one, one_mul]
        have hR : (∑ x : γ j, (∏ i ∈ sᶜ, (μ i).prob (e (x, y) i)) *
            |∏ i ∈ s, (μ i).prob (e (x, y) i) - ∏ i ∈ s, (ν i).prob (e (x, y) i)|) = tailVal := by
          calc
            _ = ∑ x : γ j, (μ j).prob x * tailVal :=
              Finset.sum_congr rfl fun x _ => by
                have hej : e (x, y) j = x := by simp [e]
                rw [hsc, Finset.prod_insert hjnot, hej, mul_assoc, hindep x]
            _ = (∑ x : γ j, (μ j).prob x) * tailVal := (Finset.sum_mul _ _ _).symm
            _ = tailVal := by rw [(μ j).sum_eq_one, one_mul]
        rw [hL, hR]
      linarith
  have huniv := hind Finset.univ
  simp only [Finset.compl_univ, Finset.prod_empty, one_mul] at huniv
  exact huniv

/-- Pushforward of `prodDist` under coordinatewise maps `f i : α i → β i`. -/
lemma prodDist_map_coord_probOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (d : ∀ i, FinDist (α i)) (f : ∀ i, α i → β i) (A : Set (∀ i, β i)) :
    (prodDist (fun i => (d i).map (f i))).probOf A =
      (prodDist d).probOf {ω | (fun i => f i (ω i)) ∈ A} := by
  classical
  let F : (∀ i, α i) → (∀ i, β i) := fun ω i => f i (ω i)
  have hmap_eq : prodDist (fun i => (d i).map (f i)) = (prodDist d).map F := by
    cases h : prodDist (fun i => (d i).map (f i)) with
    | mk p1 _ _ =>
      cases h2 : (prodDist d).map F with
      | mk p2 _ _ =>
        congr 1
        funext z
        have hp1 : p1 z = ∏ i : ι, ∑ a ∈ Finset.univ.filter (fun a => f i a = z i), (d i).prob a := by
          have := congrFun (congrArg FinDist.prob h) z; simpa [prodDist, FinDist.map] using this.symm
        have hp2 : p2 z = ∑ ω ∈ Finset.univ.filter (fun ω => F ω = z), ∏ i : ι, (d i).prob (ω i) := by
          have := congrFun (congrArg FinDist.prob h2) z; simpa [prodDist, FinDist.map] using this.symm
        rw [hp1, hp2]
        have hpi : Fintype.piFinset (fun i => Finset.univ.filter (fun a => f i a = z i)) =
            Finset.univ.filter (fun ω : ∀ i, α i => F ω = z) := by
          ext ω
          simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and, F]
          exact ⟨fun h => funext h, fun h i => congrFun h i⟩
        let e : (∀ i, {a : α i // a ∈ Finset.univ.filter (fun a => f i a = z i)}) ≃
            {ω : ∀ i, α i // ω ∈ Fintype.piFinset (fun i => Finset.univ.filter (fun a => f i a = z i))} :=
          { toFun := fun g => ⟨fun i => (g i).1, Fintype.mem_piFinset.2 fun i => (g i).2⟩
            invFun := fun ω i => ⟨ω.1 i, Fintype.mem_piFinset.1 ω.2 i⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have h1 : (∑ g : ∀ i, {a : α i // a ∈ Finset.univ.filter (fun a => f i a = z i)},
            ∏ i : ι, (d i).prob (g i).1) =
            ∑ ω : {ω : ∀ i, α i // ω ∈ Fintype.piFinset (fun i => Finset.univ.filter (fun a => f i a = z i))},
              ∏ i : ι, (d i).prob (ω.1 i) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
        rw [← hpi, ← Finset.sum_coe_sort (Fintype.piFinset _), ← h1]
        have hLHS : (∏ i : ι, ∑ a ∈ Finset.univ.filter (fun a => f i a = z i), (d i).prob a) =
            ∏ i : ι, ∑ a : {a : α i // a ∈ Finset.univ.filter (fun a => f i a = z i)}, (d i).prob a.1 :=
          Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort _ (fun a => (d i).prob a)).symm
        rw [hLHS, Fintype.prod_sum]
  rw [hmap_eq, FinDist.map_probOf]
  rfl

/-- Two-projection decorrelation on any finite product space:
if `E₁` depends on `ω ↦ (fun i => g₁ i (ω i))` and `E₂` depends on `ω ↦ (fun i => g₂ i (ω i))`,
then `|Pr(E₁ ∩ E₂) - Pr(E₁) * Pr(E₂)| ≤ (1 / 2) * ∑ i, l1Dist (joint_i) (indep_i)`. -/
theorem prodDist_two_proj_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β₁ β₂ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β₁ i)] [∀ i, Fintype (β₂ i)]
    [∀ i, DecidableEq (β₁ i)] [∀ i, DecidableEq (β₂ i)]
    (d : ∀ i, FinDist (α i))
    (g₁ : ∀ i, α i → β₁ i) (g₂ : ∀ i, α i → β₂ i)
    (A₁ : Set (∀ i, β₁ i)) (A₂ : Set (∀ i, β₂ i)) :
    |(prodDist d).probOf ({ω | (fun i => g₁ i (ω i)) ∈ A₁} ∩ {ω | (fun i => g₂ i (ω i)) ∈ A₂}) -
      (prodDist d).probOf {ω | (fun i => g₁ i (ω i)) ∈ A₁} *
      (prodDist d).probOf {ω | (fun i => g₂ i (ω i)) ∈ A₂}| ≤
    (1 / 2 : ℝ) * ∑ i : ι,
      l1Dist ((d i).map (fun a => (g₁ i a, g₂ i a)))
        (((d i).map (g₁ i)).prod ((d i).map (g₂ i))) := by
  classical
  let P : FinDist (∀ i, β₁ i × β₂ i) := prodDist (fun i => (d i).map (fun a => (g₁ i a, g₂ i a)))
  let Q : FinDist (∀ i, β₁ i × β₂ i) := prodDist (fun i => ((d i).map (g₁ i)).prod ((d i).map (g₂ i)))
  let E : Set (∀ i, β₁ i × β₂ i) := {z | (fun i => (z i).1) ∈ A₁ ∧ (fun i => (z i).2) ∈ A₂}
  have hP : P.probOf E =
      (prodDist d).probOf ({ω | (fun i => g₁ i (ω i)) ∈ A₁} ∩ {ω | (fun i => g₂ i (ω i)) ∈ A₂}) := by
    exact prodDist_map_coord_probOf d (fun i a => (g₁ i a, g₂ i a)) E
  have hQ : Q.probOf E =
      (prodDist d).probOf {ω | (fun i => g₁ i (ω i)) ∈ A₁} *
      (prodDist d).probOf {ω | (fun i => g₂ i (ω i)) ∈ A₂} := by
    let e : ((∀ i, β₁ i) × (∀ i, β₂ i)) ≃ (∀ i, β₁ i × β₂ i) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let Q1 : FinDist (∀ i, β₁ i) := prodDist (fun i => (d i).map (g₁ i))
    let Q2 : FinDist (∀ i, β₂ i) := prodDist (fun i => (d i).map (g₂ i))
    have hQeq : Q = FinDist.mapEquiv e (Q1.prod Q2) := by
      cases hq : Q with
      | mk p1 _ _ =>
        cases hm : FinDist.mapEquiv e (Q1.prod Q2) with
        | mk p2 _ _ =>
          congr 1
          funext z
          have hp1 : p1 z = ∏ i : ι, ((d i).map (g₁ i)).prob (z i).1 * ((d i).map (g₂ i)).prob (z i).2 := by
            have := congrFun (congrArg FinDist.prob hq) z; simpa [Q, prodDist] using this.symm
          have hp2 : p2 z = (∏ i : ι, ((d i).map (g₁ i)).prob (z i).1) *
              (∏ i : ι, ((d i).map (g₂ i)).prob (z i).2) := by
            have := congrFun (congrArg FinDist.prob hm) z
            simpa [Q1, Q2, prodDist, FinDist.mapEquiv, FinDist.prod, e] using this.symm
          rw [hp1, hp2, Finset.prod_mul_distrib]
    rw [hQeq, FinDist.mapEquiv_probOf]
    have hpre : e ⁻¹' E = A₁ ×ˢ A₂ := by
      ext p; simp [E, e]
    rw [hpre, FinDist.prod_probOf_prod]
    rw [prodDist_map_coord_probOf d g₁ A₁, prodDist_map_coord_probOf d g₂ A₂]
  rw [← hP, ← hQ]
  exact (abs_probOf_sub_le_half_l1Dist P Q E).trans
    (mul_le_mul_of_nonneg_left (l1Dist_prodDist_le _ _) (by norm_num))

end ProductTV

section SingleCoordL1

variable {p : TCC4Params} (s : SiteSetup p)

/-- Project an ordinary-vertex offer onto a color subset `A`: keeps `some c` if `c ∈ A`, else `none`. -/
noncomputable def projOffer (A : Finset (Fin (p.mainN s.q)))
    (x : Option (Fin (p.mainN s.q) × Bool)) : Option (Fin (p.mainN s.q)) :=
  match x with
  | some (c, _) => if c ∈ A then some c else none
  | none => none

lemma rawOffer_eq_of_projOffer_eq {A : Finset (Fin (p.mainN s.q))} {c : Fin (p.mainN s.q)}
    (hc : c ∈ A) {x : Option (Fin (p.mainN s.q) × Bool)} :
    (Option.map Prod.fst x = some c) ↔ projOffer s A x = some c := by
  cases x with
  | none => simp [projOffer]
  | some cb =>
    rcases cb with ⟨c', b⟩
    by_cases hmem : c' ∈ A
    · simp [projOffer, hmem]
    · simp only [projOffer, hmem, ↓reduceIte, Option.map_some, Option.some.injEq, reduceCtorEq,
        iff_false]
      intro hEq
      exact hmem (hEq ▸ hc)

/-- Exact single-coordinate L1 bound for two projections `projOffer s A₁`, `projOffer s A₂`:
`l1Dist (joint) (indep) ≤ 4 * (|A₁ ∩ A₂| * β + (|A₁| * β) * (|A₂| * β))` where `β = γ / n`. -/
lemma single_coord_l1Dist_le (hd : 20 ≤ s.d) (u : OrdV s)
    (A₁ A₂ : Finset (Fin (p.mainN s.q))) :
    l1Dist
      ((vertexOfferDist s hd u).map (fun x => (projOffer s A₁ x, projOffer s A₂ x)))
      (((vertexOfferDist s hd u).map (projOffer s A₁)).prod
        ((vertexOfferDist s hd u).map (projOffer s A₂))) ≤
    4 * ((((A₁ ∩ A₂).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) +
      ((A₁.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) *
      ((A₂.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)))) := by
  classical
  set d := vertexOfferDist s hd u
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hβ_nn : 0 ≤ β := div_nonneg γ_pos.le hn_pos.le
  set p₁ : ℝ := (A₁.card : ℝ) * β
  set p₂ : ℝ := (A₂.card : ℝ) * β
  set p₁₂ : ℝ := ((A₁ ∩ A₂).card : ℝ) * β
  have hp1_nn : 0 ≤ p₁ := mul_nonneg (Nat.cast_nonneg _) hβ_nn
  have hp2_nn : 0 ≤ p₂ := mul_nonneg (Nat.cast_nonneg _) hβ_nn
  have hp12_nn : 0 ≤ p₁₂ := mul_nonneg (Nat.cast_nonneg _) hβ_nn
  have hp1_le : p₁ ≤ 1 := by
    have hcard : (A₁.card : ℝ) ≤ (p.mainN s.q : ℝ) := by
      exact_mod_cast (Finset.card_le_univ A₁).trans (by simp)
    calc
      p₁ ≤ (p.mainN s.q : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard hβ_nn
      _ = TCC4Params.γ := by field_simp [hn_pos.ne']
      _ ≤ 1 := γ_lt_one.le
  have hp2_le : p₂ ≤ 1 := by
    have hcard : (A₂.card : ℝ) ≤ (p.mainN s.q : ℝ) := by
      exact_mod_cast (Finset.card_le_univ A₂).trans (by simp)
    calc
      p₂ ≤ (p.mainN s.q : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard hβ_nn
      _ = TCC4Params.γ := by field_simp [hn_pos.ne']
      _ ≤ 1 := γ_lt_one.le
  -- Probability of raw color `c` under `d` is exactly `β`.
  have hraw_c : ∀ c : Fin (p.mainN s.q),
      d.probOf {x | Option.map Prod.fst x = some c} = β := by
    intro c
    have h1 := offerDist_probOf_rawOffer_eq s hd u c
    unfold offerDist at h1
    have h2 := prodDist_probOf_coord (vertexOfferDist s hd) u {x | Option.map Prod.fst x = some c}
    have hset : {ω : OfferSpace s | rawOffer s ω u = some c} =
        {ω : OfferSpace s | ω u ∈ {x | Option.map Prod.fst x = some c}} := rfl
    rw [hset] at h1
    exact h2.symm.trans h1
  -- Probability of raw color in a Finset `A` is `A.card * β`.
  have hraw_set : ∀ A : Finset (Fin (p.mainN s.q)),
      d.probOf {x | ∃ c ∈ A, Option.map Prod.fst x = some c} = (A.card : ℝ) * β := by
    intro A
    have h1 := offerDist_probOf_rawOffer_mem s hd u A
    unfold offerDist at h1
    have h2 := prodDist_probOf_coord (vertexOfferDist s hd) u
      {x | ∃ c ∈ A, Option.map Prod.fst x = some c}
    have hset : {ω : OfferSpace s | ∃ c ∈ A, rawOffer s ω u = some c} =
        {ω : OfferSpace s | ω u ∈ {x | ∃ c ∈ A, Option.map Prod.fst x = some c}} := rfl
    rw [hset] at h1
    exact h2.symm.trans h1
  -- Helper: `(d.map f).prob y = d.probOf {x | f x = y}`.
  have hmap_prob : ∀ {α' : Type} [Fintype α'] [DecidableEq α']
      (f : Option (Fin (p.mainN s.q) × Bool) → α') (y : α'),
      (d.map f).prob y = d.probOf {x | f x = y} := by
    intro α' _ _ f y
    dsimp only [FinDist.map, FinDist.probOf]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by simp
  -- Exact marginal probabilities of `d.map (projOffer s A)`.
  have hmarg_some : ∀ (A : Finset (Fin (p.mainN s.q))) (c : Fin (p.mainN s.q)),
      (d.map (projOffer s A)).prob (some c) = if c ∈ A then β else 0 := by
    intro A c
    rw [hmap_prob]
    by_cases hc : c ∈ A
    · simp only [hc, ↓reduceIte]
      have hEq : {x | projOffer s A x = some c} = {x | Option.map Prod.fst x = some c} := by
        ext x; exact (rawOffer_eq_of_projOffer_eq s hc).symm
      rw [hEq, hraw_c c]
    · simp only [hc, ↓reduceIte]
      have hEq : {x | projOffer s A x = some c} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases hm : c' ∈ A
          · simp only [projOffer, hm, ↓reduceIte, Option.some.injEq]
            intro hEq; exact hc (hEq ▸ hm)
          · simp [projOffer, hm]
      rw [hEq, FinDist.probOf_empty]
  have hmarg_none : ∀ (A : Finset (Fin (p.mainN s.q))),
      (d.map (projOffer s A)).prob none = 1 - (A.card : ℝ) * β := by
    intro A
    rw [hmap_prob]
    have hEq : {x | projOffer s A x = none} = ({x | ∃ c ∈ A, Option.map Prod.fst x = some c})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases x with
      | none => simp [projOffer]
      | some cb =>
        rcases cb with ⟨c', b⟩
        by_cases hm : c' ∈ A <;> simp [projOffer, hm]
    rw [hEq, FinDist.probOf_compl, hraw_set A]
  -- Exact joint probabilities of `d.map (fun x => (projOffer s A₁ x, projOffer s A₂ x))`.
  set μ := d.map (fun x => (projOffer s A₁ x, projOffer s A₂ x))
  set ν := (d.map (projOffer s A₁)).prod (d.map (projOffer s A₂))
  have hμ_nn : μ.prob (none, none) = 1 - p₁ - p₂ + p₁₂ := by
    dsimp [μ]
    rw [hmap_prob]
    have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (none, none)} =
        ({x | ∃ c ∈ A₁ ∪ A₂, Option.map Prod.fst x = some c})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Prod.mk.injEq]
      cases x with
      | none => simp [projOffer]
      | some cb =>
        rcases cb with ⟨c', b⟩
        by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂ <;> simp [projOffer, h1, h2]
    rw [hEq, FinDist.probOf_compl, hraw_set (A₁ ∪ A₂)]
    have hcard : ((A₁ ∪ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A₁ A₂
    have hcardβ : ((A₁ ∪ A₂).card : ℝ) * β + p₁₂ = p₁ + p₂ := by
      dsimp [p₁, p₂, p₁₂]
      rw [← add_mul, hcard, add_mul]
    linarith
  have hμ_sn : ∀ c₁ : Fin (p.mainN s.q),
      μ.prob (some c₁, none) = if c₁ ∈ A₁ ∧ c₁ ∉ A₂ then β else 0 := by
    intro c₁
    dsimp [μ]
    rw [hmap_prob]
    by_cases h : c₁ ∈ A₁ ∧ c₁ ∉ A₂
    · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (some c₁, none)} =
          {x | Option.map Prod.fst x = some c₁} := by
        ext x
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂
          · simp only [projOffer, h1, h2, ↓reduceIte, Option.some.injEq, reduceCtorEq, and_false,
              Option.map_some, false_iff]
            intro hEq; exact h.2 (hEq ▸ h2)
          · simp [projOffer, h1, h2]
          · simp only [projOffer, h1, h2, ↓reduceIte, reduceCtorEq, false_and, Option.map_some,
              Option.some.injEq, false_iff]
            intro hEq; exact h1 (hEq ▸ h.1)
          · simp only [projOffer, h1, h2, ↓reduceIte, reduceCtorEq, and_true, Option.map_some,
              Option.some.injEq, false_iff]
            intro hEq; exact h1 (hEq ▸ h.1)
      rw [hEq, hraw_c c₁]
    · simp only [h, ↓reduceIte]
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (some c₁, none)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂ <;> simp [projOffer, h1, h2]
          intro hEq; exact h ⟨hEq ▸ h1, hEq ▸ h2⟩
      rw [hEq, FinDist.probOf_empty]
  have hμ_ns : ∀ c₂ : Fin (p.mainN s.q),
      μ.prob (none, some c₂) = if c₂ ∈ A₂ ∧ c₂ ∉ A₁ then β else 0 := by
    intro c₂
    dsimp [μ]
    rw [hmap_prob]
    by_cases h : c₂ ∈ A₂ ∧ c₂ ∉ A₁
    · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (none, some c₂)} =
          {x | Option.map Prod.fst x = some c₂} := by
        ext x
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂
          · simp only [projOffer, h1, h2, ↓reduceIte, reduceCtorEq, false_and, Option.map_some,
              Option.some.injEq, false_iff]
            intro hEq; exact h.2 (hEq ▸ h1)
          · simp only [projOffer, h1, h2, ↓reduceIte, reduceCtorEq, and_false, Option.map_some,
              Option.some.injEq, false_iff]
            intro hEq; exact h2 (hEq ▸ h.1)
          · simp [projOffer, h1, h2]
          · simp only [projOffer, h1, h2, ↓reduceIte, reduceCtorEq, and_false, Option.map_some,
              Option.some.injEq, false_iff]
            intro hEq; exact h2 (hEq ▸ h.1)
      rw [hEq, hraw_c c₂]
    · simp only [h, ↓reduceIte]
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (none, some c₂)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂ <;> simp [projOffer, h1, h2]
          intro hEq; exact h ⟨hEq ▸ h2, hEq ▸ h1⟩
      rw [hEq, FinDist.probOf_empty]
  have hμ_ss : ∀ c₁ c₂ : Fin (p.mainN s.q),
      μ.prob (some c₁, some c₂) = if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0 := by
    intro c₁ c₂
    dsimp [μ]
    rw [hmap_prob]
    by_cases h : c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂
    · rcases h with ⟨rfl, hmem⟩
      simp only [hmem, and_self, ↓reduceIte]
      have h1m : c₁ ∈ A₁ := (Finset.mem_inter.1 hmem).1
      have h2m : c₁ ∈ A₂ := (Finset.mem_inter.1 hmem).2
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (some c₁, some c₁)} =
          {x | Option.map Prod.fst x = some c₁} := by
        ext x
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
        rw [← rawOffer_eq_of_projOffer_eq s h1m, ← rawOffer_eq_of_projOffer_eq s h2m, and_self]
      rw [hEq, hraw_c c₁]
    · simp only [h, ↓reduceIte]
      have hEq : {x | (projOffer s A₁ x, projOffer s A₂ x) = (some c₁, some c₂)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
        cases x with
        | none => simp [projOffer]
        | some cb =>
          rcases cb with ⟨c', b⟩
          by_cases h1 : c' ∈ A₁ <;> by_cases h2 : c' ∈ A₂ <;> simp [projOffer, h1, h2]
          rintro rfl rfl
          exact h ⟨rfl, Finset.mem_inter.2 ⟨h1, h2⟩⟩
      rw [hEq, FinDist.probOf_empty]
  -- Expand `l1Dist μ ν` into the 4 regions `(none, none)`, `(some, none)`, `(none, some)`, `(some, some)`.
  change l1Dist μ ν ≤ 4 * (p₁₂ + p₁ * p₂)
  unfold l1Dist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  -- Region 1: `(none, none)`.
  have hR1 : |μ.prob (none, none) - ν.prob (none, none)| ≤ p₁₂ + p₁ * p₂ := by
    have hν_nn : ν.prob (none, none) = (1 - p₁) * (1 - p₂) := by
      simp [ν, FinDist.prod_prob, hmarg_none, p₁, p₂]
    rw [hμ_nn, hν_nn]
    have hsub : 1 - p₁ - p₂ + p₁₂ - (1 - p₁) * (1 - p₂) = p₁₂ - p₁ * p₂ := by ring
    rw [hsub]
    calc
      |p₁₂ - p₁ * p₂| ≤ |p₁₂| + |p₁ * p₂| := abs_sub _ _
      _ = p₁₂ + p₁ * p₂ := by rw [abs_of_nonneg hp12_nn, abs_of_nonneg (mul_nonneg hp1_nn hp2_nn)]
  -- Region 2: `(some c₁, none)`.
  have hR2 : (∑ c₁ : Fin (p.mainN s.q), |μ.prob (some c₁, none) - ν.prob (some c₁, none)|) ≤
      p₁₂ + p₁ * p₂ := by
    have hpt : ∀ c₁ : Fin (p.mainN s.q),
        |μ.prob (some c₁, none) - ν.prob (some c₁, none)| ≤
          (if c₁ ∈ A₁ ∩ A₂ then β else 0) + (if c₁ ∈ A₁ then β * p₂ else 0) := by
      intro c₁
      rw [hμ_sn c₁]
      have hν : ν.prob (some c₁, none) = (if c₁ ∈ A₁ then β else 0) * (1 - p₂) := by
        simp [ν, FinDist.prod_prob, hmarg_some, hmarg_none, p₂]
      rw [hν]
      by_cases h1 : c₁ ∈ A₁ <;> by_cases h2 : c₁ ∈ A₂
      · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, zero_sub, abs_neg,
          Finset.mem_inter, and_self]
        rw [abs_of_nonneg (mul_nonneg hβ_nn (by linarith))]
        nlinarith
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_inter, and_false,
          zero_add]
        have hsub : β - β * (1 - p₂) = β * p₂ := by ring
        rw [hsub, abs_of_nonneg (mul_nonneg hβ_nn hp2_nn)]
      · simp [h1, h2]
      · simp [h1, h2]
    calc
      (∑ c₁ : Fin (p.mainN s.q), |μ.prob (some c₁, none) - ν.prob (some c₁, none)|) ≤
          ∑ c₁ : Fin (p.mainN s.q),
            ((if c₁ ∈ A₁ ∩ A₂ then β else 0) + (if c₁ ∈ A₁ then β * p₂ else 0)) :=
        Finset.sum_le_sum fun c₁ _ => hpt c₁
      _ = (∑ c₁ : Fin (p.mainN s.q), if c₁ ∈ A₁ ∩ A₂ then β else 0) +
          (∑ c₁ : Fin (p.mainN s.q), if c₁ ∈ A₁ then β * p₂ else 0) := Finset.sum_add_distrib
      _ = p₁₂ + p₁ * p₂ := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : (Finset.univ.filter fun c₁ : Fin (p.mainN s.q) => c₁ ∈ A₁ ∩ A₂) = A₁ ∩ A₂ := by
          ext c; simp
        have hf2 : (Finset.univ.filter fun c₁ : Fin (p.mainN s.q) => c₁ ∈ A₁) = A₁ := by
          ext c; simp
        rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        dsimp [p₁₂, p₁]; ring
  -- Region 3: `(none, some c₂)`.
  have hR3 : (∑ c₂ : Fin (p.mainN s.q), |μ.prob (none, some c₂) - ν.prob (none, some c₂)|) ≤
      p₁₂ + p₁ * p₂ := by
    have hpt : ∀ c₂ : Fin (p.mainN s.q),
        |μ.prob (none, some c₂) - ν.prob (none, some c₂)| ≤
          (if c₂ ∈ A₁ ∩ A₂ then β else 0) + (if c₂ ∈ A₂ then p₁ * β else 0) := by
      intro c₂
      rw [hμ_ns c₂]
      have hν : ν.prob (none, some c₂) = (1 - p₁) * (if c₂ ∈ A₂ then β else 0) := by
        simp [ν, FinDist.prod_prob, hmarg_some, hmarg_none, p₁]
      rw [hν]
      by_cases h1 : c₂ ∈ A₁ <;> by_cases h2 : c₂ ∈ A₂
      · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, zero_sub, abs_neg,
          Finset.mem_inter, and_self]
        rw [abs_of_nonneg (mul_nonneg (by linarith) hβ_nn)]
        nlinarith
      · simp [h1, h2]
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, Finset.mem_inter, false_and,
          zero_add]
        have hsub : β - (1 - p₁) * β = p₁ * β := by ring
        rw [hsub, abs_of_nonneg (mul_nonneg hp1_nn hβ_nn)]
      · simp [h1, h2]
    calc
      (∑ c₂ : Fin (p.mainN s.q), |μ.prob (none, some c₂) - ν.prob (none, some c₂)|) ≤
          ∑ c₂ : Fin (p.mainN s.q),
            ((if c₂ ∈ A₁ ∩ A₂ then β else 0) + (if c₂ ∈ A₂ then p₁ * β else 0)) :=
        Finset.sum_le_sum fun c₂ _ => hpt c₂
      _ = (∑ c₂ : Fin (p.mainN s.q), if c₂ ∈ A₁ ∩ A₂ then β else 0) +
          (∑ c₂ : Fin (p.mainN s.q), if c₂ ∈ A₂ then p₁ * β else 0) := Finset.sum_add_distrib
      _ = p₁₂ + p₁ * p₂ := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : (Finset.univ.filter fun c₂ : Fin (p.mainN s.q) => c₂ ∈ A₁ ∩ A₂) = A₁ ∩ A₂ := by
          ext c; simp
        have hf2 : (Finset.univ.filter fun c₂ : Fin (p.mainN s.q) => c₂ ∈ A₂) = A₂ := by
          ext c; simp
        rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        dsimp [p₁₂, p₂]; ring
  -- Region 4: `(some c₁, some c₂)`.
  have hR4 : (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
        |μ.prob (some c₁, some c₂) - ν.prob (some c₁, some c₂)|) ≤
      p₁₂ + p₁ * p₂ := by
    have hpt : ∀ c₁ c₂ : Fin (p.mainN s.q),
        |μ.prob (some c₁, some c₂) - ν.prob (some c₁, some c₂)| ≤
          (if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) +
          (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0) := by
      intro c₁ c₂
      rw [hμ_ss c₁ c₂]
      have hν : ν.prob (some c₁, some c₂) =
          (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0) := by
        simp [ν, FinDist.prod_prob, hmarg_some]
      rw [hν]
      have ha_nn : 0 ≤ (if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) := by split_ifs <;> linarith
      have hb_nn : 0 ≤ (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0) := by
        split_ifs <;> positivity
      calc
        |(if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) -
            (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0)| ≤
          |(if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0)| +
          |(if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0)| := abs_sub _ _
        _ = (if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) +
            (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0) := by
          rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    calc
      (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
          |μ.prob (some c₁, some c₂) - ν.prob (some c₁, some c₂)|) ≤
        ∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
          ((if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) +
            (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0)) :=
        Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => hpt c₁ c₂
      _ = (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
            if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) +
          (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
            (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0)) := by
        simp_rw [Finset.sum_add_distrib]
      _ = p₁₂ + p₁ * p₂ := by
        have hdiag : (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
            if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) = p₁₂ := by
          have hinner : ∀ c₁ : Fin (p.mainN s.q),
              (∑ c₂ : Fin (p.mainN s.q), if c₁ = c₂ ∧ c₁ ∈ A₁ ∩ A₂ then β else 0) =
              if c₁ ∈ A₁ ∩ A₂ then β else 0 := by
            intro c₁
            rw [Finset.sum_eq_single c₁]
            · simp
            · intro c₂ _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ c₁) h
          simp_rw [hinner]
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter fun c₁ : Fin (p.mainN s.q) => c₁ ∈ A₁ ∩ A₂) = A₁ ∩ A₂ := by
            ext c; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
        have hprod : (∑ c₁ : Fin (p.mainN s.q), ∑ c₂ : Fin (p.mainN s.q),
            (if c₁ ∈ A₁ then β else 0) * (if c₂ ∈ A₂ then β else 0)) = p₁ * p₂ := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
          have hf1 : (∑ c₁ : Fin (p.mainN s.q), if c₁ ∈ A₁ then β else 0) = p₁ := by
            rw [← Finset.sum_filter]
            have hf : (Finset.univ.filter fun c₁ : Fin (p.mainN s.q) => c₁ ∈ A₁) = A₁ := by
              ext c; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]
          have hf2 : (∑ c₂ : Fin (p.mainN s.q), if c₂ ∈ A₂ then β else 0) = p₂ := by
            rw [← Finset.sum_filter]
            have hf : (Finset.univ.filter fun c₂ : Fin (p.mainN s.q) => c₂ ∈ A₂) = A₂ := by
              ext c; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]
          rw [hf1, hf2]
        rw [hdiag, hprod]
  -- Combine all 4 regions (note `sum_option` puts `none` first, then `∑ c, some c`).
  rw [Finset.sum_add_distrib]
  linarith

/-- Specialization of `prodDist_two_proj_cov_le` to `offerDist` and color-set projections `A₁, A₂`:
if `E₁` depends on `ω` only via `z ↦ projOffer s (A₁ z) (ω z)` and `E₂` only via
`z ↦ projOffer s (A₂ z) (ω z)`, then
`|Pr(E₁ ∩ E₂) - Pr(E₁) * Pr(E₂)| ≤ 2 * ∑ z, (|A₁ z ∩ A₂ z| * β + |A₁ z| * |A₂ z| * β^2)`. -/
theorem offerDist_two_proj_cov_le (hd : 20 ≤ s.d)
    (A₁ A₂ : OrdV s → Finset (Fin (p.mainN s.q)))
    (E₁ E₂ : Set (OfferSpace s))
    (hE₁ : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₁ z) (ω₁ z) = projOffer s (A₁ z) (ω₂ z)) →
      (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁))
    (hE₂ : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₂ z) (ω₁ z) = projOffer s (A₂ z) (ω₂ z)) →
      (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂)) :
    |(offerDist s hd).probOf (E₁ ∩ E₂) - (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤
    2 * ∑ z : OrdV s,
      ((((A₁ z ∩ A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) +
        ((A₁ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) *
        (((A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)))) := by
  classical
  let g₁ : ∀ z : OrdV s, Option (Fin (p.mainN s.q) × Bool) → Option (Fin (p.mainN s.q)) :=
    fun z => projOffer s (A₁ z)
  let g₂ : ∀ z : OrdV s, Option (Fin (p.mainN s.q) × Bool) → Option (Fin (p.mainN s.q)) :=
    fun z => projOffer s (A₂ z)
  let B₁ : Set (OrdV s → Option (Fin (p.mainN s.q))) :=
    {y | ∃ ω : OfferSpace s, (fun z => g₁ z (ω z)) = y ∧ ω ∈ E₁}
  let B₂ : Set (OrdV s → Option (Fin (p.mainN s.q))) :=
    {y | ∃ ω : OfferSpace s, (fun z => g₂ z (ω z)) = y ∧ ω ∈ E₂}
  have hE₁_eq : E₁ = {ω : OfferSpace s | (fun z => g₁ z (ω z)) ∈ B₁} := by
    ext ω
    constructor
    · intro h; exact ⟨ω, rfl, h⟩
    · rintro ⟨ω', hEq, hmem⟩
      exact (hE₁ ω' ω fun z => congrFun hEq z).1 hmem
  have hE₂_eq : E₂ = {ω : OfferSpace s | (fun z => g₂ z (ω z)) ∈ B₂} := by
    ext ω
    constructor
    · intro h; exact ⟨ω, rfl, h⟩
    · rintro ⟨ω', hEq, hmem⟩
      exact (hE₂ ω' ω fun z => congrFun hEq z).1 hmem
  rw [hE₁_eq, hE₂_eq]
  unfold offerDist
  have hmain := prodDist_two_proj_cov_le (vertexOfferDist s hd) g₁ g₂ B₁ B₂
  refine hmain.trans ?_
  calc
    (1 / 2 : ℝ) * ∑ z : OrdV s,
        l1Dist ((vertexOfferDist s hd z).map (fun a => (g₁ z a, g₂ z a)))
          (((vertexOfferDist s hd z).map (g₁ z)).prod ((vertexOfferDist s hd z).map (g₂ z))) ≤
      (1 / 2 : ℝ) * ∑ z : OrdV s,
        4 * ((((A₁ z ∩ A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) +
          ((A₁ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) *
          (((A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => single_coord_l1Dist_le s hd z (A₁ z) (A₂ z))
        (by norm_num)
    _ = 2 * ∑ z : OrdV s,
        ((((A₁ z ∩ A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))) +
          ((A₁ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) *
          (((A₂ z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)))) := by
      rw [← Finset.mul_sum]; ring

end SingleCoordL1

section Bonferroni

/-- Alternating Bonferroni partial sum `∑_{r = 1}^L (-1)^(r-1) C(m, r)`. -/
def bonfSum (L m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (r - 1) * (m.choose r : ℝ)

lemma one_sub_bonfSum_succ (L m : ℕ) :
    1 - bonfSum L (m + 1) = (-1 : ℝ) ^ L * (m.choose L : ℝ) := by
  induction L with
  | zero =>
    unfold bonfSum
    simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
    unfold bonfSum at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    have hpas : ((m + 1).choose (L + 1) : ℝ) = (m.choose L : ℝ) + (m.choose (L + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m L
    have hsub : L + 1 - 1 = L := by omega
    rw [hsub, hpas, pow_succ]
    linarith

lemma bonfSum_even_le_ind (k m : ℕ) :
    bonfSum (2 * k) m ≤ if 0 < m then (1 : ℝ) else 0 := by
  cases m with
  | zero =>
    have h0 : bonfSum (2 * k) 0 = 0 := by
      unfold bonfSum
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
      simp
    simp [h0]
  | succ m' =>
    simp only [Nat.succ_pos, ↓reduceIte]
    have h := one_sub_bonfSum_succ (2 * k) m'
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul] at h
    have hnn : (0 : ℝ) ≤ (m'.choose (2 * k) : ℝ) := Nat.cast_nonneg _
    linarith

lemma ind_le_bonfSum_odd (k m : ℕ) :
    (if 0 < m then (1 : ℝ) else 0) ≤ bonfSum (2 * k + 1) m := by
  cases m with
  | zero =>
    have h0 : bonfSum (2 * k + 1) 0 = 0 := by
      unfold bonfSum
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
      simp
    simp [h0]
  | succ m' =>
    simp only [Nat.succ_pos, ↓reduceIte]
    have h := one_sub_bonfSum_succ (2 * k + 1) m'
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at h
    have hnn : (0 : ℝ) ≤ (m'.choose (2 * k + 1) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Bonferroni covariance bound for `B = ⋃_{u ∈ U} F u` and any event `H`:
`|Cov(H, B)| ≤ ∑_{r=1}^{2k} ∑_{|T|=r} |Cov(H, ⋂_{u ∈ T} F u)| + 2 * ∑_{|T|=2k+1} Pr(⋂_{u ∈ T} F u)`. -/
lemma abs_cov_biUnion_le_bonferroni {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : FinDist Ω) (U : Finset ι) (F : ι → Set Ω) (H : Set Ω) (k : ℕ) :
    |μ.probOf (H ∩ ⋃ u ∈ U, F u) - μ.probOf H * μ.probOf (⋃ u ∈ U, F u)| ≤
    (∑ r ∈ Finset.Icc 1 (2 * k),
      ∑ T ∈ U.powersetCard r,
        |μ.probOf (H ∩ ⋂ u ∈ T, F u) - μ.probOf H * μ.probOf (⋂ u ∈ T, F u)|) +
    2 * ∑ T ∈ U.powersetCard (2 * k + 1), μ.probOf (⋂ u ∈ T, F u) := by
  classical
  -- Express `C(m(ω), r) = ∑_{T ∈ powersetCard r U} 1_{⋂_{u ∈ T} F u}(ω)`.
  have hchoose_eq : ∀ (ω : Ω) (r : ℕ),
      (((U.filter fun u => ω ∈ F u).card.choose r : ℕ) : ℝ) =
        ∑ T ∈ U.powersetCard r, FinDist.ind (⋂ u ∈ T, F u) ω := by
    intro ω r
    have hfilt : (U.filter fun u => ω ∈ F u).powersetCard r =
        (U.powersetCard r).filter fun T => ω ∈ ⋂ u ∈ T, F u := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Set.mem_iInter]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun u hu => (Finset.mem_filter.1 (hsub hu)).1, hcard⟩,
          fun u hu => (Finset.mem_filter.1 (hsub hu)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hall⟩
        exact ⟨fun u hu => Finset.mem_filter.2 ⟨hsub hu, hall u hu⟩, hcard⟩
    rw [← Finset.card_powersetCard, hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : ω ∈ ⋂ u ∈ T, F u <;> simp [FinDist.ind, h]
  have hind_union : ∀ ω : Ω,
      FinDist.ind (⋃ u ∈ U, F u) ω =
        if 0 < (U.filter fun u => ω ∈ F u).card then (1 : ℝ) else 0 := by
    intro ω
    by_cases h : ω ∈ ⋃ u ∈ U, F u
    · rw [FinDist.ind_apply_mem h]
      rcases Set.mem_iUnion₂.1 h with ⟨u, hu, hFu⟩
      have hpos : 0 < (U.filter fun u => ω ∈ F u).card :=
        Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hFu⟩⟩
      simp [hpos]
    · rw [FinDist.ind_apply_notMem h]
      have hemp : (U.filter fun u => ω ∈ F u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu hFu
        exact h (Set.mem_biUnion hu hFu)
      simp [hemp]
  let S : ℕ → Set Ω → ℝ := fun r A => ∑ T ∈ U.powersetCard r, μ.probOf (A ∩ ⋂ u ∈ T, F u)
  have hS_mono : ∀ r, S r H ≤ S r Set.univ := fun r =>
    Finset.sum_le_sum fun T _ => μ.probOf_mono (fun ω h => ⟨trivial, h.2⟩)
  have hS_nn : ∀ r A, 0 ≤ S r A := fun r A =>
    Finset.sum_nonneg fun T _ => μ.probOf_nonneg _
  have hbonf_bounds : ∀ A : Set Ω,
      (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r A) ≤ μ.probOf (A ∩ ⋃ u ∈ U, F u) ∧
      μ.probOf (A ∩ ⋃ u ∈ U, F u) ≤
        (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r A) + S (2 * k + 1) A := by
    intro A
    have hexp_bonf : ∀ L : ℕ,
        μ.expect (fun ω => FinDist.ind A ω * bonfSum L (U.filter fun u => ω ∈ F u).card) =
          ∑ r ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (r - 1) * S r A := by
      intro L
      have hfun : (fun ω => FinDist.ind A ω * bonfSum L (U.filter fun u => ω ∈ F u).card) =
          fun ω => ∑ r ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (r - 1) *
            ∑ T ∈ U.powersetCard r, FinDist.ind (A ∩ ⋂ u ∈ T, F u) ω := by
        funext ω
        unfold bonfSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hchoose_eq ω r]
        rw [show FinDist.ind A ω * ((-1 : ℝ) ^ (r - 1) * ∑ T ∈ U.powersetCard r, FinDist.ind (⋂ u ∈ T, F u) ω) =
            (-1 : ℝ) ^ (r - 1) * (FinDist.ind A ω * ∑ T ∈ U.powersetCard r, FinDist.ind (⋂ u ∈ T, F u) ω) by ring]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun T _ => (FinDist.ind_inter A (⋂ u ∈ T, F u) ω).symm
      rw [hfun, FinDist.expect_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [FinDist.expect_const_mul, FinDist.expect_sum]
      congr 1
      refine Finset.sum_congr rfl fun T _ => FinDist.expect_ind μ _
    have hlo : (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r A) ≤
        μ.probOf (A ∩ ⋃ u ∈ U, F u) := by
      rw [← hexp_bonf (2 * k), ← FinDist.expect_ind]
      refine μ.expect_mono fun ω => ?_
      rw [FinDist.ind_inter, hind_union]
      exact mul_le_mul_of_nonneg_left (bonfSum_even_le_ind k _) (FinDist.ind_nonneg _ _)
    have hhi : μ.probOf (A ∩ ⋃ u ∈ U, F u) ≤
        (∑ r ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (r - 1) * S r A) := by
      rw [← hexp_bonf (2 * k + 1), ← FinDist.expect_ind]
      refine μ.expect_mono fun ω => ?_
      rw [FinDist.ind_inter, hind_union]
      exact mul_le_mul_of_nonneg_left (ind_le_bonfSum_odd k _) (FinDist.ind_nonneg _ _)
    have hsplit : (∑ r ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ (r - 1) * S r A) =
        (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r A) + S (2 * k + 1) A := by
      have hIcc : Finset.Icc 1 (2 * k + 1) = insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hpow : (-1 : ℝ) ^ (2 * k + 1 - 1) = 1 := by
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub, pow_mul]; norm_num
      rw [hpow, one_mul, add_comm]
    rw [hsplit] at hhi
    exact ⟨hlo, hhi⟩
  have hH := hbonf_bounds H
  have hU := hbonf_bounds Set.univ
  rw [Set.univ_inter] at hU
  have hpH_nn : 0 ≤ μ.probOf H := μ.probOf_nonneg H
  have hpH_le : μ.probOf H ≤ 1 := μ.probOf_le_one H
  have hS_univ : ∀ r, S r Set.univ = ∑ T ∈ U.powersetCard r, μ.probOf (⋂ u ∈ T, F u) := by
    intro r
    refine Finset.sum_congr rfl fun T _ => by rw [Set.univ_inter]
  have hdiff_sum :
      |(∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r H) -
        μ.probOf H * (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r Set.univ)| ≤
      ∑ r ∈ Finset.Icc 1 (2 * k),
        ∑ T ∈ U.powersetCard r,
          |μ.probOf (H ∩ ⋂ u ∈ T, F u) - μ.probOf H * μ.probOf (⋂ u ∈ T, F u)| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have hfac : (-1 : ℝ) ^ (r - 1) * S r H - μ.probOf H * ((-1 : ℝ) ^ (r - 1) * S r Set.univ) =
        (-1 : ℝ) ^ (r - 1) * (S r H - μ.probOf H * S r Set.univ) := by ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hS_univ r]
    dsimp [S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hrem_le : S (2 * k + 1) H + μ.probOf H * S (2 * k + 1) Set.univ ≤
      2 * ∑ T ∈ U.powersetCard (2 * k + 1), μ.probOf (⋂ u ∈ T, F u) := by
    have h1 := hS_mono (2 * k + 1)
    have h2 := hS_nn (2 * k + 1) Set.univ
    rw [← hS_univ (2 * k + 1)]
    nlinarith
  have hupper : μ.probOf (H ∩ ⋃ u ∈ U, F u) - μ.probOf H * μ.probOf (⋃ u ∈ U, F u) ≤
      ((∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r H) -
        μ.probOf H * (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r Set.univ)) +
      S (2 * k + 1) H := by
    have h3 : μ.probOf H * (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r Set.univ) ≤
        μ.probOf H * μ.probOf (⋃ u ∈ U, F u) :=
      mul_le_mul_of_nonneg_left hU.1 hpH_nn
    linarith [hH.2]
  have hlower :
      ((∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r H) -
        μ.probOf H * (∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r Set.univ)) -
      μ.probOf H * S (2 * k + 1) Set.univ ≤
      μ.probOf (H ∩ ⋃ u ∈ U, F u) - μ.probOf H * μ.probOf (⋃ u ∈ U, F u) := by
    have h3 : μ.probOf H * μ.probOf (⋃ u ∈ U, F u) ≤
        μ.probOf H * ((∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (r - 1) * S r Set.univ) +
          S (2 * k + 1) Set.univ) :=
      mul_le_mul_of_nonneg_left hU.2 hpH_nn
    linarith [hH.1]
  have hS1_nn := hS_nn (2 * k + 1) H
  have hS2_nn : 0 ≤ μ.probOf H * S (2 * k + 1) Set.univ := mul_nonneg hpH_nn (hS_nn _ _)
  rw [abs_le]
  have hdm := abs_le.1 hdiff_sum
  constructor <;> linarith

end Bonferroni

section PilotDecorrelationBounds

variable {p : TCC4Params} (s : SiteSetup p)

open Classical in
/-- Set of vertices queried by `prefixOK s u c` (independent of `c`). -/
noncomputable def prefSupport (u : OrdV s) : Finset (OrdV s) :=
  Finset.univ.filter fun z : OrdV s =>
    ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧
      isNontinyLight s i u ∧ isNontinyLight s i z ∧ precedes s i z u

lemma card_prefSupport_le (hd : 20 ≤ s.d) (u : OrdV s) :
    ((prefSupport s u).card : ℝ) ≤ (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
  let Bu : Finset (Fin s.numBlocks) :=
    Finset.univ.filter fun i => tinyThresh s ≤ s.blockWeight i (.inl u)
  let Vi : Fin s.numBlocks → Finset (OrdV s) := fun i =>
    Finset.univ.filter fun z : OrdV s => tinyThresh s ≤ s.blockWeight i (.inl z)
  have hsub : prefSupport s u ⊆ Bu.biUnion Vi := by
    intro z hz
    rcases (Finset.mem_filter.1 hz).2 with ⟨i, _, hiu, hiz, _⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hiu.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ z, hiz.1⟩⟩
  have hcard_le : (prefSupport s u).card ≤ ∑ i ∈ Bu, (Vi i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hBu : (Bu.card : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 := by
    have h1 := card_blocks_weight_ge_le s u htin
    have hinv : 1 / tinyThresh s = (Real.log (s.q : ℝ)) ^ 2 := by
      unfold tinyThresh; rw [one_div, inv_inv]
    rwa [hinv] at h1
  have hVi : ∀ i : Fin s.numBlocks, ((Vi i).card : ℝ) ≤ (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    intro i
    have h1 := card_ord_weight_ge_le s i htin
    have hcut : s.cutRatio i ≤ p.K := s.hcut_le i
    have hK : p.K < 1 := K_lt_one p
    have hq_nn : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ (Real.log (s.q : ℝ)) ^ 2 := sq_nonneg _
    have hinv : s.cutRatio i * (s.q : ℝ) / tinyThresh s =
        s.cutRatio i * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      unfold tinyThresh; rw [div_inv_eq_mul]
    rw [hinv] at h1
    have h2 : s.cutRatio i * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 ≤
        1 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcut.trans hK.le) hq_nn) hlog_nn
    linarith
  have hcast : ((prefSupport s u).card : ℝ) ≤ ∑ i ∈ Bu, ((Vi i).card : ℝ) := by
    exact_mod_cast hcard_le
  calc
    ((prefSupport s u).card : ℝ) ≤ ∑ i ∈ Bu, ((Vi i).card : ℝ) := hcast
    _ ≤ ∑ _i ∈ Bu, (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun i _ => hVi i
    _ = (Bu.card : ℝ) * ((s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (s.q : ℝ)) ^ 2 * ((s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hBu (by positivity)
    _ = (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by ring

/-- Helper: `realHit` decomposes as a pairwise-disjoint union over colors `h` with a sender to `w`. -/
lemma offerDist_probOf_realHit_inter_eq_sum (hd : 20 ≤ s.d) (w : Fin s.N) (B : Set (OfferSpace s)) :
    let Hw : Finset (Fin (p.mainN s.q)) :=
      Finset.univ.filter fun h => ∃ y : OrdV s, s.targetHead y h = .inl w
    (offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) =
      ∑ h ∈ Hw, (offerDist s hd).probOf
        ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) := by
  classical
  intro Hw
  have hU : {ω : OfferSpace s | realHit s ω w} ∩ B =
      ⋃ h ∈ Hw, ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Hw, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, h, hf, ht⟩, hB⟩
      exact ⟨h, ⟨y, ht⟩, ⟨y, ht, (fPilot_eq_some_iff s ω y h).1 hf⟩, hB⟩
    · rintro ⟨h, _, ⟨y, ht, hr⟩, hB⟩
      exact ⟨⟨y, h, (fPilot_eq_some_iff s ω y h).2 hr, ht⟩, hB⟩
  have hdisj : (Hw : Set (Fin (p.mainN s.q))).PairwiseDisjoint
      (fun h => {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) := by
    intro h₁ _ h₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨⟨y₁, ht₁, hr₁⟩, _⟩ ⟨⟨y₂, ht₂, hr₂⟩, _⟩
    have hf₁ := (fPilot_eq_some_iff s ω y₁ h₁).2 hr₁
    have hf₂ := (fPilot_eq_some_iff s ω y₂ h₂).2 hr₂
    have hyEq : y₁ = y₂ := fPilot_at_most_one_send s ω hf₁ hf₂ ht₁ ht₂
    subst hyEq
    exact hne (Option.some.inj (hf₁.symm.trans hf₂))
  rw [hU]
  -- Pairwise-disjoint biUnion probability equals sum.
  have hdisj_sum : ∀ (S : Finset (Fin (p.mainN s.q))),
      (S : Set (Fin (p.mainN s.q))).PairwiseDisjoint
        (fun h => {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) →
      (offerDist s hd).probOf
        (⋃ h ∈ S, ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B)) =
      ∑ h ∈ S, (offerDist s hd).probOf
        ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert h₀ H' hh₀ ih =>
      intro hdj
      rw [Finset.sum_insert hh₀]
      have hsplit : (⋃ h ∈ insert h₀ H',
          ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B)) =
        ({ω | ∃ y : OrdV s, s.targetHead y h₀ = .inl w ∧ retains s y h₀ ω} ∩ B) ∪
        (⋃ h ∈ H', ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B)) := by
        ext ω; simp
      rw [hsplit]
      have hd_head : Disjoint
          ({ω | ∃ y : OrdV s, s.targetHead y h₀ = .inl w ∧ retains s y h₀ ω} ∩ B)
          (⋃ h ∈ H', ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B)) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        rcases Set.mem_iUnion₂.1 h2 with ⟨h, hh, hm⟩
        have hne : h₀ ≠ h := fun hEq => hh₀ (hEq ▸ hh)
        exact Set.disjoint_left.1
          (hdj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hh) hne) h1 hm
      rw [FinDist.probOf_union_eq_of_disjoint _ hd_head]
      congr 1
      exact ih (hdj.subset fun h hh => Finset.mem_insert_of_mem hh)
  exact hdisj_sum Hw hdisj

/-- Core single-pair covariance bound between `retains s y h` and `preRetains s u c'`
when `y ≠ u`, `h ≠ c'`, `c' ∉ forbiddenColors s y h u`, `h ∉ forbiddenColors s u c' y`,
and `s.targetHead y h = .inl w`. -/
lemma abs_cov_retains_preRetains_noncolliding (hd : 20 ≤ s.d)
    {w : Fin s.N} {y u : OrdV s} {h c' : Fin (p.mainN s.q)}
    (hyw : s.targetHead y h = .inl w)
    (hyu : y ≠ u) (hhc : h ≠ c')
    (hforb1 : c' ∉ forbiddenColors s y h u)
    (hforb2 : h ∉ forbiddenColors s u c' y) :
    |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) -
      (offerDist s hd).probOf {ω | retains s y h ω} *
      (offerDist s hd).probOf {ω | preRetains s u c' ω}| ≤
    12 * (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ 3 := by
  classical
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hβ_nn : 0 ≤ β := div_nonneg γ_pos.le hn_pos.le
  -- Modified configurations dropping `{y, u}` from the rest events.
  let blankYU : OfferSpace s → OfferSpace s := fun ω z => if z = y ∨ z = u then none else ω z
  let E₁ : Set (OfferSpace s) := {ω | escapes s y h (blankYU ω) ∧ prefixOK s y h (blankYU ω)}
  let E₂ : Set (OfferSpace s) := {ω | escapes s u c' (blankYU ω)}
  let Srest : Finset (OrdV s) := (Finset.univ.erase y).erase u
  -- Helper: agreement on `Srest` implies equal `blankYU`.
  have hblank_eq : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z ∈ Srest, ω₁ z = ω₂ z) → blankYU ω₁ = blankYU ω₂ := by
    intro ω₁ ω₂ hEq
    funext z
    dsimp [blankYU]
    split_ifs with hz
    · rfl
    · push Not at hz
      exact hEq z (Finset.mem_erase.2 ⟨hz.2, Finset.mem_erase.2 ⟨hz.1, Finset.mem_univ z⟩⟩)
  have hdep_E₁ : EventDependsOn E₁ Srest := by
    intro ω₁ ω₂ hEq; simp [E₁, hblank_eq ω₁ ω₂ hEq]
  have hdep_E₂ : EventDependsOn E₂ Srest := by
    intro ω₁ ω₂ hEq; simp [E₂, hblank_eq ω₁ ω₂ hEq]
  have hdep_y : EventDependsOn {ω : OfferSpace s | ω y = some (h, true)} {y} := by
    intro ω₁ ω₂ hEq; simp [hEq y (Finset.mem_singleton_self y)]
  have hdep_u : EventDependsOn {ω : OfferSpace s | ω u = some (c', true)} {u} := by
    intro ω₁ ω₂ hEq; simp [hEq u (Finset.mem_singleton_self u)]
  -- Exact joint identity: when `ω y = some (h, true)` and `ω u = some (c', true)`,
  -- `(escapes y h ∧ prefixOK y h)` iff `E₁`, and `escapes u c'` iff `E₂`.
  have hjoint_eq :
      ({ω : OfferSpace s | retains s y h ω} ∩ {ω | preRetains s u c' ω}) =
      {ω | ω y = some (h, true)} ∩ ({ω | ω u = some (c', true)} ∩ (E₁ ∩ E₂)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, retains, preRetains, E₁, E₂]
    constructor
    · rintro ⟨⟨⟨hy, hesc1⟩, hpref1⟩, ⟨hu, hesc2⟩⟩
      refine ⟨hy, hu, ⟨?_, ?_⟩, ?_⟩
      · intro z hzy c0 hc0
        dsimp [rawOffer, blankYU]
        split_ifs with hzu
        · simp
        · exact hesc1 z hzy c0 hc0
      · intro i hcut hfail
        apply hpref1 i hcut
        refine ⟨hfail.1, lt_of_lt_of_le hfail.2 ?_⟩
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun v _ _ => s.hweight_nonneg i (.inl v))
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, hv.2.1, ?_⟩
        have hraw := hv.2.2
        dsimp [rawOffer, blankYU] at hraw
        split_ifs at hraw with hvyu
        · simp at hraw
        · exact hraw
      · intro z hzu c0 hc0
        dsimp [rawOffer, blankYU]
        split_ifs with hzy
        · simp
        · exact hesc2 z hzu c0 hc0
    · rintro ⟨hy, hu, ⟨hesc1, hpref1⟩, hesc2⟩
      refine ⟨⟨⟨hy, ?_⟩, ?_⟩, ⟨hu, ?_⟩⟩
      · intro z hzy c0 hc0
        by_cases hzu : z = u
        · subst hzu
          simp only [rawOffer, hu, Option.map_some, ne_eq, Option.some.injEq]
          intro hEq; exact hforb1 (hEq ▸ hc0)
        · have h1 := hesc1 z hzy c0 hc0
          simpa [rawOffer, blankYU, hzy, hzu] using h1
      · intro i hcut hfail
        apply hpref1 i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hvy : v ≠ y := fun hv => precedes_irrefl s i y (hv ▸ hprec)
        by_cases hvu : v = u
        · subst hvu
          simp [rawOffer, blankYU, hu, hhc.symm]
        · simp [rawOffer, blankYU, hvy, hvu]
      · intro z hzu c0 hc0
        by_cases hzy : z = y
        · subst hzy
          simp only [rawOffer, hy, Option.map_some, ne_eq, Option.some.injEq]
          intro hEq; exact hforb2 (hEq ▸ hc0)
        · have h1 := hesc2 z hzu c0 hc0
          simpa [rawOffer, blankYU, hzy, hzu] using h1
  -- Factor joint probability.
  set qy : ℝ := (offerDist s hd).probOf {ω | ω y = some (h, true)}
  set qu : ℝ := (offerDist s hd).probOf {ω | ω u = some (c', true)}
  have hqy_le : qy ≤ β := by
    dsimp [qy]; rw [offerDist_probOf_some_true s hd y h]
    have htl := (thinProb_bounds s hd y h).2.le
    nlinarith
  have hqu_le : qu ≤ β := by
    dsimp [qu]; rw [offerDist_probOf_some_true s hd u c']
    have htl := (thinProb_bounds s hd u c').2.le
    nlinarith
  have hqy_nn : 0 ≤ qy := (offerDist s hd).probOf_nonneg _
  have hqu_nn : 0 ≤ qu := (offerDist s hd).probOf_nonneg _
  have hdisj_u_rest : Disjoint ({u} : Finset (OrdV s)) Srest :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase u _)
  have hdisj_y_urest : Disjoint ({y} : Finset (OrdV s)) ({u} ∪ Srest) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
    push Not
    exact ⟨hyu, fun hm => (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1 rfl⟩
  have hjoint_prob :
      (offerDist s hd).probOf ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) =
        qy * qu * (offerDist s hd).probOf (E₁ ∩ E₂) := by
    rw [hjoint_eq]
    unfold offerDist
    have hdep_12 : EventDependsOn (E₁ ∩ E₂) Srest := by
      have h1 := eventDependsOn_inter hdep_E₁ hdep_E₂
      rwa [Finset.union_idempotent] at h1
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_y
      (eventDependsOn_inter hdep_u hdep_12) hdisj_y_urest]
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_u hdep_12 hdisj_u_rest]
    dsimp [qy, qu, offerDist]; ring
  -- Compare `Pr(retains y h)` with `qy * Pr(E₁)`: differs only if `rawOffer ω u ∈ forbiddenColors y h u ∪ {h}`.
  have hdiff1 : |(offerDist s hd).probOf {ω | retains s y h ω} - qy * (offerDist s hd).probOf E₁| ≤
      qy * (3 * β) := by
    have hfac1 : qy * (offerDist s hd).probOf E₁ =
        (offerDist s hd).probOf ({ω | ω y = some (h, true)} ∩ E₁) := by
      unfold offerDist
      have hdisj : Disjoint ({y} : Finset (OrdV s)) Srest :=
        Finset.disjoint_singleton_left.2 (fun hm => (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1 rfl)
      exact (prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_y hdep_E₁ hdisj).symm
    rw [hfac1]
    have hsub : {ω | retains s y h ω} ⊆ {ω | ω y = some (h, true)} ∩ E₁ := by
      rintro ω ⟨⟨hy, hesc⟩, hpref⟩
      refine ⟨hy, ?_, ?_⟩
      · intro z hzy c0 hc0
        dsimp [rawOffer, blankYU]
        split_ifs
        · simp
        · exact hesc z hzy c0 hc0
      · intro i hcut hfail
        apply hpref i hcut
        refine ⟨hfail.1, lt_of_lt_of_le hfail.2 ?_⟩
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun v _ _ => s.hweight_nonneg i (.inl v))
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨hv.1, hv.2.1, ?_⟩
        have hraw := hv.2.2
        dsimp [rawOffer, blankYU] at hraw
        split_ifs at hraw with hvyu
        · simp at hraw
        · exact hraw
    have hsd : ({ω | ω y = some (h, true)} ∩ E₁) \ {ω | retains s y h ω} ⊆
        {ω | ω y = some (h, true)} ∩
          {ω | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0} := by
      rintro ω ⟨⟨hy, hesc, hpref⟩, hnot⟩
      refine ⟨hy, ?_⟩
      by_contra hnone
      change ¬ ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0 at hnone
      push Not at hnone
      apply hnot
      refine ⟨⟨hy, ?_⟩, ?_⟩
      · intro z hzy c0 hc0
        by_cases hzu : z = u
        · subst hzu; exact hnone c0 (Finset.mem_insert_of_mem hc0)
        · simpa [rawOffer, blankYU, hzy, hzu] using hesc z hzy c0 hc0
      · intro i hcut hfail
        apply hpref i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hvy : v ≠ y := fun hv => precedes_irrefl s i y (hv ▸ hprec)
        by_cases hvu : v = u
        · subst v
          have hne : rawOffer s ω u ≠ some h := hnone h (Finset.mem_insert_self _ _)
          have hblank : (rawOffer s (blankYU ω) u = some h) ↔ False := by
            simp [rawOffer, blankYU]
          rw [hblank]; simp [hne]
        · simp [rawOffer, blankYU, hvy, hvu]
    have hle : (offerDist s hd).probOf {ω | retains s y h ω} ≤
        (offerDist s hd).probOf ({ω | ω y = some (h, true)} ∩ E₁) :=
      (offerDist s hd).probOf_mono hsub
    have hgap : (offerDist s hd).probOf ({ω | ω y = some (h, true)} ∩ E₁) -
        (offerDist s hd).probOf {ω | retains s y h ω} =
        (offerDist s hd).probOf (({ω | ω y = some (h, true)} ∩ E₁) \ {ω | retains s y h ω}) := by
      have hi : ({ω | ω y = some (h, true)} ∩ E₁) ∩ {ω | retains s y h ω} =
          {ω | retains s y h ω} := Set.inter_eq_right.2 hsub
      have h1 := (offerDist s hd).probOf_sdiff ({ω | ω y = some (h, true)} ∩ E₁) {ω | retains s y h ω}
      rw [hi] at h1; linarith
    rw [abs_of_nonpos (by linarith), neg_sub, hgap]
    refine ((offerDist s hd).probOf_mono hsd).trans ?_
    have hdep_fu : EventDependsOn
        {ω : OfferSpace s | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0} {u} := by
      intro ω₁ ω₂ hEq; simp [rawOffer, hEq u (Finset.mem_singleton_self u)]
    unfold offerDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_y hdep_fu (Finset.disjoint_singleton.2 hyu)]
    change qy * (offerDist s hd).probOf _ ≤ qy * (3 * β)
    rw [offerDist_probOf_rawOffer_mem s hd u (insert h (forbiddenColors s y h u))]
    have hcard : ((insert h (forbiddenColors s y h u)).card : ℝ) ≤ 3 := by
      have h1 : (insert h (forbiddenColors s y h u)).card ≤ (forbiddenColors s y h u).card + 1 :=
        Finset.card_insert_le _ _
      have h2 := card_forbiddenColors_le_two s y h u
      exact_mod_cast (by omega : (insert h (forbiddenColors s y h u)).card ≤ 3)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hβ_nn) hqy_nn
  -- Compare `Pr(preRetains u c')` with `qu * Pr(E₂)`: differs only if `rawOffer ω y ∈ forbiddenColors u c' y`.
  have hdiff2 : |(offerDist s hd).probOf {ω | preRetains s u c' ω} - qu * (offerDist s hd).probOf E₂| ≤
      qu * (2 * β) := by
    have hfac2 : qu * (offerDist s hd).probOf E₂ =
        (offerDist s hd).probOf ({ω | ω u = some (c', true)} ∩ E₂) := by
      unfold offerDist
      exact (prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_u hdep_E₂ hdisj_u_rest).symm
    rw [hfac2]
    have hsub : {ω | preRetains s u c' ω} ⊆ {ω | ω u = some (c', true)} ∩ E₂ := by
      rintro ω ⟨hu, hesc⟩
      refine ⟨hu, fun z hzu c0 hc0 => ?_⟩
      dsimp [rawOffer, blankYU]
      split_ifs
      · simp
      · exact hesc z hzu c0 hc0
    have hsd : ({ω | ω u = some (c', true)} ∩ E₂) \ {ω | preRetains s u c' ω} ⊆
        {ω | ω u = some (c', true)} ∩
          {ω | ∃ c0 ∈ forbiddenColors s u c' y, rawOffer s ω y = some c0} := by
      rintro ω ⟨⟨hu, hesc⟩, hnot⟩
      refine ⟨hu, ?_⟩
      by_contra hnone
      change ¬ ∃ c0 ∈ forbiddenColors s u c' y, rawOffer s ω y = some c0 at hnone
      push Not at hnone
      apply hnot
      refine ⟨hu, fun z hzu c0 hc0 => ?_⟩
      by_cases hzy : z = y
      · subst hzy; exact hnone c0 hc0
      · simpa [rawOffer, blankYU, hzy, hzu] using hesc z hzu c0 hc0
    have hle : (offerDist s hd).probOf {ω | preRetains s u c' ω} ≤
        (offerDist s hd).probOf ({ω | ω u = some (c', true)} ∩ E₂) :=
      (offerDist s hd).probOf_mono hsub
    have hgap : (offerDist s hd).probOf ({ω | ω u = some (c', true)} ∩ E₂) -
        (offerDist s hd).probOf {ω | preRetains s u c' ω} =
        (offerDist s hd).probOf (({ω | ω u = some (c', true)} ∩ E₂) \ {ω | preRetains s u c' ω}) := by
      have hi : ({ω | ω u = some (c', true)} ∩ E₂) ∩ {ω | preRetains s u c' ω} =
          {ω | preRetains s u c' ω} := Set.inter_eq_right.2 hsub
      have h1 := (offerDist s hd).probOf_sdiff ({ω | ω u = some (c', true)} ∩ E₂) {ω | preRetains s u c' ω}
      rw [hi] at h1; linarith
    rw [abs_of_nonpos (by linarith), neg_sub, hgap]
    refine ((offerDist s hd).probOf_mono hsd).trans ?_
    have hdep_fy : EventDependsOn
        {ω : OfferSpace s | ∃ c0 ∈ forbiddenColors s u c' y, rawOffer s ω y = some c0} {y} := by
      intro ω₁ ω₂ hEq; simp [rawOffer, hEq y (Finset.mem_singleton_self y)]
    unfold offerDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_u hdep_fy (Finset.disjoint_singleton.2 hyu.symm)]
    change qu * (offerDist s hd).probOf _ ≤ qu * (2 * β)
    rw [offerDist_probOf_rawOffer_mem s hd y (forbiddenColors s u c' y)]
    have hcard : ((forbiddenColors s u c' y).card : ℝ) ≤ 2 := by
      exact_mod_cast card_forbiddenColors_le_two s u c' y
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hβ_nn) hqu_nn
  -- Apply `offerDist_two_proj_cov_le` to `E₁` and `E₂`.
  let A₁ : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    if z = y ∨ z = u then ∅ else insert h (forbiddenColors s y h z)
  let A₂ : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    if z = y ∨ z = u then ∅ else forbiddenColors s u c' z
  have hE₁_proj : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₁ z) (ω₁ z) = projOffer s (A₁ z) (ω₂ z)) →
      (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁) := by
    intro ω₁ ω₂ hEq
    simp only [Set.mem_ofPred_eq, E₁]
    refine and_congr ?_ ?_
    · refine forall₂_congr fun z hzy => forall₂_congr fun c0 hc0 => ?_
      by_cases hzu : z = u
      · simp [rawOffer, blankYU, hzu]
      · have hnot : ¬ (z = y ∨ z = u) := by push Not; exact ⟨hzy, hzu⟩
        have hc0A : c0 ∈ A₁ z := by
          dsimp [A₁]; simp only [hnot, ↓reduceIte]; exact Finset.mem_insert_of_mem hc0
        have hiff : (rawOffer s ω₁ z = some c0) ↔ (rawOffer s ω₂ z = some c0) := by
          dsimp [rawOffer]
          rw [rawOffer_eq_of_projOffer_eq s hc0A, rawOffer_eq_of_projOffer_eq s hc0A, hEq z]
        simpa [rawOffer, blankYU, hnot] using not_congr hiff
    · refine forall₂_congr fun i _ => not_congr (and_congr_right fun _ => ?_)
      have hfilt :
          (Finset.univ.filter fun v : OrdV s =>
            isNontinyLight s i v ∧ precedes s i v y ∧ rawOffer s (blankYU ω₁) v = some h) =
          (Finset.univ.filter fun v : OrdV s =>
            isNontinyLight s i v ∧ precedes s i v y ∧ rawOffer s (blankYU ω₂) v = some h) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hvy : v ≠ y := fun hv => precedes_irrefl s i y (hv ▸ hprec)
        by_cases hvu : v = u
        · simp [rawOffer, blankYU, hvu]
        · have hnot : ¬ (v = y ∨ v = u) := by push Not; exact ⟨hvy, hvu⟩
          have hhA : h ∈ A₁ v := by
            dsimp [A₁]; simp only [hnot, ↓reduceIte]; exact Finset.mem_insert_self _ _
          have hiff : (rawOffer s ω₁ v = some h) ↔ (rawOffer s ω₂ v = some h) := by
            dsimp [rawOffer]
            rw [rawOffer_eq_of_projOffer_eq s hhA, rawOffer_eq_of_projOffer_eq s hhA, hEq v]
          simpa [rawOffer, blankYU, hnot] using hiff
      rw [hfilt]
  have hE₂_proj : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₂ z) (ω₁ z) = projOffer s (A₂ z) (ω₂ z)) →
      (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂) := by
    intro ω₁ ω₂ hEq
    simp only [Set.mem_ofPred_eq, E₂]
    refine forall₂_congr fun z hzu => forall₂_congr fun c0 hc0 => ?_
    by_cases hzy : z = y
    · simp [rawOffer, blankYU, hzy]
    · have hnot : ¬ (z = y ∨ z = u) := by push Not; exact ⟨hzy, hzu⟩
      have hc0A : c0 ∈ A₂ z := by dsimp [A₂]; simp only [hnot, ↓reduceIte]; exact hc0
      have hiff : (rawOffer s ω₁ z = some c0) ↔ (rawOffer s ω₂ z = some c0) := by
        dsimp [rawOffer]
        rw [rawOffer_eq_of_projOffer_eq s hc0A, rawOffer_eq_of_projOffer_eq s hc0A, hEq z]
      simpa [rawOffer, blankYU, hnot] using not_congr hiff
  -- Bound `∑ z, (A₁ z ∩ A₂ z).card ≤ 2`.
  have hinter_sum : (∑ z : OrdV s, (A₁ z ∩ A₂ z).card) ≤ 2 := by
    let P1 : Finset (OrdV s) := Finset.univ.filter fun z =>
      ∃ w' : Fin s.N, s.targetHead u c' = .inl w' ∧ s.targetHead z h = .inl w'
    let P2 : Finset (OrdV s) := Finset.univ.filter fun z =>
      s.targetHead z c' = .inl w
    have hP1 : P1.card ≤ 1 := by
      refine Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ => ?_
      rcases (Finset.mem_filter.1 hz₁).2 with ⟨w₁, hu1, hz1⟩
      rcases (Finset.mem_filter.1 hz₂).2 with ⟨w₂, hu2, hz2⟩
      have hwEq : w₁ = w₂ := Sum.inl.inj (hu1.symm.trans hu2)
      exact targetHead_injective_tail s h (hz1.trans (hwEq ▸ hz2.symm))
    have hP2 : P2.card ≤ 1 := by
      refine Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ =>
        targetHead_injective_tail s c'
          ((Finset.mem_filter.1 hz₁).2.trans (Finset.mem_filter.1 hz₂).2.symm)
    have hpt : ∀ z : OrdV s, (A₁ z ∩ A₂ z).card ≤
        (if z ∈ P1 then 1 else 0) + (if z ∈ P2 then 1 else 0) := by
      intro z
      have hsub : A₁ z ∩ A₂ z ⊆ (if z ∈ P1 then ({h} : Finset _) else ∅) ∪
          (if z ∈ P2 then ({c'} : Finset _) else ∅) := by
        intro c0 hc0
        rcases Finset.mem_inter.1 hc0 with ⟨h1, h2⟩
        dsimp [A₁, A₂] at h1 h2
        split_ifs at h1 h2 with hzyu
        · simp at h1
        · have hf2 := (Finset.mem_filter.1 h2).2
          rcases Finset.mem_insert.1 h1 with rfl | hf1mem
          · refine Finset.mem_union_left _ ?_
            rcases hf2 with ⟨_, heq⟩ | ⟨w', hu', hz'⟩
            · exact absurd heq hhc
            · have hzP1 : z ∈ P1 := Finset.mem_filter.2 ⟨Finset.mem_univ z, ⟨w', hu', hz'⟩⟩
              simp [hzP1]
          · have hf1 := (Finset.mem_filter.1 hf1mem).2
            rcases hf1 with ⟨_, rfl⟩ | ⟨w1, hy1, hz1⟩
            · refine Finset.mem_union_left _ ?_
              rcases hf2 with ⟨_, heq⟩ | ⟨w', hu', hz'⟩
              · exact absurd heq hhc
              · have hzP1 : z ∈ P1 := Finset.mem_filter.2 ⟨Finset.mem_univ z, ⟨w', hu', hz'⟩⟩
                simp [hzP1]
            · have hw1 : w1 = w := Sum.inl.inj (hy1.symm.trans hyw)
              subst w1
              rcases hf2 with ⟨_, rfl⟩ | ⟨w', hu', hz'⟩
              · refine Finset.mem_union_right _ ?_
                have hzP2 : z ∈ P2 := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz1⟩
                simp [hzP2]
              · have hw' : w' = w := Sum.inl.inj (hz'.symm.trans hz1)
                subst w'
                exact absurd
                  (Finset.mem_filter.2 ⟨Finset.mem_univ h, Or.inr ⟨w, hu', hyw⟩⟩)
                  hforb2
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have ha : (if z ∈ P1 then ({h} : Finset (Fin (p.mainN s.q))) else ∅).card =
          if z ∈ P1 then 1 else 0 := by split_ifs <;> simp
      have hb : (if z ∈ P2 then ({c'} : Finset (Fin (p.mainN s.q))) else ∅).card =
          if z ∈ P2 then 1 else 0 := by split_ifs <;> simp
      omega
    calc
      ∑ z : OrdV s, (A₁ z ∩ A₂ z).card ≤
          ∑ z : OrdV s, ((if z ∈ P1 then 1 else 0) + (if z ∈ P2 then 1 else 0)) :=
        Finset.sum_le_sum fun z _ => hpt z
      _ = P1.card + P2.card := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      _ ≤ 2 := by omega
  -- Bound `∑ z, |A₁ z| * |A₂ z| * β² ≤ 12 * γ * β`.
  have hprod_sum : (∑ z : OrdV s, ((A₁ z).card : ℝ) * β * (((A₂ z).card : ℝ) * β)) ≤ 12 * TCC4Params.γ * β := by
    have hA1 : ∀ z : OrdV s, ((A₁ z).card : ℝ) ≤ 3 := by
      intro z
      dsimp [A₁]
      split_ifs
      · simp
      · have h1 := Finset.card_insert_le h (forbiddenColors s y h z)
        have h2 := card_forbiddenColors_le_two s y h z
        exact_mod_cast (by omega : (insert h (forbiddenColors s y h z)).card ≤ 3)
    have hA2_sum : (∑ z : OrdV s, ((A₂ z).card : ℝ)) ≤ 2 * (s.d : ℝ) := by
      have hle : ∑ z : OrdV s, (A₂ z).card ≤ ∑ z ∈ Finset.univ.erase u, (forbiddenColors s u c' z).card := by
        have h1 : (∑ z : OrdV s, (A₂ z).card) = ∑ z ∈ Finset.univ.erase u, (A₂ z).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp [A₂]
        rw [h1]
        refine Finset.sum_le_sum fun z _ => ?_
        dsimp [A₂]
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
      exact_mod_cast hle.trans (sum_card_forbiddenColors_le s u c')
    have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (d_div_mainN_le_Dstar p s.hq_lo).trans (Dstar_lt_two p).le
    calc
      (∑ z : OrdV s, ((A₁ z).card : ℝ) * β * (((A₂ z).card : ℝ) * β)) ≤
          ∑ z : OrdV s, (3 * β) * (((A₂ z).card : ℝ) * β) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA1 z) hβ_nn) (by positivity)
      _ = (3 * β) * ((∑ z : OrdV s, ((A₂ z).card : ℝ)) * β) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (3 * β) * ((2 * (s.d : ℝ)) * β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2_sum hβ_nn) (by positivity)
      _ = 6 * ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ * β := by dsimp [β]; ring
      _ ≤ 6 * 2 * TCC4Params.γ * β := by
        have := γ_pos; nlinarith [mul_nonneg γ_pos.le hβ_nn]
      _ = 12 * TCC4Params.γ * β := by ring
  have htv : |(offerDist s hd).probOf (E₁ ∩ E₂) -
      (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤ 5 * β := by
    have h1 := offerDist_two_proj_cov_le s hd A₁ A₂ E₁ E₂ hE₁_proj hE₂_proj
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have hi_r : (∑ z : OrdV s, ((A₁ z ∩ A₂ z).card : ℝ)) ≤ 2 := by exact_mod_cast hinter_sum
    have hγ_le : 12 * TCC4Params.γ ≤ (1 : ℝ) / 2 := by rw [γ_eq]; norm_num
    calc
      |(offerDist s hd).probOf (E₁ ∩ E₂) - (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤
        2 * ((∑ z : OrdV s, ((A₁ z ∩ A₂ z).card : ℝ)) * β +
          ∑ z : OrdV s, ((A₁ z).card : ℝ) * β * (((A₂ z).card : ℝ) * β)) := h1
      _ ≤ 2 * (2 * β + 12 * TCC4Params.γ * β) := by
        have h2 := mul_le_mul_of_nonneg_right hi_r hβ_nn
        linarith
      _ ≤ 5 * β := by nlinarith
  -- Combine `hjoint_prob`, `hdiff1`, `hdiff2`, and `htv`.
  set P1 := (offerDist s hd).probOf {ω | retains s y h ω}
  set P2 := (offerDist s hd).probOf {ω | preRetains s u c' ω}
  set Q1 := qy * (offerDist s hd).probOf E₁
  set Q2 := qu * (offerDist s hd).probOf E₂
  have hP2_le : P2 ≤ qu :=
    (offerDist s hd).probOf_mono (fun ω h => h.1)
  have hQ1_le : Q1 ≤ qy := by
    dsimp [Q1]
    have := (offerDist s hd).probOf_le_one E₁
    nlinarith
  have htri : |qy * qu * (offerDist s hd).probOf (E₁ ∩ E₂) - P1 * P2| ≤
      qy * qu * |(offerDist s hd).probOf (E₁ ∩ E₂) -
        (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| +
      |Q1 - P1| * P2 + Q1 * |Q2 - P2| := by
    have hdecomp : qy * qu * (offerDist s hd).probOf (E₁ ∩ E₂) - P1 * P2 =
        qy * qu * ((offerDist s hd).probOf (E₁ ∩ E₂) -
          (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
        (Q1 - P1) * P2 + Q1 * (Q2 - P2) := by
      dsimp [Q1, Q2]; ring
    rw [hdecomp]
    calc
      |qy * qu * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
          (Q1 - P1) * P2 + Q1 * (Q2 - P2)| ≤
        |qy * qu * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
          (Q1 - P1) * P2| + |Q1 * (Q2 - P2)| := abs_add_le _ _
      _ ≤ |qy * qu * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂)| +
          |(Q1 - P1) * P2| + |Q1 * (Q2 - P2)| := add_le_add (abs_add_le _ _) le_rfl
      _ = qy * qu * |(offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| +
          |Q1 - P1| * P2 + Q1 * |Q2 - P2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hqy_nn, abs_of_nonneg hqu_nn,
          abs_of_nonneg ((offerDist s hd).probOf_nonneg _),
          abs_of_nonneg (mul_nonneg hqy_nn ((offerDist s hd).probOf_nonneg _))]
  rw [hjoint_prob]
  have h1 : qy * qu * |(offerDist s hd).probOf (E₁ ∩ E₂) -
      (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤ β ^ 2 * (5 * β) := by
    have hqyqu : qy * qu ≤ β ^ 2 := by nlinarith
    exact mul_le_mul hqyqu htv (abs_nonneg _) (sq_nonneg β)
  have h2 : |Q1 - P1| * P2 ≤ β ^ 2 * (3 * β) := by
    rw [abs_sub_comm]
    have ha : |P1 - Q1| ≤ β * (3 * β) := hdiff1.trans (mul_le_mul_of_nonneg_right hqy_le (by positivity))
    have hb : P2 ≤ β := hP2_le.trans hqu_le
    calc
      |P1 - Q1| * P2 ≤ (β * (3 * β)) * β := mul_le_mul ha hb ((offerDist s hd).probOf_nonneg _) (by positivity)
      _ = β ^ 2 * (3 * β) := by ring
  have h3 : Q1 * |Q2 - P2| ≤ β ^ 2 * (2 * β) := by
    rw [abs_sub_comm]
    have ha : Q1 ≤ β := hQ1_le.trans hqy_le
    have hb : |P2 - Q2| ≤ β * (2 * β) := hdiff2.trans (mul_le_mul_of_nonneg_right hqu_le (by positivity))
    calc
      Q1 * |P2 - Q2| ≤ β * (β * (2 * β)) := mul_le_mul ha hb (abs_nonneg _) hβ_nn
      _ = β ^ 2 * (2 * β) := by ring
  have hsum_le : β ^ 2 * (5 * β) + β ^ 2 * (3 * β) + β ^ 2 * (2 * β) ≤ 12 * β ^ 3 := by
    have : 0 ≤ β ^ 3 := pow_nonneg hβ_nn 3
    linarith [show β ^ 2 * (5 * β) + β ^ 2 * (3 * β) + β ^ 2 * (2 * β) = 10 * β ^ 3 by ring]
  exact htri.trans (by linarith)

/-- **Quantitative Lemma 4.1 (Case 2 — `inVrem`)**:
`|Cov(realHit w, inVrem u)| ≤ 20 / n`. -/
theorem cov_realHit_inVrem_le (hd : 20 ≤ s.d) (w : Fin s.N) (u : OrdV s) :
    |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | inVrem s ω u}) -
      (offerDist s hd).probOf {ω | realHit s ω w} *
      (offerDist s hd).probOf {ω | inVrem s ω u}| ≤
    20 / (p.mainN s.q : ℝ) := by
  classical
  -- Complement `inVrem u`: `|Cov(A, Bᶜ)| = |Cov(A, B)|`.
  let B : Set (OfferSpace s) := {ω | ¬ inVrem s ω u}
  have hcompl_cov :
      |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | inVrem s ω u}) -
        (offerDist s hd).probOf {ω | realHit s ω w} *
        (offerDist s hd).probOf {ω | inVrem s ω u}| =
      |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) -
        (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf B| := by
    have h1 : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | inVrem s ω u}) +
        (offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) =
        (offerDist s hd).probOf {ω | realHit s ω w} := by
      have hsd : {ω | realHit s ω w} \ {ω | inVrem s ω u} = {ω | realHit s ω w} ∩ B := rfl
      rw [← hsd]
      exact (offerDist s hd).probOf_inter_add_sdiff _ _
    have h2 : (offerDist s hd).probOf {ω | inVrem s ω u} + (offerDist s hd).probOf B = 1 :=
      (offerDist s hd).probOf_add_compl _
    have hneg : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | inVrem s ω u}) -
        (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf {ω | inVrem s ω u} =
        -((offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) -
          (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf B) := by
      have ha := eq_sub_of_add_eq h1
      have hb := eq_sub_of_add_eq h2
      rw [ha, hb]; ring
    rw [hneg, abs_neg]
  rw [hcompl_cov]
  -- Expand `realHit w` over `Hw`.
  let Hw : Finset (Fin (p.mainN s.q)) :=
    Finset.univ.filter fun h => ∃ y : OrdV s, s.targetHead y h = .inl w
  have hreal_B : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) =
      ∑ h ∈ Hw, (offerDist s hd).probOf
        ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) := by
    refine (offerDist_probOf_realHit_inter_eq_sum s hd w B).trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext h; simp [Hw]
  have hrw_eq : (offerDist s hd).probOf {ω | realHit s ω w} =
      ∑ h ∈ Hw, (offerDist s hd).probOf
        {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} := by
    rw [← Set.inter_univ {ω | realHit s ω w}]
    refine (offerDist_probOf_realHit_inter_eq_sum s hd w Set.univ).trans (Finset.sum_congr ?_ fun _ _ => by rw [Set.inter_univ])
    ext h; simp [Hw]
  rw [hreal_B, hrw_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hβ_nn : 0 ≤ β := div_nonneg γ_pos.le hn_pos.le
  -- Split `Hw` into `s.targetHead u h = .inl w` (at most 1 color `h`) vs `y ≠ u`.
  have hterm : ∀ h ∈ Hw,
      |(offerDist s hd).probOf ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ B) -
        (offerDist s hd).probOf {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} *
        (offerDist s hd).probOf B| ≤
      (if s.targetHead u h = .inl w then β else 0) +
      (4 * β ^ 2 + (p.mainN s.q : ℝ) * (12 * β ^ 3)) := by
    intro h hh
    rcases (Finset.mem_filter.1 hh).2 with ⟨y, hyw⟩
    have hEv : {ω : OfferSpace s | ∃ y' : OrdV s, s.targetHead y' h = .inl w ∧ retains s y' h ω} =
        {ω | retains s y h ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y', hy'w, hr⟩
        have hyEq : y' = y := targetHead_injective_tail s h (hy'w.trans hyw.symm)
        exact hyEq ▸ hr
      · intro hr; exact ⟨y, hyw, hr⟩
    rw [hEv]
    have hpr_le : (offerDist s hd).probOf {ω | retains s y h ω} ≤ β := by
      have hsub : {ω | retains s y h ω} ⊆ {ω | rawOffer s ω y = some h} :=
        fun ω hr => by simp [rawOffer, hr.1.1]
      exact ((offerDist s hd).probOf_mono hsub).trans (le_of_eq (offerDist_probOf_rawOffer_eq s hd y h))
    by_cases hyu : y = u
    · subst hyu
      simp only [hyw, ↓reduceIte]
      have h1 : (offerDist s hd).probOf ({ω | retains s y h ω} ∩ B) ≤
          (offerDist s hd).probOf {ω | retains s y h ω} :=
        (offerDist s hd).probOf_mono Set.inter_subset_left
      have h2 : (offerDist s hd).probOf {ω | retains s y h ω} * (offerDist s hd).probOf B ≤
          (offerDist s hd).probOf {ω | retains s y h ω} :=
        mul_le_of_le_one_right ((offerDist s hd).probOf_nonneg _) ((offerDist s hd).probOf_le_one _)
      have habs : |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ B) -
          (offerDist s hd).probOf {ω | retains s y h ω} * (offerDist s hd).probOf B| ≤ β := by
        rw [abs_le]
        have ha := (offerDist s hd).probOf_nonneg ({ω | retains s y h ω} ∩ B)
        have hb : 0 ≤ (offerDist s hd).probOf {ω | retains s y h ω} * (offerDist s hd).probOf B :=
          mul_nonneg ((offerDist s hd).probOf_nonneg _) ((offerDist s hd).probOf_nonneg _)
        constructor <;> linarith
      have hnn : 0 ≤ 4 * β ^ 2 + (p.mainN s.q : ℝ) * (12 * β ^ 3) := by positivity
      linarith
    · -- Expand `B = ⋃_{c'} {preRetains u c'}` (pairwise disjoint over `c'`).
      have hB_sum : ∀ A : Set (OfferSpace s),
          (offerDist s hd).probOf (A ∩ B) =
            ∑ c' : Fin (p.mainN s.q), (offerDist s hd).probOf (A ∩ {ω | preRetains s u c' ω}) := by
        intro A
        have hBU : A ∩ B = ⋃ c' ∈ (Finset.univ : Finset (Fin (p.mainN s.q))),
            (A ∩ {ω | preRetains s u c' ω}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, inVrem, not_forall,
            Classical.not_not, Set.mem_iUnion, Finset.mem_univ]
          exact ⟨fun ⟨hA, c', hc'⟩ => ⟨c', trivial, hA, hc'⟩, fun ⟨c', _, hA, hc'⟩ => ⟨hA, c', hc'⟩⟩
        rw [hBU]
        have hdisj : ∀ (S : Finset (Fin (p.mainN s.q))),
            (offerDist s hd).probOf (⋃ c' ∈ S, (A ∩ {ω | preRetains s u c' ω})) =
              ∑ c' ∈ S, (offerDist s hd).probOf (A ∩ {ω | preRetains s u c' ω}) := by
          intro S
          induction S using Finset.induction with
          | empty => simp
          | @insert c0 S' hc0 ih =>
            rw [Finset.sum_insert hc0]
            have hs : (⋃ c' ∈ insert c0 S', (A ∩ {ω | preRetains s u c' ω})) =
                (A ∩ {ω | preRetains s u c0 ω}) ∪ ⋃ c' ∈ S', (A ∩ {ω | preRetains s u c' ω}) := by
              ext ω; simp
            rw [hs, FinDist.probOf_union_eq_of_disjoint]
            · rw [ih]
            · rw [Set.disjoint_left]
              rintro ω ⟨_, hpre0⟩ hmem
              rcases Set.mem_iUnion₂.1 hmem with ⟨c', hc', _, hpre'⟩
              have hEq : some (c0, true) = some (c', true) := hpre0.1.symm.trans hpre'.1
              have hcEq : c0 = c' := congrArg Prod.fst (Option.some.inj hEq)
              exact hc0 (hcEq ▸ hc')
        exact hdisj Finset.univ
      rw [hB_sum {ω | retains s y h ω}]
      have hB_eq : (offerDist s hd).probOf B =
          ∑ c' : Fin (p.mainN s.q), (offerDist s hd).probOf {ω | preRetains s u c' ω} := by
        simpa [Set.univ_inter] using hB_sum Set.univ
      rw [hB_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let Coll : Finset (Fin (p.mainN s.q)) :=
        Finset.univ.filter fun c' =>
          c' = h ∨ c' ∈ forbiddenColors s y h u ∨ h ∈ forbiddenColors s u c' y
      have hColl_card : Coll.card ≤ 4 := by
        let C3 : Finset (Fin (p.mainN s.q)) :=
          Finset.univ.filter fun c' => s.targetHead u c' = .inl w
        have hC3 : C3.card ≤ 1 := Finset.card_le_one.2 fun c1 hc1 c2 hc2 =>
          targetHead_injective_color s u
            ((Finset.mem_filter.1 hc1).2.trans (Finset.mem_filter.1 hc2).2.symm)
        have hsub : Coll ⊆ insert h (forbiddenColors s y h u ∪ C3) := by
          intro c' hc'
          rcases (Finset.mem_filter.1 hc').2 with rfl | hf1 | hf2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hf1)
          · rcases (Finset.mem_filter.1 hf2).2 with ⟨_, rfl⟩ | ⟨w', hu', hy'⟩
            · exact Finset.mem_insert_self _ _
            · have hwEq : w' = w := Sum.inl.inj (hy'.symm.trans hyw)
              exact Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ c', hwEq ▸ hu'⟩))
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h2 := Finset.card_union_le (forbiddenColors s y h u) C3
        have h3 := card_forbiddenColors_le_two s y h u
        omega
      have hc'_bound : ∀ c' : Fin (p.mainN s.q),
          |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) -
            (offerDist s hd).probOf {ω | retains s y h ω} *
            (offerDist s hd).probOf {ω | preRetains s u c' ω}| ≤
          (if c' ∈ Coll then β ^ 2 else 0) + 12 * β ^ 3 := by
        intro c'
        by_cases hC : c' ∈ Coll
        · simp only [hC, ↓reduceIte]
          have hjoint_le : (offerDist s hd).probOf
              ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) ≤ β ^ 2 := by
            have hsub : ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) ⊆
                {ω | rawOffer s ω y = some h} ∩ {ω | rawOffer s ω u = some c'} :=
              fun ω ⟨h1, h2⟩ => ⟨by simp [rawOffer, h1.1.1], by simp [rawOffer, h2.1]⟩
            refine ((offerDist s hd).probOf_mono hsub).trans ?_
            unfold offerDist
            have hd1 : EventDependsOn {ω : OfferSpace s | rawOffer s ω y = some h} {y} :=
              fun ω₁ ω₂ hEq => by simp [rawOffer, hEq y (Finset.mem_singleton_self y)]
            have hd2 : EventDependsOn {ω : OfferSpace s | rawOffer s ω u = some c'} {u} :=
              fun ω₁ ω₂ hEq => by simp [rawOffer, hEq u (Finset.mem_singleton_self u)]
            rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hd1 hd2 (Finset.disjoint_singleton.2 hyu)]
            change (offerDist s hd).probOf _ * (offerDist s hd).probOf _ ≤ β ^ 2
            rw [offerDist_probOf_rawOffer_eq s hd y h, offerDist_probOf_rawOffer_eq s hd u c']
            exact le_of_eq (sq β).symm
          have hprod_le : (offerDist s hd).probOf {ω | retains s y h ω} *
              (offerDist s hd).probOf {ω | preRetains s u c' ω} ≤ β ^ 2 := by
            have hp2 : (offerDist s hd).probOf {ω | preRetains s u c' ω} ≤ β := by
              rw [offerDist_probOf_preRetains s hd u c']
              exact div_le_div_of_nonneg_right TCC4Params.g_lt_γ.le hn_pos.le
            exact (mul_le_mul hpr_le hp2 ((offerDist s hd).probOf_nonneg _) hβ_nn).trans
              (le_of_eq (sq β).symm)
          have h1 : |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω}) -
              (offerDist s hd).probOf {ω | retains s y h ω} *
              (offerDist s hd).probOf {ω | preRetains s u c' ω}| ≤ β ^ 2 := by
            rw [abs_le]
            have ha := (offerDist s hd).probOf_nonneg
              ({ω | retains s y h ω} ∩ {ω | preRetains s u c' ω})
            have hb : 0 ≤ (offerDist s hd).probOf {ω | retains s y h ω} *
                (offerDist s hd).probOf {ω | preRetains s u c' ω} :=
              mul_nonneg ((offerDist s hd).probOf_nonneg _) ((offerDist s hd).probOf_nonneg _)
            constructor <;> linarith
          have hnn : 0 ≤ 12 * β ^ 3 := by positivity
          linarith
        · simp only [hC, ↓reduceIte, zero_add]
          have hnot : ¬ (c' = h ∨ c' ∈ forbiddenColors s y h u ∨ h ∈ forbiddenColors s u c' y) :=
            fun hdisj => hC (Finset.mem_filter.2 ⟨Finset.mem_univ c', hdisj⟩)
          push Not at hnot
          exact abs_cov_retains_preRetains_noncolliding s hd hyw hyu (Ne.symm hnot.1)
            hnot.2.1 hnot.2.2
      have hsum_c' := Finset.sum_le_sum fun c' (_ : c' ∈ Finset.univ) => hc'_bound c'
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_c'
      have hcoll_sum : (∑ c' : Fin (p.mainN s.q), if c' ∈ Coll then β ^ 2 else 0) ≤ 4 * β ^ 2 := by
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter fun c' : Fin (p.mainN s.q) => c' ∈ Coll) = Coll := by ext c; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
        have h4 : (Coll.card : ℝ) ≤ 4 := by exact_mod_cast hColl_card
        exact mul_le_mul_of_nonneg_right h4 (sq_nonneg β)
      have hif_nn : 0 ≤ (if s.targetHead u h = .inl w then β else 0) := by split_ifs <;> linarith
      linarith
  have hsum_all := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_all
  have hdiag_le : (∑ h ∈ Hw, if s.targetHead u h = .inl w then β else 0) ≤ β := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Hw.filter fun h => s.targetHead u h = .inl w).card ≤ 1 :=
      Finset.card_le_one.2 fun h1 hh1 h2 hh2 =>
        targetHead_injective_color s u
          ((Finset.mem_filter.1 hh1).2.trans (Finset.mem_filter.1 hh2).2.symm)
    have h1 : ((Hw.filter fun h => s.targetHead u h = .inl w).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  have hHw_le : (Hw.card : ℝ) ≤ (p.mainN s.q : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hrest_le : (Hw.card : ℝ) * (4 * β ^ 2 + (p.mainN s.q : ℝ) * (12 * β ^ 3)) ≤
      (4 * TCC4Params.γ ^ 2 + 12 * TCC4Params.γ ^ 3) / (p.mainN s.q : ℝ) := by
    calc
      (Hw.card : ℝ) * (4 * β ^ 2 + (p.mainN s.q : ℝ) * (12 * β ^ 3)) ≤
          (p.mainN s.q : ℝ) * (4 * β ^ 2 + (p.mainN s.q : ℝ) * (12 * β ^ 3)) :=
        mul_le_mul_of_nonneg_right hHw_le (by positivity)
      _ = (4 * TCC4Params.γ ^ 2 + 12 * TCC4Params.γ ^ 3) / (p.mainN s.q : ℝ) := by
        dsimp [β]; field_simp [hn_pos.ne']
  have hnum : TCC4Params.γ + 4 * TCC4Params.γ ^ 2 + 12 * TCC4Params.γ ^ 3 ≤ 20 := by
    rw [γ_eq]; norm_num
  have hcomb : β + (4 * TCC4Params.γ ^ 2 + 12 * TCC4Params.γ ^ 3) / (p.mainN s.q : ℝ) ≤
      20 / (p.mainN s.q : ℝ) := by
    dsimp [β]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  linarith

set_option maxHeartbeats 800000 in
/-- Core single-tuple covariance bound between `retains s y h` and `⋂_{u ∈ T} retains s u c`
for `T ⊆ N_{Ho}(v)` (`|T| = r`), `s.targetHead v c = .inl w`, `s.targetHead y h = .inl w`,
`h ≠ c`, and `y ∉ T`. -/
lemma abs_cov_retains_tuple_noncolliding (hd : 20 ≤ s.d)
    {v y : OrdV s} {c h : Fin (p.mainN s.q)} {w : Fin s.N}
    (hvc : s.targetHead v c = .inl w) (hyh : s.targetHead y h = .inl w)
    (hhc : h ≠ c) {T : Finset (OrdV s)}
    (hT_sub : ∀ u ∈ T, s.Ho.Adj v u) (hyT : y ∉ T) :
    |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ ⋂ u ∈ T, {ω | retains s u c ω}) -
      (offerDist s hd).probOf {ω | retains s y h ω} *
      (offerDist s hd).probOf (⋂ u ∈ T, {ω | retains s u c ω})| ≤
    (TCC4Params.γ / (p.mainN s.q : ℝ)) ^ (T.card + 1) *
      (40 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 *
        (TCC4Params.γ / (p.mainN s.q : ℝ))) := by
  classical
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hβ_nn : 0 ≤ β := div_nonneg γ_pos.le hn_pos.le
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog_ge1 : 1 ≤ Real.log (s.q : ℝ) := by
    have he : Real.exp 1 ≤ (s.q : ℝ) :=
      (Real.exp_one_lt_d9.le).trans (by
        have h3 : (3 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq3
        linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (s.q : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog4_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 4 := one_le_pow₀ hlog_ge1
  -- Key non-collision facts between `(y, h)` and every `u ∈ T`:
  have hforb1 : ∀ u ∈ T, c ∉ forbiddenColors s y h u := by
    intro u hu hf
    rcases (Finset.mem_filter.1 hf).2 with ⟨_, hEq⟩ | ⟨w', hy', hu'⟩
    · exact hhc hEq.symm
    · have hw' : w' = w := Sum.inl.inj (hy'.symm.trans hyh)
      subst hw'
      have huv : u = v := targetHead_injective_tail s c (hu'.trans hvc.symm)
      exact s.Ho.loopless.irrefl v (huv ▸ hT_sub u hu)
  have hforb2 : ∀ u ∈ T, h ∉ forbiddenColors s u c y := by
    intro u hu hf
    rcases (Finset.mem_filter.1 hf).2 with ⟨_, hEq⟩ | ⟨w', hu', hy'⟩
    · exact hhc hEq
    · have hw' : w' = w := Sum.inl.inj (hy'.symm.trans hyh)
      subst hw'
      have huv : u = v := targetHead_injective_tail s c (hu'.trans hvc.symm)
      exact s.Ho.loopless.irrefl v (huv ▸ hT_sub u hu)
  -- Modified configurations on `Srest := univ \ (insert y T)`.
  let mod1 : OfferSpace s → OfferSpace s := fun ω z => if z = y ∨ z ∈ T then none else ω z
  let mod2 : OfferSpace s → OfferSpace s := fun ω z =>
    if z ∈ T then some (c, true) else if z = y then none else ω z
  let E₁ : Set (OfferSpace s) := {ω | escapes s y h (mod1 ω) ∧ prefixOK s y h (mod1 ω)}
  let E₂ : Set (OfferSpace s) :=
    {ω | ∀ u ∈ T, escapes s u c (mod2 ω) ∧ prefixOK s u c (mod2 ω)}
  let Srest : Finset (OrdV s) := Finset.univ \ insert y T
  have hmod_eq : ∀ ω₁ ω₂ : OfferSpace s, (∀ z ∈ Srest, ω₁ z = ω₂ z) →
      mod1 ω₁ = mod1 ω₂ ∧ mod2 ω₁ = mod2 ω₂ := by
    intro ω₁ ω₂ hEq
    constructor
    · funext z
      dsimp [mod1]
      split_ifs with hz
      · rfl
      · push Not at hz
        exact hEq z (Finset.mem_sdiff.2 ⟨Finset.mem_univ z, by simp [hz.1, hz.2]⟩)
    · funext z
      dsimp [mod2]
      split_ifs with hz1 hz2
      · rfl
      · rfl
      · exact hEq z (Finset.mem_sdiff.2 ⟨Finset.mem_univ z, by simp [hz1, hz2]⟩)
  have hdep_E₁ : EventDependsOn E₁ Srest := by
    intro ω₁ ω₂ hEq; simp [E₁, (hmod_eq ω₁ ω₂ hEq).1]
  have hdep_E₂ : EventDependsOn E₂ Srest := by
    intro ω₁ ω₂ hEq; simp [E₂, (hmod_eq ω₁ ω₂ hEq).2]
  let Ay : Set (OfferSpace s) := {ω | ω y = some (h, true)}
  let AT : Set (OfferSpace s) := ⋂ u ∈ T, {ω | ω u = some (c, true)}
  have hdep_Ay : EventDependsOn Ay {y} := fun ω₁ ω₂ hEq => by simp [Ay, hEq y (Finset.mem_singleton_self y)]
  have hdep_AT : EventDependsOn AT T := by
    have h1 := eventDependsOn_biInter T (fun u => {ω : OfferSpace s | ω u = some (c, true)})
      (fun u => {u}) (fun u _ ω₁ ω₂ hEq => by simp [hEq u (Finset.mem_singleton_self u)])
    have hbi : (T.biUnion fun u => ({u} : Finset (OrdV s))) = T := by ext u; simp
    rwa [hbi] at h1
  -- Exact joint identity.
  have hjoint_eq :
      ({ω : OfferSpace s | retains s y h ω} ∩ ⋂ u ∈ T, {ω | retains s u c ω}) =
      Ay ∩ (AT ∩ (E₁ ∩ E₂)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, retains, preRetains, Ay, AT,
      E₁, E₂]
    constructor
    · rintro ⟨⟨⟨hy, hesc1⟩, hpref1⟩, hall⟩
      have hAT : ∀ u ∈ T, ω u = some (c, true) := fun u hu => (hall u hu).1.1
      refine ⟨hy, hAT, ⟨?_, ?_⟩, fun u hu => ⟨?_, ?_⟩⟩
      · intro z hzy c0 hc0
        dsimp [rawOffer, mod1]
        split_ifs
        · simp
        · exact hesc1 z hzy c0 hc0
      · intro i hcut hfail
        apply hpref1 i hcut
        refine ⟨hfail.1, lt_of_lt_of_le hfail.2 ?_⟩
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun x _ _ => s.hweight_nonneg i (.inl x))
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨hx.1, hx.2.1, ?_⟩
        have hraw := hx.2.2
        dsimp [rawOffer, mod1] at hraw
        split_ifs at hraw
        · simp at hraw
        · exact hraw
      · intro z hzu c0 hc0
        dsimp [rawOffer, mod2]
        split_ifs with hzT hzy
        · have hraw := (hall u hu).1.2 z hzu c0 hc0
          simpa [rawOffer, hAT z hzT] using hraw
        · simp
        · exact (hall u hu).1.2 z hzu c0 hc0
      · intro i hcut hfail
        apply (hall u hu).2 i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod2, hxT, hAT x hxT]
        · by_cases hxy : x = y
          · subst hxy; simp [rawOffer, mod2, hxT, hy, hhc]
          · simp [rawOffer, mod2, hxT, hxy]
    · rintro ⟨hy, hAT, ⟨hesc1, hpref1⟩, hE2⟩
      refine ⟨⟨⟨hy, ?_⟩, ?_⟩, fun u hu => ⟨⟨hAT u hu, ?_⟩, ?_⟩⟩
      · intro z hzy c0 hc0
        by_cases hzT : z ∈ T
        · simp only [rawOffer, hAT z hzT, Option.map_some, ne_eq, Option.some.injEq]
          intro hEq; exact hforb1 z hzT (hEq ▸ hc0)
        · simpa [rawOffer, mod1, hzy, hzT] using hesc1 z hzy c0 hc0
      · intro i hcut hfail
        apply hpref1 i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hxy : x ≠ y := fun h => precedes_irrefl s i y (h ▸ hprec)
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod1, hxT, hAT x hxT, hhc.symm]
        · simp [rawOffer, mod1, hxy, hxT]
      · intro z hzu c0 hc0
        by_cases hzT : z ∈ T
        · have h1 := (hE2 u hu).1 z hzu c0 hc0
          simpa [rawOffer, mod2, hzT, hAT z hzT] using h1
        · by_cases hzy : z = y
          · subst hzy
            simp only [rawOffer, hy, Option.map_some, ne_eq, Option.some.injEq]
            intro hEq; exact hforb2 u hu (hEq ▸ hc0)
          · simpa [rawOffer, mod2, hzT, hzy] using (hE2 u hu).1 z hzu c0 hc0
      · intro i hcut hfail
        apply (hE2 u hu).2 i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod2, hxT, hAT x hxT]
        · by_cases hxy : x = y
          · subst hxy; simp [rawOffer, mod2, hxT, hy, hhc]
          · simp [rawOffer, mod2, hxT, hxy]
  -- Factor `qy`, `qT`, and joint probability.
  set qy : ℝ := (offerDist s hd).probOf Ay
  set qT : ℝ := (offerDist s hd).probOf AT
  have hqy_nn : 0 ≤ qy := (offerDist s hd).probOf_nonneg _
  have hqT_nn : 0 ≤ qT := (offerDist s hd).probOf_nonneg _
  have hqy_le : qy ≤ β := by
    dsimp [qy, Ay]; rw [offerDist_probOf_some_true s hd y h]
    have htl := (thinProb_bounds s hd y h).2.le
    nlinarith
  have hqT_le : qT ≤ β ^ T.card := by
    dsimp [qT, AT]
    unfold offerDist
    have hdisj : (T : Set (OrdV s)).PairwiseDisjoint (fun u => ({u} : Finset (OrdV s))) :=
      fun u₁ _ u₂ _ hne => Finset.disjoint_singleton.2 hne
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ T _ (fun u => {u})
      (fun u _ ω₁ ω₂ hEq => by simp [hEq u (Finset.mem_singleton_self u)]) hdisj]
    have hle : ∀ u ∈ T, (prodDist (vertexOfferDist s hd)).probOf {ω | ω u = some (c, true)} ≤ β := by
      intro u _
      change (offerDist s hd).probOf {ω | ω u = some (c, true)} ≤ β
      rw [offerDist_probOf_some_true s hd u c]
      have htl := (thinProb_bounds s hd u c).2.le
      nlinarith
    have hprod_bound : ∀ S : Finset (OrdV s),
        (∀ u ∈ S, (prodDist (vertexOfferDist s hd)).probOf {ω | ω u = some (c, true)} ≤ β) →
        (∏ u ∈ S, (prodDist (vertexOfferDist s hd)).probOf {ω | ω u = some (c, true)}) ≤ β ^ S.card := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert u₀ S' hu₀ ih =>
        intro hall
        rw [Finset.prod_insert hu₀, Finset.card_insert_of_notMem hu₀, pow_succ']
        exact mul_le_mul (hall u₀ (Finset.mem_insert_self _ _))
          (ih fun u hu => hall u (Finset.mem_insert_of_mem hu))
          (Finset.prod_nonneg fun u _ => (prodDist _).probOf_nonneg _) hβ_nn
    exact hprod_bound T hle
  have hdisj_T_rest : Disjoint T Srest := by
    rw [Finset.disjoint_left]; intro u hu hrest
    exact (Finset.mem_sdiff.1 hrest).2 (Finset.mem_insert_of_mem hu)
  have hdisj_y_Trest : Disjoint ({y} : Finset (OrdV s)) (T ∪ Srest) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    push Not
    exact ⟨hyT, fun hrest => (Finset.mem_sdiff.1 hrest).2 (Finset.mem_insert_self _ _)⟩
  have hdisj_y_rest : Disjoint ({y} : Finset (OrdV s)) Srest := by
    rw [Finset.disjoint_singleton_left]
    exact fun hrest => (Finset.mem_sdiff.1 hrest).2 (Finset.mem_insert_self _ _)
  have hjoint_prob :
      (offerDist s hd).probOf ({ω | retains s y h ω} ∩ ⋂ u ∈ T, {ω | retains s u c ω}) =
        qy * qT * (offerDist s hd).probOf (E₁ ∩ E₂) := by
    rw [hjoint_eq]
    unfold offerDist
    have hdep_12 : EventDependsOn (E₁ ∩ E₂) Srest := by
      have h1 := eventDependsOn_inter hdep_E₁ hdep_E₂
      rwa [Finset.union_idempotent] at h1
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_Ay
      (eventDependsOn_inter hdep_AT hdep_12) hdisj_y_Trest]
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_AT hdep_12 hdisj_T_rest]
    dsimp [qy, qT, offerDist]; ring
  -- Compare `Pr(retains y h)` with `qy * Pr(E₁)`: error `≤ qy * (3 * |T| * β)`.
  have hdiff1 : |(offerDist s hd).probOf {ω | retains s y h ω} - qy * (offerDist s hd).probOf E₁| ≤
      qy * (3 * (T.card : ℝ) * β) := by
    have hfac1 : qy * (offerDist s hd).probOf E₁ = (offerDist s hd).probOf (Ay ∩ E₁) := by
      unfold offerDist
      exact (prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_Ay hdep_E₁ hdisj_y_rest).symm
    rw [hfac1]
    have hsub : {ω | retains s y h ω} ⊆ Ay ∩ E₁ := by
      rintro ω ⟨⟨hy, hesc⟩, hpref⟩
      refine ⟨hy, ?_, ?_⟩
      · intro z hzy c0 hc0
        dsimp [rawOffer, mod1]
        split_ifs
        · simp
        · exact hesc z hzy c0 hc0
      · intro i hcut hfail
        apply hpref i hcut
        refine ⟨hfail.1, lt_of_lt_of_le hfail.2 ?_⟩
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun x _ _ => s.hweight_nonneg i (.inl x))
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨hx.1, hx.2.1, ?_⟩
        have hraw := hx.2.2
        dsimp [rawOffer, mod1] at hraw
        split_ifs at hraw
        · simp at hraw
        · exact hraw
    have hsd : (Ay ∩ E₁) \ {ω | retains s y h ω} ⊆
        ⋃ u ∈ T, (Ay ∩ {ω | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0}) := by
      rintro ω ⟨⟨hy, hesc, hpref⟩, hnot⟩
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and] at hnone
      have hclean : ∀ u ∈ T, ∀ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u ≠ some c0 := by
        intro u hu c0 hc0 hraw
        exact hnone u hu hy ⟨c0, hc0, hraw⟩
      apply hnot
      refine ⟨⟨hy, ?_⟩, ?_⟩
      · intro z hzy c0 hc0
        by_cases hzT : z ∈ T
        · exact hclean z hzT c0 (Finset.mem_insert_of_mem hc0)
        · simpa [rawOffer, mod1, hzy, hzT] using hesc z hzy c0 hc0
      · intro i hcut hfail
        apply hpref i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hxy : x ≠ y := fun h => precedes_irrefl s i y (h ▸ hprec)
        by_cases hxT : x ∈ T
        · have hne := hclean x hxT h (Finset.mem_insert_self _ _)
          have hmod : (rawOffer s (mod1 ω) x = some h) ↔ False := by simp [rawOffer, mod1, hxT]
          rw [hmod]; simp [hne]
        · simp [rawOffer, mod1, hxy, hxT]
    have hle : (offerDist s hd).probOf {ω | retains s y h ω} ≤ (offerDist s hd).probOf (Ay ∩ E₁) :=
      (offerDist s hd).probOf_mono hsub
    have hgap : (offerDist s hd).probOf (Ay ∩ E₁) - (offerDist s hd).probOf {ω | retains s y h ω} =
        (offerDist s hd).probOf ((Ay ∩ E₁) \ {ω | retains s y h ω}) := by
      have hi : (Ay ∩ E₁) ∩ {ω | retains s y h ω} = {ω | retains s y h ω} := Set.inter_eq_right.2 hsub
      have h1 := (offerDist s hd).probOf_sdiff (Ay ∩ E₁) {ω | retains s y h ω}
      rw [hi] at h1; linarith
    rw [abs_of_nonpos (by linarith), neg_sub, hgap]
    refine (((offerDist s hd).probOf_mono hsd).trans ((offerDist s hd).probOf_biUnion_le T _)).trans ?_
    have hterm : ∀ u ∈ T,
        (offerDist s hd).probOf (Ay ∩ {ω | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0}) ≤
          qy * (3 * β) := by
      intro u hu
      have hyu : y ≠ u := fun hEq => hyT (hEq ▸ hu)
      have hdep_u : EventDependsOn
          {ω : OfferSpace s | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0} {u} :=
        fun ω₁ ω₂ hEq => by simp [rawOffer, hEq u (Finset.mem_singleton_self u)]
      unfold offerDist
      rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_Ay hdep_u (Finset.disjoint_singleton.2 hyu)]
      change qy * (offerDist s hd).probOf _ ≤ qy * (3 * β)
      rw [offerDist_probOf_rawOffer_mem s hd u _]
      have hcard : ((insert h (forbiddenColors s y h u)).card : ℝ) ≤ 3 := by
        have h1 := Finset.card_insert_le h (forbiddenColors s y h u)
        have h2 := card_forbiddenColors_le_two s y h u
        exact_mod_cast (by omega : (insert h (forbiddenColors s y h u)).card ≤ 3)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hβ_nn) hqy_nn
    calc
      ∑ u ∈ T, (offerDist s hd).probOf
          (Ay ∩ {ω | ∃ c0 ∈ insert h (forbiddenColors s y h u), rawOffer s ω u = some c0}) ≤
        ∑ _u ∈ T, qy * (3 * β) := Finset.sum_le_sum hterm
      _ = qy * (3 * (T.card : ℝ) * β) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Compare `Pr(⋂_{u ∈ T} retains u c)` with `qT * Pr(E₂)`: error `≤ qT * ((2 * |T| + 1) * β)`.
  have hdiff2 : |(offerDist s hd).probOf (⋂ u ∈ T, {ω | retains s u c ω}) -
      qT * (offerDist s hd).probOf E₂| ≤ qT * ((2 * (T.card : ℝ) + 1) * β) := by
    have hfac2 : qT * (offerDist s hd).probOf E₂ = (offerDist s hd).probOf (AT ∩ E₂) := by
      unfold offerDist
      exact (prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_AT hdep_E₂ hdisj_T_rest).symm
    rw [hfac2]
    have hsub : (⋂ u ∈ T, {ω | retains s u c ω}) ⊆ AT ∩ E₂ := by
      intro ω hall
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, retains, preRetains] at hall
      have hAT : ∀ u ∈ T, ω u = some (c, true) := fun u hu => (hall u hu).1.1
      refine ⟨Set.mem_iInter₂.2 hAT, fun u hu => ⟨?_, ?_⟩⟩
      · intro z hzu c0 hc0
        dsimp [rawOffer, mod2]
        split_ifs with hzT hzy
        · simpa [rawOffer, hAT z hzT] using (hall u hu).1.2 z hzu c0 hc0
        · simp
        · exact (hall u hu).1.2 z hzu c0 hc0
      · intro i hcut hfail
        apply (hall u hu).2 i hcut
        refine ⟨hfail.1, lt_of_lt_of_le hfail.2 ?_⟩
        refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun x _ _ => s.hweight_nonneg i (.inl x))
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨hx.1, hx.2.1, ?_⟩
        have hraw := hx.2.2
        dsimp [rawOffer, mod2] at hraw
        split_ifs at hraw with hxT hxy
        · simp [rawOffer, hAT x hxT]
        · simp at hraw
        · exact hraw
    let Fy : Finset (Fin (p.mainN s.q)) := insert c (T.biUnion fun u => forbiddenColors s u c y)
    have hsd : (AT ∩ E₂) \ (⋂ u ∈ T, {ω | retains s u c ω}) ⊆
        AT ∩ {ω | ∃ c0 ∈ Fy, rawOffer s ω y = some c0} := by
      rintro ω ⟨⟨hAT, hE2⟩, hnot⟩
      refine ⟨hAT, ?_⟩
      by_contra hnone
      change ¬ ∃ c0 ∈ Fy, rawOffer s ω y = some c0 at hnone
      push Not at hnone
      have hAT' : ∀ u ∈ T, ω u = some (c, true) := fun u hu => Set.mem_iInter₂.1 hAT u hu
      apply hnot
      refine Set.mem_iInter₂.2 fun u hu => ⟨⟨hAT' u hu, ?_⟩, ?_⟩
      · intro z hzu c0 hc0
        by_cases hzT : z ∈ T
        · have h1 := (hE2 u hu).1 z hzu c0 hc0
          simpa [rawOffer, mod2, hzT, hAT' z hzT] using h1
        · by_cases hzy : z = y
          · subst hzy
            exact hnone c0 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨u, hu, hc0⟩))
          · simpa [rawOffer, mod2, hzT, hzy] using (hE2 u hu).1 z hzu c0 hc0
      · intro i hcut hfail
        apply (hE2 u hu).2 i hcut
        refine ⟨hfail.1, lt_of_lt_of_eq hfail.2 ?_⟩
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod2, hxT, hAT' x hxT]
        · by_cases hxy : x = y
          · subst x
            have hne := hnone c (Finset.mem_insert_self _ _)
            have hmod : (rawOffer s (mod2 ω) y = some c) ↔ False := by simp [rawOffer, mod2, hxT]
            rw [hmod]; simp [hne]
          · simp [rawOffer, mod2, hxT, hxy]
    have hle : (offerDist s hd).probOf (⋂ u ∈ T, {ω | retains s u c ω}) ≤
        (offerDist s hd).probOf (AT ∩ E₂) := (offerDist s hd).probOf_mono hsub
    have hgap : (offerDist s hd).probOf (AT ∩ E₂) -
        (offerDist s hd).probOf (⋂ u ∈ T, {ω | retains s u c ω}) =
        (offerDist s hd).probOf ((AT ∩ E₂) \ (⋂ u ∈ T, {ω | retains s u c ω})) := by
      have hi : (AT ∩ E₂) ∩ (⋂ u ∈ T, {ω | retains s u c ω}) =
          (⋂ u ∈ T, {ω | retains s u c ω}) := Set.inter_eq_right.2 hsub
      have h1 := (offerDist s hd).probOf_sdiff (AT ∩ E₂) (⋂ u ∈ T, {ω | retains s u c ω})
      rw [hi] at h1; linarith
    rw [abs_of_nonpos (by linarith), neg_sub, hgap]
    refine ((offerDist s hd).probOf_mono hsd).trans ?_
    have hdep_fy : EventDependsOn {ω : OfferSpace s | ∃ c0 ∈ Fy, rawOffer s ω y = some c0} {y} :=
      fun ω₁ ω₂ hEq => by simp [rawOffer, hEq y (Finset.mem_singleton_self y)]
    unfold offerDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_AT hdep_fy
      (Finset.disjoint_singleton_right.2 hyT)]
    change qT * (offerDist s hd).probOf _ ≤ qT * ((2 * (T.card : ℝ) + 1) * β)
    rw [offerDist_probOf_rawOffer_mem s hd y Fy]
    have hFy_card : Fy.card ≤ 2 * T.card + 1 := by
      dsimp only [Fy]
      have h1 := Finset.card_insert_le c (T.biUnion fun u => forbiddenColors s u c y)
      have h2 : (T.biUnion fun u => forbiddenColors s u c y).card ≤
          ∑ u ∈ T, (forbiddenColors s u c y).card := Finset.card_biUnion_le
      have h3 : (∑ u ∈ T, (forbiddenColors s u c y).card) ≤ ∑ _u ∈ T, 2 :=
        Finset.sum_le_sum fun u _ => card_forbiddenColors_le_two s u c y
      rw [Finset.sum_const, smul_eq_mul] at h3
      omega
    have hFy_r : (Fy.card : ℝ) ≤ 2 * (T.card : ℝ) + 1 := by exact_mod_cast hFy_card
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFy_r hβ_nn) hqT_nn
  -- Apply `offerDist_two_proj_cov_le` to `E₁` and `E₂`.
  let A₁ : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    if z = y ∨ z ∈ T then ∅ else insert h (forbiddenColors s y h z)
  let A₂ : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    if z = y ∨ z ∈ T then ∅
    else (T.biUnion fun u => forbiddenColors s u c z) ∪
      (if ∃ u ∈ T, z ∈ prefSupport s u then {c} else ∅)
  have hE₁_proj : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₁ z) (ω₁ z) = projOffer s (A₁ z) (ω₂ z)) →
      (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁) := by
    intro ω₁ ω₂ hEq
    simp only [Set.mem_ofPred_eq, E₁]
    refine and_congr ?_ ?_
    · refine forall₂_congr fun z hzy => forall₂_congr fun c0 hc0 => ?_
      by_cases hzT : z ∈ T
      · simp [rawOffer, mod1, hzy, hzT]
      · have hnot : ¬ (z = y ∨ z ∈ T) := by push Not; exact ⟨hzy, hzT⟩
        have hc0A : c0 ∈ A₁ z := by dsimp [A₁]; simp only [hnot, ↓reduceIte]; exact Finset.mem_insert_of_mem hc0
        have hiff : (rawOffer s ω₁ z = some c0) ↔ (rawOffer s ω₂ z = some c0) := by
          dsimp [rawOffer]
          rw [rawOffer_eq_of_projOffer_eq s hc0A, rawOffer_eq_of_projOffer_eq s hc0A, hEq z]
        simpa [rawOffer, mod1, hnot] using not_congr hiff
    · refine forall₂_congr fun i _ => not_congr (and_congr_right fun _ => ?_)
      have hfilt :
          (Finset.univ.filter fun x : OrdV s =>
            isNontinyLight s i x ∧ precedes s i x y ∧ rawOffer s (mod1 ω₁) x = some h) =
          (Finset.univ.filter fun x : OrdV s =>
            isNontinyLight s i x ∧ precedes s i x y ∧ rawOffer s (mod1 ω₂) x = some h) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => and_congr_right fun hprec => ?_
        have hxy : x ≠ y := fun h => precedes_irrefl s i y (h ▸ hprec)
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod1, hxy, hxT]
        · have hnot : ¬ (x = y ∨ x ∈ T) := by push Not; exact ⟨hxy, hxT⟩
          have hhA : h ∈ A₁ x := by dsimp [A₁]; simp only [hnot, ↓reduceIte]; exact Finset.mem_insert_self _ _
          have hiff : (rawOffer s ω₁ x = some h) ↔ (rawOffer s ω₂ x = some h) := by
            dsimp [rawOffer]
            rw [rawOffer_eq_of_projOffer_eq s hhA, rawOffer_eq_of_projOffer_eq s hhA, hEq x]
          simpa [rawOffer, mod1, hnot] using hiff
      rw [hfilt]
  have hE₂_proj : ∀ ω₁ ω₂ : OfferSpace s,
      (∀ z : OrdV s, projOffer s (A₂ z) (ω₁ z) = projOffer s (A₂ z) (ω₂ z)) →
      (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂) := by
    intro ω₁ ω₂ hEq
    simp only [Set.mem_ofPred_eq, E₂]
    refine forall₂_congr fun u hu => and_congr ?_ ?_
    · refine forall₂_congr fun z hzu => forall₂_congr fun c0 hc0 => ?_
      by_cases hzT : z ∈ T
      · simp [rawOffer, mod2, hzT]
      · by_cases hzy : z = y
        · simp [rawOffer, mod2, hzy]
        · have hnot : ¬ (z = y ∨ z ∈ T) := by push Not; exact ⟨hzy, hzT⟩
          have hc0A : c0 ∈ A₂ z := by
            dsimp [A₂]; simp only [hnot, ↓reduceIte]
            exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hc0⟩)
          have hiff : (rawOffer s ω₁ z = some c0) ↔ (rawOffer s ω₂ z = some c0) := by
            dsimp [rawOffer]
            rw [rawOffer_eq_of_projOffer_eq s hc0A, rawOffer_eq_of_projOffer_eq s hc0A, hEq z]
          simpa [rawOffer, mod2, hzT, hzy] using not_congr hiff
    · refine forall₂_congr fun i hcut => not_congr (and_congr_right fun hiu => ?_)
      have hfilt :
          (Finset.univ.filter fun x : OrdV s =>
            isNontinyLight s i x ∧ precedes s i x u ∧ rawOffer s (mod2 ω₁) x = some c) =
          (Finset.univ.filter fun x : OrdV s =>
            isNontinyLight s i x ∧ precedes s i x u ∧ rawOffer s (mod2 ω₂) x = some c) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hix => and_congr_right fun hprec => ?_
        by_cases hxT : x ∈ T
        · simp [rawOffer, mod2, hxT]
        · by_cases hxy : x = y
          · simp [rawOffer, mod2, hxy]
          · have hnot : ¬ (x = y ∨ x ∈ T) := by push Not; exact ⟨hxy, hxT⟩
            have hxpref : x ∈ prefSupport s u :=
              Finset.mem_filter.2 ⟨Finset.mem_univ x, ⟨i, hcut, hiu, hix, hprec⟩⟩
            have hcA : c ∈ A₂ x := by
              dsimp [A₂]; simp only [hnot, ↓reduceIte]
              refine Finset.mem_union_right _ ?_
              have hex : ∃ u' ∈ T, x ∈ prefSupport s u' := ⟨u, hu, hxpref⟩
              simp [hex]
            have hiff : (rawOffer s ω₁ x = some c) ↔ (rawOffer s ω₂ x = some c) := by
              dsimp [rawOffer]
              rw [rawOffer_eq_of_projOffer_eq s hcA, rawOffer_eq_of_projOffer_eq s hcA, hEq x]
            simpa [rawOffer, mod2, hxT, hxy] using hiff
      rw [hfilt]
  -- Bound `∑ z, (A₁ z ∩ A₂ z).card ≤ T.card + 1`.
  have hinter_sum : (∑ z : OrdV s, (A₁ z ∩ A₂ z).card) ≤ T.card + 1 := by
    let P1 : OrdV s → Finset (OrdV s) := fun u => Finset.univ.filter fun z =>
      ∃ w' : Fin s.N, s.targetHead u c = .inl w' ∧ s.targetHead z h = .inl w'
    let P2 : Finset (OrdV s) := Finset.univ.filter fun z => s.targetHead z c = .inl w
    have hP1 : ∀ u : OrdV s, (P1 u).card ≤ 1 := fun u =>
      Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ => by
        rcases (Finset.mem_filter.1 hz₁).2 with ⟨w₁, hu1, hz1⟩
        rcases (Finset.mem_filter.1 hz₂).2 with ⟨w₂, hu2, hz2⟩
        have hwEq : w₁ = w₂ := Sum.inl.inj (hu1.symm.trans hu2)
        exact targetHead_injective_tail s h (hz1.trans (hwEq ▸ hz2.symm))
    have hP2 : P2.card ≤ 1 := Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ =>
      targetHead_injective_tail s c ((Finset.mem_filter.1 hz₁).2.trans (Finset.mem_filter.1 hz₂).2.symm)
    have hpt : ∀ z : OrdV s, (A₁ z ∩ A₂ z).card ≤
        (if z ∈ T.biUnion P1 then 1 else 0) + (if z ∈ P2 then 1 else 0) := by
      intro z
      have hsub : A₁ z ∩ A₂ z ⊆ (if z ∈ T.biUnion P1 then ({h} : Finset _) else ∅) ∪
          (if z ∈ P2 then ({c} : Finset _) else ∅) := by
        intro c0 hc0
        rcases Finset.mem_inter.1 hc0 with ⟨h1, h2⟩
        dsimp [A₁, A₂] at h1 h2
        by_cases hzyT : z = y ∨ z ∈ T
        · simp [hzyT] at h1
        · simp only [hzyT, ↓reduceIte] at h1 h2
          have h2' : c0 = c ∨ ∃ u ∈ T, c0 ∈ forbiddenColors s u c z := by
            rcases Finset.mem_union.1 h2 with hbi | hsing
            · exact Or.inr (Finset.mem_biUnion.1 hbi)
            · by_cases hex : ∃ u ∈ T, z ∈ prefSupport s u
              · simp only [hex, ↓reduceIte] at hsing
                exact Or.inl (Finset.mem_singleton.1 hsing)
              · simp [hex] at hsing
          rcases Finset.mem_insert.1 h1 with rfl | hf1mem
          · refine Finset.mem_union_left _ ?_
            rcases h2' with hEq | ⟨u, hu, hfu⟩
            · exact absurd hEq hhc
            · rcases (Finset.mem_filter.1 hfu).2 with ⟨_, hEq⟩ | ⟨w', hu', hz'⟩
              · exact absurd hEq hhc
              · have hzP : z ∈ T.biUnion P1 := Finset.mem_biUnion.2
                  ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ z, ⟨w', hu', hz'⟩⟩⟩
                simp [hzP]
          · rcases (Finset.mem_filter.1 hf1mem).2 with ⟨_, rfl⟩ | ⟨w1, hy1, hz1⟩
            · refine Finset.mem_union_left _ ?_
              rcases h2' with hEq | ⟨u, hu, hfu⟩
              · exact absurd hEq hhc
              · rcases (Finset.mem_filter.1 hfu).2 with ⟨_, hEq⟩ | ⟨w', hu', hz'⟩
                · exact absurd hEq hhc
                · have hzP : z ∈ T.biUnion P1 := Finset.mem_biUnion.2
                    ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ z, ⟨w', hu', hz'⟩⟩⟩
                  simp [hzP]
            · have hw1 : w1 = w := Sum.inl.inj (hy1.symm.trans hyh)
              subst w1
              rcases h2' with rfl | ⟨u, hu, hfu⟩
              · refine Finset.mem_union_right _ ?_
                have hzP2 : z ∈ P2 := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz1⟩
                simp [hzP2]
              · rcases (Finset.mem_filter.1 hfu).2 with ⟨_, rfl⟩ | ⟨w', hu', hz'⟩
                · refine Finset.mem_union_right _ ?_
                  have hzP2 : z ∈ P2 := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz1⟩
                  simp [hzP2]
                · have hw' : w' = w := Sum.inl.inj (hz'.symm.trans hz1)
                  subst w'
                  have huv : u = v := targetHead_injective_tail s c (hu'.trans hvc.symm)
                  exact absurd (huv ▸ hT_sub u hu) (s.Ho.loopless.irrefl v)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have ha : (if z ∈ T.biUnion P1 then ({h} : Finset (Fin (p.mainN s.q))) else ∅).card =
          if z ∈ T.biUnion P1 then 1 else 0 := by split_ifs <;> simp
      have hb : (if z ∈ P2 then ({c} : Finset (Fin (p.mainN s.q))) else ∅).card =
          if z ∈ P2 then 1 else 0 := by split_ifs <;> simp
      omega
    have hbi_le : (T.biUnion P1).card ≤ T.card := by
      calc
        (T.biUnion P1).card ≤ ∑ u ∈ T, (P1 u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ T, 1 := Finset.sum_le_sum fun u _ => hP1 u
        _ = T.card := by simp
    calc
      ∑ z : OrdV s, (A₁ z ∩ A₂ z).card ≤
          ∑ z : OrdV s, ((if z ∈ T.biUnion P1 then 1 else 0) + (if z ∈ P2 then 1 else 0)) :=
        Finset.sum_le_sum fun z _ => hpt z
      _ = (T.biUnion P1).card + P2.card := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      _ ≤ T.card + 1 := by omega
  -- Bound `∑ z, |A₁ z| * |A₂ z| * β² ≤ 18 * |T| * (log q)^4 * γ * β`.
  have hprod_sum : (∑ z : OrdV s, ((A₁ z).card : ℝ) * β * (((A₂ z).card : ℝ) * β)) ≤
      18 * (T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β := by
    have hA1 : ∀ z : OrdV s, ((A₁ z).card : ℝ) ≤ 3 := by
      intro z
      dsimp [A₁]
      split_ifs
      · simp
      · have h1 := Finset.card_insert_le h (forbiddenColors s y h z)
        have h2 := card_forbiddenColors_le_two s y h z
        exact_mod_cast (by omega : (insert h (forbiddenColors s y h z)).card ≤ 3)
    have hA2_sum : (∑ z : OrdV s, ((A₂ z).card : ℝ)) ≤
        3 * (T.card : ℝ) * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by
      have hpt : ∀ z : OrdV s, (A₂ z).card ≤
          (∑ u ∈ T, (forbiddenColors s u c z).card) +
          (∑ u ∈ T, if z ∈ prefSupport s u then 1 else 0) := by
        intro z
        dsimp [A₂]
        by_cases hzyT : z = y ∨ z ∈ T
        · simp [hzyT]
        · simp only [hzyT, ↓reduceIte]
          have h1 := Finset.card_union_le (T.biUnion fun u => forbiddenColors s u c z)
            (if ∃ u ∈ T, z ∈ prefSupport s u then {c} else ∅)
          have h2 : (T.biUnion fun u => forbiddenColors s u c z).card ≤
              ∑ u ∈ T, (forbiddenColors s u c z).card := Finset.card_biUnion_le
          have h3 : (if ∃ u ∈ T, z ∈ prefSupport s u then ({c} : Finset (Fin (p.mainN s.q))) else ∅).card ≤
              ∑ u ∈ T, if z ∈ prefSupport s u then 1 else 0 := by
            by_cases hex : ∃ u ∈ T, z ∈ prefSupport s u
            · simp only [hex, ↓reduceIte, Finset.card_singleton]
              rcases hex with ⟨u0, hu0, hz0⟩
              have hle := Finset.single_le_sum (f := fun u => if z ∈ prefSupport s u then 1 else 0)
                (fun _ _ => Nat.zero_le _) hu0
              simpa [hz0] using hle
            · simp [hex]
          omega
      have hsum_nat : (∑ z : OrdV s, (A₂ z).card) ≤
          (∑ u ∈ T, ∑ z : OrdV s, (forbiddenColors s u c z).card) +
          (∑ u ∈ T, (prefSupport s u).card) := by
        calc
          ∑ z : OrdV s, (A₂ z).card ≤
              ∑ z : OrdV s, ((∑ u ∈ T, (forbiddenColors s u c z).card) +
                (∑ u ∈ T, if z ∈ prefSupport s u then 1 else 0)) :=
            Finset.sum_le_sum fun z _ => hpt z
          _ = (∑ z : OrdV s, ∑ u ∈ T, (forbiddenColors s u c z).card) +
              (∑ z : OrdV s, ∑ u ∈ T, if z ∈ prefSupport s u then 1 else 0) := Finset.sum_add_distrib
          _ = (∑ u ∈ T, ∑ z : OrdV s, (forbiddenColors s u c z).card) +
              (∑ u ∈ T, ∑ z : OrdV s, if z ∈ prefSupport s u then 1 else 0) := by
            rw [Finset.sum_comm, Finset.sum_comm (f := fun z u => if z ∈ prefSupport s u then 1 else 0)]
          _ = (∑ u ∈ T, ∑ z : OrdV s, (forbiddenColors s u c z).card) +
              (∑ u ∈ T, (prefSupport s u).card) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      have hforb_each : ∀ u : OrdV s, ∑ z : OrdV s, (forbiddenColors s u c z).card ≤ 2 * s.q := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hself := card_forbiddenColors_le_two s u c u
        have hrest := sum_card_forbiddenColors_le s u c
        have hq := s.hq_lo
        omega
      have hcast : (∑ z : OrdV s, ((A₂ z).card : ℝ)) ≤
          (∑ u ∈ T, (2 * (s.q : ℝ))) + ∑ u ∈ T, ((prefSupport s u).card : ℝ) := by
        have h1 : (∑ z : OrdV s, ((A₂ z).card : ℝ)) ≤
            (∑ u ∈ T, ∑ z : OrdV s, ((forbiddenColors s u c z).card : ℝ)) +
            ∑ u ∈ T, ((prefSupport s u).card : ℝ) := by exact_mod_cast hsum_nat
        refine h1.trans (add_le_add (Finset.sum_le_sum fun u _ => ?_) le_rfl)
        exact_mod_cast hforb_each u
      have hpref_sum : (∑ u ∈ T, ((prefSupport s u).card : ℝ)) ≤
          (T.card : ℝ) * ((s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4) := by
        calc
          ∑ u ∈ T, ((prefSupport s u).card : ℝ) ≤
              ∑ _u ∈ T, (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 :=
            Finset.sum_le_sum fun u _ => card_prefSupport_le s hd u
          _ = (T.card : ℝ) * ((s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hforb_sum : (∑ _u ∈ T, (2 * (s.q : ℝ))) ≤
          2 * (T.card : ℝ) * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hnn : 0 ≤ 2 * (T.card : ℝ) * (s.q : ℝ) := by positivity
        nlinarith
      linarith
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (q_div_mainN_le_Dstar p (by have := s.hq_lo; omega)).trans (Dstar_lt_two p).le
    calc
      (∑ z : OrdV s, ((A₁ z).card : ℝ) * β * (((A₂ z).card : ℝ) * β)) ≤
          ∑ z : OrdV s, (3 * β) * (((A₂ z).card : ℝ) * β) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA1 z) hβ_nn) (by positivity)
      _ = (3 * β) * ((∑ z : OrdV s, ((A₂ z).card : ℝ)) * β) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (3 * β) * ((3 * (T.card : ℝ) * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 4) * β) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2_sum hβ_nn) (by positivity)
      _ = (9 * ((s.q : ℝ) / (p.mainN s.q : ℝ))) *
            ((T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β) := by dsimp [β]; ring
      _ ≤ (9 * 2) * ((T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β) := by
        have hnn : 0 ≤ (T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β := by
          have := γ_pos; positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqn (by norm_num)) hnn
      _ = 18 * (T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β := by ring
  have htv : |(offerDist s hd).probOf (E₁ ∩ E₂) -
      (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤
      30 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β := by
    have h1 := offerDist_two_proj_cov_le s hd A₁ A₂ E₁ E₂ hE₁_proj hE₂_proj
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have hi_r : (∑ z : OrdV s, ((A₁ z ∩ A₂ z).card : ℝ)) ≤ ((T.card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hinter_sum
    have hT_le : (T.card : ℝ) ≤ ((T.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ T.card
    have ha : ((T.card + 1 : ℕ) : ℝ) * β ≤
        ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β := by
      have h1' : 1 * (((T.card + 1 : ℕ) : ℝ) * β) ≤
          (Real.log (s.q : ℝ)) ^ 4 * (((T.card + 1 : ℕ) : ℝ) * β) :=
        mul_le_mul_of_nonneg_right hlog4_ge1 (by positivity)
      linarith
    have hb : 18 * (T.card : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * TCC4Params.γ * β ≤
        ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β := by
      have h18γ : 18 * TCC4Params.γ ≤ 1 := by rw [γ_eq]; norm_num
      have h1' : 18 * TCC4Params.γ * (T.card : ℝ) ≤ ((T.card + 1 : ℕ) : ℝ) := by
        have hstep : 18 * TCC4Params.γ * (T.card : ℝ) ≤ 1 * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right h18γ (Nat.cast_nonneg _)
        linarith
      have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ (Real.log (s.q : ℝ)) ^ 4 * β by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right hi_r hβ_nn
    have hnn_term : 0 ≤ ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β := by positivity
    linarith
  -- Combine `hjoint_prob`, `hdiff1`, `hdiff2`, and `htv`.
  set P1 := (offerDist s hd).probOf {ω | retains s y h ω}
  set P2 := (offerDist s hd).probOf (⋂ u ∈ T, {ω | retains s u c ω})
  set Q1 := qy * (offerDist s hd).probOf E₁
  set Q2 := qT * (offerDist s hd).probOf E₂
  have hP2_le : P2 ≤ qT := (offerDist s hd).probOf_mono fun ω hall =>
    Set.mem_iInter₂.2 fun u hu => (Set.mem_iInter₂.1 hall u hu).1.1
  have hQ1_le : Q1 ≤ qy := mul_le_of_le_one_right hqy_nn ((offerDist s hd).probOf_le_one E₁)
  have htri : |qy * qT * (offerDist s hd).probOf (E₁ ∩ E₂) - P1 * P2| ≤
      qy * qT * |(offerDist s hd).probOf (E₁ ∩ E₂) -
        (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| +
      |Q1 - P1| * P2 + Q1 * |Q2 - P2| := by
    have hdecomp : qy * qT * (offerDist s hd).probOf (E₁ ∩ E₂) - P1 * P2 =
        qy * qT * ((offerDist s hd).probOf (E₁ ∩ E₂) -
          (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
        (Q1 - P1) * P2 + Q1 * (Q2 - P2) := by
      dsimp [Q1, Q2]; ring
    rw [hdecomp]
    calc
      |qy * qT * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
          (Q1 - P1) * P2 + Q1 * (Q2 - P2)| ≤
        |qy * qT * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂) +
          (Q1 - P1) * P2| + |Q1 * (Q2 - P2)| := abs_add_le _ _
      _ ≤ |qy * qT * ((offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂)| +
          |(Q1 - P1) * P2| + |Q1 * (Q2 - P2)| := add_le_add (abs_add_le _ _) le_rfl
      _ = qy * qT * |(offerDist s hd).probOf (E₁ ∩ E₂) -
            (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| +
          |Q1 - P1| * P2 + Q1 * |Q2 - P2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hqy_nn, abs_of_nonneg hqT_nn,
          abs_of_nonneg ((offerDist s hd).probOf_nonneg _),
          abs_of_nonneg (mul_nonneg hqy_nn ((offerDist s hd).probOf_nonneg _))]
  rw [hjoint_prob]
  have hqyqT : qy * qT ≤ β ^ (T.card + 1) := by
    rw [pow_succ']
    exact mul_le_mul hqy_le hqT_le hqT_nn hβ_nn
  have hpow_nn : 0 ≤ β ^ (T.card + 1) := pow_nonneg hβ_nn _
  have hT1_cast : ((T.card + 1 : ℕ) : ℝ) = (T.card : ℝ) + 1 := by push_cast; ring
  have h1 : qy * qT * |(offerDist s hd).probOf (E₁ ∩ E₂) -
      (offerDist s hd).probOf E₁ * (offerDist s hd).probOf E₂| ≤
      β ^ (T.card + 1) * (30 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) :=
    mul_le_mul hqyqT htv (abs_nonneg _) hpow_nn
  have h2 : |Q1 - P1| * P2 ≤
      β ^ (T.card + 1) * (3 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) := by
    rw [abs_sub_comm]
    have h3Tβ_nn : 0 ≤ 3 * (T.card : ℝ) * β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hβ_nn
    have ha : |P1 - Q1| ≤ β * (3 * (T.card : ℝ) * β) :=
      hdiff1.trans (mul_le_mul_of_nonneg_right hqy_le h3Tβ_nn)
    have hb : P2 ≤ β ^ T.card := hP2_le.trans hqT_le
    have hmul : |P1 - Q1| * P2 ≤ β ^ (T.card + 1) * (3 * (T.card : ℝ) * β) := by
      calc
        |P1 - Q1| * P2 ≤ (β * (3 * (T.card : ℝ) * β)) * β ^ T.card :=
          mul_le_mul ha hb ((offerDist s hd).probOf_nonneg _) (mul_nonneg hβ_nn h3Tβ_nn)
        _ = (β * β ^ T.card) * (3 * (T.card : ℝ) * β) := by ring
        _ = β ^ (T.card + 1) * (3 * (T.card : ℝ) * β) := by rw [← pow_succ']
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ hpow_nn)
    have hTle : (T.card : ℝ) ≤ ((T.card + 1 : ℕ) : ℝ) := by linarith
    have hstep1 : 3 * (T.card : ℝ) * β ≤ 3 * ((T.card + 1 : ℕ) : ℝ) * β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle (by norm_num)) hβ_nn
    have hnn2 : 0 ≤ 3 * ((T.card + 1 : ℕ) : ℝ) * β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hβ_nn
    have hstep2 : 1 * (3 * ((T.card + 1 : ℕ) : ℝ) * β) ≤
        (Real.log (s.q : ℝ)) ^ 4 * (3 * ((T.card + 1 : ℕ) : ℝ) * β) :=
      mul_le_mul_of_nonneg_right hlog4_ge1 hnn2
    linarith
  have h3 : Q1 * |Q2 - P2| ≤
      β ^ (T.card + 1) * (3 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) := by
    rw [abs_sub_comm]
    have h2T1β_nn : 0 ≤ (2 * (T.card : ℝ) + 1) * β :=
      mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) hβ_nn
    have ha : Q1 ≤ β := hQ1_le.trans hqy_le
    have hb : |P2 - Q2| ≤ β ^ T.card * ((2 * (T.card : ℝ) + 1) * β) :=
      hdiff2.trans (mul_le_mul_of_nonneg_right hqT_le h2T1β_nn)
    have hmul : Q1 * |P2 - Q2| ≤ β ^ (T.card + 1) * ((2 * (T.card : ℝ) + 1) * β) := by
      calc
        Q1 * |P2 - Q2| ≤ β * (β ^ T.card * ((2 * (T.card : ℝ) + 1) * β)) :=
          mul_le_mul ha hb (abs_nonneg _) hβ_nn
        _ = β ^ (T.card + 1) * ((2 * (T.card : ℝ) + 1) * β) := by rw [pow_succ']; ring
    refine hmul.trans (mul_le_mul_of_nonneg_left ?_ hpow_nn)
    have hle3 : 2 * (T.card : ℝ) + 1 ≤ 3 * ((T.card + 1 : ℕ) : ℝ) := by linarith
    have hstep1 : (2 * (T.card : ℝ) + 1) * β ≤ 3 * ((T.card + 1 : ℕ) : ℝ) * β :=
      mul_le_mul_of_nonneg_right hle3 hβ_nn
    have hnn2 : 0 ≤ 3 * ((T.card + 1 : ℕ) : ℝ) * β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hβ_nn
    have hstep2 : 1 * (3 * ((T.card + 1 : ℕ) : ℝ) * β) ≤
        (Real.log (s.q : ℝ)) ^ 4 * (3 * ((T.card + 1 : ℕ) : ℝ) * β) :=
      mul_le_mul_of_nonneg_right hlog4_ge1 hnn2
    linarith
  have hcomb :
      β ^ (T.card + 1) * (30 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) +
      β ^ (T.card + 1) * (3 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) +
      β ^ (T.card + 1) * (3 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) ≤
      β ^ (T.card + 1) * (40 * ((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) := by
    have hnn : 0 ≤ β ^ (T.card + 1) * (((T.card + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) :=
      mul_nonneg hpow_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hβ_nn)
    linarith
  exact htri.trans (by linarith)

/-- Helper: `(m.choose r : ℝ) * β ^ r ≤ (m * β) ^ r / (r.factorial : ℝ)`. -/
lemma choose_mul_pow_le_div_factorial (m r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (m.choose r : ℝ) * β ^ r ≤ ((m : ℝ) * β) ^ r / (r.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  rw [le_div_iff₀ hfac_pos]
  have hnat : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have hcast : (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hnat
  calc
    (m.choose r : ℝ) * β ^ r * (r.factorial : ℝ) =
        ((m.choose r : ℝ) * (r.factorial : ℝ)) * β ^ r := by ring
    _ ≤ (m : ℝ) ^ r * β ^ r := mul_le_mul_of_nonneg_right hcast (pow_nonneg hβ r)
    _ = ((m : ℝ) * β) ^ r := (mul_pow _ _ _).symm

/-- Helper: `(r + 1 : ℝ) / (r.factorial : ℝ) ≤ 2` for every `r : ℕ`. -/
lemma succ_div_factorial_le_two (r : ℕ) : ((r + 1 : ℕ) : ℝ) / (r.factorial : ℝ) ≤ 2 := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  rw [div_le_iff₀ hfac_pos]
  have hnat : r + 1 ≤ 2 * r.factorial := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ]
      cases r with
      | zero => simp
      | succ r' =>
        have hpos : 1 ≤ (r' + 1).factorial := Nat.factorial_pos _
        nlinarith
  exact_mod_cast hnat

/-- Helper: finite geometric sum `∑ r ∈ Icc 1 L, (1 / 2 : ℝ) ^ r ≤ 1`. -/
lemma sum_half_pow_Icc_le_one (L : ℕ) :
    ∑ r ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ r ≤ 1 := by
  have hind : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ r = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
      ring
  rw [hind L]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
  linarith

/-- **Quantitative Lemma 4.1 (Case 1 — `c ∈ LremSet v`)**:
when `s.targetHead v c = .inl w`,
`|Cov(realHit w, c ∈ LremSet v)| ≤ 20 * (log q)^4 / n`. -/
theorem cov_realHit_Lrem_le (hd : 20 ≤ s.d) (v : OrdV s) (c : Fin (p.mainN s.q))
    (w : Fin s.N) (hvc : s.targetHead v c = .inl w) :
    |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | c ∈ LremSet s ω v}) -
      (offerDist s hd).probOf {ω | realHit s ω w} *
      (offerDist s hd).probOf {ω | c ∈ LremSet s ω v}| ≤
    20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by
  classical
  set β : ℝ := TCC4Params.γ / (p.mainN s.q : ℝ)
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hβ_nn : 0 ≤ β := div_nonneg γ_pos.le hn_pos.le
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog_ge1 : 1 ≤ Real.log (s.q : ℝ) := by
    have he : Real.exp 1 ≤ (s.q : ℝ) :=
      (Real.exp_one_lt_d9.le).trans (by
        have h3 : (3 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq3
        linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (s.q : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog4_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 4 := one_le_pow₀ hlog_ge1
  let Nv : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
  let F : OrdV s → Set (OfferSpace s) := fun u => {ω | retains s u c ω}
  let B : Set (OfferSpace s) := ⋃ u ∈ Nv, F u
  have hB_compl : B = {ω | c ∈ LremSet s ω v}ᶜ := by
    ext ω
    simp only [B, F, Nv, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, LremSet,
      Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Classical.not_not]
    constructor
    · rintro ⟨u, huv, hr⟩
      exact ⟨u, huv, (fPilot_eq_some_iff s ω u c).2 hr⟩
    · rintro ⟨u, huv, hf⟩
      exact ⟨u, huv, (fPilot_eq_some_iff s ω u c).1 hf⟩
  -- Complement invariance `|Cov(H, Lrem)| = |Cov(H, B)|`.
  have hcompl_cov :
      |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | c ∈ LremSet s ω v}) -
        (offerDist s hd).probOf {ω | realHit s ω w} *
        (offerDist s hd).probOf {ω | c ∈ LremSet s ω v}| =
      |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) -
        (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf B| := by
    have h1 : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | c ∈ LremSet s ω v}) +
        (offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) =
        (offerDist s hd).probOf {ω | realHit s ω w} := by
      have hsd : {ω | realHit s ω w} \ {ω | c ∈ LremSet s ω v} = {ω | realHit s ω w} ∩ B := by
        rw [hB_compl]; rfl
      rw [← hsd]
      exact (offerDist s hd).probOf_inter_add_sdiff _ _
    have h2 : (offerDist s hd).probOf {ω | c ∈ LremSet s ω v} + (offerDist s hd).probOf B = 1 := by
      rw [hB_compl]; exact (offerDist s hd).probOf_add_compl _
    have hneg : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ {ω | c ∈ LremSet s ω v}) -
        (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf {ω | c ∈ LremSet s ω v} =
        -((offerDist s hd).probOf ({ω | realHit s ω w} ∩ B) -
          (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf B) := by
      have ha := eq_sub_of_add_eq h1
      have hb := eq_sub_of_add_eq h2
      rw [ha, hb]; ring
    rw [hneg, abs_neg]
  rw [hcompl_cov]
  -- Apply Bonferroni at `k = Nat.clog 2 s.q`.
  let k : ℕ := Nat.clog 2 s.q
  have hbonf := abs_cov_biUnion_le_bonferroni (offerDist s hd) Nv F {ω | realHit s ω w} k
  -- Bound the tail term `2 * ∑_{|T|=2k+1} Pr(⋂_{u ∈ T} F u) ≤ 4 / n`.
  have htuple_pr : ∀ T : Finset (OrdV s), (offerDist s hd).probOf (⋂ u ∈ T, F u) ≤ β ^ T.card := by
    intro T
    have hsub : (⋂ u ∈ T, F u) ⊆ ⋂ u ∈ T, {ω | rawOffer s ω u = some c} :=
      Set.iInter₂_mono fun u _ ω hr => by simp [rawOffer, hr.1.1]
    refine ((offerDist s hd).probOf_mono hsub).trans ?_
    unfold offerDist
    have hdisj : (T : Set (OrdV s)).PairwiseDisjoint (fun u => ({u} : Finset (OrdV s))) :=
      fun u₁ _ u₂ _ hne => Finset.disjoint_singleton.2 hne
    rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ T _ (fun u => {u})
      (fun u _ ω₁ ω₂ hEq => by simp [rawOffer, hEq u (Finset.mem_singleton_self u)]) hdisj]
    have heq : ∀ u ∈ T, (prodDist (vertexOfferDist s hd)).probOf {ω | rawOffer s ω u = some c} = β :=
      fun u _ => offerDist_probOf_rawOffer_eq s hd u c
    rw [Finset.prod_congr rfl heq, Finset.prod_const]
  have hNv_le : Nv.card ≤ s.d := card_Ho_neighbors_le s v
  have hNv_β_le : (Nv.card : ℝ) * β ≤ 2 * TCC4Params.γ := by
    have h1 : (Nv.card : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast hNv_le
    have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (d_div_mainN_le_Dstar p s.hq_lo).trans (Dstar_lt_two p).le
    calc
      (Nv.card : ℝ) * β ≤ (s.d : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 hβ_nn
      _ = ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
      _ ≤ 2 * TCC4Params.γ := mul_le_mul_of_nonneg_right hdn γ_pos.le
  have h2γ_le_half : 2 * TCC4Params.γ ≤ (1 / 2 : ℝ) := by rw [γ_eq]; norm_num
  have htail_le : 2 * ∑ T ∈ Nv.powersetCard (2 * k + 1), (offerDist s hd).probOf (⋂ u ∈ T, F u) ≤
      4 / (p.mainN s.q : ℝ) := by
    have hsum_le : (∑ T ∈ Nv.powersetCard (2 * k + 1), (offerDist s hd).probOf (⋂ u ∈ T, F u)) ≤
        (Nv.card.choose (2 * k + 1) : ℝ) * β ^ (2 * k + 1) := by
      calc
        ∑ T ∈ Nv.powersetCard (2 * k + 1), (offerDist s hd).probOf (⋂ u ∈ T, F u) ≤
            ∑ T ∈ Nv.powersetCard (2 * k + 1), β ^ T.card :=
          Finset.sum_le_sum fun T _ => htuple_pr T
        _ = ∑ _T ∈ Nv.powersetCard (2 * k + 1), β ^ (2 * k + 1) :=
          Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.1 hT).2]
        _ = (Nv.card.choose (2 * k + 1) : ℝ) * β ^ (2 * k + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hpow_le : (Nv.card.choose (2 * k + 1) : ℝ) * β ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ k := by
      have hfac1 : (1 : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * k + 1)
      have h1 := choose_mul_pow_le_div_factorial Nv.card (2 * k + 1) hβ_nn
      have h2 : ((Nv.card : ℝ) * β) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) ≤
          ((Nv.card : ℝ) * β) ^ (2 * k + 1) :=
        div_le_self (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ_nn) _) hfac1
      have h3 : ((Nv.card : ℝ) * β) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hβ_nn) (hNv_β_le.trans h2γ_le_half) _
      have h4 : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact h1.trans (h2.trans (h3.trans h4))
    have hhalf_k : (1 / 2 : ℝ) ^ k ≤ 1 / (s.q : ℝ) := by
      have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 (by omega)
      have hpow2 : (s.q : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) s.q
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
        _ ≤ 1 / (s.q : ℝ) := one_div_le_one_div_of_le hq_pos hpow2
    have hnq : (p.mainN s.q : ℝ) ≤ 2 * (s.q : ℝ) := by
      have hle : p.mainN s.q ≤ s.q := mainN_le_q p s.q
      have hcast : (p.mainN s.q : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hle
      linarith
    have hdiv_le : 2 * (1 / (s.q : ℝ)) ≤ 4 / (p.mainN s.q : ℝ) := by
      have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 (by omega)
      rw [mul_one_div, div_le_div_iff₀ hq_pos hn_pos]
      linarith
    linarith
  -- Bound the main Bonferroni sum `∑_{r=1}^{2k} ∑_{|T|=r} |Cov(realHit w, ⋂_{u ∈ T} F u)|`.
  let Hw : Finset (Fin (p.mainN s.q)) :=
    Finset.univ.filter fun h => ∃ y : OrdV s, s.targetHead y h = .inl w
  have hmain_r : ∀ r ∈ Finset.Icc 1 (2 * k),
      (∑ T ∈ Nv.powersetCard r,
        |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ ⋂ u ∈ T, F u) -
          (offerDist s hd).probOf {ω | realHit s ω w} *
          (offerDist s hd).probOf (⋂ u ∈ T, F u)|) ≤
      (1 / 2 : ℝ) ^ r * (10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    -- For each `T ∈ Nv.powersetCard r`, expand `realHit w` over `h ∈ Hw`.
    have hT_bound : ∀ T ∈ Nv.powersetCard r,
        |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ ⋂ u ∈ T, F u) -
          (offerDist s hd).probOf {ω | realHit s ω w} *
          (offerDist s hd).probOf (⋂ u ∈ T, F u)| ≤
        β ^ (r + 1) +
        (r : ℝ) * β ^ (r + 1) +
        (p.mainN s.q : ℝ) * (β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β)) := by
      intro T hT
      have hT_sub : ∀ u ∈ T, s.Ho.Adj v u := fun u hu =>
        (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 hT).1 hu)).2
      have hT_card : T.card = r := (Finset.mem_powersetCard.1 hT).2
      have hreal_T : (offerDist s hd).probOf ({ω | realHit s ω w} ∩ ⋂ u ∈ T, F u) =
          ∑ h ∈ Hw, (offerDist s hd).probOf
            ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ ⋂ u ∈ T, F u) := by
        refine (offerDist_probOf_realHit_inter_eq_sum s hd w (⋂ u ∈ T, F u)).trans
          (Finset.sum_congr ?_ fun _ _ => rfl)
        ext h; simp [Hw]
      have hrw_eq : (offerDist s hd).probOf {ω | realHit s ω w} =
          ∑ h ∈ Hw, (offerDist s hd).probOf
            {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} := by
        rw [← Set.inter_univ {ω | realHit s ω w}]
        refine (offerDist_probOf_realHit_inter_eq_sum s hd w Set.univ).trans
          (Finset.sum_congr ?_ fun _ _ => by rw [Set.inter_univ])
        ext h; simp [Hw]
      rw [hreal_T, hrw_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hh_bound : ∀ h ∈ Hw,
          |(offerDist s hd).probOf
              ({ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} ∩ ⋂ u ∈ T, F u) -
            (offerDist s hd).probOf {ω | ∃ y : OrdV s, s.targetHead y h = .inl w ∧ retains s y h ω} *
            (offerDist s hd).probOf (⋂ u ∈ T, F u)| ≤
          (if h = c then β ^ (r + 1) else 0) +
          (if ∃ y ∈ T, s.targetHead y h = .inl w then β ^ (r + 1) else 0) +
          β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) := by
        intro h hh
        rcases (Finset.mem_filter.1 hh).2 with ⟨y, hyw⟩
        have hEv : {ω : OfferSpace s | ∃ y' : OrdV s, s.targetHead y' h = .inl w ∧ retains s y' h ω} =
            {ω | retains s y h ω} := by
          ext ω; simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y', hy'w, hr'⟩
            exact (targetHead_injective_tail s h (hy'w.trans hyw.symm)) ▸ hr'
          · intro hr'; exact ⟨y, hyw, hr'⟩
        rw [hEv]
        have hpy_le : (offerDist s hd).probOf {ω | retains s y h ω} ≤ β := by
          have hsub : {ω | retains s y h ω} ⊆ {ω | rawOffer s ω y = some h} :=
            fun ω hr' => by simp [rawOffer, hr'.1.1]
          exact ((offerDist s hd).probOf_mono hsub).trans (le_of_eq (offerDist_probOf_rawOffer_eq s hd y h))
        have hpT_le : (offerDist s hd).probOf (⋂ u ∈ T, F u) ≤ β ^ r := by
          rw [← hT_card]; exact htuple_pr T
        have hprod_le : (offerDist s hd).probOf {ω | retains s y h ω} *
            (offerDist s hd).probOf (⋂ u ∈ T, F u) ≤ β ^ (r + 1) := by
          rw [pow_succ']
          exact mul_le_mul hpy_le hpT_le ((offerDist s hd).probOf_nonneg _) hβ_nn
        have hrest_nn : 0 ≤ β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β) := by
          positivity
        by_cases hhc : h = c
        · subst hhc
          have hy_eq_v : y = v := targetHead_injective_tail s h (hyw.trans hvc.symm)
          subst hy_eq_v
          have hdisj_yT : y ∉ T := fun hyT => s.Ho.loopless.irrefl y (hT_sub y hyT)
          -- Bound joint prob by `Pr(rawOffer y = h ∧ ∀ u ∈ T, rawOffer u = h) = β ^ (r + 1)`.
          have hjoint_le : (offerDist s hd).probOf ({ω | retains s y h ω} ∩ ⋂ u ∈ T, F u) ≤
              β ^ (r + 1) := by
            have hsub : ({ω | retains s y h ω} ∩ ⋂ u ∈ T, F u) ⊆
                ⋂ u ∈ insert y T, {ω | rawOffer s ω u = some h} := by
              rintro ω ⟨h1, h2⟩
              refine Set.mem_iInter₂.2 fun u hu => ?_
              rcases Finset.mem_insert.1 hu with rfl | huT
              · simp [rawOffer, h1.1.1]
              · simp [rawOffer, (Set.mem_iInter₂.1 h2 u huT).1.1]
            refine ((offerDist s hd).probOf_mono hsub).trans ?_
            unfold offerDist
            have hdisj : ((insert y T : Finset (OrdV s)) : Set (OrdV s)).PairwiseDisjoint
                (fun u => ({u} : Finset (OrdV s))) :=
              fun u₁ _ u₂ _ hne => Finset.disjoint_singleton.2 hne
            rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ (insert y T) _ (fun u => {u})
              (fun u _ ω₁ ω₂ hEq => by simp [rawOffer, hEq u (Finset.mem_singleton_self u)]) hdisj]
            have heq : ∀ u ∈ insert y T, (prodDist (vertexOfferDist s hd)).probOf
                {ω | rawOffer s ω u = some h} = β := fun u _ => offerDist_probOf_rawOffer_eq s hd u h
            rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_insert_of_notMem hdisj_yT, hT_card]
          have habs : |(offerDist s hd).probOf ({ω | retains s y h ω} ∩ ⋂ u ∈ T, F u) -
              (offerDist s hd).probOf {ω | retains s y h ω} *
              (offerDist s hd).probOf (⋂ u ∈ T, F u)| ≤ β ^ (r + 1) := by
            rw [abs_le]
            have ha := (offerDist s hd).probOf_nonneg ({ω | retains s y h ω} ∩ ⋂ u ∈ T, F u)
            have hb : 0 ≤ (offerDist s hd).probOf {ω | retains s y h ω} *
                (offerDist s hd).probOf (⋂ u ∈ T, F u) :=
              mul_nonneg ((offerDist s hd).probOf_nonneg _) ((offerDist s hd).probOf_nonneg _)
            constructor <;> linarith
          have h2_nn : 0 ≤ (if ∃ y' ∈ T, s.targetHead y' h = .inl w then β ^ (r + 1) else 0) := by
            split_ifs <;> positivity
          simp only [↓reduceIte]
          linarith
        · by_cases hyT : y ∈ T
          · -- Disjoint because `ω y` cannot be both `some (h, true)` and `some (c, true)`.
            have hemp : ({ω | retains s y h ω} ∩ ⋂ u ∈ T, F u) = ∅ := by
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_and]
              intro hr1 hall
              have hr2 := hall y hyT
              have hEq : some (h, true) = some (c, true) := hr1.1.1.symm.trans hr2.1.1
              exact hhc (congrArg Prod.fst (Option.some.inj hEq))
            rw [hemp, FinDist.probOf_empty, zero_sub, abs_neg,
              abs_of_nonneg (mul_nonneg ((offerDist s hd).probOf_nonneg _) ((offerDist s hd).probOf_nonneg _))]
            have hex : ∃ y' ∈ T, s.targetHead y' h = .inl w := ⟨y, hyT, hyw⟩
            simp only [hhc, hex, ↓reduceIte, zero_add]
            linarith
          · -- Non-colliding: apply `abs_cov_retains_tuple_noncolliding`.
            have hnc := abs_cov_retains_tuple_noncolliding s hd hvc hyw hhc hT_sub hyT
            rw [hT_card] at hnc
            have h1_nn : 0 ≤ (if h = c then β ^ (r + 1) else 0) := by simp [hhc]
            have h2_nn : 0 ≤ (if ∃ y' ∈ T, s.targetHead y' h = .inl w then β ^ (r + 1) else 0) := by
              split_ifs <;> positivity
            linarith
      have hsum_h := Finset.sum_le_sum hh_bound
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_h
      have hs1 : (∑ h ∈ Hw, if h = c then β ^ (r + 1) else 0) ≤ β ^ (r + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Hw.filter fun h => h = c).card ≤ 1 :=
          Finset.card_le_one.2 fun h1 hh1 h2 hh2 =>
            (Finset.mem_filter.1 hh1).2.trans (Finset.mem_filter.1 hh2).2.symm
        have h1 : ((Hw.filter fun h => h = c).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        nlinarith [pow_nonneg hβ_nn (r + 1)]
      have hs2 : (∑ h ∈ Hw, if ∃ y ∈ T, s.targetHead y h = .inl w then β ^ (r + 1) else 0) ≤
          (r : ℝ) * β ^ (r + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        -- Each `y ∈ T` has at most 1 color `h` with `s.targetHead y h = .inl w`.
        have hcard : (Hw.filter fun h => ∃ y ∈ T, s.targetHead y h = .inl w).card ≤ T.card := by
          have hsub : (Hw.filter fun h => ∃ y ∈ T, s.targetHead y h = .inl w) ⊆
              T.biUnion fun y => Finset.univ.filter fun h => s.targetHead y h = .inl w := by
            intro h hh
            rcases (Finset.mem_filter.1 hh).2 with ⟨y, hyT, hyh⟩
            exact Finset.mem_biUnion.2 ⟨y, hyT, Finset.mem_filter.2 ⟨Finset.mem_univ h, hyh⟩⟩
          calc
            (Hw.filter fun h => ∃ y ∈ T, s.targetHead y h = .inl w).card ≤
                ∑ y ∈ T, (Finset.univ.filter fun h => s.targetHead y h = .inl w).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ T, 1 := Finset.sum_le_sum fun y _ =>
              Finset.card_le_one.2 fun h1 hh1 h2 hh2 =>
                targetHead_injective_color s y
                  ((Finset.mem_filter.1 hh1).2.trans (Finset.mem_filter.1 hh2).2.symm)
            _ = T.card := by simp
        have hr_le : ((Hw.filter fun h => ∃ y ∈ T, s.targetHead y h = .inl w).card : ℝ) ≤ (r : ℝ) := by
          rw [← hT_card]; exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hr_le (pow_nonneg hβ_nn (r + 1))
      have hs3 : (Hw.card : ℝ) * (β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β)) ≤
          (p.mainN s.q : ℝ) * (β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β)) := by
        have hHw : (Hw.card : ℝ) ≤ (p.mainN s.q : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        exact mul_le_mul_of_nonneg_right hHw (by positivity)
      linarith
    have hsum_T := (Finset.sum_le_sum hT_bound).trans_eq (by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul])
    -- Simplify RHS: `C(|Nv|, r) * β^r * ((r + 1) * β + n * 40 * (r + 1) * (log q)^4 * β^2)`.
    have hchoose_β : (Nv.card.choose r : ℝ) * β ^ r ≤ (2 * TCC4Params.γ) ^ r / (r.factorial : ℝ) := by
      calc
        (Nv.card.choose r : ℝ) * β ^ r ≤ ((Nv.card : ℝ) * β) ^ r / (r.factorial : ℝ) :=
          choose_mul_pow_le_div_factorial Nv.card r hβ_nn
        _ ≤ (2 * TCC4Params.γ) ^ r / (r.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hβ_nn) hNv_β_le r)
            (Nat.cast_nonneg _)
    have hrew : (Nv.card.choose r : ℝ) *
        (β ^ (r + 1) + (r : ℝ) * β ^ (r + 1) +
          (p.mainN s.q : ℝ) * (β ^ (r + 1) * (40 * ((r + 1 : ℕ) : ℝ) * (Real.log (s.q : ℝ)) ^ 4 * β))) =
        ((Nv.card.choose r : ℝ) * β ^ r) * ((r + 1 : ℕ) : ℝ) *
          (β * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4)) := by
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      have hnβ : (p.mainN s.q : ℝ) * β = TCC4Params.γ := by dsimp [β]; field_simp [hn_pos.ne']
      rw [hcast, pow_succ]
      calc
        (Nv.card.choose r : ℝ) *
            (β ^ r * β + (r : ℝ) * (β ^ r * β) +
              (p.mainN s.q : ℝ) * (β ^ r * β * (40 * ((r : ℝ) + 1) * (Real.log (s.q : ℝ)) ^ 4 * β))) =
          ((Nv.card.choose r : ℝ) * β ^ r) * ((r : ℝ) + 1) *
            (β * (1 + 40 * ((p.mainN s.q : ℝ) * β) * (Real.log (s.q : ℝ)) ^ 4)) := by ring
        _ = ((Nv.card.choose r : ℝ) * β ^ r) * ((r : ℝ) + 1) *
            (β * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4)) := by rw [hnβ]
    rw [hrew] at hsum_T
    have hbracket : β * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4) ≤
        5 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by
      dsimp [β]
      rw [show TCC4Params.γ / (p.mainN s.q : ℝ) * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4) =
          (TCC4Params.γ * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4)) / (p.mainN s.q : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      rw [γ_eq]
      nlinarith
    have hfac_step : ((2 * TCC4Params.γ) ^ r / (r.factorial : ℝ)) * ((r + 1 : ℕ) : ℝ) ≤
        2 * (1 / 2 : ℝ) ^ r := by
      rw [show (2 * TCC4Params.γ) ^ r / (r.factorial : ℝ) * ((r + 1 : ℕ) : ℝ) =
          (2 * TCC4Params.γ) ^ r * (((r + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) by ring]
      have h1 : (2 * TCC4Params.γ) ^ r ≤ (1 / 2 : ℝ) ^ r :=
        pow_le_pow_left₀ (by have := γ_pos; positivity) h2γ_le_half r
      have h2 := succ_div_factorial_le_two r
      have h3 : 0 ≤ ((r + 1 : ℕ) : ℝ) / (r.factorial : ℝ) := by positivity
      calc
        (2 * TCC4Params.γ) ^ r * (((r + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) ≤
            (1 / 2 : ℝ) ^ r * 2 := mul_le_mul h1 h2 h3 (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ r := by ring
    refine hsum_T.trans ?_
    calc
      ((Nv.card.choose r : ℝ) * β ^ r) * ((r + 1 : ℕ) : ℝ) *
          (β * (1 + 40 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 4)) ≤
        ((2 * TCC4Params.γ) ^ r / (r.factorial : ℝ) * ((r + 1 : ℕ) : ℝ)) *
          (5 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hchoose_β (Nat.cast_nonneg _)) hbracket
          (by have := γ_pos; positivity) (by have := γ_pos; positivity)
      _ ≤ (2 * (1 / 2 : ℝ) ^ r) * (5 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac_step (by positivity)
      _ = (1 / 2 : ℝ) ^ r * (10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := by ring
  -- Sum over `r = 1 .. 2k` and add the tail `4 / n`.
  have hmain_sum :
      (∑ r ∈ Finset.Icc 1 (2 * k),
        ∑ T ∈ Nv.powersetCard r,
          |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ ⋂ u ∈ T, F u) -
            (offerDist s hd).probOf {ω | realHit s ω w} *
            (offerDist s hd).probOf (⋂ u ∈ T, F u)|) ≤
      10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 1 (2 * k),
            (1 / 2 : ℝ) ^ r * (10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) :=
        Finset.sum_le_sum hmain_r
      _ = (∑ r ∈ Finset.Icc 1 (2 * k), (1 / 2 : ℝ) ^ r) *
            (10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_half_pow_Icc_le_one (2 * k)) (by positivity)
      _ = 10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := one_mul _
  have h4_le : 4 / (p.mainN s.q : ℝ) ≤ 4 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hfinal : 10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) +
      4 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) ≤
      20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by
    have hnn : 0 ≤ (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by positivity
    linarith [show 10 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) +
        4 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) =
        14 * ((Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) by ring,
      show 20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) =
        20 * ((Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) by ring]
  linarith

/-- Exact reduction from `JBit` covariance on `pilotDist` to `realHit` covariance on `offerDist`
(with covariance identically `0` for virtual heads `.inr uc`). -/
lemma pilotDist_cov_JBit_toOffer_le (hd : 20 ≤ s.d) (h : s.Head) (A : Set (OfferSpace s)) :
    |(pilotDist s hd).probOf ({z | JBit s z h = true} ∩ {z | toOffer s z ∈ A}) -
      TCC4Params.γ * (offerDist s hd).probOf A| ≤
    match h with
    | .inl w =>
      |(offerDist s hd).probOf ({ω | realHit s ω w} ∩ A) -
        (offerDist s hd).probOf {ω | realHit s ω w} * (offerDist s hd).probOf A|
    | .inr _ => 0 := by
  classical
  let S_ord : Finset (PilotCoord s) := Finset.univ.image Sum.inl
  have hdep_A : EventDependsOn {z : PilotSpace s | toOffer s z ∈ A} S_ord := by
    intro z₁ z₂ hEq
    have hto : toOffer s z₁ = toOffer s z₂ := funext fun u =>
      hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
    simp [hto]
  cases h with
  | inr uc =>
    dsimp only
    have hdep_J : EventDependsOn {z : PilotSpace s | JBit s z (.inr uc) = true} {.inr (.inr uc)} := by
      intro z₁ z₂ hEq
      have h2 := hEq (.inr (.inr uc)) (Finset.mem_singleton_self _)
      simp [JBit, h2]
    have hdisj : Disjoint ({.inr (.inr uc)} : Finset (PilotCoord s)) S_ord := by
      rw [Finset.disjoint_singleton_left]; simp [S_ord]
    unfold pilotDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_J hdep_A hdisj]
    change |(pilotDist s hd).probOf {z | JBit s z (.inr uc) = true} *
        (pilotDist s hd).probOf {z | toOffer s z ∈ A} -
      TCC4Params.γ * (offerDist s hd).probOf A| ≤ 0
    rw [pilotDist_probOf_JBit s hd (.inr uc), pilotDist_probOf_toOffer s hd A]
    simp
  | inl w =>
    dsimp only
    -- Split `{JBit (.inl w) = true} ∩ {toOffer ∈ A}` into `{realHit w ∧ A}` and `{¬ realHit w ∧ A ∧ ghost = true}`.
    let Ehit : Set (PilotSpace s) := {z | realHit s (toOffer s z) w ∧ toOffer s z ∈ A}
    let Emiss : Set (PilotSpace s) := {z | ¬ realHit s (toOffer s z) w ∧ toOffer s z ∈ A}
    let Gcoin : Set (PilotSpace s) := {z | z (.inr (.inl w)) = true}
    have hdecomp : ({z : PilotSpace s | JBit s z (.inl w) = true} ∩ {z | toOffer s z ∈ A}) =
        Ehit ∪ (Emiss ∩ Gcoin) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, JBit, Ehit, Emiss, Gcoin]
      by_cases hh : realHit s (toOffer s z) w <;> cases z (.inr (.inl w)) <;> simp [hh]
    have hdisj_u : Disjoint Ehit (Emiss ∩ Gcoin) := by
      rw [Set.disjoint_left]; rintro z ⟨hh, _⟩ ⟨⟨hnh, _⟩, _⟩; exact hnh hh
    rw [hdecomp, FinDist.probOf_union_eq_of_disjoint _ hdisj_u]
    have hdep_miss : EventDependsOn Emiss S_ord := by
      intro z₁ z₂ hEq
      have hto : toOffer s z₁ = toOffer s z₂ := funext fun u =>
        hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
      simp [Emiss, hto]
    have hdep_coin : EventDependsOn Gcoin {.inr (.inl w)} := by
      intro z₁ z₂ hEq
      have h2 := hEq (.inr (.inl w)) (Finset.mem_singleton_self _)
      simp [Gcoin, h2]
    have hdisj_mc : Disjoint S_ord {.inr (.inl w)} := by
      rw [Finset.disjoint_singleton_right]; simp [S_ord]
    have hmiss_coin : (pilotDist s hd).probOf (Emiss ∩ Gcoin) =
        (pilotDist s hd).probOf Emiss * ghostProb s hd (.inl w) := by
      unfold pilotDist
      rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep_miss hdep_coin hdisj_mc]
      congr 1
      have h1 := prodDist_probOf_coord (pilotCoordDist s hd) (.inr (.inl w)) ({true} : Set Bool)
      have hset : Gcoin = {z : PilotSpace s | z (.inr (.inl w)) ∈ ({true} : Set Bool)} := rfl
      rw [hset]
      exact h1.trans (FinDist.bernoulli_probOf_true _
        (ghostProb_bounds s hd (.inl w)).1 (ghostProb_bounds s hd (.inl w)).2)
    have hhit_eq : (pilotDist s hd).probOf Ehit = (offerDist s hd).probOf ({ω | realHit s ω w} ∩ A) := by
      have hset : Ehit = {z | toOffer s z ∈ ({ω | realHit s ω w} ∩ A)} := rfl
      rw [hset]; exact pilotDist_probOf_toOffer s hd _
    have hmiss_eq : (pilotDist s hd).probOf Emiss =
        (offerDist s hd).probOf A - (offerDist s hd).probOf ({ω | realHit s ω w} ∩ A) := by
      have hset : Emiss = {z | toOffer s z ∈ (A \ {ω | realHit s ω w})} := by
        ext z; simp [Emiss, and_comm]
      rw [hset, pilotDist_probOf_toOffer s hd _, FinDist.probOf_sdiff, Set.inter_comm]
    rw [hmiss_coin, hhit_eq, hmiss_eq]
    set rw := (offerDist s hd).probOf {ω | realHit s ω w}
    set gw := ghostProb s hd (.inl w)
    have hgw_def : gw = (TCC4Params.γ - rw) / (1 - rw) := rfl
    have hrw_le : rw ≤ TCC4Params.g := realHitProb_le_g s hd w
    have hden_pos : 0 < 1 - rw := by linarith [TCC4Params.g_lt_γ, γ_lt_one]
    have h1mgw_nn : 0 ≤ 1 - gw := by linarith [(ghostProb_bounds s hd (.inl w)).2]
    have h1mgw_le : 1 - gw ≤ 1 := by linarith [(ghostProb_bounds s hd (.inl w)).1]
    have hγ_id : (1 - gw) * rw + gw = TCC4Params.γ := by
      rw [hgw_def]; field_simp [hden_pos.ne']; ring
    have halg :
        (offerDist s hd).probOf ({ω | realHit s ω w} ∩ A) +
          ((offerDist s hd).probOf A - (offerDist s hd).probOf ({ω | realHit s ω w} ∩ A)) * gw -
          TCC4Params.γ * (offerDist s hd).probOf A =
        (1 - gw) * ((offerDist s hd).probOf ({ω | realHit s ω w} ∩ A) -
          rw * (offerDist s hd).probOf A) := by
      rw [← hγ_id]; ring
    rw [halg, abs_mul, abs_of_nonneg h1mgw_nn]
    exact mul_le_of_le_one_left (abs_nonneg _) h1mgw_le

/-- Summed expectation deviation for Step-1 `htails_W`:
`|E[∑_{c ∈ Q_k} 1_{c ∈ L_rem v} (1_{J(T_c(v))} - γ)]| ≤ 20 * (log q)^4`. -/
theorem expect_JBit_Lrem_bin_dev_le (hd : 20 ≤ s.d) (v : OrdV s) (k : Fin p.B) :
    |(pilotDist s hd).expect (fun z =>
        ∑ c ∈ colorBin p s.q k,
          if c ∈ LremSet s (toOffer s z) v then
            (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0)| ≤
    20 * (Real.log (s.q : ℝ)) ^ 4 := by
  classical
  rw [FinDist.expect_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hterm : ∀ c ∈ colorBin p s.q k,
      |(pilotDist s hd).expect (fun z =>
        if c ∈ LremSet s (toOffer s z) v then
          (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
        else 0)| ≤
      20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) := by
    intro c _
    have hexp_eq :
        (pilotDist s hd).expect (fun z =>
          if c ∈ LremSet s (toOffer s z) v then
            (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0) =
        (pilotDist s hd).probOf
          ({z | JBit s z (s.targetHead v c) = true} ∩ {z | toOffer s z ∈ {ω | c ∈ LremSet s ω v}}) -
        TCC4Params.γ * (offerDist s hd).probOf {ω | c ∈ LremSet s ω v} := by
      have hfun : (fun z : PilotSpace s =>
            if c ∈ LremSet s (toOffer s z) v then
              (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
            else 0) =
          fun z => FinDist.ind
            ({z' | JBit s z' (s.targetHead v c) = true} ∩
              {z' | toOffer s z' ∈ {ω | c ∈ LremSet s ω v}}) z -
            TCC4Params.γ * FinDist.ind {z' | toOffer s z' ∈ {ω | c ∈ LremSet s ω v}} z := by
        funext z
        by_cases hc : c ∈ LremSet s (toOffer s z) v <;>
          cases hJ : JBit s z (s.targetHead v c) <;>
          simp [FinDist.ind, hc, hJ]
      rw [hfun, FinDist.expect_sub, FinDist.expect_const_mul, FinDist.expect_ind, FinDist.expect_ind,
        pilotDist_probOf_toOffer s hd _]
    rw [hexp_eq]
    have hred := pilotDist_cov_JBit_toOffer_le s hd (s.targetHead v c) {ω | c ∈ LremSet s ω v}
    cases hth : s.targetHead v c with
    | inl w =>
      rw [hth] at hred
      exact hred.trans (cov_realHit_Lrem_le s hd v c w hth)
    | inr uc =>
      rw [hth] at hred
      exact hred.trans (by positivity)
  calc
    ∑ c ∈ colorBin p s.q k,
        |(pilotDist s hd).expect (fun z =>
          if c ∈ LremSet s (toOffer s z) v then
            (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0)| ≤
      ∑ _c ∈ colorBin p s.q k, 20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ) :=
      Finset.sum_le_sum hterm
    _ = ((colorBin p s.q k).card : ℝ) * (20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p.mainN s.q : ℝ) * (20 * (Real.log (s.q : ℝ)) ^ 4 / (p.mainN s.q : ℝ)) := by
      have hcard : ((colorBin p s.q k).card : ℝ) ≤ (p.mainN s.q : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (colorBin p s.q k)).trans (by simp)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 20 * (Real.log (s.q : ℝ)) ^ 4 := by field_simp [hn_pos.ne']

open Classical in
/-- Summed expectation deviation for Step-1 `htails_U`:
`|E[∑_{u ∈ N_{Ho}(v)} 1_{u ∈ V_rem} (1_{J(T_c(u))} - γ)]| ≤ 40`. -/
theorem expect_JBit_Vrem_Ho_dev_le (hd : 20 ≤ s.d) (v : OrdV s) (c : Fin (p.mainN s.q)) :
    |(pilotDist s hd).expect (fun z =>
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ VremSet s (toOffer s z) then
            (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0)| ≤
    40 := by
  classical
  rw [FinDist.expect_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  have hterm : ∀ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
      |(pilotDist s hd).expect (fun z =>
        if u ∈ VremSet s (toOffer s z) then
          (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
        else 0)| ≤
      20 / (p.mainN s.q : ℝ) := by
    intro u _
    have hexp_eq :
        (pilotDist s hd).expect (fun z =>
          if u ∈ VremSet s (toOffer s z) then
            (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0) =
        (pilotDist s hd).probOf
          ({z | JBit s z (s.targetHead u c) = true} ∩ {z | toOffer s z ∈ {ω | inVrem s ω u}}) -
        TCC4Params.γ * (offerDist s hd).probOf {ω | inVrem s ω u} := by
      have hfun : (fun z : PilotSpace s =>
            if u ∈ VremSet s (toOffer s z) then
              (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
            else 0) =
          fun z => FinDist.ind
            ({z' | JBit s z' (s.targetHead u c) = true} ∩
              {z' | toOffer s z' ∈ {ω | inVrem s ω u}}) z -
            TCC4Params.γ * FinDist.ind {z' | toOffer s z' ∈ {ω | inVrem s ω u}} z := by
        funext z
        have hmem : (u ∈ VremSet s (toOffer s z)) ↔ inVrem s (toOffer s z) u := by
          simp [VremSet]
        by_cases hu : inVrem s (toOffer s z) u <;>
          cases hJ : JBit s z (s.targetHead u c) <;>
          simp [FinDist.ind, hmem, hu, hJ]
      rw [hfun, FinDist.expect_sub, FinDist.expect_const_mul, FinDist.expect_ind, FinDist.expect_ind,
        pilotDist_probOf_toOffer s hd _]
    rw [hexp_eq]
    have hred := pilotDist_cov_JBit_toOffer_le s hd (s.targetHead u c) {ω | inVrem s ω u}
    cases hth : s.targetHead u c with
    | inl w =>
      rw [hth] at hred
      exact hred.trans (cov_realHit_inVrem_le s hd w u)
    | inr uc =>
      rw [hth] at hred
      exact hred.trans (by positivity)
  have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
    (d_div_mainN_le_Dstar p s.hq_lo).trans (Dstar_lt_two p).le
  calc
    ∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
        |(pilotDist s hd).expect (fun z =>
          if u ∈ VremSet s (toOffer s z) then
            (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0)| ≤
      ∑ _u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u), 20 / (p.mainN s.q : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).card : ℕ) : ℝ) *
          (20 / (p.mainN s.q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s.d : ℝ) * (20 / (p.mainN s.q : ℝ)) := by
      have hcard : (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).card : ℕ) : ℝ) ≤ (s.d : ℝ) := by
        exact_mod_cast card_Ho_neighbors_le s v
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 20 * ((s.d : ℝ) / (p.mainN s.q : ℝ)) := by ring
    _ ≤ 20 * 2 := by linarith
    _ = 40 := by norm_num

end PilotDecorrelationBounds

end TCC4.M2
