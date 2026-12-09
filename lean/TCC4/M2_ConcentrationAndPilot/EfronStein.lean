module

public import TCC4.Contracts
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Lemma 3.1: Efron–Stein Dyadic `p`-Norm Moment Inequality

Proves `TCC4.LocalConcentrationStmt` on finite product probability spaces `prodDist ν`:
1. `efron_stein_variance`: For `p = 2`, `E[(Y - E[Y])^2] ≤ ∑_i E[(Y - Ydel i)^2]`.
2. `poly_young_ineq`: Elementary polynomial Young inequality
   `q * x ^ (q - 1) * y ≤ (q - 1) * x ^ q + y ^ q` for `x, y ≥ 0` and `q ≥ 1`.
3. `efron_stein_local_concentration`: Dyadic induction `m → m + 1` proving `LocalConcentrationStmt`.
4. `moment_tail_of_good_event`: Reusable Markov + good-event tail wrapper for Section 4 concentration.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.ProbTools

section ConditionalExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Conditional expectation of `f` averaging over coordinates in `S` while fixing `Sᶜ`. -/
noncomputable def condExp (ν : ∀ i, FinDist (α i)) (S : Finset ι)
    (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) : ℝ :=
  (prodDist (fun i : {i // i ∈ S} => ν i.1)).expect
    (fun x => f (combine S x (fun i : {i // i ∉ S} => ω i.1)))

omit [Fintype ι] in
lemma condExp_empty (ν : ∀ i, FinDist (α i)) (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condExp ν ∅ f ω = f ω := by
  unfold condExp
  have hconst : ∀ x : (i : {i // i ∈ (∅ : Finset ι)}) → α i.1,
      f (combine ∅ x (fun i : {i // i ∉ (∅ : Finset ι)} => ω i.1)) = f ω := by
    intro x
    congr 1
  calc
    (prodDist (fun i : {i // i ∈ (∅ : Finset ι)} => ν i.1)).expect
        (fun x => f (combine ∅ x (fun i : {i // i ∉ (∅ : Finset ι)} => ω i.1))) =
      (prodDist (fun i : {i // i ∈ (∅ : Finset ι)} => ν i.1)).expect (fun _ => f ω) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hconst x]
    _ = f ω := FinDist.expect_const _ _

lemma condExp_univ (ν : ∀ i, FinDist (α i)) (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condExp ν Finset.univ f ω = (prodDist ν).expect f := by
  unfold condExp
  symm
  exact prodDist_expect_eq_marginal ν (S := Finset.univ)
    (f := f) (fun _ _ hEq => by
      congr 1
      ext i
      exact hEq i (Finset.mem_univ i))
    (fun i : {i // i ∉ (Finset.univ : Finset ι)} => ω i.1)

lemma condExp_dependsOn_compl (ν : ∀ i, FinDist (α i)) (S : Finset ι)
    (f : (∀ i, α i) → ℝ) :
    ProbTools.DependsOn (condExp ν S f) Sᶜ := by
  intro ω₁ ω₂ h
  unfold condExp
  congr 1
  ext x
  congr 1
  ext i
  dsimp [combine]
  split_ifs with hi
  · rfl
  · exact h i (Finset.mem_compl.2 hi)

omit [Fintype ι] in
lemma condExp_sub (ν : ∀ i, FinDist (α i)) (S : Finset ι)
    (f g : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condExp ν S (fun z => f z - g z) ω = condExp ν S f ω - condExp ν S g ω := by
  unfold condExp
  exact FinDist.expect_sub _ _ _

lemma expect_condExp (ν : ∀ i, FinDist (α i)) (S : Finset ι) (f : (∀ i, α i) → ℝ) :
    (prodDist ν).expect (condExp ν S f) = (prodDist ν).expect f := by
  rw [prodDist_expect_fubini (S := Sᶜ) ν (condExp ν S f)]
  rw [prodDist_expect_fubini (S := Sᶜ) ν f]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hconst : ∀ y : (i : {i // i ∉ Sᶜ}) → α i.1,
      condExp ν S f (combine Sᶜ x y) =
        (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).expect (fun z => f (combine Sᶜ x z)) := by
    intro y
    unfold condExp
    let e : {i // i ∈ S} ≃ {i // i ∉ Sᶜ} := Equiv.subtypeEquivRight fun i => by simp
    let ePi : ((i : {i // i ∈ S}) → α i.1) ≃ ((i : {i // i ∉ Sᶜ}) → α i.1) :=
      { toFun := fun u i => u (e.symm i)
        invFun := fun v i => v (e i)
        left_inv := fun u => by ext i; rfl
        right_inv := fun v => by ext i; rfl }
    unfold FinDist.expect
    refine Fintype.sum_equiv ePi _ _ fun u => ?_
    have hprob :
        (prodDist (fun i : {i // i ∈ S} => ν i.1)).prob u =
          (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).prob (ePi u) := by
      dsimp [prodDist]
      refine Fintype.prod_equiv e _ _ fun i => ?_
      rfl
    have harg :
        combine S u (fun i : {i // i ∉ S} => combine Sᶜ x y i.1) = combine Sᶜ x (ePi u) := by
      ext i
      by_cases hi : i ∈ S
      · have hni : i ∉ Sᶜ := by simp [hi]
        simp only [combine, hi, ↓reduceDIte, hni]
        rfl
      · have hic : i ∈ Sᶜ := Finset.mem_compl.2 hi
        simp [combine, hi, hic]
    dsimp only
    rw [hprob, harg]
  calc
    (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).expect
        (fun y => condExp ν S f (combine Sᶜ x y)) =
      (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).expect
        (fun _ => (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).expect (fun z => f (combine Sᶜ x z))) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hconst y]; rfl
    _ = (prodDist (fun i : {i // i ∉ Sᶜ} => ν i.1)).expect (fun z => f (combine Sᶜ x z)) :=
      FinDist.expect_const _ _

lemma expect_mul_sub_condExp_eq_zero (ν : ∀ i, FinDist (α i)) (S : Finset ι)
    (f g : (∀ i, α i) → ℝ) (hg : ProbTools.DependsOn g Sᶜ) :
    (prodDist ν).expect (fun ω => (f ω - condExp ν S f ω) * g ω) = 0 := by
  have h1 :
      (prodDist ν).expect (fun ω => (f ω - condExp ν S f ω) * g ω) =
        (prodDist ν).expect (condExp ν S (fun ω => (f ω - condExp ν S f ω) * g ω)) :=
    (expect_condExp ν S _).symm
  rw [h1]
  have hzero : ∀ ω, condExp ν S (fun z => (f z - condExp ν S f z) * g z) ω = 0 := by
    intro ω
    unfold condExp
    have hconst_c : ∀ x : (i : {i // i ∈ S}) → α i.1,
        condExp ν S f (combine S x (fun i : {i // i ∉ S} => ω i.1)) = condExp ν S f ω := by
      intro x
      exact condExp_dependsOn_compl ν S f _ _ fun i hi => by
        simp [combine, Finset.mem_compl.1 hi]
    have hconst_g : ∀ x : (i : {i // i ∈ S}) → α i.1,
        g (combine S x (fun i : {i // i ∉ S} => ω i.1)) = g ω := by
      intro x
      exact hg _ _ fun i hi => by simp [combine, Finset.mem_compl.1 hi]
    calc
      (prodDist (fun i : {i // i ∈ S} => ν i.1)).expect
          (fun x => (f (combine S x (fun i : {i // i ∉ S} => ω i.1)) -
            condExp ν S f (combine S x (fun i : {i // i ∉ S} => ω i.1))) *
            g (combine S x (fun i : {i // i ∉ S} => ω i.1))) =
        (prodDist (fun i : {i // i ∈ S} => ν i.1)).expect
          (fun x => (f (combine S x (fun i : {i // i ∉ S} => ω i.1)) - condExp ν S f ω) * g ω) := by
          unfold FinDist.expect
          refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hconst_c x, hconst_g x]
      _ = (prodDist (fun i : {i // i ∈ S} => ν i.1)).expect
            (fun x => f (combine S x (fun i : {i // i ∉ S} => ω i.1)) - condExp ν S f ω) * g ω :=
          FinDist.expect_mul_const _ _ _
      _ = (condExp ν S f ω - condExp ν S f ω) * g ω := by
          rw [FinDist.expect_sub, FinDist.expect_const]
          rfl
      _ = 0 := by ring
  calc
    (prodDist ν).expect (condExp ν S (fun z => (f z - condExp ν S f z) * g z)) =
        (prodDist ν).expect (fun _ => (0 : ℝ)) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hzero ω]
    _ = 0 := FinDist.expect_const _ 0

lemma sq_expect_le_expect_sq {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (X : Ω → ℝ) :
    (μ.expect X) ^ 2 ≤ μ.expect (fun ω => (X ω) ^ 2) := by
  have hnn : 0 ≤ μ.expect (fun ω => (X ω - μ.expect X) ^ 2) :=
    μ.expect_nonneg fun ω => sq_nonneg _
  have hexp :
      μ.expect (fun ω => (X ω - μ.expect X) ^ 2) =
        μ.expect (fun ω => (X ω) ^ 2) - (μ.expect X) ^ 2 := by
    have hpt : (fun ω => (X ω - μ.expect X) ^ 2) =
        fun ω => (X ω) ^ 2 - 2 * μ.expect X * X ω + (μ.expect X) ^ 2 := by
      ext ω; ring
    rw [hpt, μ.expect_add, μ.expect_sub, μ.expect_const_mul, μ.expect_const]
    ring
  linarith

omit [Fintype ι] in
lemma sq_condExp_le_condExp_sq (ν : ∀ i, FinDist (α i)) (S : Finset ι)
    (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    (condExp ν S f ω) ^ 2 ≤ condExp ν S (fun z => (f z) ^ 2) ω :=
  sq_expect_le_expect_sq _ _

omit [Fintype ι] in
lemma condExp_insert_eq_comp (ν : ∀ i, FinDist (α i)) {i₀ : ι} {S : Finset ι} (hi₀ : i₀ ∉ S)
    (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condExp ν (insert i₀ S) f ω = condExp ν S (condExp ν {i₀} f) ω := by
  unfold condExp
  let μS := prodDist (fun i : {i // i ∈ S} => ν i.1)
  let μ1 := prodDist (fun i : {i // i ∈ ({i₀} : Finset ι)} => ν i.1)
  let μIS := prodDist (fun i : {i // i ∈ insert i₀ S} => ν i.1)
  let splitIS :
      ((i : {i // i ∈ insert i₀ S}) → α i.1) ≃
        ((i : {i // i ∈ S}) → α i.1) × ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1) :=
    { toFun := fun z =>
        (fun i => z ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
         fun i => z ⟨i.1, by
           have : i.1 = i₀ := Finset.mem_singleton.1 i.2
           rw [this]
           exact Finset.mem_insert_self i₀ S⟩)
      invFun := fun p i =>
        if h : i.1 ∈ S then p.1 ⟨i.1, h⟩
        else p.2 ⟨i.1, by
          rcases Finset.mem_insert.1 i.2 with hEq | hmem
          · exact Finset.mem_singleton.2 hEq
          · exact absurd hmem h⟩
      left_inv := fun z => by
        ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · have hi : i.1 = i₀ := Finset.mem_singleton.1 i.2
          have hni : i.1 ∉ S := fun h => hi₀ (hi ▸ h)
          simp [hni] }
  have hprob : ∀ p : ((i : {i // i ∈ S}) → α i.1) × ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1),
      μIS.prob (splitIS.symm p) = μS.prob p.1 * μ1.prob p.2 := by
    intro p
    change (∏ i : {i // i ∈ insert i₀ S}, (ν i.1).prob (splitIS.symm p i)) =
      (∏ i : {i // i ∈ S}, (ν i.1).prob (p.1 i)) *
        (∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.2 i))
    let e0 : {i // i ∈ insert i₀ S} := ⟨i₀, Finset.mem_insert_self i₀ S⟩
    rw [← Finset.mul_prod_erase (Finset.univ : Finset {i // i ∈ insert i₀ S}) _ (Finset.mem_univ e0)]
    have hfirst : (ν i₀).prob (splitIS.symm p e0) =
        ∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.2 i) := by
      have h1 : (∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.2 i)) =
          (ν i₀).prob (p.2 ⟨i₀, Finset.mem_singleton_self i₀⟩) := by
        let eSing : {i // i ∈ ({i₀} : Finset ι)} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨i₀, Finset.mem_singleton_self i₀⟩
            left_inv := fun i => Subtype.ext (Finset.mem_singleton.1 i.2).symm
            right_inv := fun _ => rfl }
        rw [Fintype.prod_equiv eSing _ (fun _ => (ν i₀).prob (p.2 ⟨i₀, Finset.mem_singleton_self i₀⟩))]
        · simp
        · intro i
          have hi : i = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
            Subtype.ext (Finset.mem_singleton.1 i.2)
          rw [hi]
      rw [h1]
      dsimp [splitIS, e0]
      simp [hi₀]
    have hrest :
        (∏ i ∈ Finset.univ.erase e0, (ν i.1).prob (splitIS.symm p i)) =
          ∏ i : {i // i ∈ S}, (ν i.1).prob (p.1 i) := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase e0)]
      let eRest : {i : {j // j ∈ insert i₀ S} // i ∈ Finset.univ.erase e0} ≃ {i // i ∈ S} :=
        { toFun := fun i => ⟨i.1.1, by
            have hne : i.1 ≠ e0 := (Finset.mem_erase.1 i.2).1
            rcases Finset.mem_insert.1 i.1.2 with hEq | hS
            · exact absurd (Subtype.ext hEq) hne
            · exact hS⟩
          invFun := fun i => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, by
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
            intro hEq
            have : i.1 = i₀ := congrArg Subtype.val hEq
            exact hi₀ (this ▸ i.2)⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun i => by ext; rfl }
      refine Fintype.prod_equiv eRest _ _ fun i => ?_
      have hmem : i.1.1 ∈ S := (eRest i).2
      dsimp [splitIS, eRest]
      simp [hmem]
      rfl
    rw [hfirst, hrest, mul_comm]
  have harg : ∀ p : ((i : {i // i ∈ S}) → α i.1) × ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1),
      combine (insert i₀ S) (splitIS.symm p) (fun i : {i // i ∉ insert i₀ S} => ω i.1) =
        combine {i₀} p.2 (fun i : {i // i ∉ ({i₀} : Finset ι)} =>
          combine S p.1 (fun j : {j // j ∉ S} => ω j.1) i.1) := by
    intro p
    ext i
    by_cases hS : i ∈ S
    · have hne : i ≠ i₀ := fun hEq => hi₀ (hEq ▸ hS)
      simp [combine, splitIS, hS, hne]
    · by_cases h0 : i = i₀
      · subst h0
        simp [combine, splitIS, hS]
      · simp [combine, hS, h0]
  unfold FinDist.expect
  change ∑ z, μIS.prob z * f (combine (insert i₀ S) z (fun i => ω i.1)) =
    ∑ x, μS.prob x * ∑ y, μ1.prob y *
      f (combine {i₀} y (fun i => combine S x (fun j => ω j.1) i.1))
  rw [Fintype.sum_equiv splitIS _
    (fun p => μIS.prob (splitIS.symm p) *
      f (combine (insert i₀ S) (splitIS.symm p) (fun i : {i // i ∉ insert i₀ S} => ω i.1)))
    (fun z => by
      have hz : splitIS.symm (splitIS z) = z := splitIS.left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hprob (x, y), harg (x, y)]
  ring

omit [Fintype ι] in
lemma condExp_insert_comm (ν : ∀ i, FinDist (α i)) {i₀ : ι} {S : Finset ι} (hi₀ : i₀ ∉ S)
    (f : (∀ i, α i) → ℝ) (ω : ∀ i, α i) :
    condExp ν {i₀} (condExp ν S f) ω = condExp ν S (condExp ν {i₀} f) ω := by
  rw [← condExp_insert_eq_comp ν hi₀ f ω]
  unfold condExp
  let μS := prodDist (fun i : {i // i ∈ S} => ν i.1)
  let μ1 := prodDist (fun i : {i // i ∈ ({i₀} : Finset ι)} => ν i.1)
  let μIS := prodDist (fun i : {i // i ∈ insert i₀ S} => ν i.1)
  let splitIS :
      ((i : {i // i ∈ insert i₀ S}) → α i.1) ≃
        ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1) × ((i : {i // i ∈ S}) → α i.1) :=
    { toFun := fun z =>
        (fun i => z ⟨i.1, by
           have : i.1 = i₀ := Finset.mem_singleton.1 i.2
           rw [this]
           exact Finset.mem_insert_self i₀ S⟩,
         fun i => z ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      invFun := fun p i =>
        if h : i.1 ∈ S then p.2 ⟨i.1, h⟩
        else p.1 ⟨i.1, by
          rcases Finset.mem_insert.1 i.2 with hEq | hmem
          · exact Finset.mem_singleton.2 hEq
          · exact absurd hmem h⟩
      left_inv := fun z => by
        ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · have hi : i.1 = i₀ := Finset.mem_singleton.1 i.2
          have hni : i.1 ∉ S := fun h => hi₀ (hi ▸ h)
          simp [hni]
        · simp [i.2] }
  have hprob : ∀ p : ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1) × ((i : {i // i ∈ S}) → α i.1),
      μIS.prob (splitIS.symm p) = μ1.prob p.1 * μS.prob p.2 := by
    intro p
    change (∏ i : {i // i ∈ insert i₀ S}, (ν i.1).prob (splitIS.symm p i)) =
      (∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.1 i)) *
        (∏ i : {i // i ∈ S}, (ν i.1).prob (p.2 i))
    let e0 : {i // i ∈ insert i₀ S} := ⟨i₀, Finset.mem_insert_self i₀ S⟩
    rw [← Finset.mul_prod_erase (Finset.univ : Finset {i // i ∈ insert i₀ S}) _ (Finset.mem_univ e0)]
    have hfirst : (ν i₀).prob (splitIS.symm p e0) =
        ∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.1 i) := by
      have h1 : (∏ i : {i // i ∈ ({i₀} : Finset ι)}, (ν i.1).prob (p.1 i)) =
          (ν i₀).prob (p.1 ⟨i₀, Finset.mem_singleton_self i₀⟩) := by
        let eSing : {i // i ∈ ({i₀} : Finset ι)} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨i₀, Finset.mem_singleton_self i₀⟩
            left_inv := fun i => Subtype.ext (Finset.mem_singleton.1 i.2).symm
            right_inv := fun _ => rfl }
        rw [Fintype.prod_equiv eSing _ (fun _ => (ν i₀).prob (p.1 ⟨i₀, Finset.mem_singleton_self i₀⟩))]
        · simp
        · intro i
          have hi : i = ⟨i₀, Finset.mem_singleton_self i₀⟩ :=
            Subtype.ext (Finset.mem_singleton.1 i.2)
          rw [hi]
      rw [h1]
      dsimp [splitIS, e0]
      simp [hi₀]
    have hrest :
        (∏ i ∈ Finset.univ.erase e0, (ν i.1).prob (splitIS.symm p i)) =
          ∏ i : {i // i ∈ S}, (ν i.1).prob (p.2 i) := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase e0)]
      let eRest : {i : {j // j ∈ insert i₀ S} // i ∈ Finset.univ.erase e0} ≃ {i // i ∈ S} :=
        { toFun := fun i => ⟨i.1.1, by
            have hne : i.1 ≠ e0 := (Finset.mem_erase.1 i.2).1
            rcases Finset.mem_insert.1 i.1.2 with hEq | hS
            · exact absurd (Subtype.ext hEq) hne
            · exact hS⟩
          invFun := fun i => ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, by
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
            intro hEq
            have : i.1 = i₀ := congrArg Subtype.val hEq
            exact hi₀ (this ▸ i.2)⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun i => by ext; rfl }
      refine Fintype.prod_equiv eRest _ _ fun i => ?_
      have hmem : i.1.1 ∈ S := (eRest i).2
      dsimp [splitIS, eRest]
      simp [hmem]
      rfl
    rw [hfirst, hrest]
  have harg : ∀ p : ((i : {i // i ∈ ({i₀} : Finset ι)}) → α i.1) × ((i : {i // i ∈ S}) → α i.1),
      combine (insert i₀ S) (splitIS.symm p) (fun i : {i // i ∉ insert i₀ S} => ω i.1) =
        combine S p.2 (fun i : {i // i ∉ S} =>
          combine {i₀} p.1 (fun j : {j // j ∉ ({i₀} : Finset ι)} => ω j.1) i.1) := by
    intro p
    ext i
    by_cases hS : i ∈ S
    · simp [combine, splitIS, hS]
    · by_cases h0 : i = i₀
      · subst h0
        simp [combine, splitIS, hS]
      · simp [combine, hS, h0]
  symm
  unfold FinDist.expect
  change ∑ z, μIS.prob z * f (combine (insert i₀ S) z (fun i => ω i.1)) =
    ∑ y, μ1.prob y * ∑ x, μS.prob x *
      f (combine S x (fun i => combine {i₀} y (fun j => ω j.1) i.1))
  rw [Fintype.sum_equiv splitIS _
    (fun p => μIS.prob (splitIS.symm p) *
      f (combine (insert i₀ S) (splitIS.symm p) (fun i : {i // i ∉ insert i₀ S} => ω i.1)))
    (fun z => by
      have hz : splitIS.symm (splitIS z) = z := splitIS.left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hprob (y, x), harg (y, x)]
  ring

/-- Efron–Stein variance inequality on any coordinate subset `S`. -/
lemma efron_stein_variance_subset (ν : ∀ i, FinDist (α i)) (f : (∀ i, α i) → ℝ) (S : Finset ι) :
    (prodDist ν).expect (fun ω => (f ω - condExp ν S f ω) ^ 2) ≤
      ∑ i ∈ S, (prodDist ν).expect (fun ω => (f ω - condExp ν {i} f ω) ^ 2) := by
  induction S using Finset.induction with
  | empty =>
    simp [condExp_empty]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have hsplit : ∀ ω,
        f ω - condExp ν (insert i S) f ω =
          (f ω - condExp ν S f ω) + (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) := by
      intro ω
      rw [condExp_insert_eq_comp ν hi, ← condExp_insert_comm ν hi]
      ring
    have hsq : ∀ ω,
        (f ω - condExp ν (insert i S) f ω) ^ 2 =
          (f ω - condExp ν S f ω) ^ 2 +
          (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) ^ 2 +
          2 * ((f ω - condExp ν S f ω) *
            (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω)) := by
      intro ω
      rw [hsplit ω]
      ring
    have hdep : ProbTools.DependsOn (fun ω => condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) Sᶜ := by
      have h1 := condExp_dependsOn_compl ν S f
      have h2 : ProbTools.DependsOn (condExp ν {i} (condExp ν S f)) Sᶜ := by
        intro ω₁ ω₂ hEq
        rw [condExp_insert_comm ν hi, ← condExp_insert_eq_comp ν hi,
          condExp_insert_comm ν hi, ← condExp_insert_eq_comp ν hi]
        exact condExp_dependsOn_compl ν (insert i S) f ω₁ ω₂ fun j hj =>
          hEq j (Finset.mem_compl.2 fun hjS => (Finset.mem_compl.1 hj) (Finset.mem_insert_of_mem hjS))
      intro ω₁ ω₂ hEq
      dsimp only
      rw [h1 ω₁ ω₂ hEq, h2 ω₁ ω₂ hEq]
    have hcross :
        (prodDist ν).expect (fun ω => (f ω - condExp ν S f ω) *
          (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω)) = 0 :=
      expect_mul_sub_condExp_eq_zero ν S f _ hdep
    have hterm2 :
        (prodDist ν).expect (fun ω => (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) ^ 2) ≤
          (prodDist ν).expect (fun ω => (f ω - condExp ν {i} f ω) ^ 2) := by
      have hcomm : ∀ ω,
          condExp ν S f ω - condExp ν {i} (condExp ν S f) ω =
            condExp ν S (fun z => f z - condExp ν {i} f z) ω := by
        intro ω
        rw [condExp_sub, condExp_insert_comm ν hi]
      calc
        (prodDist ν).expect (fun ω => (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) ^ 2) =
            (prodDist ν).expect (fun ω => (condExp ν S (fun z => f z - condExp ν {i} f z) ω) ^ 2) := by
          unfold FinDist.expect
          refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hcomm ω]
        _ ≤ (prodDist ν).expect (condExp ν S (fun z => (f z - condExp ν {i} f z) ^ 2)) :=
          (prodDist ν).expect_mono fun ω => sq_condExp_le_condExp_sq ν S _ ω
        _ = (prodDist ν).expect (fun ω => (f ω - condExp ν {i} f ω) ^ 2) :=
          expect_condExp ν S _
    have hexp_eq :
        (prodDist ν).expect (fun ω => (f ω - condExp ν (insert i S) f ω) ^ 2) =
          (prodDist ν).expect (fun ω => (f ω - condExp ν S f ω) ^ 2) +
          (prodDist ν).expect (fun ω => (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) ^ 2) := by
      have hfun : (fun ω => (f ω - condExp ν (insert i S) f ω) ^ 2) =
          fun ω => (f ω - condExp ν S f ω) ^ 2 +
            (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω) ^ 2 +
            2 * ((f ω - condExp ν S f ω) *
              (condExp ν S f ω - condExp ν {i} (condExp ν S f) ω)) := funext hsq
      rw [hfun, FinDist.expect_add, FinDist.expect_add, FinDist.expect_const_mul, hcross]
      ring
    linarith

/-- Least-squares optimality of `condExp ν {i} f` over any function independent of coordinate `i`. -/
lemma expect_sq_sub_condExp_le (ν : ∀ i, FinDist (α i)) (f g : (∀ i, α i) → ℝ) (i : ι)
    (hg : ∀ ω₁ ω₂ : ∀ j, α j, (∀ j, j ≠ i → ω₁ j = ω₂ j) → g ω₁ = g ω₂) :
    (prodDist ν).expect (fun ω => (f ω - condExp ν {i} f ω) ^ 2) ≤
      (prodDist ν).expect (fun ω => (f ω - g ω) ^ 2) := by
  have hdep_g : ProbTools.DependsOn g ({i} : Finset ι)ᶜ := by
    intro ω₁ ω₂ hEq
    exact hg ω₁ ω₂ fun j hj => hEq j (Finset.mem_compl.2 (by simpa using hj))
  have hdep_diff : ProbTools.DependsOn (fun ω => condExp ν {i} f ω - g ω) ({i} : Finset ι)ᶜ := by
    intro ω₁ ω₂ hEq
    dsimp only
    rw [condExp_dependsOn_compl ν {i} f ω₁ ω₂ hEq, hdep_g ω₁ ω₂ hEq]
  have hcross := expect_mul_sub_condExp_eq_zero ν {i} f (fun ω => condExp ν {i} f ω - g ω) hdep_diff
  have hexp :
      (prodDist ν).expect (fun ω => (f ω - g ω) ^ 2) =
        (prodDist ν).expect (fun ω => (f ω - condExp ν {i} f ω) ^ 2) +
        (prodDist ν).expect (fun ω => (condExp ν {i} f ω - g ω) ^ 2) := by
    have hpt : (fun ω => (f ω - g ω) ^ 2) =
        fun ω => (f ω - condExp ν {i} f ω) ^ 2 +
          (condExp ν {i} f ω - g ω) ^ 2 +
          2 * ((f ω - condExp ν {i} f ω) * (condExp ν {i} f ω - g ω)) := by
      ext ω; ring
    rw [hpt, FinDist.expect_add, FinDist.expect_add, FinDist.expect_const_mul, hcross]
    ring
  have hnn : 0 ≤ (prodDist ν).expect (fun ω => (condExp ν {i} f ω - g ω) ^ 2) :=
    (prodDist ν).expect_nonneg fun ω => sq_nonneg _
  linarith

/-- **Efron–Stein variance inequality (`p = 2`)** with arbitrary coordinate-deleted surrogates. -/
theorem efron_stein_variance (ν : ∀ i, FinDist (α i))
    (f : (∀ i, α i) → ℝ) (fdel : ι → (∀ i, α i) → ℝ)
    (hdel : ∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → fdel i ω₁ = fdel i ω₂) :
    (prodDist ν).expect (fun ω => (f ω - (prodDist ν).expect f) ^ 2) ≤
      (prodDist ν).expect (fun ω => ∑ i : ι, (f ω - fdel i ω) ^ 2) := by
  have h1 := efron_stein_variance_subset ν f Finset.univ
  have hLHS :
      (prodDist ν).expect (fun ω => (f ω - (prodDist ν).expect f) ^ 2) =
        (prodDist ν).expect (fun ω => (f ω - condExp ν Finset.univ f ω) ^ 2) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [condExp_univ]
    rfl
  rw [hLHS, FinDist.expect_sum]
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  exact expect_sq_sub_condExp_le ν f (fdel i) i (hdel i)

end ConditionalExpectation

section ElementaryMomentInequalities

/-- Polynomial Young inequality: `q * x ^ (q - 1) * y ≤ (q - 1) * x ^ q + y ^ q`
for `x, y ≥ 0` and `q ≥ 1`. -/
lemma poly_young_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * x ^ (q - 1) * y ≤ ((q - 1 : ℕ) : ℝ) * x ^ q + y ^ q := by
  have hdiff :
      ((q - 1 : ℕ) : ℝ) * x ^ q + y ^ q - (q : ℝ) * x ^ (q - 1) * y =
        ∑ k ∈ Finset.range q, (y - x) * (y ^ k - x ^ k) * x ^ (q - 1 - k) := by
    have hgeom : y ^ q - x ^ q = (y - x) * ∑ k ∈ Finset.range q, y ^ k * x ^ (q - 1 - k) := by
      have h := geom_sum₂_mul y x q
      rw [mul_comm] at h
      linarith
    have hsum_split :
        ∑ k ∈ Finset.range q, (y - x) * (y ^ k - x ^ k) * x ^ (q - 1 - k) =
          (y - x) * (∑ k ∈ Finset.range q, y ^ k * x ^ (q - 1 - k)) -
          (y - x) * (∑ k ∈ Finset.range q, x ^ (q - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < q := Finset.mem_range.1 hk
      have hexp : k + (q - 1 - k) = q - 1 := by omega
      have hpow : x ^ k * x ^ (q - 1 - k) = x ^ (q - 1) := by rw [← pow_add, hexp]
      calc
        (y - x) * (y ^ k - x ^ k) * x ^ (q - 1 - k) =
            (y - x) * (y ^ k * x ^ (q - 1 - k)) - (y - x) * (x ^ k * x ^ (q - 1 - k)) := by ring
        _ = (y - x) * (y ^ k * x ^ (q - 1 - k)) - (y - x) * x ^ (q - 1) := by rw [hpow]
    rw [hsum_split, ← hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hq
    have hxq : x ^ q = x * x ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    rw [hq_cast, hxq]
    ring
  have hnn : 0 ≤ ∑ k ∈ Finset.range q, (y - x) * (y ^ k - x ^ k) * x ^ (q - 1 - k) := by
    refine Finset.sum_nonneg fun k _ => ?_
    refine mul_nonneg ?_ (pow_nonneg hx _)
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (pow_le_pow_left₀ hx hxy k))
    · have h1 : y - x ≤ 0 := sub_nonpos.2 hyx
      have h2 : y ^ k - x ^ k ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ hy hyx k)
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

/-- Scaled Young inequality: for `K ≥ 1`, `q ≥ 2`, `a ≥ 0`, `b ≥ 0`,
`K * a ^ (q - 1) * b ≤ (1 / 2) * a ^ q + K * (2 * K) ^ ((q - 1) * q) * b ^ q`. -/
lemma scaled_young_ineq {K a b : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℕ} (hq : 2 ≤ q) :
    K * a ^ (q - 1) * b ≤ (1 / 2 : ℝ) * a ^ q + K * (2 * K) ^ ((q - 1) * q) * b ^ q := by
  have hK_pos : 0 < K := by linarith
  let ε : ℝ := (2 * K)⁻¹
  have hε_pos : 0 < ε := inv_pos.2 (by positivity)
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hy := poly_young_ineq (x := ε * a) (y := (2 * K) ^ (q - 1) * b)
    (mul_nonneg hε_pos.le ha) (mul_nonneg (pow_nonneg (by positivity) _) hb) (by omega : 1 ≤ q)
  have hε_cancel : ε ^ (q - 1) * (2 * K) ^ (q - 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hLHS : (ε * a) ^ (q - 1) * ((2 * K) ^ (q - 1) * b) = a ^ (q - 1) * b := by
    rw [mul_pow]
    calc
      ε ^ (q - 1) * a ^ (q - 1) * ((2 * K) ^ (q - 1) * b) =
          (ε ^ (q - 1) * (2 * K) ^ (q - 1)) * (a ^ (q - 1) * b) := by ring
      _ = a ^ (q - 1) * b := by rw [hε_cancel, one_mul]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiv : a ^ (q - 1) * b ≤ (ε * a) ^ q + ((2 * K) ^ (q - 1) * b) ^ q := by
    have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (Nat.sub_le q 1)
    have h1_le : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hRHS_le : ((q - 1 : ℕ) : ℝ) * (ε * a) ^ q + ((2 * K) ^ (q - 1) * b) ^ q ≤
        (q : ℝ) * ((ε * a) ^ q + ((2 * K) ^ (q - 1) * b) ^ q) := by
      nlinarith [pow_nonneg (mul_nonneg hε_pos.le ha) q,
        pow_nonneg (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * K) (q - 1)) hb) q]
    have hmul : (q : ℝ) * (a ^ (q - 1) * b) ≤
        (q : ℝ) * ((ε * a) ^ q + ((2 * K) ^ (q - 1) * b) ^ q) := by
      rw [← hLHS, ← mul_assoc]
      exact hy.trans hRHS_le
    exact le_of_mul_le_mul_left hmul hq_pos
  have hKmul : K * a ^ (q - 1) * b ≤ K * (ε * a) ^ q + K * ((2 * K) ^ (q - 1) * b) ^ q := by
    have := mul_le_mul_of_nonneg_left hdiv hK_pos.le
    linarith
  have hεq : K * ε ^ q ≤ 1 / 2 := by
    have hpow_le : ε ^ q ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le_one (by omega : 1 ≤ q)
    rw [pow_one] at hpow_le
    have hKε : K * ε = 1 / 2 := by
      dsimp [ε]
      field_simp [hK_pos.ne']
    nlinarith [hK_pos]
  have hterm1 : K * (ε * a) ^ q ≤ (1 / 2 : ℝ) * a ^ q := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεq (pow_nonneg ha q)
  have hterm2 : K * ((2 * K) ^ (q - 1) * b) ^ q = K * (2 * K) ^ ((q - 1) * q) * b ^ q := by
    rw [mul_pow, ← pow_mul]
    ring
  linarith

lemma add_pow_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ 2 ^ k * (u ^ k + v ^ k) := by
  have hmax : u + v ≤ 2 * max u v := by
    have h1 := le_max_left u v
    have h2 := le_max_right u v
    linarith
  have hmax_nn : 0 ≤ max u v := le_trans hu (le_max_left u v)
  have hpow_le : (max u v) ^ k ≤ u ^ k + v ^ k := by
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv]
      linarith [pow_nonneg hu k]
    · rw [max_eq_left hvu]
      linarith [pow_nonneg hv k]
  calc
    (u + v) ^ k ≤ (2 * max u v) ^ k := pow_le_pow_left₀ (by linarith) hmax k
    _ = 2 ^ k * (max u v) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (u ^ k + v ^ k) := mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- Pointwise power-difference bound:
`(|a| ^ q - |b| ^ q) ^ 2 ≤ 2 * q ^ 2 * 4 ^ (q - 1) * (|a| ^ (2 * q - 2) * (a - b) ^ 2 + (a - b) ^ (2 * q))`
for all real `a, b` and `q ≥ 1`. -/
lemma abs_pow_sub_sq_le (a b : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (|a| ^ q - |b| ^ q) ^ 2 ≤
      2 * (q : ℝ) ^ 2 * (4 : ℝ) ^ (q - 1) *
        (|a| ^ (2 * q - 2) * (a - b) ^ 2 + (a - b) ^ (2 * q)) := by
  let u : ℝ := |a|
  let v : ℝ := |b|
  let d : ℝ := |a - b|
  have hu : 0 ≤ u := abs_nonneg a
  have hv : 0 ≤ v := abs_nonneg b
  have hd : 0 ≤ d := abs_nonneg (a - b)
  have huv_le_d : |u - v| ≤ d := abs_abs_sub_abs_le_abs_sub a b
  have hv_le : v ≤ u + d := by
    have h1 : v - u ≤ |u - v| := by
      have := neg_le_abs (u - v)
      linarith
    linarith
  have hu_le : u ≤ u + d := by linarith
  have hgeom : u ^ q - v ^ q = (u - v) * ∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k) := by
    have h := geom_sum₂_mul u v q
    rw [mul_comm] at h
    exact h.symm
  have hsum_le :
      |∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k)| ≤ (q : ℝ) * (u + d) ^ (q - 1) := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
    rw [abs_of_nonneg hnn]
    calc
      ∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k) ≤
          ∑ _k ∈ Finset.range q, (u + d) ^ (q - 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < q := Finset.mem_range.1 hk
        have hexp : k + (q - 1 - k) = q - 1 := by omega
        calc
          u ^ k * v ^ (q - 1 - k) ≤ (u + d) ^ k * (u + d) ^ (q - 1 - k) :=
            mul_le_mul (pow_le_pow_left₀ hu hu_le k) (pow_le_pow_left₀ hv hv_le _)
              (pow_nonneg hv _) (pow_nonneg (by linarith) _)
          _ = (u + d) ^ (q - 1) := by rw [← pow_add, hexp]
      _ = (q : ℝ) * (u + d) ^ (q - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have habs_le : |u ^ q - v ^ q| ≤ (q : ℝ) * 2 ^ (q - 1) * (u ^ (q - 1) * d + d ^ q) := by
    rw [hgeom, abs_mul]
    have hstep1 : |u - v| * |∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k)| ≤
        d * ((q : ℝ) * (u + d) ^ (q - 1)) :=
      mul_le_mul huv_le_d hsum_le (abs_nonneg _) hd
    have hstep2 : (u + d) ^ (q - 1) ≤ 2 ^ (q - 1) * (u ^ (q - 1) + d ^ (q - 1)) :=
      add_pow_le_two_pow hu hd (q - 1)
    have hdq : d * d ^ (q - 1) = d ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    calc
      |u - v| * |∑ k ∈ Finset.range q, u ^ k * v ^ (q - 1 - k)| ≤
          d * ((q : ℝ) * (u + d) ^ (q - 1)) := hstep1
      _ ≤ d * ((q : ℝ) * (2 ^ (q - 1) * (u ^ (q - 1) + d ^ (q - 1)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg q)) hd
      _ = (q : ℝ) * 2 ^ (q - 1) * (u ^ (q - 1) * d + d * d ^ (q - 1)) := by ring
      _ = (q : ℝ) * 2 ^ (q - 1) * (u ^ (q - 1) * d + d ^ q) := by rw [hdq]
  have hsq1 : (u ^ q - v ^ q) ^ 2 ≤ ((q : ℝ) * 2 ^ (q - 1) * (u ^ (q - 1) * d + d ^ q)) ^ 2 := by
    rw [← sq_abs (u ^ q - v ^ q)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hsq2 : (u ^ (q - 1) * d + d ^ q) ^ 2 ≤ 2 * ((u ^ (q - 1) * d) ^ 2 + (d ^ q) ^ 2) := by
    nlinarith [sq_nonneg (u ^ (q - 1) * d - d ^ q)]
  have h4 : ((2 : ℝ) ^ (q - 1)) ^ 2 = (4 : ℝ) ^ (q - 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hu2 : (u ^ (q - 1) * d) ^ 2 = u ^ (2 * q - 2) * (a - b) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (q - 1) * 2 = 2 * q - 2 by omega]
    dsimp [d]
    rw [sq_abs]
  have hd2 : (d ^ q) ^ 2 = (a - b) ^ (2 * q) := by
    rw [← pow_mul, mul_comm q 2, pow_mul]
    dsimp [d]
    rw [sq_abs, ← pow_mul]
  calc
    (u ^ q - v ^ q) ^ 2 ≤ ((q : ℝ) * 2 ^ (q - 1) * (u ^ (q - 1) * d + d ^ q)) ^ 2 := hsq1
    _ = (q : ℝ) ^ 2 * ((2 : ℝ) ^ (q - 1)) ^ 2 * (u ^ (q - 1) * d + d ^ q) ^ 2 := by ring
    _ ≤ (q : ℝ) ^ 2 * ((2 : ℝ) ^ (q - 1)) ^ 2 * (2 * ((u ^ (q - 1) * d) ^ 2 + (d ^ q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = 2 * (q : ℝ) ^ 2 * (4 : ℝ) ^ (q - 1) * (u ^ (2 * q - 2) * (a - b) ^ 2 + (a - b) ^ (2 * q)) := by
        rw [h4, hu2, hd2]; ring

/-- For nonnegative summands `a i ≥ 0` and `q ≥ 1`, `∑ i, (a i) ^ q ≤ (∑ i, a i) ^ q`. -/
lemma sum_pow_le_pow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {q : ℕ} (hq : 1 ≤ q) :
    ∑ i ∈ s, (a i) ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  induction s using Finset.induction with
  | empty =>
    simp [zero_pow (by omega : q ≠ 0)]
  | @insert x s hx ih =>
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha'
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hbinom : a x ^ q + (∑ i ∈ s, a i) ^ q ≤ (a x + ∑ i ∈ s, a i) ^ q := by
      have h1 : a x ^ q ≤ (a x + ∑ i ∈ s, a i) ^ q :=
        pow_le_pow_left₀ hax (by linarith) q
      -- Prove `(u + v)^q ≥ u^q + v^q` directly by induction on `q ≥ 1`.
      have hsuper : ∀ (n : ℕ), 1 ≤ n → ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ n + v ^ n ≤ (u + v) ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ihk =>
          intro u v hu hv
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have hprev := ihk hk hu hv
            calc
              u ^ (k + 1) + v ^ (k + 1) = u * u ^ k + v * v ^ k := by
                rw [pow_succ', pow_succ']
              _ ≤ u * u ^ k + v * u ^ k + (u * v ^ k + v * v ^ k) := by
                nlinarith [pow_nonneg hu k, pow_nonneg hv k]
              _ = (u + v) * (u ^ k + v ^ k) := by ring
              _ ≤ (u + v) * (u + v) ^ k := mul_le_mul_of_nonneg_left hprev (by linarith)
              _ = (u + v) ^ (k + 1) := by rw [pow_succ']
      exact hsuper q hq hax hsum_nn
    linarith [ih ha']

end ElementaryMomentInequalities

section MainEfronStein

/-- **Lemma 3.1**: Efron–Stein dyadic `p`-norm moment inequality (`TCC4.LocalConcentrationStmt`). -/
theorem efron_stein_local_concentration : TCC4.LocalConcentrationStmt := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {ι} _ _ {α} _ ν Y Ydel hdel => ?_⟩
    dsimp only
    rw [pow_one, one_mul]
    have hvar := efron_stein_variance ν Y Ydel hdel
    have hpow2 : (fun ω => |Y ω - (prodDist ν).expect Y| ^ 2) =
        fun ω => (Y ω - (prodDist ν).expect Y) ^ 2 := by
      ext ω; exact sq_abs _
    simpa [hpow2] using hvar
  | succ m ih =>
    rcases ih with ⟨Cm, hCm_pos, hCm⟩
    let q : ℕ := 2 ^ (m + 1)
    have hq_ge2 : 2 ≤ q := by
      dsimp [q]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    let K : ℝ := 2 * (q : ℝ) ^ 2 * (4 : ℝ) ^ (q - 1)
    have hK_ge1 : 1 ≤ K := by
      dsimp [K]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      nlinarith
    let Cnext : ℝ := 2 * (Cm ^ 2 + K * (2 * K) ^ ((q - 1) * q) + K)
    have hCnext_pos : 0 < Cnext := by positivity
    refine ⟨Cnext, hCnext_pos, fun {ι} _ _ {α} _ ν Y Ydel hdel => ?_⟩
    let μ := prodDist ν
    let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
    let Zdel : ι → (∀ i, α i) → ℝ := fun i ω => Ydel i ω - μ.expect Y
    let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
    have hV_nn : ∀ ω, 0 ≤ V ω := fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2q : 2 ^ (m + 1 + 1) = 2 * q := by
      dsimp [q]; rw [pow_succ']
    have hq_eq : 2 ^ (m + 1) = q := rfl
    change μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1 + 1))) ≤ Cnext * μ.expect (fun ω => V ω ^ (2 ^ (m + 1)))
    rw [h2q, hq_eq]
    -- Apply `p = 2` Efron–Stein to `f ω = |Z ω|^q` with deletions `fdel i ω = |Zdel i ω|^q`.
    let f : (∀ i, α i) → ℝ := fun ω => |Z ω| ^ q
    let fdel : ι → (∀ i, α i) → ℝ := fun i ω => |Zdel i ω| ^ q
    have hfdel : ∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → fdel i ω₁ = fdel i ω₂ := by
      intro i ω₁ ω₂ hEq
      dsimp [fdel, Zdel]
      rw [hdel i ω₁ ω₂ hEq]
    have hvar := efron_stein_variance ν f fdel hfdel
    have hvar_expand :
        μ.expect (fun ω => (f ω - μ.expect f) ^ 2) =
          μ.expect (fun ω => |Z ω| ^ (2 * q)) - (μ.expect f) ^ 2 := by
      have hpt : (fun ω => (f ω - μ.expect f) ^ 2) =
          fun ω => |Z ω| ^ (2 * q) - 2 * μ.expect f * f ω + (μ.expect f) ^ 2 := by
        ext ω
        dsimp [f]
        have hpow : (|Z ω| ^ q) ^ 2 = |Z ω| ^ (2 * q) := by rw [← pow_mul, mul_comm]
        linarith [show (|Z ω| ^ q - μ.expect f) ^ 2 =
          (|Z ω| ^ q) ^ 2 - 2 * μ.expect f * |Z ω| ^ q + (μ.expect f) ^ 2 by ring]
      rw [hpt, μ.expect_add, μ.expect_sub, μ.expect_const_mul, μ.expect_const]
      ring
    -- Term 1: `(E[|Z|^q])^2 ≤ Cm^2 * E[V^q]` by IH + Cauchy-Schwarz.
    have hterm1 : (μ.expect f) ^ 2 ≤ Cm ^ 2 * μ.expect (fun ω => V ω ^ q) := by
      have hIH : μ.expect f ≤ Cm * μ.expect (fun ω => V ω ^ (2 ^ m)) := hCm ν Y Ydel hdel
      have hf_nn : 0 ≤ μ.expect f := μ.expect_nonneg fun ω => pow_nonneg (abs_nonneg _) q
      have hsq1 : (μ.expect f) ^ 2 ≤ (Cm * μ.expect (fun ω => V ω ^ (2 ^ m))) ^ 2 :=
        pow_le_pow_left₀ hf_nn hIH 2
      have hcs : (μ.expect (fun ω => V ω ^ (2 ^ m))) ^ 2 ≤ μ.expect (fun ω => V ω ^ q) := by
        have h1 := sq_expect_le_expect_sq μ (fun ω => V ω ^ (2 ^ m))
        have hpow : (fun ω => (V ω ^ (2 ^ m)) ^ 2) = fun ω => V ω ^ q := by
          ext ω
          rw [← pow_mul]
          dsimp [q]
          rw [pow_succ]
        rwa [hpow] at h1
      calc
        (μ.expect f) ^ 2 ≤ Cm ^ 2 * (μ.expect (fun ω => V ω ^ (2 ^ m))) ^ 2 := by
          simpa [mul_pow] using hsq1
        _ ≤ Cm ^ 2 * μ.expect (fun ω => V ω ^ q) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg Cm)
    -- Pointwise bound on `∑ i, (f ω - fdel i ω)^2` using `abs_pow_sub_sq_le` + `scaled_young_ineq`.
    have hpt_sum : ∀ ω,
        ∑ i : ι, (f ω - fdel i ω) ^ 2 ≤
          (1 / 2 : ℝ) * |Z ω| ^ (2 * q) +
            (K * (2 * K) ^ ((q - 1) * q) + K) * V ω ^ q := by
      intro ω
      have hdiff_eq : ∀ i : ι, Z ω - Zdel i ω = Y ω - Ydel i ω := fun i => by
        dsimp [Z, Zdel]; ring
      have hstep1 :
          ∑ i : ι, (f ω - fdel i ω) ^ 2 ≤
            K * (|Z ω| ^ (2 * q - 2) * V ω + V ω ^ q) := by
        calc
          ∑ i : ι, (f ω - fdel i ω) ^ 2 ≤
              ∑ i : ι, K * (|Z ω| ^ (2 * q - 2) * (Y ω - Ydel i ω) ^ 2 +
                (Y ω - Ydel i ω) ^ (2 * q)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa [f, K, hdiff_eq i] using abs_pow_sub_sq_le (Z ω) (Zdel i ω) (by omega : 1 ≤ q)
          _ = K * (|Z ω| ^ (2 * q - 2) * V ω + ∑ i : ι, ((Y ω - Ydel i ω) ^ 2) ^ q) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← pow_mul]
          _ ≤ K * (|Z ω| ^ (2 * q - 2) * V ω + V ω ^ q) := by
            refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by linarith)
            exact sum_pow_le_pow_sum Finset.univ (fun i _ => sq_nonneg _) (by omega : 1 ≤ q)
      have hyoung := scaled_young_ineq (K := K) (a := |Z ω| ^ 2) (b := V ω)
        hK_ge1 (sq_nonneg _) (hV_nn ω) hq_ge2
      have ha1 : (|Z ω| ^ 2) ^ (q - 1) = |Z ω| ^ (2 * q - 2) := by
        rw [← pow_mul, show 2 * (q - 1) = 2 * q - 2 by omega]
      have ha2 : (|Z ω| ^ 2) ^ q = |Z ω| ^ (2 * q) := by rw [← pow_mul]
      rw [ha1, ha2] at hyoung
      linarith
    have hsum_expect :
        μ.expect (fun ω => ∑ i : ι, (f ω - fdel i ω) ^ 2) ≤
          (1 / 2 : ℝ) * μ.expect (fun ω => |Z ω| ^ (2 * q)) +
            (K * (2 * K) ^ ((q - 1) * q) + K) * μ.expect (fun ω => V ω ^ q) := by
      calc
        μ.expect (fun ω => ∑ i : ι, (f ω - fdel i ω) ^ 2) ≤
            μ.expect (fun ω => (1 / 2 : ℝ) * |Z ω| ^ (2 * q) +
              (K * (2 * K) ^ ((q - 1) * q) + K) * V ω ^ q) :=
          μ.expect_mono hpt_sum
        _ = (1 / 2 : ℝ) * μ.expect (fun ω => |Z ω| ^ (2 * q)) +
              (K * (2 * K) ^ ((q - 1) * q) + K) * μ.expect (fun ω => V ω ^ q) := by
          rw [μ.expect_add, μ.expect_const_mul, μ.expect_const_mul]
    have hcomb :
        μ.expect (fun ω => |Z ω| ^ (2 * q)) ≤
          Cm ^ 2 * μ.expect (fun ω => V ω ^ q) +
            (1 / 2 : ℝ) * μ.expect (fun ω => |Z ω| ^ (2 * q)) +
            (K * (2 * K) ^ ((q - 1) * q) + K) * μ.expect (fun ω => V ω ^ q) := by
      linarith
    dsimp [Cnext]
    linarith

/-- Reusable high-moment concentration tail wrapper built from `efron_stein_local_concentration`
and Markov's inequality on a high-probability good event `E_good`. -/
theorem moment_tail_of_good_event
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (ν : ∀ i, FinDist (α i))
    (Y : (∀ i, α i) → ℝ) (Ydel : ι → (∀ i, α i) → ℝ)
    (hdel : ∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂)
    (E_good : Set (∀ i, α i))
    {B_good B_all p_exc t : ℝ} (hBg : 0 ≤ B_good) (hBa : 0 ≤ B_all) (ht : 0 < t)
    (hV_good : ∀ ω ∈ E_good, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ B_good)
    (hV_all : ∀ ω, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ B_all)
    (hexc : (prodDist ν).probOf E_goodᶜ ≤ p_exc)
    (m : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧
      (prodDist ν).probOf {ω | t ≤ |Y ω - (prodDist ν).expect Y|} ≤
        Cp * (B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m)) / t ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := efron_stein_local_concentration m
  refine ⟨Cp, hCp_pos, ?_⟩
  let μ := prodDist ν
  let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
  let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hmom := hCp ν Y Ydel hdel
  have hEV : μ.expect (fun ω => V ω ^ (2 ^ m)) ≤ B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m) := by
    have hpt : ∀ ω, V ω ^ (2 ^ m) ≤
        B_good ^ (2 ^ m) + FinDist.ind E_goodᶜ ω * B_all ^ (2 ^ m) := by
      intro ω
      by_cases hω : ω ∈ E_good
      · have hnot : ω ∉ E_goodᶜ := by simpa using hω
        rw [FinDist.ind_apply_notMem hnot, zero_mul, add_zero]
        exact pow_le_pow_left₀ (hV_nn ω) (hV_good ω hω) _
      · have hmem : ω ∈ E_goodᶜ := hω
        rw [FinDist.ind_apply_mem hmem, one_mul]
        have h1 : V ω ^ (2 ^ m) ≤ B_all ^ (2 ^ m) := pow_le_pow_left₀ (hV_nn ω) (hV_all ω) _
        have h2 : 0 ≤ B_good ^ (2 ^ m) := pow_nonneg hBg _
        linarith
    calc
      μ.expect (fun ω => V ω ^ (2 ^ m)) ≤
          μ.expect (fun ω => B_good ^ (2 ^ m) + FinDist.ind E_goodᶜ ω * B_all ^ (2 ^ m)) :=
        μ.expect_mono hpt
      _ = B_good ^ (2 ^ m) + μ.probOf E_goodᶜ * B_all ^ (2 ^ m) := by
        rw [μ.expect_add, μ.expect_const, μ.expect_mul_const, μ.expect_ind]
      _ ≤ B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m) := by
        gcongr
  have hmarkov := markov_pow_on_event_le μ (fun ω => |Z ω|) (fun ω => abs_nonneg _) Set.univ ht (2 ^ (m + 1))
  have hEq_set : Set.univ ∩ {ω | t ≤ |Z ω|} = {ω | t ≤ |Z ω|} := Set.univ_inter _
  rw [hEq_set] at hmarkov
  have hind_univ : (fun ω => |Z ω| ^ (2 ^ (m + 1)) * FinDist.ind Set.univ ω) =
      fun ω => |Z ω| ^ (2 ^ (m + 1)) := by
    ext ω; simp
  rw [hind_univ] at hmarkov
  have hpow_pos : 0 < t ^ (2 ^ (m + 1)) := pow_pos ht _
  calc
    μ.probOf {ω | t ≤ |Z ω|} ≤ μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1))) / t ^ (2 ^ (m + 1)) :=
      hmarkov
    _ ≤ (Cp * μ.expect (fun ω => V ω ^ (2 ^ m))) / t ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right hmom hpow_pos.le
    _ ≤ (Cp * (B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m))) / t ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEV hCp_pos.le) hpow_pos.le

end MainEfronStein

end TCC4.M2
