module

public import TCC4.Contracts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-Threshold Probability Coins, Local Concentration Wrapper, and Asymptotic Helpers

Provides reusable pure-kernel building blocks for `M3`:
1. `thresholdDist S`: a finite discrete probability distribution on `[0, 1]` intervals
   that realizes **exact** probability `p` for every threshold `p ∈ S ∩ [0, 1]`.
2. `local_concentration_tail`: clean wrapper around `TCC4.LocalConcentrationStmt`
   turning an on-event variance bound `V ≤ A` plus deterministic bound `V ≤ M` into a
   Markov `2^(m+1)`-th moment tail.
3. `prodDist_restrict_local_concentration`: restricts a function depending only on a local
   coordinate subset `S : Finset ι` to apply `LocalConcentrationStmt` on `S` (keeping
   deterministic bounds independent of the ambient graph size).
4. Elementary asymptotic lemmas (`log^k q / q^ε → 0`, `q^k * exp(-c * log^2 q) → 0`,
   `q^k * exp(-c * q) → 0`).
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

/-! ### 1. Exact Finite-Threshold Uniform Distribution -/

/-- Sorted finite grid `T(S) = {0, 1} ∪ (S ∩ [0, 1])`. -/
def thresholdGrid (S : Finset ℝ) : Finset ℝ := by
  classical
  exact insert (0 : ℝ) (insert (1 : ℝ) (S.filter fun x => 0 ≤ x ∧ x ≤ 1))

lemma zero_mem_thresholdGrid (S : Finset ℝ) : (0 : ℝ) ∈ thresholdGrid S := by
  classical
  simp [thresholdGrid]

lemma one_mem_thresholdGrid (S : Finset ℝ) : (1 : ℝ) ∈ thresholdGrid S := by
  classical
  simp [thresholdGrid]

lemma mem_thresholdGrid_of_mem {S : Finset ℝ} {p : ℝ} (hp : p ∈ S) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p ∈ thresholdGrid S := by
  classical
  simp [thresholdGrid, hp, h0, h1]

lemma mem_thresholdGrid_bounds {S : Finset ℝ} {x : ℝ} (hx : x ∈ thresholdGrid S) :
    0 ≤ x ∧ x ≤ 1 := by
  classical
  simp only [thresholdGrid, Finset.mem_insert, Finset.mem_filter] at hx
  rcases hx with rfl | rfl | ⟨_, h0, h1⟩
  · norm_num
  · norm_num
  · exact ⟨h0, h1⟩

lemma two_le_card_thresholdGrid (S : Finset ℝ) : 2 ≤ (thresholdGrid S).card := by
  have hsub : ({0, 1} : Finset ℝ) ⊆ thresholdGrid S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_thresholdGrid S
    · exact one_mem_thresholdGrid S
  have hcard : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  linarith [Finset.card_le_card hsub]

/-- Number of subintervals determined by `thresholdGrid S`. -/
def thresholdBins (S : Finset ℝ) : ℕ := (thresholdGrid S).card - 1

lemma thresholdBins_pos (S : Finset ℝ) : 0 < thresholdBins S := by
  unfold thresholdBins
  have := two_le_card_thresholdGrid S
  omega

/-- Increasing enumeration of the grid points of `thresholdGrid S`. -/
def thresholdPt (S : Finset ℝ) (i : Fin (thresholdGrid S).card) : ℝ :=
  ((thresholdGrid S).orderEmbOfFin rfl) i

lemma thresholdPt_strictMono (S : Finset ℝ) : StrictMono (thresholdPt S) :=
  ((thresholdGrid S).orderEmbOfFin rfl).strictMono

lemma thresholdPt_mem (S : Finset ℝ) (i : Fin (thresholdGrid S).card) :
    thresholdPt S i ∈ thresholdGrid S :=
  Finset.orderEmbOfFin_mem (thresholdGrid S) rfl i

lemma thresholdPt_zero (S : Finset ℝ) :
    thresholdPt S ⟨0, by have := two_le_card_thresholdGrid S; omega⟩ = 0 := by
  have hmem := thresholdPt_mem S ⟨0, by have := two_le_card_thresholdGrid S; omega⟩
  have h0_ge := (mem_thresholdGrid_bounds hmem).1
  have h0_in : (0 : ℝ) ∈ Set.range (thresholdPt S) := by
    have hrange := Finset.range_orderEmbOfFin (thresholdGrid S) rfl
    rw [show Set.range (thresholdPt S) = Set.range ((thresholdGrid S).orderEmbOfFin rfl) from rfl,
      hrange]
    exact Finset.mem_coe.2 (zero_mem_thresholdGrid S)
  rcases h0_in with ⟨j, hj⟩
  have hle : thresholdPt S ⟨0, by have := two_le_card_thresholdGrid S; omega⟩ ≤ thresholdPt S j :=
    (thresholdPt_strictMono S).monotone (show (⟨0, _⟩ : Fin (thresholdGrid S).card) ≤ j from Nat.zero_le j.1)
  rw [hj] at hle
  linarith

lemma thresholdPt_last (S : Finset ℝ) :
    thresholdPt S ⟨thresholdBins S, by unfold thresholdBins; have := two_le_card_thresholdGrid S; omega⟩ = 1 := by
  have hlt : thresholdBins S < (thresholdGrid S).card := by
    unfold thresholdBins; have := two_le_card_thresholdGrid S; omega
  have hmem := thresholdPt_mem S ⟨thresholdBins S, hlt⟩
  have h1_le := (mem_thresholdGrid_bounds hmem).2
  have h1_in : (1 : ℝ) ∈ Set.range (thresholdPt S) := by
    have hrange := Finset.range_orderEmbOfFin (thresholdGrid S) rfl
    rw [show Set.range (thresholdPt S) = Set.range ((thresholdGrid S).orderEmbOfFin rfl) from rfl,
      hrange]
    exact Finset.mem_coe.2 (one_mem_thresholdGrid S)
  rcases h1_in with ⟨j, hj⟩
  have hj_le : j ≤ ⟨thresholdBins S, hlt⟩ := by
    change j.1 ≤ thresholdBins S
    unfold thresholdBins
    omega
  have hge : thresholdPt S j ≤ thresholdPt S ⟨thresholdBins S, hlt⟩ :=
    (thresholdPt_strictMono S).monotone hj_le
  rw [hj] at hge
  linarith

private lemma sum_fin_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i => f i.castSucc)
    have hsimp :
        ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    rw [hsimp, hprev]
    have hlast : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hsucc, h0]
    ring

/-- Finite distribution on `Fin (thresholdBins S)` whose interval masses realize every
threshold in `S ∩ [0, 1]` with exact probability. -/
def thresholdDist (S : Finset ℝ) : FinDist (Fin (thresholdBins S)) where
  prob k :=
    thresholdPt S ⟨k.1 + 1, by unfold thresholdBins at k ⊢; have := two_le_card_thresholdGrid S; omega⟩ -
    thresholdPt S ⟨k.1, by unfold thresholdBins at k ⊢; have := two_le_card_thresholdGrid S; omega⟩
  nonneg k := by
    have hlt : (⟨k.1, by unfold thresholdBins at k ⊢; have := two_le_card_thresholdGrid S; omega⟩ :
        Fin (thresholdGrid S).card) <
        ⟨k.1 + 1, by unfold thresholdBins at k ⊢; have := two_le_card_thresholdGrid S; omega⟩ := by
      simp [Fin.lt_def]
    linarith [thresholdPt_strictMono S hlt]
  sum_eq_one := by
    have hcard : thresholdBins S + 1 = (thresholdGrid S).card := by
      unfold thresholdBins; have := two_le_card_thresholdGrid S; omega
    let f : Fin (thresholdBins S + 1) → ℝ := fun i => thresholdPt S ⟨i.1, by omega⟩
    have hsum :
        ∑ k : Fin (thresholdBins S),
          (thresholdPt S ⟨k.1 + 1, by omega⟩ - thresholdPt S ⟨k.1, by omega⟩) =
        ∑ k : Fin (thresholdBins S), (f k.succ - f k.castSucc) := by
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hsum, sum_fin_telescope f]
    have hlast : f (Fin.last (thresholdBins S)) = 1 := thresholdPt_last S
    have hzero : f 0 = 0 := thresholdPt_zero S
    rw [hlast, hzero]
    ring

/-- Event `{k | upper endpoint of bin k ≤ p}` for `thresholdDist S`. -/
def thresholdEvent (S : Finset ℝ) (p : ℝ) : Set (Fin (thresholdBins S)) :=
  {k | thresholdPt S ⟨k.1 + 1, by unfold thresholdBins at k ⊢; have := two_le_card_thresholdGrid S; omega⟩ ≤ p}

lemma thresholdEvent_mono {S : Finset ℝ} {p₁ p₂ : ℝ} (h : p₁ ≤ p₂) :
    thresholdEvent S p₁ ⊆ thresholdEvent S p₂ :=
  fun _ hk => hk.trans h

/-- Exact probability theorem: for every `p ∈ thresholdGrid S`,
`(thresholdDist S).probOf (thresholdEvent S p) = p`. -/
theorem thresholdDist_probOf_grid {S : Finset ℝ} {p : ℝ} (hp : p ∈ thresholdGrid S) :
    (thresholdDist S).probOf (thresholdEvent S p) = p := by
  classical
  have hcard : thresholdBins S + 1 = (thresholdGrid S).card := by
    unfold thresholdBins; have := two_le_card_thresholdGrid S; omega
  have hp_in : p ∈ Set.range (thresholdPt S) := by
    have hrange := Finset.range_orderEmbOfFin (thresholdGrid S) rfl
    rw [show Set.range (thresholdPt S) = Set.range ((thresholdGrid S).orderEmbOfFin rfl) from rfl,
      hrange]
    exact Finset.mem_coe.2 hp
  rcases hp_in with ⟨j, rfl⟩
  let g : ℕ → ℝ := fun n =>
    if h : n < (thresholdGrid S).card then thresholdPt S ⟨n, h⟩ else 0
  have hsum_eq :
      (thresholdDist S).probOf (thresholdEvent S (thresholdPt S j)) =
        ∑ n ∈ Finset.range j.1, (g (n + 1) - g n) := by
    have hfilter :
        ∑ k : Fin (thresholdBins S),
          (if thresholdPt S ⟨k.1 + 1, by omega⟩ ≤ thresholdPt S j then
            thresholdPt S ⟨k.1 + 1, by omega⟩ - thresholdPt S ⟨k.1, by omega⟩ else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (thresholdBins S) => k.1 < j.1),
          (thresholdPt S ⟨k.1 + 1, by omega⟩ - thresholdPt S ⟨k.1, by omega⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : thresholdPt S ⟨k.1 + 1, by omega⟩ ≤ thresholdPt S j ↔ k.1 < j.1 := by
        rw [(thresholdPt_strictMono S).le_iff_le]
        change k.1 + 1 ≤ j.1 ↔ k.1 < j.1
        omega
      simp [hiff]
    unfold FinDist.probOf thresholdEvent
    change
      (∑ k : Fin (thresholdBins S),
        if thresholdPt S ⟨k.1 + 1, by omega⟩ ≤ thresholdPt S j then
          thresholdPt S ⟨k.1 + 1, by omega⟩ - thresholdPt S ⟨k.1, by omega⟩ else 0) =
      ∑ n ∈ Finset.range j.1, (g (n + 1) - g n)
    rw [hfilter]
    refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro n hn
      have hnj : n < j.1 := Finset.mem_range.1 hn
      have hnB : n < thresholdBins S := by omega
      exact ⟨⟨n, hnB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnj⟩, rfl⟩
    · intro k hk
      have hk1 : k.1 + 1 < (thresholdGrid S).card := by omega
      have hk0 : k.1 < (thresholdGrid S).card := by omega
      simp [g, hk1, hk0]
  rw [hsum_eq, Finset.sum_range_sub g j.1]
  have hj_lt : j.1 < (thresholdGrid S).card := j.2
  have h0_lt : 0 < (thresholdGrid S).card := by omega
  simp only [g, dite_eq_left, hj_lt, h0_lt, Fin.eta]
  have h0 : thresholdPt S ⟨0, h0_lt⟩ = 0 := thresholdPt_zero S
  rw [h0, sub_zero]

theorem thresholdDist_probOf {S : Finset ℝ} {p : ℝ} (hp : p ∈ S) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (thresholdDist S).probOf (thresholdEvent S p) = p :=
  thresholdDist_probOf_grid (mem_thresholdGrid_of_mem hp h0 h1)

/-! ### 2. Reusable Local Concentration Wrapper (Lemma 3.1 + Markov) -/

/-- Convert `LocalConcentrationStmt` + an on-event variance bound `V ≤ A` + a deterministic
variance bound `V ≤ M` into a `2^(m+1)`-th moment Markov tail for `|Y - E[Y]| > t`. -/
theorem local_concentration_tail
    (hConc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (Y : (∀ i, α i) → ℝ)
        (Ydel : ι → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        (∀ i (ω₁ ω₂ : ∀ j, α j), (∀ j, j ≠ i → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ m) + M ^ (2 ^ m) * (prodDist ν).probOf Gᶜ) / t ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := hConc m
  refine ⟨Cp, hCp_pos, ?_⟩
  intro ι _ _ α _ ν Y Ydel G A M t hind hA hM ht hGA hdet
  let μ := prodDist ν
  let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
  let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
  have hV_nonneg : ∀ ω, 0 ≤ V ω := fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpow_le : ∀ ω, (V ω) ^ (2 ^ m) ≤ A ^ (2 ^ m) + M ^ (2 ^ m) * FinDist.ind Gᶜ ω := by
    intro ω
    by_cases hG : ω ∈ G
    · have hnot : ω ∉ Gᶜ := by simpa using hG
      rw [FinDist.ind_apply_notMem hnot, mul_zero, add_zero]
      exact pow_le_pow_left₀ (hV_nonneg ω) (hGA ω hG) _
    · have hmem : ω ∈ Gᶜ := hG
      rw [FinDist.ind_apply_mem hmem, mul_one]
      have h1 : (V ω) ^ (2 ^ m) ≤ M ^ (2 ^ m) :=
        pow_le_pow_left₀ (hV_nonneg ω) (hdet ω) _
      have h2 : 0 ≤ A ^ (2 ^ m) := pow_nonneg hA _
      linarith
  have hEV : μ.expect (fun ω => (V ω) ^ (2 ^ m)) ≤ A ^ (2 ^ m) + M ^ (2 ^ m) * μ.probOf Gᶜ := by
    calc
      μ.expect (fun ω => (V ω) ^ (2 ^ m))
          ≤ μ.expect (fun ω => A ^ (2 ^ m) + M ^ (2 ^ m) * FinDist.ind Gᶜ ω) :=
        μ.expect_mono hpow_le
      _ = A ^ (2 ^ m) + M ^ (2 ^ m) * μ.probOf Gᶜ := by
        rw [μ.expect_add, μ.expect_const, μ.expect_const_mul, μ.expect_ind]
  have hZ := hCp ν Y Ydel hind
  have hEZ : μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1))) ≤
      Cp * (A ^ (2 ^ m) + M ^ (2 ^ m) * μ.probOf Gᶜ) :=
    hZ.trans (mul_le_mul_of_nonneg_left hEV hCp_pos.le)
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ^ (2 ^ (m + 1)) < |Z ω| ^ (2 ^ (m + 1))} := by
    intro ω hω
    exact pow_lt_pow_left₀ hω ht.le (by positivity)
  have htpow_pos : 0 < t ^ (2 ^ (m + 1)) := pow_pos ht _
  have hmarkov := probOf_gt_le_expect_div μ (fun ω => |Z ω| ^ (2 ^ (m + 1)))
    (fun ω => pow_nonneg (abs_nonneg _) _) htpow_pos
  exact (μ.probOf_mono hsub).trans
    (hmarkov.trans (div_le_div_of_nonneg_right hEZ htpow_pos.le))

/-- Restriction of `local_concentration_tail` to a local coordinate support `S : Finset ι`:
allows deleting ONLY coordinates in `S` when `Y` depends only on `S`, while keeping the
ambient `prodDist ν` probability unchanged! -/
theorem local_concentration_tail_on_support
    (hConc : LocalConcentrationStmt) (m : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι)
        (Y : (∀ i, α i) → ℝ)
        (Ydel : {i // i ∈ S} → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        ProbTools.DependsOn Y S →
        EventDependsOn G S →
        (∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S) →
        (∀ (i : {i // i ∈ S}) (ω₁ ω₂ : ∀ j, α j),
          (∀ j ∈ S, j ≠ i.1 → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ m) + M ^ (2 ^ m) * (prodDist ν).probOf Gᶜ) / t ^ (2 ^ (m + 1)) := by
  obtain ⟨Cp, hCp_pos, htail⟩ := local_concentration_tail hConc m
  refine ⟨Cp, hCp_pos, ?_⟩
  intro ι _ _ α _ ν S Y Ydel G A M t hYdep hGdep hYdel_dep hYdel_ind hA hM ht hGA hdet
  let y₀ : (i : {i // i ∉ S}) → α i := fun i => Classical.choice (FinDist.nonempty (ν i.1))
  let νS : ∀ i : {i // i ∈ S}, FinDist (α i.1) := fun i => ν i.1
  let YS : ((i : {i // i ∈ S}) → α i.1) → ℝ := fun x => Y (combine S x y₀)
  let YdelS : {i // i ∈ S} → ((i : {i // i ∈ S}) → α i.1) → ℝ :=
    fun i x => Ydel i (combine S x y₀)
  let GS : Set ((i : {i // i ∈ S}) → α i.1) := {x | combine S x y₀ ∈ G}
  have hEY : (prodDist ν).expect Y = (prodDist νS).expect YS :=
    prodDist_expect_eq_marginal ν hYdep y₀
  have hProb_eq :
      (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} =
        (prodDist νS).probOf {x | t < |YS x - (prodDist νS).expect YS|} := by
    rw [hEY, ← FinDist.expect_ind, ← FinDist.expect_ind]
    have hdep_ev : EventDependsOn {ω | t < |Y ω - (prodDist νS).expect YS|} S := by
      intro ω₁ ω₂ hω
      simp only [Set.mem_ofPred_eq]
      rw [hYdep ω₁ ω₂ hω]
    exact prodDist_expect_eq_marginal ν ((eventDependsOn_iff_ind _ S).1 hdep_ev) y₀
  have hProbGc_eq : (prodDist ν).probOf Gᶜ = (prodDist νS).probOf GSᶜ := by
    rw [← FinDist.expect_ind, ← FinDist.expect_ind]
    exact prodDist_expect_eq_marginal ν ((eventDependsOn_iff_ind Gᶜ S).1 (eventDependsOn_compl hGdep)) y₀
  rw [hProb_eq, hProbGc_eq]
  refine htail νS YS YdelS GS ?_ hA hM ht ?_ ?_
  · intro i x₁ x₂ hx
    dsimp [YdelS]
    refine hYdel_ind i (combine S x₁ y₀) (combine S x₂ y₀) ?_
    intro j hjS hjne
    have hne : (⟨j, hjS⟩ : {k // k ∈ S}) ≠ i := fun h => hjne (congrArg Subtype.val h)
    simp [combine, hjS, hx ⟨j, hjS⟩ hne]
  · intro x hx
    exact hGA (combine S x y₀) hx
  · intro x
    exact hdet (combine S x y₀)

/-! ### 3. Elementary Asymptotic Bounds -/

/-- `log x ≤ x ^ r / r` for `x > 0` and `r > 0`. -/
lemma log_le_rpow_div_pos {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / r := by
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr]
  linarith

/-- For any exponent `k : ℕ`, `ε > 0`, and `C > 0`, `(Real.log q)^k ≤ (q : ℝ)^ε / C` for large `q`. -/
lemma exists_log_pow_le_rpow (k : ℕ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → C * (Real.log (q : ℝ)) ^ k ≤ (q : ℝ) ^ ε := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨Nat.ceil (max 2 (C ^ (1 / ε))), fun q hq => ?_⟩
    have hq_ge : max 2 (C ^ (1 / ε)) ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hq_ge)
    have hq_C : C ^ (1 / ε) ≤ (q : ℝ) := (le_max_right _ _).trans hq_ge
    have hrpow : (C ^ (1 / ε)) ^ ε ≤ (q : ℝ) ^ ε :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hq_C hε.le
    rw [← Real.rpow_mul hC.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hrpow
    simpa using hrpow
  · let r : ℝ := ε / (2 * (k : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    have hr_pos : 0 < r := by positivity
    let K : ℝ := C / r ^ k
    have hK_pos : 0 < K := by positivity
    refine ⟨Nat.ceil (max 2 (K ^ (2 / ε))), fun q hq => ?_⟩
    have hq_ge : max 2 (K ^ (2 / ε)) ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hq)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq_ge
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (q : ℝ) ≤ (q : ℝ) ^ r / r := log_le_rpow_div_pos hq_pos hr_pos
    have hpow_le : (Real.log (q : ℝ)) ^ k ≤ ((q : ℝ) ^ r / r) ^ k :=
      pow_le_pow_left₀ hlog_nn hlog_le k
    rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ r), ← Real.rpow_mul hq_pos.le] at hpow_le
    have hrk : r * (k : ℝ) = ε / 2 := by
      dsimp [r]
      field_simp [hk_pos.ne']
    rw [hrk] at hpow_le
    have hqK : K ≤ (q : ℝ) ^ (ε / 2) := by
      have hq_K : K ^ (2 / ε) ≤ (q : ℝ) := (le_max_right _ _).trans hq_ge
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hq_K (show 0 ≤ ε / 2 by positivity)
      rw [← Real.rpow_mul hK_pos.le] at h1
      have hmul : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
      rw [hmul, Real.rpow_one] at h1
      exact h1
    calc
      C * (Real.log (q : ℝ)) ^ k ≤ C * ((q : ℝ) ^ (ε / 2) / r ^ k) :=
        mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = K * (q : ℝ) ^ (ε / 2) := by dsimp [K]; ring
      _ ≤ (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hqK (Real.rpow_nonneg hq_pos.le _)
      _ = (q : ℝ) ^ ε := by
        rw [← Real.rpow_add hq_pos]
        congr 1
        ring

/-- For any `a > 0`, `k : ℕ`, `C > 0`, `C * q^k * exp(-a * (log q)^2) ≤ 1` for large `q`. -/
lemma exists_poly_mul_exp_neg_log_sq_le_one {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (k : ℕ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      C * ((q : ℝ) ^ k) * Real.exp (-a * (Real.log (q : ℝ)) ^ 2) ≤ 1 := by
  let L₀ : ℝ := max 1 ((max (Real.log C) 0 + (k : ℝ)) / a + 1)
  refine ⟨Nat.ceil (Real.exp L₀), fun q hq => ?_⟩
  have hq_ge : Real.exp L₀ ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hq_ge
  have hL : L₀ ≤ Real.log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le hq_pos]
    exact hq_ge
  have hL1 : 1 ≤ Real.log (q : ℝ) := (le_max_left _ _).trans hL
  have hL2 : (max (Real.log C) 0 + (k : ℝ)) / a ≤ Real.log (q : ℝ) := by
    have := (le_max_right 1 ((max (Real.log C) 0 + (k : ℝ)) / a + 1)).trans hL
    linarith
  have hexp_neg : Real.log C + (k : ℝ) * Real.log (q : ℝ) - a * (Real.log (q : ℝ)) ^ 2 ≤ 0 := by
    have h1 : max (Real.log C) 0 + (k : ℝ) ≤ Real.log (q : ℝ) * a := (div_le_iff₀ ha).1 hL2
    have h2 : Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
    have h3 : 0 ≤ max (Real.log C) 0 := le_max_right _ _
    nlinarith
  have hprod_eq :
      C * ((q : ℝ) ^ k) * Real.exp (-a * (Real.log (q : ℝ)) ^ 2) =
        Real.exp (Real.log C + (k : ℝ) * Real.log (q : ℝ) - a * (Real.log (q : ℝ)) ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hC]
    have hqk : Real.exp ((k : ℝ) * Real.log (q : ℝ)) = (q : ℝ) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
    rw [hqk]
    ring_nf
  rw [hprod_eq]
  exact Real.exp_le_one_iff.2 hexp_neg

/-- For any `a > 0`, `k : ℕ`, `C > 0`, `C * q^k * exp(-a * q) ≤ 1` for large `q`. -/
lemma exists_poly_mul_exp_neg_linear_le_one {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (k : ℕ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      C * ((q : ℝ) ^ k) * Real.exp (-a * (q : ℝ)) ≤ 1 := by
  obtain ⟨q₁, hq₁⟩ := exists_log_pow_le_rpow 1 (ε := (1 : ℝ) / 2) (C := 1) (by norm_num) (by norm_num)
  let q₂ : ℕ := Nat.ceil (max 4 (((max (Real.log C) 0 + (k : ℝ)) / a) ^ 2 + 1))
  refine ⟨max q₁ q₂, fun q hq => ?_⟩
  have hq1 : q₁ ≤ q := (le_max_left _ _).trans hq
  have hq2 : q₂ ≤ q := (le_max_right _ _).trans hq
  have hq_ge : max 4 (((max (Real.log C) 0 + (k : ℝ)) / a) ^ 2 + 1) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hq2)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_le : Real.log (q : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa using hq₁ q hq1
  have hsqrt_sq : ((q : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    norm_num
  have hsqrt_ge : (max (Real.log C) 0 + (k : ℝ)) / a ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq_le : ((max (Real.log C) 0 + (k : ℝ)) / a) ^ 2 ≤ (q : ℝ) := by
      have := (le_max_right 4 (((max (Real.log C) 0 + (k : ℝ)) / a) ^ 2 + 1)).trans hq_ge
      linarith
    have hnn : 0 ≤ (max (Real.log C) 0 + (k : ℝ)) / a := by
      have : 0 ≤ max (Real.log C) 0 := le_max_right _ _
      positivity
    have hsq_nn : 0 ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
    nlinarith
  have hsqrt_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq_nn : 0 ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
    nlinarith
  have hexp_neg : Real.log C + (k : ℝ) * Real.log (q : ℝ) - a * (q : ℝ) ≤ 0 := by
    have h1 : max (Real.log C) 0 + (k : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) * a := (div_le_iff₀ ha).1 hsqrt_ge
    have h2 : Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
    have h3 : 0 ≤ max (Real.log C) 0 := le_max_right _ _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4 : (k : ℝ) * Real.log (q : ℝ) ≤ (k : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hlog_le hk_nn
    nlinarith
  have hprod_eq :
      C * ((q : ℝ) ^ k) * Real.exp (-a * (q : ℝ)) =
        Real.exp (Real.log C + (k : ℝ) * Real.log (q : ℝ) - a * (q : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hC]
    have hqk : Real.exp ((k : ℝ) * Real.log (q : ℝ)) = (q : ℝ) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
    rw [hqk]
    ring_nf
  rw [hprod_eq]
  exact Real.exp_le_one_iff.2 hexp_neg

end

end TCC4.M3
