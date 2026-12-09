module

public import TCC4.Contracts
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# Two-Size Hall Matching and Weak-Vertex Star Peeling

Proves:
1. `two_size_hall`: The two-size Hall matching lemma (used in both weak-vertex peeling
   and `p`-batch parity trimming).
2. `weak_vertex_peeling`: Inductive star-peeling of low-degree vertices
   `W = {v ∈ B : d_B(v) < (1 - ζ) d}` inside a dense block `B`, leaving a high-minimum-degree
   core `C_verts = B \ W` satisfying `0.99 d ≤ |C_verts| ≤ 1.01 d`, `δ_C ≥ 0.98 |C_verts|`,
   3-walk density `≥ |C_verts|² / 5`, exact prelist size `d_C(v) + p_spare`, and row/column
   omissions `≤ 4 ζ |C_verts|`.
-/

namespace TCC4.M5

open scoped BigOperators

/-! ### 1. Reusable Two-Size Hall Matching Lemma -/

/-- **Two-Size Hall Lemma**: If every left vertex `x : ι` has `|A x| ≥ R_lo` inside `U`
(`|ι| ≤ |U|`) and every right vertex `c ∈ U` is omitted by at most `C_hi ≤ R_lo` left
vertices, then there is an injective system of distinct representatives `f : ι → α`
with `∀ x, f x ∈ A x`. -/
theorem two_size_hall {ι α : Type*} [Fintype ι] [DecidableEq α]
    (U : Finset α) (A : ι → Finset α)
    (R_lo C_hi : ℕ)
    (hcard : Fintype.card ι ≤ U.card)
    (hrow : ∀ x : ι, R_lo ≤ (A x).card)
    (hcol : ∀ c ∈ U, (Finset.univ.filter fun x : ι => c ∉ A x).card ≤ C_hi)
    (hgap : C_hi ≤ R_lo) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x : ι, f x ∈ A x := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  intro s
  by_cases hs0 : s = ∅
  · simp [hs0]
  · by_cases hsmall : s.card ≤ C_hi
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hs0
      calc
        s.card ≤ C_hi := hsmall
        _ ≤ R_lo := hgap
        _ ≤ (A x).card := hrow x
        _ ≤ (s.biUnion A).card := Finset.card_le_card (Finset.subset_biUnion_of_mem A hx)
    · have hbig : C_hi < s.card := lt_of_not_ge hsmall
      have hUsub : U ⊆ s.biUnion A := by
        intro c hcU
        by_contra hcnot
        have hs_sub : s ⊆ Finset.univ.filter (fun x : ι => c ∉ A x) := by
          intro x hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hcx => ?_⟩
          exact hcnot (Finset.mem_biUnion.2 ⟨x, hx, hcx⟩)
        have hle := le_trans (Finset.card_le_card hs_sub) (hcol c hcU)
        omega
      calc
        s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ ≤ U.card := hcard
        _ ≤ (s.biUnion A).card := Finset.card_le_card hUsub

/-! ### 2. Weak-Vertex Star Peeling inside a Dense Block -/

/-- Edge predicate for internal block edges touching a peeled subset `P' ⊆ B`. -/
def isPeeledEdgeOn {N : ℕ} (G : SimpleGraph (Fin N)) (B P' : Finset (Fin N))
    (e : Sym2 (Fin N)) : Prop :=
  e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ B) ∧ (∃ x ∈ e, x ∈ P')

/-- Quantitative bounds for weak-vertex peeling and core construction in one dense block. -/
lemma peeling_numeric_bounds (p : TCC4Params) {d p_spare : ℕ}
    (hp_lo : 2 ≤ p_spare)
    (hd_large : Nat.ceil (1000 / p.ε₀) ≤ d) :
    let q : ℕ := d + 1
    (1000 : ℝ) ≤ (d : ℝ) ∧
    p.c₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 9 ∧
    p.K * ((q : ℝ) ^ 2) / (p.ζ * (d : ℝ)) ≤ (51 : ℝ) / 1000 * p.ζ * (d : ℝ) ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ (51 : ℝ) / 1000 * p.ζ * (d : ℝ) →
      (2 * p.ζ * (d : ℝ) + w ≤
        (2 * TCC4Params.a - 1 - 2 * p.c₀) * (d : ℝ) - 2 * w + (p_spare : ℝ) - 1) ∧
      ((99 : ℝ) / 100 * (d : ℝ) ≤ (q : ℝ) - p.c₀ * (d : ℝ) - w) ∧
      ((1 + p.ε₀ / TCC4Params.a) * (q : ℝ) ≤ (101 : ℝ) / 100 * (d : ℝ)) ∧
      ((98 : ℝ) / 100 * ((101 : ℝ) / 100 * (d : ℝ)) ≤ (1 - p.ζ) * (d : ℝ) - w) ∧
      (2 * p.ζ * (d : ℝ) + 1 ≤ 4 * p.ζ * ((99 : ℝ) / 100 * (d : ℝ))) ∧
      (2 * p.ζ * (d : ℝ) + w ≤ 4 * p.ζ * ((99 : ℝ) / 100 * (d : ℝ))) := by
  dsimp only
  have hζ_pos := p.hζ_pos
  have hζ_le := p.hζ_le
  have hε_pos := p.ε₀_pos
  have hε_le := p.ε₀_le
  have hd_ge_real : (1000 : ℝ) / p.ε₀ ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hd_large)
  have hd_ge_1000 : (1000 : ℝ) ≤ (d : ℝ) := by
    have : (1000 : ℝ) ≤ 1000 / p.ε₀ := by
      rw [le_div_iff₀ hε_pos]
      norm_num at hε_le ⊢
      nlinarith
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hc0_le : p.c₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 9 := by
    unfold TCC4Params.c₀
    rw [TCC4Params.t_eq]
    have hε2 : p.ε₀ ^ 2 ≤ ((1 : ℝ) / (10 : ℝ) ^ 10) ^ 2 := by nlinarith [hε_pos, hε_le]
    norm_num at hε_le hε2 ⊢
    nlinarith
  have hc0_pos := p.c₀_pos
  have hK_le := p.K_le_of_ζ
  have hq_div_d : ((d + 1 : ℕ) : ℝ) / (d : ℝ) ≤ (1001 : ℝ) / 1000 := by
    rw [div_le_iff₀ hd_pos, Nat.cast_add, Nat.cast_one]
    linarith
  have hw_bound : p.K * (((d + 1 : ℕ) : ℝ) ^ 2) / (p.ζ * (d : ℝ)) ≤ (51 : ℝ) / 1000 * p.ζ * (d : ℝ) := by
    have hqd_sq : (((d + 1 : ℕ) : ℝ) ^ 2) / ((d : ℝ) ^ 2) ≤ ((1001 : ℝ) / 1000) ^ 2 := by
      rw [← div_pow]
      have hnn : 0 ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
      nlinarith [hq_div_d]
    have hrew : p.K * (((d + 1 : ℕ) : ℝ) ^ 2) / (p.ζ * (d : ℝ)) =
        (p.K / (p.ζ ^ 2)) * ((((d + 1 : ℕ) : ℝ) ^ 2) / ((d : ℝ) ^ 2)) * (p.ζ * (d : ℝ)) := by
      field_simp [ne_of_gt hζ_pos, ne_of_gt hd_pos]
    rw [hrew]
    have hKz : p.K / (p.ζ ^ 2) ≤ (50001 : ℝ) / 1000000 := by
      rw [div_le_iff₀ (sq_pos_of_pos hζ_pos)]
      linarith
    have hprod : (p.K / (p.ζ ^ 2)) * ((((d + 1 : ℕ) : ℝ) ^ 2) / ((d : ℝ) ^ 2)) ≤ (51 : ℝ) / 1000 := by
      have h1 : 0 ≤ p.K / (p.ζ ^ 2) := div_nonneg p.K_pos.le (sq_nonneg _)
      have h2 : 0 ≤ (((d + 1 : ℕ) : ℝ) ^ 2) / ((d : ℝ) ^ 2) := by positivity
      have h3 := mul_le_mul hKz hqd_sq h2 (by norm_num)
      norm_num at h3 ⊢
      linarith
    have hstep := mul_le_mul_of_nonneg_right hprod (mul_nonneg hζ_pos.le hd_pos.le)
    linarith
  refine ⟨hd_ge_1000, hc0_le, hw_bound, ?_⟩
  intro w hw_nn hw_le
  have hp_real : (2 : ℝ) ≤ (p_spare : ℝ) := by exact_mod_cast hp_lo
  have h1_le_ζd : (1 : ℝ) ≤ p.ζ * (d : ℝ) := by
    have h1 : (1000 : ℝ) ≤ p.ε₀ * (d : ℝ) := by
      rwa [div_le_iff₀ hε_pos, mul_comm] at hd_ge_real
    have hεdef : p.ε₀ = p.ζ ^ 2 / 100 := rfl
    rw [hεdef] at h1
    nlinarith [hζ_pos, hζ_le, hd_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Hall peeling margin
    unfold TCC4Params.a
    norm_num at hc0_le hζ_le ⊢
    nlinarith [hd_pos, hζ_pos, hw_nn, hw_le, hp_real]
  · -- Core lower bound `0.99 d`
    rw [Nat.cast_add, Nat.cast_one]
    norm_num at hc0_le hζ_le ⊢
    nlinarith [hd_pos, hζ_pos, hw_le]
  · -- Core upper bound `1.01 d`
    unfold TCC4Params.a
    rw [Nat.cast_add, Nat.cast_one]
    norm_num at hε_le ⊢
    nlinarith [hd_ge_1000, hε_pos]
  · -- Core minimum degree `≥ 0.98 * (1.01 d)`
    norm_num at hζ_le ⊢
    nlinarith [hd_pos, hζ_pos, hw_le]
  · -- Row omissions `2 ζ d + 1 ≤ 4 ζ * (0.99 d)`
    nlinarith [h1_le_ζd, hd_pos, hζ_pos]
  · -- Column omissions `2 ζ d + w ≤ 4 ζ * (0.99 d)`
    nlinarith [hw_le, hd_pos, hζ_pos]

open Classical in
/-- **Weak-Vertex Peeling Theorem**: Peels all low-degree vertices
`W = {v ∈ B : d_B(v) < (1 - ζ) d}` inside a dense block `B`, properly coloring all internal
block edges incident to `W` from the prelists `L₀` and leaving a core `C_verts = B \ W` with
high minimum degree, `≥ m² / 5` walks of length 3, exact prelist degrees `d_C(v) + p_spare`,
and row/column omissions `≤ 4 ζ m`. -/
theorem weak_vertex_peeling
    {N d Q₀ p_spare : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (p : TCC4Params)
    (B : Finset (Fin N))
    (L₀ : Fin N → Finset (Fin Q₀))
    (hp_lo : 2 ≤ p_spare)
    (hQ₀ : Q₀ = d + p_spare + 1)
    (hreg : ∀ v : Fin N, @SimpleGraph.degree _ G v (by classical infer_instance) = d)
    (hd_large : Nat.ceil (1000 / p.ε₀) ≤ d)
    (hB_lo : ((d + 1 : ℕ) : ℝ) - p.c₀ * (d : ℝ) ≤ (B.card : ℝ))
    (hB_hi : (B.card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ))
    (hB_min_deg : ∀ v ∈ B, (TCC4Params.a - p.c₀) * (d : ℝ) ≤ ((B.filter fun u => G.Adj v u).card : ℝ))
    (hB_cut : ((G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ B) ∧ (∃ v ∈ e, v ∉ B)).card : ℝ) ≤
      p.K * (((d + 1 : ℕ) : ℝ) ^ 2))
    (hL₀_card : ∀ v ∈ B, (L₀ v).card = (B.filter fun u => G.Adj v u).card + p_spare)
    (hL₀_col : ∀ c : Fin Q₀, ((B.filter fun v => c ∉ L₀ v).card : ℝ) ≤ 2 * p.ζ * (d : ℝ)) :
    let W := B.filter fun v => ((B.filter fun u => G.Adj v u).card : ℝ) < (1 - p.ζ) * (d : ℝ)
    let C_verts := B \ W
    ∃ φ_peel : {e : Sym2 (Fin N) // isPeeledEdgeOn G B W e} → Fin Q₀,
      (∀ e₁ e₂ : {e : Sym2 (Fin N) // isPeeledEdgeOn G B W e}, e₁ ≠ e₂ →
        (∃ w : Fin N, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N))) →
        φ_peel e₁ ≠ φ_peel e₂) ∧
      (∀ e : {e : Sym2 (Fin N) // isPeeledEdgeOn G B W e}, ∀ x ∈ (e : Sym2 (Fin N)), φ_peel e ∈ L₀ x) ∧
      let L_core : Fin N → Finset (Fin Q₀) := fun v =>
        L₀ v \ (Finset.univ.filter fun c : Fin Q₀ =>
          ∃ e : {e : Sym2 (Fin N) // isPeeledEdgeOn G B W e}, v ∈ (e : Sym2 (Fin N)) ∧ φ_peel e = c)
      (99 : ℝ) / 100 * (d : ℝ) ≤ (C_verts.card : ℝ) ∧
      (C_verts.card : ℝ) ≤ (101 : ℝ) / 100 * (d : ℝ) ∧
      (∀ v ∈ C_verts, (98 : ℝ) / 100 * (C_verts.card : ℝ) ≤ ((C_verts.filter fun u => G.Adj v u).card : ℝ)) ∧
      (∀ v ∈ C_verts, (L_core v).card = (C_verts.filter fun u => G.Adj v u).card + p_spare) ∧
      (∀ v ∈ C_verts, ((Q₀ - (L_core v).card : ℕ) : ℝ) ≤ 4 * p.ζ * (C_verts.card : ℝ)) ∧
      (∀ c : Fin Q₀, ((C_verts.filter fun v => c ∉ L_core v).card : ℝ) ≤ 4 * p.ζ * (C_verts.card : ℝ)) ∧
      (∀ u ∈ C_verts, ∀ v ∈ C_verts,
        (1 : ℝ) / 5 * ((C_verts.card : ℝ) ^ 2) ≤
          (((C_verts ×ˢ C_verts).filter fun xy => G.Adj u xy.1 ∧ G.Adj xy.1 xy.2 ∧ G.Adj xy.2 v).card : ℝ)) := by
  classical
  dsimp only
  set W := B.filter fun v => ((B.filter fun u => G.Adj v u).card : ℝ) < (1 - p.ζ) * (d : ℝ)
  set C_verts := B \ W
  obtain ⟨hd_1000, hc0_le, hw_cal, hnum⟩ := peeling_numeric_bounds p hp_lo hd_large
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  -- Step 1: Bound `W.card ≤ 0.051 * ζ * d`.
  have hdeg_split : ∀ v : Fin N,
      (B.filter fun u => G.Adj v u).card +
      (Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card = d := by
    intro v
    have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun u => u ∈ B)
    have h1 : (G.neighborFinset v).filter (fun u => u ∈ B) = B.filter (fun u => G.Adj v u) := by
      ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : (G.neighborFinset v).filter (fun u => u ∉ B) =
        Finset.univ.filter (fun u : Fin N => u ∉ B ∧ G.Adj v u) := by
      ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h1, h2, G.card_neighborFinset_eq_degree] at hpart
    rw [hpart]
    exact (degree_subsingleton_eq G v _ (by classical infer_instance)).trans (hreg v)
  have hW_card_le : (W.card : ℝ) ≤ (51 : ℝ) / 1000 * p.ζ * (d : ℝ) := by
    -- Sum exterior degrees over `W` and inject into `∂ B`.
    have hsum_ge : (W.card : ℝ) * (p.ζ * (d : ℝ)) ≤
        ∑ v ∈ W, ((Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card : ℝ) := by
      calc
        (W.card : ℝ) * (p.ζ * (d : ℝ)) = ∑ _v ∈ W, (p.ζ * (d : ℝ)) := by simp
        _ ≤ ∑ v ∈ W, ((Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            have hlt : ((B.filter fun u => G.Adj v u).card : ℝ) < (1 - p.ζ) * (d : ℝ) :=
              (Finset.mem_filter.1 hv).2
            have hsp : ((B.filter fun u => G.Adj v u).card : ℝ) +
                ((Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card : ℝ) = (d : ℝ) := by
              exact_mod_cast hdeg_split v
            linarith
    have hsum_le_cut :
        ∑ v ∈ W, (Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card ≤
        (G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ B) ∧ (∃ v ∈ e, v ∉ B)).card := by
      let pairs := (W ×ˢ (Finset.univ : Finset (Fin N))).filter fun vu => vu.2 ∉ B ∧ G.Adj vu.1 vu.2
      have hcard_p : pairs.card = ∑ v ∈ W, (Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card := by
        dsimp only [pairs]
        rw [Finset.card_filter, Finset.sum_product]
        congr 1; funext v
        rw [Finset.card_filter]
      rw [← hcard_p]
      refine Finset.card_le_card_of_injOn (fun vu => s(vu.1, vu.2)) ?_ ?_
      · intro ⟨v, u⟩ hvu
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hvu
        have hvB : v ∈ B := (Finset.mem_filter.1 hvu.1).1
        simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨G.mem_edgeSet.2 hvu.2.2, ⟨v, Sym2.mem_mk_left v u, hvB⟩, ⟨u, Sym2.mem_mk_right v u, hvu.2.1⟩⟩
      · intro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 heq
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at h1 h2
        have hv1B : v₁ ∈ B := (Finset.mem_filter.1 h1.1).1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨hv1u2, _⟩
        · rfl
        · dsimp only at hv1u2; rw [hv1u2] at hv1B; exact absurd hv1B h2.2.1
    have hsum_le_r :
        (∑ v ∈ W, ((Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card : ℝ)) ≤
        p.K * (((d + 1 : ℕ) : ℝ) ^ 2) := by
      have h1 : (∑ v ∈ W, ((Finset.univ.filter fun u : Fin N => u ∉ B ∧ G.Adj v u).card : ℝ)) ≤
          ((G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ B) ∧ (∃ v ∈ e, v ∉ B)).card : ℝ) := by
        exact_mod_cast hsum_le_cut
      exact le_trans h1 hB_cut
    have hζd_pos : 0 < p.ζ * (d : ℝ) := mul_pos p.hζ_pos hd_pos
    have hdiv : (W.card : ℝ) ≤ p.K * (((d + 1 : ℕ) : ℝ) ^ 2) / (p.ζ * (d : ℝ)) := by
      rw [le_div_iff₀ hζd_pos]
      linarith
    exact le_trans hdiv hw_cal
  obtain ⟨hmargin, hcore_lo_cal, hcore_hi_cal, hcore_deg_cal, hrow_omit_cal, hcol_omit_cal⟩ :=
    hnum (W.card : ℝ) (Nat.cast_nonneg _) hW_card_le
  -- Step 2: Inductive peeling over subsets `P' ⊆ W`.
  have hpeel_ind : ∀ P' : Finset (Fin N), P' ⊆ W →
      ∃ φ_P : {e : Sym2 (Fin N) // isPeeledEdgeOn G B P' e} → Fin Q₀,
        (∀ e₁ e₂ : {e : Sym2 (Fin N) // isPeeledEdgeOn G B P' e}, e₁ ≠ e₂ →
          (∃ w : Fin N, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N))) →
          φ_P e₁ ≠ φ_P e₂) ∧
        (∀ e : {e : Sym2 (Fin N) // isPeeledEdgeOn G B P' e}, ∀ x ∈ (e : Sym2 (Fin N)), φ_P e ∈ L₀ x) := by
    intro P'
    induction P' using Finset.induction with
    | empty =>
      intro _
      refine ⟨fun e => False.elim (by rcases e.2.2.2 with ⟨x, _, hx⟩; simp at hx), ?_, ?_⟩
      · intro e₁; rcases e₁.2.2.2 with ⟨x, _, hx⟩; simp at hx
      · intro e; rcases e.2.2.2 with ⟨x, _, hx⟩; simp at hx
    | @insert u P' huNot ih =>
      intro hsub
      have huW : u ∈ W := hsub (Finset.mem_insert_self u P')
      have huB : u ∈ B := (Finset.mem_filter.1 huW).1
      have hP'sub : P' ⊆ W := Finset.Subset.trans (Finset.subset_insert u P') hsub
      have hP'B : P' ⊆ B := Finset.Subset.trans hP'sub (Finset.filter_subset _ _)
      obtain ⟨φ_P, hφ_prop, hφ_pre⟩ := ih hP'sub
      -- Unpeeled neighbors `S' = (B \ P').filter (G.Adj u ·)` of `u` inside `B`.
      let S' := (B \ P').filter fun v => G.Adj u v
      -- Remaining prelist for any vertex `x ∈ B \ P'`.
      let usedAt (x : Fin N) : Finset (Fin Q₀) :=
        Finset.univ.filter fun c : Fin Q₀ =>
          ∃ e : {e : Sym2 (Fin N) // isPeeledEdgeOn G B P' e}, x ∈ (e : Sym2 (Fin N)) ∧ φ_P e = c
      let L_rem (x : Fin N) : Finset (Fin Q₀) := L₀ x \ usedAt x
      have hused_sub : ∀ x ∈ B, usedAt x ⊆ L₀ x := by
        intro x _ c hc
        rcases (Finset.mem_filter.1 hc).2 with ⟨e, hx, rfl⟩
        exact hφ_pre e x hx
      have hused_card : ∀ x ∈ B \ P', (usedAt x).card = (P'.filter fun y => G.Adj x y).card := by
        intro x hx
        have hxB : x ∈ B := (Finset.mem_sdiff.1 hx).1
        have hxNotP : x ∉ P' := (Finset.mem_sdiff.1 hx).2
        refine (Finset.card_bij (fun (y : Fin N) (hy : y ∈ P'.filter fun y => G.Adj x y) =>
            φ_P ⟨s(x, y), G.mem_edgeSet.2 (Finset.mem_filter.1 hy).2,
              fun z hz => by
                rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
                · exact hxB
                · exact hP'B (Finset.mem_filter.1 hy).1,
              ⟨y, Sym2.mem_mk_right x y, (Finset.mem_filter.1 hy).1⟩⟩) ?_ ?_ ?_).symm
        · intro y hy
          simp only [usedAt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨s(x, y), _⟩, Sym2.mem_mk_left x y, rfl⟩
        · intro y₁ hy₁ y₂ hy₂ heq
          by_contra hne
          have hne_e : (⟨s(x, y₁), G.mem_edgeSet.2 (Finset.mem_filter.1 hy₁).2,
                fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hxB; exact hP'B (Finset.mem_filter.1 hy₁).1,
                ⟨y₁, Sym2.mem_mk_right x y₁, (Finset.mem_filter.1 hy₁).1⟩⟩ : {e // isPeeledEdgeOn G B P' e}) ≠
              ⟨s(x, y₂), G.mem_edgeSet.2 (Finset.mem_filter.1 hy₂).2,
                fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hxB; exact hP'B (Finset.mem_filter.1 hy₂).1,
                ⟨y₂, Sym2.mem_mk_right x y₂, (Finset.mem_filter.1 hy₂).1⟩⟩ := by
            intro hs
            have hsym : s(x, y₁) = s(x, y₂) := congrArg Subtype.val hs
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h12⟩ | ⟨_, hy1x⟩
            · exact hne h12
            · exact G.loopless.irrefl x (hy1x ▸ (Finset.mem_filter.1 hy₁).2)
          exact hφ_prop _ _ hne_e ⟨x, Sym2.mem_mk_left x y₁, Sym2.mem_mk_left x y₂⟩ heq
        · intro c hc
          rcases (Finset.mem_filter.1 hc).2 with ⟨⟨e, he⟩, hxe, rfl⟩
          induction e using Sym2.ind with
          | _ a b =>
            have h1 : ∃ y, s(a, b) = s(x, y) := by
              rw [Sym2.mem_iff] at hxe
              rcases hxe with rfl | rfl
              · exact ⟨b, rfl⟩
              · exact ⟨a, Sym2.eq_swap⟩
            rcases h1 with ⟨y, hy⟩
            have hyP : y ∈ P' := by
              rcases he.2.2 with ⟨z, hz, hzP⟩
              rw [hy, Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact absurd hzP hxNotP
              · exact hzP
            have hadj : G.Adj x y := G.mem_edgeSet.1 (hy ▸ he.1)
            refine ⟨y, Finset.mem_filter.2 ⟨hyP, hadj⟩, ?_⟩
            congr 1
            exact Subtype.ext hy.symm
      have hLrem_card : ∀ x ∈ B \ P',
          (L_rem x).card = ((B \ P').filter fun y => G.Adj x y).card + p_spare := by
        intro x hx
        have hxB : x ∈ B := (Finset.mem_sdiff.1 hx).1
        have hpart : ((B \ P').filter fun y => G.Adj x y).card + (P'.filter fun y => G.Adj x y).card =
            (B.filter fun y => G.Adj x y).card := by
          have hdisj : Disjoint ((B \ P').filter fun y => G.Adj x y) (P'.filter fun y => G.Adj x y) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy1).1).2 (Finset.mem_filter.1 hy2).1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext y
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨hyB, _⟩, hadj⟩ | ⟨hyP, hadj⟩)
            · exact ⟨hyB, hadj⟩
            · exact ⟨hP'B hyP, hadj⟩
          · rintro ⟨hyB, hadj⟩
            by_cases hyP : y ∈ P'
            · exact Or.inr ⟨hyP, hadj⟩
            · exact Or.inl ⟨⟨hyB, hyP⟩, hadj⟩
        dsimp only [L_rem]
        rw [Finset.card_sdiff_of_subset (hused_sub x hxB), hL₀_card x hxB, hused_card x hx]
        omega
      -- Apply `two_size_hall` on `ι = {v // v ∈ S'}`, `U = L_rem u`, `A v = L_rem u ∩ L_rem v.1`.
      have hu_rem : u ∈ B \ P' := Finset.mem_sdiff.2 ⟨huB, huNot⟩
      have hU_card : (L_rem u).card = S'.card + p_spare := hLrem_card u hu_rem
      have hP'_le_W : P'.card ≤ W.card := Finset.card_le_card hP'sub
      let C_hi : ℕ := Nat.floor (2 * p.ζ * (d : ℝ)) + W.card
      have hC_hi_real : (C_hi : ℝ) ≤ 2 * p.ζ * (d : ℝ) + (W.card : ℝ) := by
        dsimp only [C_hi]
        rw [Nat.cast_add]
        have := Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.hζ_pos.le) hd_pos.le)
        linarith
      -- Lower bound on `|(L_rem u) ∩ (L_rem v)|` for `v ∈ S'`.
      have hrow_hall : ∀ v : {v // v ∈ S'}, C_hi ≤ (L_rem u ∩ L_rem v.1).card := by
        intro ⟨v, hvS'⟩
        have hv_rem : v ∈ B \ P' := (Finset.mem_filter.1 hvS').1
        have hvB : v ∈ B := (Finset.mem_sdiff.1 hv_rem).1
        -- `L_rem u \ (L_rem u ∩ L_rem v) ⊆ (univ \ L₀ v) ∪ usedAt v`
        have hdiff_sub : L_rem u \ (L_rem u ∩ L_rem v) ⊆ (Finset.univ \ L₀ v) ∪ usedAt v := by
          intro c hc
          rw [Finset.mem_sdiff, Finset.mem_inter] at hc
          have hnotv : c ∉ L_rem v := fun hv => hc.2 ⟨hc.1, hv⟩
          dsimp only [L_rem] at hnotv
          rw [Finset.mem_sdiff] at hnotv
          by_cases hcL0 : c ∈ L₀ v
          · refine Finset.mem_union_right _ ?_
            by_contra hcU
            exact hnotv ⟨hcL0, hcU⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hcL0⟩)
        have hdiff_card : (L_rem u).card - (L_rem u ∩ L_rem v).card ≤
            (Q₀ - (L₀ v).card) + P'.card := by
          have h1 : (L_rem u \ (L_rem u ∩ L_rem v)).card =
              (L_rem u).card - (L_rem u ∩ L_rem v).card :=
            Finset.card_sdiff_of_subset Finset.inter_subset_left
          rw [← h1]
          have h2 := le_trans (Finset.card_le_card hdiff_sub) (Finset.card_union_le _ _)
          have h3 : (Finset.univ \ L₀ v).card = Q₀ - (L₀ v).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have h4 : (usedAt v).card ≤ P'.card := by
            rw [hused_card v hv_rem]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          omega
        have hu_min : (TCC4Params.a - p.c₀) * (d : ℝ) ≤ ((B.filter fun y => G.Adj u y).card : ℝ) :=
          hB_min_deg u huB
        have hv_min : (TCC4Params.a - p.c₀) * (d : ℝ) ≤ ((B.filter fun y => G.Adj v y).card : ℝ) :=
          hB_min_deg v hvB
        have hS'_lo : (B.filter fun y => G.Adj u y).card ≤ S'.card + P'.card := by
          have hsubB : B.filter (fun y => G.Adj u y) ⊆ S' ∪ P' := by
            intro y hy
            rcases Finset.mem_filter.1 hy with ⟨hyB, hadj⟩
            by_cases hyP : y ∈ P'
            · exact Finset.mem_union_right _ hyP
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hyB, hyP⟩, hadj⟩)
          exact le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
        have hL0v_le_Q0 : (L₀ v).card ≤ Q₀ := by
          calc _ ≤ (Finset.univ : Finset (Fin Q₀)).card := Finset.card_le_card (Finset.subset_univ _)
               _ = Q₀ := by simp
        have hreal_bound : (C_hi : ℝ) ≤ ((L_rem u ∩ L_rem v).card : ℝ) := by
          have h1 : ((L_rem u).card : ℝ) - ((L_rem u ∩ L_rem v).card : ℝ) ≤
              ((Q₀ : ℝ) - ((L₀ v).card : ℝ)) + (P'.card : ℝ) := by
            have hle_inter : (L_rem u ∩ L_rem v).card ≤ (L_rem u).card :=
              Finset.card_le_card Finset.inter_subset_left
            have hcast : (((L_rem u).card - (L_rem u ∩ L_rem v).card : ℕ) : ℝ) ≤
                (((Q₀ - (L₀ v).card) + P'.card : ℕ) : ℝ) := by exact_mod_cast hdiff_card
            rw [Nat.cast_sub hle_inter, Nat.cast_add, Nat.cast_sub hL0v_le_Q0] at hcast
            exact hcast
          have h2 : ((L_rem u).card : ℝ) = (S'.card : ℝ) + (p_spare : ℝ) := by exact_mod_cast hU_card
          have h3 : ((L₀ v).card : ℝ) = ((B.filter fun y => G.Adj v y).card : ℝ) + (p_spare : ℝ) := by
            exact_mod_cast hL₀_card v hvB
          have h4 : (Q₀ : ℝ) = (d : ℝ) + (p_spare : ℝ) + 1 := by exact_mod_cast hQ₀
          have h5 : ((B.filter fun y => G.Adj u y).card : ℝ) ≤ (S'.card : ℝ) + (P'.card : ℝ) := by
            exact_mod_cast hS'_lo
          have h6 : (P'.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hP'_le_W
          linarith [hmargin, hC_hi_real]
        exact_mod_cast hreal_bound
      -- Upper bound on `|{v ∈ S' : c ∉ L_rem u ∩ L_rem v}| ≤ C_hi` for `c ∈ L_rem u`.
      have hcol_hall : ∀ c ∈ L_rem u,
          (Finset.univ.filter fun v : {v // v ∈ S'} => c ∉ L_rem u ∩ L_rem v.1).card ≤ C_hi := by
        intro c hcU
        let S_miss := Finset.univ.filter fun v : {v // v ∈ S'} => c ∉ L₀ v.1
        let S_used := Finset.univ.filter fun v : {v // v ∈ S'} => c ∈ usedAt v.1
        have hsub_u : (Finset.univ.filter fun v : {v // v ∈ S'} => c ∉ L_rem u ∩ L_rem v.1) ⊆
            S_miss ∪ S_used := by
          intro v hv
          have hnot : c ∉ L_rem u ∩ L_rem v.1 := (Finset.mem_filter.1 hv).2
          have hnotv : c ∉ L_rem v.1 := fun h => hnot (Finset.mem_inter.2 ⟨hcU, h⟩)
          dsimp only [L_rem] at hnotv
          rw [Finset.mem_sdiff] at hnotv
          by_cases hcL0 : c ∈ L₀ v.1
          · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            by_contra hnotU; exact hnotv ⟨hcL0, hnotU⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcL0⟩)
        have hmiss_le : S_miss.card ≤ Nat.floor (2 * p.ζ * (d : ℝ)) := by
          have hinj : S_miss.card ≤ (B.filter fun v => c ∉ L₀ v).card := by
            refine Finset.card_le_card_of_injOn (fun v => v.1) ?_ ?_
            · intro v hv
              have hvB : v.1 ∈ B := (Finset.mem_sdiff.1 (Finset.mem_filter.1 v.2).1).1
              exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hvB, (Finset.mem_filter.1 hv).2⟩)
            · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          have hle_r : (S_miss.card : ℝ) ≤ 2 * p.ζ * (d : ℝ) :=
            le_trans (by exact_mod_cast hinj) (hL₀_col c)
          exact Nat.le_floor hle_r
        have hused_le : S_used.card ≤ W.card := by
          -- Map each `v ∈ S_used` injectively to the unique `y ∈ P'` such that `φ_P(v, y) = c`.
          have hpick : ∀ v : {v // v ∈ S'}, v ∈ S_used →
              ∃ y ∈ P', ∃ e : {e // isPeeledEdgeOn G B P' e},
                (e : Sym2 (Fin N)) = s(v.1, y) ∧ φ_P e = c := by
            intro ⟨v, hvS'⟩ hv
            have hvNotP : v ∉ P' := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hvS').1).2
            rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hv).2).2 with ⟨⟨e, he⟩, hve, hphi⟩
            induction e using Sym2.ind with
            | _ a b =>
              have h1 : ∃ y, s(a, b) = s(v, y) := by
                rw [Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact ⟨b, rfl⟩
                · exact ⟨a, Sym2.eq_swap⟩
              rcases h1 with ⟨y, hy⟩
              have hyP : y ∈ P' := by
                rcases he.2.2 with ⟨z, hz, hzP⟩
                rw [hy, Sym2.mem_iff] at hz
                rcases hz with rfl | rfl
                · exact absurd hzP hvNotP
                · exact hzP
              exact ⟨y, hyP, ⟨s(a, b), he⟩, hy, hphi⟩
          let mapY : {v // v ∈ S'} → Fin N := fun v =>
            if h : v ∈ S_used then Classical.choose (hpick v h) else u
          have hleP : S_used.card ≤ P'.card := by
            refine Finset.card_le_card_of_injOn mapY ?_ ?_
            · intro v hv
              rw [Finset.mem_coe] at hv
              dsimp only [mapY]
              simp only [hv, ↓reduceDIte]
              exact (Classical.choose_spec (hpick v hv)).1
            · intro v₁ h1 v₂ h2 heq
              rw [Finset.mem_coe] at h1 h2
              dsimp only [mapY] at heq
              simp only [h1, h2, ↓reduceDIte] at heq
              obtain ⟨hy1P, e₁, he1, hphi1⟩ := Classical.choose_spec (hpick v₁ h1)
              obtain ⟨hy2P, e₂, he2, hphi2⟩ := Classical.choose_spec (hpick v₂ h2)
              set y₁ := Classical.choose (hpick v₁ h1)
              set y₂ := Classical.choose (hpick v₂ h2)
              have hyeq : y₁ = y₂ := heq
              by_contra hne
              have hne_e : e₁ ≠ e₂ := by
                intro he12
                have hsym : s(v₁.1, y₁) = s(v₂.1, y₂) := he1.symm.trans (congrArg Subtype.val he12 |>.trans he2)
                rw [hyeq, Sym2.eq_iff] at hsym
                rcases hsym with ⟨hv12, _⟩ | ⟨hv1y2, _⟩
                · exact hne (Subtype.ext hv12)
                · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 v₁.2).1).2 (hv1y2 ▸ hy2P)
              have hshare : ∃ w, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N)) :=
                ⟨y₂, by rw [he1, hyeq]; exact Sym2.mem_mk_right _ _, by rw [he2]; exact Sym2.mem_mk_right _ _⟩
              exact hφ_prop e₁ e₂ hne_e hshare (hphi1.trans hphi2.symm)
          exact le_trans hleP hP'_le_W
        have htot := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
        dsimp only [C_hi]
        omega
      have hcard_le_U : Fintype.card {v // v ∈ S'} ≤ (L_rem u).card := by
        rw [Fintype.card_coe, hU_card]
        omega
      obtain ⟨g, hg_inj, hg_mem⟩ :=
        two_size_hall (L_rem u) (fun v : {v // v ∈ S'} => L_rem u ∩ L_rem v.1)
          C_hi C_hi hcard_le_U hrow_hall hcol_hall le_rfl
      -- Extend `φ_P` to `insert u P'` using `g` on new edges `{u, v}` (`v ∈ S'`).
      have hnew_vert : ∀ (e : Sym2 (Fin N)),
          isPeeledEdgeOn G B (insert u P') e → ¬ isPeeledEdgeOn G B P' e →
          ∃ v : Fin N, v ∈ S' ∧ e = s(u, v) := by
        intro e he hnotP
        have hu_mem : u ∈ e := by
          rcases he.2.2 with ⟨x, hxe, hxins⟩
          rcases Finset.mem_insert.1 hxins with rfl | hxP
          · exact hxe
          · exact absurd ⟨he.1, he.2.1, x, hxe, hxP⟩ hnotP
        induction e using Sym2.ind with
        | _ a b =>
          have h1 : ∃ v, s(a, b) = s(u, v) := by
            rw [Sym2.mem_iff] at hu_mem
            rcases hu_mem with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
          rcases h1 with ⟨v, hv⟩
          have hvB : v ∈ B := he.2.1 v (hv ▸ Sym2.mem_mk_right u v)
          have hvNotP : v ∉ P' := fun hvP =>
            hnotP ⟨he.1, he.2.1, v, hv ▸ Sym2.mem_mk_right u v, hvP⟩
          have hadj : G.Adj u v := G.mem_edgeSet.1 (hv ▸ he.1)
          exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hvB, hvNotP⟩, hadj⟩, hv⟩
      let φ_next : {e : Sym2 (Fin N) // isPeeledEdgeOn G B (insert u P') e} → Fin Q₀ := fun e =>
        if h : isPeeledEdgeOn G B P' e.1 then
          φ_P ⟨e.1, h⟩
        else
          g ⟨Classical.choose (hnew_vert e.1 e.2 h), (Classical.choose_spec (hnew_vert e.1 e.2 h)).1⟩
      have hφ_next_new : ∀ (e : {e // isPeeledEdgeOn G B (insert u P') e})
          (h : ¬ isPeeledEdgeOn G B P' e.1) (v : Fin N) (hv : v ∈ S'),
          e.1 = s(u, v) → φ_next e = g ⟨v, hv⟩ := by
        intro e h v hv hev
        dsimp only [φ_next]
        simp only [h, ↓reduceDIte]
        congr 1
        apply Subtype.ext
        set v' := Classical.choose (hnew_vert e.1 e.2 h)
        have hv'_eq : e.1 = s(u, v') := (Classical.choose_spec (hnew_vert e.1 e.2 h)).2
        have hsym : s(u, v') = s(u, v) := hv'_eq.symm.trans hev
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, hvv⟩ | ⟨huv, _⟩
        · exact hvv
        · exact absurd (huv ▸ (Finset.mem_filter.1 hv).2) (G.loopless.irrefl u)
      refine ⟨φ_next, ?_, ?_⟩
      · -- Properness of `φ_next`
        intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
        by_cases h1 : isPeeledEdgeOn G B P' e₁.1
        · by_cases h2 : isPeeledEdgeOn G B P' e₂.1
          · dsimp only [φ_next]
            simp only [h1, h2, ↓reduceDIte]
            exact hφ_prop ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩
              (fun h => hne (Subtype.ext (congrArg (Subtype.val : {e // isPeeledEdgeOn G B P' e} → _) h)))
              ⟨w, hw₁, hw₂⟩
          · -- `e₁` old, `e₂` new `{u, v}`
            obtain ⟨v, hvS', he2v⟩ := hnew_vert e₂.1 e₂.2 h2
            rw [hφ_next_new e₂ h2 v hvS' he2v]
            dsimp only [φ_next]
            simp only [h1, ↓reduceDIte]
            have hg_in : g ⟨v, hvS'⟩ ∈ L_rem u ∩ L_rem v := hg_mem ⟨v, hvS'⟩
            rw [he2v, Sym2.mem_iff] at hw₂
            rcases hw₂ with rfl | rfl
            · intro heq
              have hmemU : φ_P ⟨e₁.1, h1⟩ ∈ usedAt w :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e₁.1, h1⟩, hw₁, rfl⟩
              exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).1).2 (heq ▸ hmemU)
            · intro heq
              have hmemV : φ_P ⟨e₁.1, h1⟩ ∈ usedAt w :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e₁.1, h1⟩, hw₁, rfl⟩
              exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).2).2 (heq ▸ hmemV)
        · by_cases h2 : isPeeledEdgeOn G B P' e₂.1
          · -- `e₁` new `{u, v}`, `e₂` old
            obtain ⟨v, hvS', he1v⟩ := hnew_vert e₁.1 e₁.2 h1
            rw [hφ_next_new e₁ h1 v hvS' he1v]
            dsimp only [φ_next]
            simp only [h2, ↓reduceDIte]
            have hg_in : g ⟨v, hvS'⟩ ∈ L_rem u ∩ L_rem v := hg_mem ⟨v, hvS'⟩
            rw [he1v, Sym2.mem_iff] at hw₁
            rcases hw₁ with rfl | rfl
            · intro heq
              have hmemU : φ_P ⟨e₂.1, h2⟩ ∈ usedAt w :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e₂.1, h2⟩, hw₂, rfl⟩
              exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).1).2 (heq.symm ▸ hmemU)
            · intro heq
              have hmemV : φ_P ⟨e₂.1, h2⟩ ∈ usedAt w :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e₂.1, h2⟩, hw₂, rfl⟩
              exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).2).2 (heq.symm ▸ hmemV)
          · -- Both new: `e₁ = s(u, v₁)`, `e₂ = s(u, v₂)`, distinct so `v₁ ≠ v₂`, hence `g v₁ ≠ g v₂`
            obtain ⟨v₁, hv1S', he1v⟩ := hnew_vert e₁.1 e₁.2 h1
            obtain ⟨v₂, hv2S', he2v⟩ := hnew_vert e₂.1 e₂.2 h2
            rw [hφ_next_new e₁ h1 v₁ hv1S' he1v, hφ_next_new e₂ h2 v₂ hv2S' he2v]
            intro heq
            have hv12 : v₁ = v₂ := congrArg Subtype.val (hg_inj heq)
            exact hne (Subtype.ext (he1v.trans (hv12 ▸ he2v.symm)))
      · -- Prelist respect of `φ_next`
        intro e x hxe
        by_cases h1 : isPeeledEdgeOn G B P' e.1
        · dsimp only [φ_next]
          simp only [h1, ↓reduceDIte]
          exact hφ_pre ⟨e.1, h1⟩ x hxe
        · obtain ⟨v, hvS', hev⟩ := hnew_vert e.1 e.2 h1
          rw [hφ_next_new e h1 v hvS' hev]
          have hg_in : g ⟨v, hvS'⟩ ∈ L_rem u ∩ L_rem v := hg_mem ⟨v, hvS'⟩
          rw [hev, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).1).1
          · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hg_in).2).1
  -- Step 3: Extract `φ_peel` at `P' = W` and verify all core properties.
  obtain ⟨φ_peel, hφ_prop, hφ_pre⟩ := hpeel_ind W (Finset.Subset.refl W)
  let usedFinal (x : Fin N) : Finset (Fin Q₀) :=
    Finset.univ.filter fun c : Fin Q₀ =>
      ∃ e : {e : Sym2 (Fin N) // isPeeledEdgeOn G B W e}, x ∈ (e : Sym2 (Fin N)) ∧ φ_peel e = c
  let L_core (v : Fin N) : Finset (Fin Q₀) := L₀ v \ usedFinal v
  have hW_sub_B : W ⊆ B := Finset.filter_subset _ _
  have hC_card_eq : C_verts.card = B.card - W.card := Finset.card_sdiff_of_subset hW_sub_B
  have hC_lo : (99 : ℝ) / 100 * (d : ℝ) ≤ (C_verts.card : ℝ) := by
    have hWleB : W.card ≤ B.card := Finset.card_le_card hW_sub_B
    have h1 : (C_verts.card : ℝ) = (B.card : ℝ) - (W.card : ℝ) := by
      rw [hC_card_eq, Nat.cast_sub hWleB]
    linarith [hB_lo, hcore_lo_cal]
  have hC_hi : (C_verts.card : ℝ) ≤ (101 : ℝ) / 100 * (d : ℝ) := by
    have hle : C_verts.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    have h1 : (C_verts.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
    linarith [hB_hi, hcore_hi_cal]
  have hC_deg_lo : ∀ v ∈ C_verts,
      (98 : ℝ) / 100 * (C_verts.card : ℝ) ≤ ((C_verts.filter fun u => G.Adj v u).card : ℝ) := by
    intro v hv
    have hvB : v ∈ B := (Finset.mem_sdiff.1 hv).1
    have hvNotW : v ∉ W := (Finset.mem_sdiff.1 hv).2
    have hdegB : (1 - p.ζ) * (d : ℝ) ≤ ((B.filter fun u => G.Adj v u).card : ℝ) := by
      by_contra hlt
      exact hvNotW (Finset.mem_filter.2 ⟨hvB, lt_of_not_ge hlt⟩)
    have hsplit : (B.filter fun u => G.Adj v u).card ≤ (C_verts.filter fun u => G.Adj v u).card + W.card := by
      have hsub : B.filter (fun u => G.Adj v u) ⊆ (C_verts.filter fun u => G.Adj v u) ∪ W := by
        intro u hu
        rcases Finset.mem_filter.1 hu with ⟨huB, hadj⟩
        by_cases huW : u ∈ W
        · exact Finset.mem_union_right _ huW
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huB, huW⟩, hadj⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsp_r : ((B.filter fun u => G.Adj v u).card : ℝ) ≤
        ((C_verts.filter fun u => G.Adj v u).card : ℝ) + (W.card : ℝ) := by exact_mod_cast hsplit
    linarith [hC_hi, hcore_deg_cal]
  have hLcore_card : ∀ v ∈ C_verts,
      (L_core v).card = (C_verts.filter fun u => G.Adj v u).card + p_spare := by
    intro v hv
    have hvB : v ∈ B := (Finset.mem_sdiff.1 hv).1
    have hvNotW : v ∉ W := (Finset.mem_sdiff.1 hv).2
    have hused_sub : usedFinal v ⊆ L₀ v := by
      intro c hc
      rcases (Finset.mem_filter.1 hc).2 with ⟨e, hve, rfl⟩
      exact hφ_pre e v hve
    have hused_card : (usedFinal v).card = (W.filter fun y => G.Adj v y).card := by
      refine (Finset.card_bij (fun (y : Fin N) (hy : y ∈ W.filter fun y => G.Adj v y) =>
          φ_peel ⟨s(v, y), G.mem_edgeSet.2 (Finset.mem_filter.1 hy).2,
            fun z hz => by
              rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
              · exact hvB
              · exact hW_sub_B (Finset.mem_filter.1 hy).1,
            ⟨y, Sym2.mem_mk_right v y, (Finset.mem_filter.1 hy).1⟩⟩) ?_ ?_ ?_).symm
      · intro y hy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s(v, y), _⟩, Sym2.mem_mk_left v y, rfl⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        by_contra hne
        have hne_e : (⟨s(v, y₁), G.mem_edgeSet.2 (Finset.mem_filter.1 hy₁).2,
              fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hvB; exact hW_sub_B (Finset.mem_filter.1 hy₁).1,
              ⟨y₁, Sym2.mem_mk_right v y₁, (Finset.mem_filter.1 hy₁).1⟩⟩ : {e // isPeeledEdgeOn G B W e}) ≠
            ⟨s(v, y₂), G.mem_edgeSet.2 (Finset.mem_filter.1 hy₂).2,
              fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hvB; exact hW_sub_B (Finset.mem_filter.1 hy₂).1,
              ⟨y₂, Sym2.mem_mk_right v y₂, (Finset.mem_filter.1 hy₂).1⟩⟩ := by
          intro hs
          have hsym : s(v, y₁) = s(v, y₂) := congrArg Subtype.val hs
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h12⟩ | ⟨_, hy1v⟩
          · exact hne h12
          · exact G.loopless.irrefl v (hy1v ▸ (Finset.mem_filter.1 hy₁).2)
        exact hφ_prop _ _ hne_e ⟨v, Sym2.mem_mk_left v y₁, Sym2.mem_mk_left v y₂⟩ heq
      · intro c hc
        rcases (Finset.mem_filter.1 hc).2 with ⟨⟨e, he⟩, hve, rfl⟩
        induction e using Sym2.ind with
        | _ a b =>
          have h1 : ∃ y, s(a, b) = s(v, y) := by
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
          rcases h1 with ⟨y, hy⟩
          have hyW : y ∈ W := by
            rcases he.2.2 with ⟨z, hz, hzW⟩
            rw [hy, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact absurd hzW hvNotW
            · exact hzW
          have hadj : G.Adj v y := G.mem_edgeSet.1 (hy ▸ he.1)
          refine ⟨y, Finset.mem_filter.2 ⟨hyW, hadj⟩, ?_⟩
          congr 1; exact Subtype.ext hy.symm
    have hpart : (C_verts.filter fun y => G.Adj v y).card + (W.filter fun y => G.Adj v y).card =
        (B.filter fun y => G.Adj v y).card := by
      have hdisj : Disjoint (C_verts.filter fun y => G.Adj v y) (W.filter fun y => G.Adj v y) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy1).1).2 (Finset.mem_filter.1 hy2).1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext y
      simp only [C_verts, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hyB, _⟩, hadj⟩ | ⟨hyW, hadj⟩)
        · exact ⟨hyB, hadj⟩
        · exact ⟨hW_sub_B hyW, hadj⟩
      · rintro ⟨hyB, hadj⟩
        by_cases hyW : y ∈ W
        · exact Or.inr ⟨hyW, hadj⟩
        · exact Or.inl ⟨⟨hyB, hyW⟩, hadj⟩
    dsimp only [L_core]
    rw [Finset.card_sdiff_of_subset hused_sub, hL₀_card v hvB, hused_card]
    omega
  have hrow_omit : ∀ v ∈ C_verts,
      ((Q₀ - (L_core v).card : ℕ) : ℝ) ≤ 4 * p.ζ * (C_verts.card : ℝ) := by
    intro v hv
    have hLcard := hLcore_card v hv
    have hvB : v ∈ B := (Finset.mem_sdiff.1 hv).1
    have hvNotW : v ∉ W := (Finset.mem_sdiff.1 hv).2
    have hdegB : (1 - p.ζ) * (d : ℝ) ≤ ((B.filter fun u => G.Adj v u).card : ℝ) := by
      by_contra hlt; exact hvNotW (Finset.mem_filter.2 ⟨hvB, lt_of_not_ge hlt⟩)
    have hsplit : (B.filter fun u => G.Adj v u).card ≤ (C_verts.filter fun u => G.Adj v u).card + W.card := by
      have hsub : B.filter (fun u => G.Adj v u) ⊆ (C_verts.filter fun u => G.Adj v u) ∪ W := by
        intro u hu
        rcases Finset.mem_filter.1 hu with ⟨huB, hadj⟩
        by_cases huW : u ∈ W
        · exact Finset.mem_union_right _ huW
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huB, huW⟩, hadj⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hdegC_lo : (1 - 2 * p.ζ) * (d : ℝ) ≤ ((C_verts.filter fun u => G.Adj v u).card : ℝ) := by
      have hsp_r : ((B.filter fun u => G.Adj v u).card : ℝ) ≤
          ((C_verts.filter fun u => G.Adj v u).card : ℝ) + (W.card : ℝ) := by exact_mod_cast hsplit
      nlinarith [hW_card_le, p.hζ_pos, hd_pos]
    have hle_Q0 : (L_core v).card ≤ Q₀ := by
      calc _ ≤ (Finset.univ : Finset (Fin Q₀)).card := Finset.card_le_card (Finset.subset_univ _)
           _ = Q₀ := by simp
    rw [Nat.cast_sub hle_Q0, hLcard, hQ₀]
    push_cast
    nlinarith [hdegC_lo, hrow_omit_cal, hC_lo, p.hζ_pos]
  have hcol_omit : ∀ c : Fin Q₀,
      ((C_verts.filter fun v => c ∉ L_core v).card : ℝ) ≤ 4 * p.ζ * (C_verts.card : ℝ) := by
    intro c
    let C_miss := C_verts.filter fun v => c ∉ L₀ v
    let C_used := C_verts.filter fun v => c ∈ usedFinal v
    have hsub : C_verts.filter (fun v => c ∉ L_core v) ⊆ C_miss ∪ C_used := by
      intro v hv
      rcases Finset.mem_filter.1 hv with ⟨hvC, hnot⟩
      dsimp only [L_core] at hnot
      rw [Finset.mem_sdiff] at hnot
      by_cases hcL0 : c ∈ L₀ v
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvC, ?_⟩)
        by_contra hu; exact hnot ⟨hcL0, hu⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvC, hcL0⟩)
    have hmiss_le : (C_miss.card : ℝ) ≤ 2 * p.ζ * (d : ℝ) := by
      have hle : C_miss.card ≤ (B.filter fun v => c ∉ L₀ v).card :=
        Finset.card_le_card fun v hv =>
          Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1, (Finset.mem_filter.1 hv).2⟩
      exact le_trans (by exact_mod_cast hle) (hL₀_col c)
    have hused_le : C_used.card ≤ W.card := by
      have hpick : ∀ v : Fin N, v ∈ C_used →
          ∃ y ∈ W, ∃ e : {e // isPeeledEdgeOn G B W e}, (e : Sym2 (Fin N)) = s(v, y) ∧ φ_peel e = c := by
        intro v hv
        have hvNotW : v ∉ W := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).2
        rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hv).2).2 with ⟨⟨e, he⟩, hve, hphi⟩
        induction e using Sym2.ind with
        | _ a b =>
          have h1 : ∃ y, s(a, b) = s(v, y) := by
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact ⟨b, rfl⟩
            · exact ⟨a, Sym2.eq_swap⟩
          rcases h1 with ⟨y, hy⟩
          have hyW : y ∈ W := by
            rcases he.2.2 with ⟨z, hz, hzW⟩
            rw [hy, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact absurd hzW hvNotW
            · exact hzW
          exact ⟨y, hyW, ⟨s(a, b), he⟩, hy, hphi⟩
      let mapY : Fin N → Fin N := fun v =>
        if h : v ∈ C_used then Classical.choose (hpick v h) else v
      refine Finset.card_le_card_of_injOn mapY ?_ ?_
      · intro v hv
        rw [Finset.mem_coe] at hv
        dsimp only [mapY]
        simp only [hv, ↓reduceDIte]
        exact (Classical.choose_spec (hpick v hv)).1
      · intro v₁ h1 v₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        dsimp only [mapY] at heq
        simp only [h1, h2, ↓reduceDIte] at heq
        obtain ⟨hy1W, e₁, he1, hphi1⟩ := Classical.choose_spec (hpick v₁ h1)
        obtain ⟨hy2W, e₂, he2, hphi2⟩ := Classical.choose_spec (hpick v₂ h2)
        set y₁ := Classical.choose (hpick v₁ h1)
        set y₂ := Classical.choose (hpick v₂ h2)
        have hyeq : y₁ = y₂ := heq
        by_contra hne
        have hne_e : e₁ ≠ e₂ := by
          intro he12
          have hsym : s(v₁, y₁) = s(v₂, y₂) := he1.symm.trans (congrArg Subtype.val he12 |>.trans he2)
          rw [hyeq, Sym2.eq_iff] at hsym
          rcases hsym with ⟨hv12, _⟩ | ⟨hv1y2, _⟩
          · exact hne hv12
          · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 (hv1y2 ▸ hy2W)
        have hshare : ∃ w, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N)) :=
          ⟨y₂, by rw [he1, hyeq]; exact Sym2.mem_mk_right _ _, by rw [he2]; exact Sym2.mem_mk_right _ _⟩
        exact hφ_prop e₁ e₂ hne_e hshare (hphi1.trans hphi2.symm)
    have hcard_le : (C_verts.filter fun v => c ∉ L_core v).card ≤ C_miss.card + C_used.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : ((C_verts.filter fun v => c ∉ L_core v).card : ℝ) ≤ (C_miss.card : ℝ) + (W.card : ℝ) := by
      have h1 : ((C_verts.filter fun v => c ∉ L_core v).card : ℝ) ≤ (C_miss.card : ℝ) + (C_used.card : ℝ) := by
        exact_mod_cast hcard_le
      have h2 : (C_used.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hused_le
      linarith
    nlinarith [hcard_r, hmiss_le, hcol_omit_cal, hC_lo, p.hζ_pos]
  -- Step 4: 3-walk count `≥ m² / 5` on `C_verts` (for all `u, v ∈ C_verts`, including `u = v`).
  have hwalks : ∀ u ∈ C_verts, ∀ v ∈ C_verts,
      (1 : ℝ) / 5 * ((C_verts.card : ℝ) ^ 2) ≤
        (((C_verts ×ˢ C_verts).filter fun xy => G.Adj u xy.1 ∧ G.Adj xy.1 xy.2 ∧ G.Adj xy.2 v).card : ℝ) := by
    intro u hu v hv
    have hcount_eq :
        (((C_verts ×ˢ C_verts).filter fun xy => G.Adj u xy.1 ∧ G.Adj xy.1 xy.2 ∧ G.Adj xy.2 v).card : ℝ) =
        ∑ x ∈ C_verts.filter (fun x => G.Adj u x),
          (((C_verts.filter fun y => G.Adj x y ∧ G.Adj y v).card : ℕ) : ℝ) := by
      have hnat :
          ((C_verts ×ˢ C_verts).filter fun xy => G.Adj u xy.1 ∧ G.Adj xy.1 xy.2 ∧ G.Adj xy.2 v).card =
          ∑ x ∈ C_verts.filter (fun x => G.Adj u x),
            (C_verts.filter fun y => G.Adj x y ∧ G.Adj y v).card := by
        rw [Finset.card_filter, Finset.sum_product]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hux : G.Adj u x
        · simp only [hux, true_and, ↓reduceIte]
          rw [Finset.card_filter]
        · simp [hux]
      exact_mod_cast hnat
    rw [hcount_eq]
    have hcommon : ∀ x ∈ C_verts,
        (96 : ℝ) / 100 * (C_verts.card : ℝ) ≤ ((C_verts.filter fun y => G.Adj x y ∧ G.Adj y v).card : ℝ) := by
      intro x hx
      let Nx := C_verts.filter fun y => G.Adj x y
      let Nv := C_verts.filter fun y => G.Adj v y
      have hinter_eq : Nx ∩ Nv = C_verts.filter fun y => G.Adj x y ∧ G.Adj y v := by
        ext y
        simp only [Nx, Nv, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, hxy⟩, ⟨_, hvy⟩⟩ => ⟨hy, hxy, hvy.symm⟩,
               fun ⟨hy, hxy, hyv⟩ => ⟨⟨hy, hxy⟩, ⟨hy, hyv.symm⟩⟩⟩
      have hunion_le : (Nx ∪ Nv).card ≤ C_verts.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hinc : (Nx ∪ Nv).card + (Nx ∩ Nv).card = Nx.card + Nv.card := Finset.card_union_add_card_inter Nx Nv
      rw [hinter_eq] at hinc
      have hinc_r : ((Nx ∪ Nv).card : ℝ) + ((C_verts.filter fun y => G.Adj x y ∧ G.Adj y v).card : ℝ) =
          (Nx.card : ℝ) + (Nv.card : ℝ) := by exact_mod_cast hinc
      have hunion_r : ((Nx ∪ Nv).card : ℝ) ≤ (C_verts.card : ℝ) := by exact_mod_cast hunion_le
      have hdx := hC_deg_lo x hx
      have hdv := hC_deg_lo v hv
      linarith
    have hsum_lo :
        ((C_verts.filter fun x => G.Adj u x).card : ℝ) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) ≤
        ∑ x ∈ C_verts.filter (fun x => G.Adj u x),
          (((C_verts.filter fun y => G.Adj x y ∧ G.Adj y v).card : ℕ) : ℝ) := by
      calc
        ((C_verts.filter fun x => G.Adj u x).card : ℝ) * ((96 : ℝ) / 100 * (C_verts.card : ℝ))
          = ∑ _x ∈ C_verts.filter (fun x => G.Adj u x), ((96 : ℝ) / 100 * (C_verts.card : ℝ)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => hcommon x (Finset.mem_filter.1 hx).1
    have hdu := hC_deg_lo u hu
    have hm_nn : (0 : ℝ) ≤ (C_verts.card : ℝ) := Nat.cast_nonneg _
    have hprod_lo : (1 : ℝ) / 5 * ((C_verts.card : ℝ) ^ 2) ≤
        ((C_verts.filter fun x => G.Adj u x).card : ℝ) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) := by
      have h1 : ((98 : ℝ) / 100 * (C_verts.card : ℝ)) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) ≤
          ((C_verts.filter fun x => G.Adj u x).card : ℝ) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hdu (by linarith)
      have h2 : (1 : ℝ) / 5 * ((C_verts.card : ℝ) ^ 2) ≤
          ((98 : ℝ) / 100 * (C_verts.card : ℝ)) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) := by
        have hsq : (0 : ℝ) ≤ (C_verts.card : ℝ) ^ 2 := sq_nonneg _
        linarith [show ((98 : ℝ) / 100 * (C_verts.card : ℝ)) * ((96 : ℝ) / 100 * (C_verts.card : ℝ)) =
          (9408 : ℝ) / 10000 * ((C_verts.card : ℝ) ^ 2) by ring]
      exact le_trans h2 h1
    exact le_trans hprod_lo hsum_lo
  exact ⟨φ_peel, hφ_prop, hφ_pre, hC_lo, hC_hi, hC_deg_lo, hLcore_card, hrow_omit, hcol_omit, hwalks⟩

end TCC4.M5
