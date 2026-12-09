module

public import TCC4.Contracts

@[expose] public section

/-!
# Reed Dense-Neighborhood Decomposition (Section 2 of TCC4)

Given a `d`-regular graph `G` on `Fin N` (`d ≥ 1`) and parameter package `p : TCC4Params`,
constructs pairwise disjoint dense blocks `D_i` (`i : Fin numBlocks`) and ordinary vertex set
`S = V \ ⋃_i D_i` such that:
- every vertex in `S` is sparse (`neighborhoodNonedgeCount G v ≥ ε₀ * d.choose 2`);
- `q - c₀ d ≤ |D_i| ≤ (1 + ε₀ / a) q`, `d_{D_i}(v) ≥ (a - c₀) d` for `v ∈ D_i`,
  and `d_{D_i}(v) ≤ (a + ε₀ / a) q` for `v ∈ S`;
- `|∂D_i| ≤ K q²` and interblock cut `e(D_i, D \ D_i) ≤ ε₀ q²`.
-/

namespace TCC4.M1

open scoped BigOperators
open TCC4.SpecGate

namespace ReedBlocks

/-- Number of cut edges between `A` and `V \ A` in `G`. -/
noncomputable def cutCount {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Finset (Fin N)) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A)).card

/-- Number of neighbors of `v` in `A`. -/
def degIn {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Finset (Fin N)) (v : Fin N) : ℕ :=
  (A.filter fun u => G.Adj v u).card

/-- Number of neighbors of `v` outside `A`. -/
def degOut {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Finset (Fin N)) (v : Fin N) : ℕ :=
  (Finset.univ.filter fun u => u ∉ A ∧ G.Adj v u).card

lemma degIn_add_degOut {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d) (A : Finset (Fin N)) (v : Fin N) :
    degIn G A v + degOut G A v = d := by
  unfold degIn degOut
  have hdisj : Disjoint (A.filter fun u => G.Adj v u)
      (Finset.univ.filter fun u => u ∉ A ∧ G.Adj v u) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).1
  have hunion : (A.filter fun u => G.Adj v u) ∪
      (Finset.univ.filter fun u => u ∉ A ∧ G.Adj v u) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_neighborFinset]
    by_cases hu : u ∈ A <;> simp [hu]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hreg v]

/-- Sum of `degIn G B u` over `u ∈ A` equals sum of `degIn G A v` over `v ∈ B`. -/
lemma sum_degIn_comm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A B : Finset (Fin N)) :
    ∑ u ∈ A, degIn G B u = ∑ v ∈ B, degIn G A v := by
  unfold degIn
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    simp [h, h']

/-- Cut count equals the sum of exterior degrees over `A`. -/
lemma cutCount_eq_sum_degOut {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Finset (Fin N)) :
    cutCount G A = ∑ u ∈ A, degOut G A u := by
  classical
  let P : Finset (Fin N × Fin N) :=
    A.sigma (fun u => Finset.univ.filter fun v => v ∉ A ∧ G.Adj u v) |>.map
      ⟨fun x => (x.1, x.2), fun a b h => by
        cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hP_card : P.card = ∑ u ∈ A, degOut G A u := by
    rw [Finset.card_map, Finset.card_sigma]
    rfl
  rw [← hP_card]
  unfold cutCount
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_map.1 hp with ⟨⟨u, v⟩, hsig, rfl⟩
    obtain ⟨huA, hv⟩ := Finset.mem_sigma.1 hsig
    obtain ⟨_, hvNot, huv⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 huv,
      ⟨u, Sym2.mem_mk_left u v, huA⟩, ⟨v, Sym2.mem_mk_right u v, hvNot⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_map.1 hp₁ with ⟨⟨u₁, v₁⟩, hsig₁, rfl⟩
    rcases Finset.mem_map.1 hp₂ with ⟨⟨u₂, v₂⟩, hsig₂, rfl⟩
    have hu1 : u₁ ∈ A := (Finset.mem_sigma.1 hsig₁).1
    have hv1 : v₁ ∉ A := (Finset.mem_filter.1 (Finset.mem_sigma.1 hsig₁).2).2.1
    have hu2 : u₂ ∈ A := (Finset.mem_sigma.1 hsig₂).1
    have hv2 : v₂ ∉ A := (Finset.mem_filter.1 (Finset.mem_sigma.1 hsig₂).2).2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · change u₁ = v₂ at h1
      exfalso; rw [h1] at hu1; exact hv2 hu1
  · intro e he
    obtain ⟨heG, ⟨u, hu_e, huA⟩, ⟨v, hv_e, hvNot⟩⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.1 heG
      have hu_or : u = x ∨ u = y := by simpa [Sym2.mem_iff] using hu_e
      have hv_or : v = x ∨ v = y := by simpa [Sym2.mem_iff] using hv_e
      have hpair : ∃ a b, a ∈ A ∧ b ∉ A ∧ G.Adj a b ∧ s(a, b) = s(x, y) := by
        rcases hu_or with rfl | rfl <;> rcases hv_or with rfl | rfl
        · exact absurd huA hvNot
        · exact ⟨u, v, huA, hvNot, hxy, rfl⟩
        · exact ⟨u, v, huA, hvNot, hxy.symm, Sym2.eq_swap⟩
        · exact absurd huA hvNot
      obtain ⟨a, b, haA, hbNot, hab, hsym⟩ := hpair
      refine ⟨(a, b), ?_, hsym⟩
      exact Finset.mem_map.2 ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨haA,
        Finset.mem_filter.2 ⟨Finset.mem_univ b, hbNot, hab⟩⟩, rfl⟩

/-- Deleting a subset `Y ⊆ A` changes the cut by at most `∑_{u ∈ Y} (2 d_A(u) - d)`. -/
lemma cutCount_sdiff_le {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d) {A Y : Finset (Fin N)} (hYA : Y ⊆ A) :
    (cutCount G (A \ Y) : ℤ) ≤
      (cutCount G A : ℤ) + ∑ u ∈ Y, (2 * (degIn G A u : ℤ) - (d : ℤ)) := by
  rw [cutCount_eq_sum_degOut G (A \ Y), cutCount_eq_sum_degOut G A]
  -- Split `degOut G (A \ Y) u = degOut G A u + degIn G Y u`
  have hsplit_deg : ∀ u : Fin N, degOut G (A \ Y) u = degOut G A u + degIn G Y u := by
    intro u
    unfold degOut degIn
    have hdisj : Disjoint (Finset.univ.filter fun v => v ∉ A ∧ G.Adj u v)
        (Y.filter fun v => G.Adj u v) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact (Finset.mem_filter.1 h1).2.1 (hYA (Finset.mem_filter.1 h2).1)
    have hunion : (Finset.univ.filter fun v => v ∉ A ∧ G.Adj u v) ∪
        (Y.filter fun v => G.Adj u v) =
        Finset.univ.filter fun v => v ∉ A \ Y ∧ G.Adj u v := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hvA : v ∈ A <;> by_cases hvY : v ∈ Y
      · simp [hvA, hvY]
      · simp [hvA, hvY]
      · exact absurd (hYA hvY) hvA
      · simp [hvA, hvY]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_sdiff : ∑ u ∈ A \ Y, degOut G (A \ Y) u =
      (∑ u ∈ A \ Y, degOut G A u) + ∑ u ∈ Y, degIn G (A \ Y) u := by
    calc
      ∑ u ∈ A \ Y, degOut G (A \ Y) u
        = ∑ u ∈ A \ Y, (degOut G A u + degIn G Y u) :=
            Finset.sum_congr rfl fun u _ => hsplit_deg u
      _ = (∑ u ∈ A \ Y, degOut G A u) + ∑ u ∈ A \ Y, degIn G Y u := Finset.sum_add_distrib
      _ = (∑ u ∈ A \ Y, degOut G A u) + ∑ u ∈ Y, degIn G (A \ Y) u := by
            rw [sum_degIn_comm]
  have hsum_A : ∑ u ∈ A, degOut G A u =
      (∑ u ∈ A \ Y, degOut G A u) + ∑ u ∈ Y, degOut G A u := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hYA]
  rw [hsum_sdiff, hsum_A]
  push_cast
  have hbound : ∑ u ∈ Y, (degIn G (A \ Y) u : ℤ) ≤
      ∑ u ∈ Y, (degOut G A u : ℤ) + ∑ u ∈ Y, (2 * (degIn G A u : ℤ) - (d : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hmono : degIn G (A \ Y) u ≤ degIn G A u := by
      unfold degIn
      refine Finset.card_le_card fun v hv => ?_
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1,
        (Finset.mem_filter.1 hv).2⟩
    have hsum_d := degIn_add_degOut G hreg A u
    omega
  linarith

/-- Adding a disjoint subset `W` whose vertices each have at least `d / 2` neighbors in `A`
does not increase the cut. -/
lemma cutCount_union_le {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d) {A W : Finset (Fin N)}
    (hdisj : Disjoint A W) (hdeg : ∀ u ∈ W, d ≤ 2 * degIn G A u) :
    cutCount G (A ∪ W) ≤ cutCount G A := by
  rw [cutCount_eq_sum_degOut G (A ∪ W), cutCount_eq_sum_degOut G A]
  rw [Finset.sum_union hdisj]
  have hsplit_A : ∀ u : Fin N, degOut G A u = degOut G (A ∪ W) u + degIn G W u := by
    intro u
    unfold degOut degIn
    have hdisj' : Disjoint (Finset.univ.filter fun v => v ∉ A ∪ W ∧ G.Adj u v)
        (W.filter fun v => G.Adj u v) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact (Finset.mem_filter.1 h1).2.1 (Finset.mem_union_right A (Finset.mem_filter.1 h2).1)
    have hunion' : (Finset.univ.filter fun v => v ∉ A ∪ W ∧ G.Adj u v) ∪
        (W.filter fun v => G.Adj u v) =
        Finset.univ.filter fun v => v ∉ A ∧ G.Adj u v := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hvA : v ∈ A <;> by_cases hvW : v ∈ W
      · exact absurd hvW (Finset.disjoint_left.1 hdisj hvA)
      · simp [hvA, hvW]
      · simp [hvA, hvW]
      · simp [hvA, hvW]
    rw [← Finset.card_union_of_disjoint hdisj', hunion']
  have hA_eq : ∑ u ∈ A, degOut G A u =
      (∑ u ∈ A, degOut G (A ∪ W) u) + ∑ u ∈ W, degIn G A u := by
    calc
      ∑ u ∈ A, degOut G A u
        = ∑ u ∈ A, (degOut G (A ∪ W) u + degIn G W u) :=
            Finset.sum_congr rfl fun u _ => hsplit_A u
      _ = (∑ u ∈ A, degOut G (A ∪ W) u) + ∑ u ∈ A, degIn G W u := Finset.sum_add_distrib
      _ = (∑ u ∈ A, degOut G (A ∪ W) u) + ∑ u ∈ W, degIn G A u := by rw [sum_degIn_comm]
  rw [hA_eq]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun u hu => ?_) _
  have h1 : degOut G (A ∪ W) u ≤ degOut G A u := by
    unfold degOut
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨_, hnot, hadj⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, fun hA => hnot (Finset.mem_union_left W hA), hadj⟩
  have h2 := degIn_add_degOut G hreg A u
  have h3 := hdeg u hu
  omega

/-- For a closed neighborhood `X = insert v (G.neighborFinset v)` in a `d`-regular graph,
`cutCount G X = 2 * neighborhoodNonedgeCount G v`. -/
lemma cutCount_closedNbhd {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin N, G.degree u = d) (v : Fin N) :
    cutCount G (insert v (G.neighborFinset v)) = 2 * neighborhoodNonedgeCount G v := by
  classical
  let X := insert v (G.neighborFinset v)
  rw [cutCount_eq_sum_degOut G X]
  have hv_not_nbhd : v ∉ G.neighborFinset v := by
    rw [G.mem_neighborFinset]; exact G.loopless.irrefl v
  have hv_degOut : degOut G X v = 0 := by
    unfold degOut
    rw [Finset.card_eq_zero]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, X,
      Finset.mem_insert, G.mem_neighborFinset]
    rintro ⟨hnot, hadj⟩
    exact hnot (Or.inr hadj)
  rw [Finset.sum_insert hv_not_nbhd, hv_degOut, zero_add]
  -- For each `u ∈ N(v)`, `degOut G X u = #{w ∈ N(v) : w ≠ u ∧ ¬ G.Adj u w}`
  have hu_eq : ∀ u ∈ G.neighborFinset v,
      degOut G X u = ((G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card := by
    intro u hu
    have huv : G.Adj v u := (G.mem_neighborFinset v u).1 hu
    have hsum_d := degIn_add_degOut G hreg X u
    have hX_deg : degIn G X u = 1 + ((G.neighborFinset v).filter fun w => G.Adj u w).card := by
      unfold degIn
      have hfil : X.filter (fun w => G.Adj u w) =
          insert v ((G.neighborFinset v).filter fun w => G.Adj u w) := by
        ext w
        simp only [X, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hw, hadj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, hadj⟩
        · rintro (rfl | ⟨hw, hadj⟩)
          · exact ⟨Or.inl rfl, huv.symm⟩
          · exact ⟨Or.inr hw, hadj⟩
      rw [hfil, Finset.card_insert_of_notMem (fun h => hv_not_nbhd (Finset.mem_filter.1 h).1)]
      omega
    have hN_part : ((G.neighborFinset v).filter fun w => G.Adj u w).card +
        ((G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card + 1 = d := by
      have h1 : Disjoint ((G.neighborFinset v).filter fun w => G.Adj u w)
          ((G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w) := by
        rw [Finset.disjoint_left]
        intro w ha hb
        exact (Finset.mem_filter.1 hb).2.2 (Finset.mem_filter.1 ha).2
      have h2 : ((G.neighborFinset v).filter fun w => G.Adj u w) ∪
          ((G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w) =
          (G.neighborFinset v).erase u := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu; simp
        · by_cases hadj : G.Adj u w <;> simp [hwu, hadj]
      rw [← Finset.card_union_of_disjoint h1, h2, Finset.card_erase_of_mem hu]
      have hcard : (G.neighborFinset v).card = d := by
        rw [G.card_neighborFinset_eq_degree, hreg v]
      have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.2 ⟨u, hu⟩
      omega
    omega
  rw [Finset.sum_congr rfl hu_eq]
  -- Double count ordered nonadjacent distinct pairs in `N(v)` = `2 * neighborhoodNonedgeCount G v`
  let pairs : Finset (Fin N × Fin N) :=
    (G.neighborFinset v).sigma (fun u => (G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w)
      |>.map ⟨fun x => (x.1, x.2), fun a b h => by
        cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hpairs_card : pairs.card =
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card := by
    rw [Finset.card_map, Finset.card_sigma]
  rw [← hpairs_card]
  let nonedges : Finset (Sym2 (Fin N)) :=
    Finset.univ.filter fun e : Sym2 (Fin N) => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v u
  have hne_card : neighborhoodNonedgeCount G v = nonedges.card := by
    unfold neighborhoodNonedgeCount
    congr 1; ext e; simp [nonedges]
  rw [hne_card]
  -- Every `e ∈ nonedges` has exact fiber size 2 under `(u, w) ↦ s(u, w)`
  have hfiber : ∀ e ∈ nonedges, (pairs.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    obtain ⟨_, hnd, hneG, hall⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab_ne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hab_notAdj : ¬ G.Adj a b := fun h => hneG (G.mem_edgeSet.2 h)
      have haN : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).2 (hall a (Sym2.mem_mk_left a b))
      have hbN : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).2 (hall b (Sym2.mem_mk_right a b))
      have hfil : pairs.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff, pairs, Finset.mem_map, Finset.mem_sigma]
        constructor
        · rintro ⟨_, hxy⟩; exact hxy
        · rintro (⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
          · subst hxa; subst hyb
            exact ⟨⟨⟨x, y⟩, ⟨haN, hbN, hab_ne.symm, hab_notAdj⟩, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          · subst hxb; subst hya
            exact ⟨⟨⟨x, y⟩, ⟨hbN, haN, hab_ne, fun h => hab_notAdj h.symm⟩, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfil, Finset.card_pair]
      intro h; exact hab_ne (congrArg Prod.fst h)
  have hmaps : ∀ p ∈ pairs, s(p.1, p.2) ∈ nonedges := by
    intro p hp
    rcases Finset.mem_map.1 hp with ⟨⟨u, w⟩, hsig, rfl⟩
    obtain ⟨huN, hwF⟩ := Finset.mem_sigma.1 hsig
    obtain ⟨hwN, hne, hnotAdj⟩ := Finset.mem_filter.1 hwF
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff]; exact hne.symm
    · intro hm; exact hnotAdj (G.mem_edgeSet.1 hm)
    · intro x hx
      change x ∈ s(u, w) at hx
      have hxu : x = u ∨ x = w := by simpa [Sym2.mem_iff] using hx
      rcases hxu with rfl | rfl
      · exact (G.mem_neighborFinset v x).1 huN
      · exact (G.mem_neighborFinset v x).1 hwN
  calc
    pairs.card = ∑ e ∈ nonedges, (pairs.filter fun p => s(p.1, p.2) = e).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _e ∈ nonedges, 2 := Finset.sum_congr rfl hfiber
    _ = 2 * nonedges.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Helper: `((d.choose 2 : ℕ) : ℝ) ≤ (d : ℝ)^2 / 2`. -/
lemma choose_two_le_sq_div_two (d : ℕ) : ((d.choose 2 : ℕ) : ℝ) ≤ ((d : ℝ) ^ 2) / 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
  rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul]
  have hsub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- Output package of the Reed dense-neighborhood decomposition (Section 2). -/
structure ReedBlocksData (p : TCC4Params) {N : ℕ} (d : ℕ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] where
  numBlocks : ℕ
  blockVerts : Fin numBlocks → Finset (Fin N)
  S : Finset (Fin N)
  hblocks_disj : Pairwise fun i j => Disjoint (blockVerts i) (blockVerts j)
  hS_disj : ∀ i, Disjoint S (blockVerts i)
  hcover : ∀ v : Fin N, v ∈ S ∨ ∃ i, v ∈ blockVerts i
  hS_sparse : ∀ v ∈ S, p.ε₀ * ((d.choose 2 : ℕ) : ℝ) ≤ (neighborhoodNonedgeCount G v : ℝ)
  hblock_card_lo : ∀ i, ((d + 1 : ℕ) : ℝ) - p.c₀ * (d : ℝ) ≤ ((blockVerts i).card : ℝ)
  hblock_card_hi : ∀ i,
    ((blockVerts i).card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ)
  hblock_min_deg : ∀ i, ∀ v ∈ blockVerts i,
    (TCC4Params.a - p.c₀) * (d : ℝ) ≤ (degIn G (blockVerts i) v : ℝ)
  hord_block_deg : ∀ i, ∀ v ∈ S,
    (degIn G (blockVerts i) v : ℝ) ≤ (TCC4Params.a + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ)
  hcut_le : ∀ i, (cutCount G (blockVerts i) : ℝ) ≤ p.K * (((d + 1 : ℕ) : ℝ) ^ 2)
  hinterblock_le : ∀ i,
    ((G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i ∧ v ∉ S)).card : ℝ) ≤
      p.ε₀ * (((d + 1 : ℕ) : ℝ) ^ 2)

/-- Construct the Reed dense-neighborhood decomposition for any `d`-regular graph (`d ≥ 1`). -/
theorem build_reed_blocks (p : TCC4Params) {N d : ℕ} (hd : 0 < d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d) :
    Nonempty (ReedBlocksData p d G) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hε_pos : 0 < p.ε₀ := p.ε₀_pos
  have hε_le : p.ε₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 10 := p.ε₀_le
  have ha_eq : TCC4Params.a = (9 : ℝ) / 10 := rfl
  have ht_eq : TCC4Params.t = (1 : ℝ) / 10 := TCC4Params.t_eq
  have hτ_eq : TCC4Params.τ = (1 : ℝ) / 20 := rfl
  have hc0_le : p.c₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 8 := by
    unfold TCC4Params.c₀
    rw [ht_eq]
    norm_num at hε_le ⊢
    nlinarith [hε_pos, hε_le]
  let isNonsparse : Fin N → Prop := fun v =>
    (neighborhoodNonedgeCount G v : ℝ) < p.ε₀ * ((d.choose 2 : ℕ) : ℝ)
  let X : Fin N → Finset (Fin N) := fun v => insert v (G.neighborFinset v)
  have hX_card : ∀ v : Fin N, (X v).card = d + 1 := by
    intro v
    have hv_not : v ∉ G.neighborFinset v := by
      rw [G.mem_neighborFinset]; exact G.loopless.irrefl v
    rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree, hreg v]
  have hX_cut : ∀ v : Fin N, isNonsparse v → (cutCount G (X v) : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) := by
    intro v hv
    rw [cutCount_closedNbhd G hreg v]
    push_cast
    have hch := choose_two_le_sq_div_two d
    nlinarith [hv, hε_pos]
  -- Pick a maximum-cardinality valid family `C_centers` of nonsparse centers
  let isValidFam : Finset (Fin N) → Prop := fun C =>
    (∀ v ∈ C, isNonsparse v) ∧
    (∀ u ∈ C, ∀ w ∈ C, u ≠ w → ((X u ∩ X w).card : ℝ) ≤ TCC4Params.τ * (d : ℝ))
  let validFams : Finset (Finset (Fin N)) := Finset.univ.powerset.filter isValidFam
  have hempty_valid : (∅ : Finset (Fin N)) ∈ validFams := by
    simp [validFams, isValidFam]
  obtain ⟨C_centers, hC_mem, hC_max⟩ := Finset.exists_max_image validFams Finset.card ⟨∅, hempty_valid⟩
  obtain ⟨hC_ns, hC_ov⟩ := (Finset.mem_filter.1 hC_mem).2
  -- Maximality: every nonsparse vertex `v ∉ C_centers` has `|X v ∩ X u| > τ d` for some `u ∈ C_centers`
  have hC_maximal : ∀ v : Fin N, isNonsparse v → v ∉ C_centers →
      ∃ u ∈ C_centers, TCC4Params.τ * (d : ℝ) < ((X v ∩ X u).card : ℝ) := by
    intro v hns hv_not
    by_contra hall
    push Not at hall
    have hins_valid : insert v C_centers ∈ validFams := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | huC
        · exact hns
        · exact hC_ns u huC
      · intro u hu w hw hne
        rcases Finset.mem_insert.1 hu with rfl | huC <;>
        rcases Finset.mem_insert.1 hw with rfl | hwC
        · exact absurd rfl hne
        · exact hall w hwC
        · rw [Finset.inter_comm]; exact hall u huC
        · exact hC_ov u huC w hwC hne
    have hle := hC_max (insert v C_centers) hins_valid
    rw [Finset.card_insert_of_notMem hv_not] at hle
    omega
  -- Index `C_centers` by `Fin numBlocks`
  let numBlocks := C_centers.card
  let eC : Fin numBlocks ≃ {u : Fin N // u ∈ C_centers} := (Fintype.equivFinOfCardEq (Fintype.card_coe C_centers)).symm
  let center : Fin numBlocks → Fin N := fun i => (eC i).1
  have hcenter_mem : ∀ i, center i ∈ C_centers := fun i => (eC i).2
  have hcenter_inj : Function.Injective center := fun i j h => eC.injective (Subtype.ext h)
  let Xi : Fin numBlocks → Finset (Fin N) := fun i => X (center i)
  let D : Fin numBlocks → Finset (Fin N) := fun i =>
    Finset.univ.filter fun v => TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi i) v : ℝ)
  let Dall : Finset (Fin N) := Finset.univ.biUnion D
  let S : Finset (Fin N) := Finset.univ \ Dall
  -- 1. Disjointness of blocks `D i`
  have hblocks_disj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hi : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi i) v : ℝ) := (Finset.mem_filter.1 hvi).2
    have hj : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi j) v : ℝ) := (Finset.mem_filter.1 hvj).2
    have hov : ((Xi i ∩ Xi j).card : ℝ) ≤ TCC4Params.τ * (d : ℝ) :=
      hC_ov (center i) (hcenter_mem i) (center j) (hcenter_mem j) (fun h => hne (hcenter_inj h))
    -- `|(N(v) ∩ Xi i) ∪ (N(v) ∩ Xi j)| ≤ |N(v)| = d`
    have hcard_union : ((Xi i).filter (G.Adj v) ∪ (Xi j).filter (G.Adj v)).card ≤ d := by
      have hsub : (Xi i).filter (G.Adj v) ∪ (Xi j).filter (G.Adj v) ⊆ G.neighborFinset v := by
        intro u hu
        rw [G.mem_neighborFinset]
        rcases Finset.mem_union.1 hu with h | h <;> exact (Finset.mem_filter.1 h).2
      calc
        _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
        _ = d := by rw [G.card_neighborFinset_eq_degree, hreg v]
    have hcard_inter : ((Xi i).filter (G.Adj v) ∩ (Xi j).filter (G.Adj v)).card ≤ (Xi i ∩ Xi j).card := by
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
      exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1⟩
    have hinc := Finset.card_union_add_card_inter ((Xi i).filter (G.Adj v)) ((Xi j).filter (G.Adj v))
    have hreal_sum : (degIn G (Xi i) v : ℝ) + (degIn G (Xi j) v : ℝ) ≤
        (d : ℝ) + ((Xi i ∩ Xi j).card : ℝ) := by
      unfold degIn
      exact_mod_cast (show ((Xi i).filter (G.Adj v)).card + ((Xi j).filter (G.Adj v)).card ≤
        d + (Xi i ∩ Xi j).card by omega)
    rw [ha_eq] at hi hj
    rw [hτ_eq] at hov
    nlinarith only [hi, hj, hov, hreal_sum, hd_pos]
  have hS_disj : ∀ i, Disjoint S (D i) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hvS hvD
    exact (Finset.mem_sdiff.1 hvS).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hvD⟩)
  have hcover : ∀ v : Fin N, v ∈ S ∨ ∃ i, v ∈ D i := by
    intro v
    by_cases hv : v ∈ Dall
    · rcases Finset.mem_biUnion.1 hv with ⟨i, _, hvi⟩
      exact Or.inr ⟨i, hvi⟩
    · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩)
  -- 2. Every nonsparse vertex belongs to `Dall`, hence every `v ∈ S` is sparse!
  have hS_sparse : ∀ v ∈ S, p.ε₀ * ((d.choose 2 : ℕ) : ℝ) ≤ (neighborhoodNonedgeCount G v : ℝ) := by
    intro v hvS
    by_contra hlt
    have hns : isNonsparse v := lt_of_not_ge hlt
    have hv_notD : v ∉ Dall := (Finset.mem_sdiff.1 hvS).2
    by_cases hvC : v ∈ C_centers
    · let i := eC.symm ⟨v, hvC⟩
      have hci : center i = v := by simp [center, i]
      have hdeg_v : degIn G (Xi i) v = d := by
        unfold degIn
        have hfil : (Xi i).filter (G.Adj v) = G.neighborFinset v := by
          ext u
          simp only [Xi, hci, X, Finset.mem_filter, Finset.mem_insert, G.mem_neighborFinset]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨Or.inr h, h⟩
        rw [hfil, G.card_neighborFinset_eq_degree, hreg v]
      have hvDi : v ∈ D i := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
        rw [hdeg_v, ha_eq]; nlinarith
      exact hv_notD (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hvDi⟩)
    · obtain ⟨u, huC, hov⟩ := hC_maximal v hns hvC
      let i := eC.symm ⟨u, huC⟩
      have hci : center i = u := by simp [center, i]
      let A := X v ∩ Xi i
      let B := X v \ Xi i
      -- Count pairs in `A × B` by splitting into adjacent (in `∂(Xi i)`) and nonadjacent (in `N(v)`)
      have hprod_bound : (A.card : ℝ) * (B.card : ℝ) ≤
          (neighborhoodNonedgeCount G v : ℝ) + (cutCount G (Xi i) : ℝ) := by
        let adjP := (A ×ˢ B).filter fun q => G.Adj q.1 q.2
        let nonP := (A ×ˢ B).filter fun q => ¬ G.Adj q.1 q.2
        have hcard_sum : A.card * B.card = adjP.card + nonP.card := by
          rw [← Finset.card_product]
          have hd' : Disjoint adjP nonP := by
            rw [Finset.disjoint_left]; intro q h1 h2
            exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
          have hu' : adjP ∪ nonP = A ×ˢ B := by
            ext q; simp only [adjP, nonP, Finset.mem_union, Finset.mem_filter]
            by_cases h : G.Adj q.1 q.2 <;> simp [h]
          rw [← Finset.card_union_of_disjoint hd', hu']
        have hadj_le : adjP.card ≤ cutCount G (Xi i) := by
          unfold cutCount
          refine Finset.card_le_card_of_injOn (fun q => s(q.1, q.2)) ?_ ?_
          · intro q hq
            obtain ⟨hmem, hadj⟩ := Finset.mem_filter.1 hq
            obtain ⟨ha, hb⟩ := Finset.mem_product.1 hmem
            have haX : q.1 ∈ Xi i := (Finset.mem_inter.1 ha).2
            have hbNot : q.2 ∉ Xi i := (Finset.mem_sdiff.1 hb).2
            exact Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 hadj,
              ⟨q.1, Sym2.mem_mk_left _ _, haX⟩, ⟨q.2, Sym2.mem_mk_right _ _, hbNot⟩⟩
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq₁).1
            have h2 := Finset.mem_product.1 (Finset.mem_filter.1 hq₂).1
            have h1a : q₁.1 ∈ Xi i := (Finset.mem_inter.1 h1.1).2
            have h2b : q₂.2 ∉ Xi i := (Finset.mem_sdiff.1 h2.2).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hf, hs⟩ | ⟨hf, hs⟩
            · exact Prod.ext hf hs
            · exfalso; rw [hf] at h1a; exact h2b h1a
        have hnon_le : nonP.card ≤ neighborhoodNonedgeCount G v := by
          let nonedges_v : Finset (Sym2 (Fin N)) :=
            Finset.univ.filter fun e : Sym2 (Fin N) => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v u
          have hne_eq : neighborhoodNonedgeCount G v = nonedges_v.card := by
            unfold neighborhoodNonedgeCount; congr 1; ext e; simp [nonedges_v]
          rw [hne_eq]
          refine Finset.card_le_card_of_injOn (fun q => s(q.1, q.2)) ?_ ?_
          · intro q hq
            obtain ⟨hmem, hnotAdj⟩ := Finset.mem_filter.1 hq
            obtain ⟨ha, hb⟩ := Finset.mem_product.1 hmem
            have haX : q.1 ∈ X v := (Finset.mem_inter.1 ha).1
            have hbX : q.2 ∈ X v := (Finset.mem_sdiff.1 hb).1
            have hq_ne : q.1 ≠ q.2 := fun h =>
              (Finset.mem_sdiff.1 hb).2 (h ▸ (Finset.mem_inter.1 ha).2)
            have haN : G.Adj v q.1 := by
              rcases Finset.mem_insert.1 haX with hq1 | hN
              · exfalso
                rcases Finset.mem_insert.1 hbX with hq2 | hbN
                · exact hq_ne (hq1.trans hq2.symm)
                · rw [hq1] at hnotAdj; exact hnotAdj ((G.mem_neighborFinset v q.2).1 hbN)
              · exact (G.mem_neighborFinset v q.1).1 hN
            have hbN : G.Adj v q.2 := by
              rcases Finset.mem_insert.1 hbX with hq2 | hN
              · rw [hq2] at hnotAdj; exact absurd haN.symm hnotAdj
              · exact (G.mem_neighborFinset v q.2).1 hN
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun hm => hnotAdj (G.mem_edgeSet.1 hm), ?_⟩
            · rw [Sym2.mk_isDiag_iff]; exact hq_ne
            · intro w hw
              rcases (by simpa [Sym2.mem_iff] using hw : w = q.1 ∨ w = q.2) with rfl | rfl
              · exact haN
              · exact hbN
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq₁).1
            have h2 := Finset.mem_product.1 (Finset.mem_filter.1 hq₂).1
            have h1a : q₁.1 ∈ Xi i := (Finset.mem_inter.1 h1.1).2
            have h2b : q₂.2 ∉ Xi i := (Finset.mem_sdiff.1 h2.2).2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hf, hs⟩ | ⟨hf, hs⟩
            · exact Prod.ext hf hs
            · exfalso; rw [hf] at h1a; exact h2b h1a
        exact_mod_cast (show A.card * B.card ≤ neighborhoodNonedgeCount G v + cutCount G (Xi i) by omega)
      have hcut_Xi : (cutCount G (Xi i) : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) := hX_cut (center i) (hC_ns _ (hcenter_mem i))
      have hne_v : (neighborhoodNonedgeCount G v : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) / 2 := by
        have hch := choose_two_le_sq_div_two d
        nlinarith [hns, hε_pos]
      have hA_gt : TCC4Params.τ * (d : ℝ) < (A.card : ℝ) := by simpa [A, Xi, hci] using hov
      have hB_le : (B.card : ℝ) ≤ 3 * p.ε₀ / (2 * TCC4Params.τ) * (d : ℝ) := by
        have hprod : (A.card : ℝ) * (B.card : ℝ) ≤ 3 / 2 * p.ε₀ * ((d : ℝ) ^ 2) := by linarith
        have hτd_pos : 0 < TCC4Params.τ * (d : ℝ) := by rw [hτ_eq]; positivity
        have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        have hmul : TCC4Params.τ * (d : ℝ) * (B.card : ℝ) ≤ 3 / 2 * p.ε₀ * ((d : ℝ) ^ 2) := by
          nlinarith
        have hτpos : (0 : ℝ) < TCC4Params.τ := by rw [hτ_eq]; norm_num
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < 2 * TCC4Params.τ)]
        nlinarith
      -- Therefore `d_{Xi i}(v) ≥ d - |B| ≥ a d`, so `v ∈ D i`, contradiction!
      have hdeg_ge : d ≤ degIn G (Xi i) v + B.card := by
        have hsub : G.neighborFinset v ⊆ (Xi i).filter (G.Adj v) ∪ B := by
          intro w hw
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).1 hw
          by_cases hwX : w ∈ Xi i
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwX, hvw⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hw, hwX⟩)
        calc
          d = (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree, hreg v]
          _ ≤ ((Xi i).filter (G.Adj v) ∪ B).card := Finset.card_le_card hsub
          _ ≤ ((Xi i).filter (G.Adj v)).card + B.card := Finset.card_union_le _ _
      have hdeg_real : (d : ℝ) ≤ (degIn G (Xi i) v : ℝ) + (B.card : ℝ) := by exact_mod_cast hdeg_ge
      have h30 : 3 * p.ε₀ / (2 * TCC4Params.τ) ≤ 1 - TCC4Params.a := by
        rw [hτ_eq, ha_eq]; norm_num at hε_le ⊢; linarith
      have hvDi : v ∈ D i := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
        nlinarith
      exact hv_notD (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hvDi⟩)
  -- 3. Bound `|Xi i \ D i| ≤ c₀ d` and `|D i \ Xi i| ≤ (ε₀ / a) d` for every block `i`
  have hdel_le : ∀ i : Fin numBlocks, (((Xi i \ D i).card : ℕ) : ℝ) ≤ p.c₀ * (d : ℝ) := by
    intro i
    let Z := Xi i \ D i
    let z := Z.card
    have hv_notZ : center i ∉ Z := by
      intro hmem
      have hnotD : center i ∉ D i := (Finset.mem_sdiff.1 hmem).2
      apply hnotD
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hdeg_c : degIn G (Xi i) (center i) = d := by
        unfold degIn
        have hfil : (Xi i).filter (G.Adj (center i)) = G.neighborFinset (center i) := by
          ext u
          simp only [Xi, X, Finset.mem_filter, Finset.mem_insert, G.mem_neighborFinset]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨Or.inr h, h⟩
        rw [hfil, G.card_neighborFinset_eq_degree, hreg (center i)]
      rw [hdeg_c, ha_eq]; nlinarith
    have hZ_sub_N : Z ⊆ G.neighborFinset (center i) := by
      intro u hu
      have huX : u ∈ Xi i := (Finset.mem_sdiff.1 hu).1
      rcases Finset.mem_insert.1 huX with rfl | hN
      · exact absurd hu hv_notZ
      · exact hN
    -- Every `u ∈ Z` has `degOut G (Xi i) u ≥ t d`
    have hu_out : ∀ u ∈ Z, TCC4Params.t * (d : ℝ) ≤ (degOut G (Xi i) u : ℝ) := by
      intro u hu
      have hlt : (degIn G (Xi i) u : ℝ) < TCC4Params.a * (d : ℝ) := by
        have hnotD : u ∉ D i := (Finset.mem_sdiff.1 hu).2
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotD
        exact hnotD
      have hsum := degIn_add_degOut G hreg (Xi i) u
      have hsumR : (degIn G (Xi i) u : ℝ) + (degOut G (Xi i) u : ℝ) = (d : ℝ) := by exact_mod_cast hsum
      unfold TCC4Params.t
      nlinarith
    -- First bound: `t d z ≤ |∂(Xi i)| ≤ ε₀ d²`, so `z ≤ (ε₀ / t) d`
    have hsum_out_le_cut : ∑ u ∈ Z, degOut G (Xi i) u ≤ cutCount G (Xi i) := by
      rw [cutCount_eq_sum_degOut G (Xi i)]
      exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hz_first : (z : ℝ) ≤ p.ε₀ / TCC4Params.t * (d : ℝ) := by
      have h1 : TCC4Params.t * (d : ℝ) * (z : ℝ) ≤ (∑ u ∈ Z, (degOut G (Xi i) u : ℝ)) := by
        calc
          TCC4Params.t * (d : ℝ) * (z : ℝ)
            = ∑ _u ∈ Z, TCC4Params.t * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ Z, (degOut G (Xi i) u : ℝ) := Finset.sum_le_sum hu_out
      have h2 : (∑ u ∈ Z, (degOut G (Xi i) u : ℝ)) ≤ (cutCount G (Xi i) : ℝ) := by
        exact_mod_cast hsum_out_le_cut
      have h3 := hX_cut (center i) (hC_ns _ (hcenter_mem i))
      have ht_pos : (0 : ℝ) < TCC4Params.t := by rw [ht_eq]; norm_num
      rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos]
      nlinarith
    -- Second bound: `∑_{u ∈ Z} degOut G (Xi i) u ≤ neighborhoodNonedgeCount G (center i) + z.choose 2`!
    -- Why? For `u ∈ Z ⊆ N(center i)`, `degOut G (Xi i) u = #{w ∈ N(center i) : w ≠ u ∧ ¬ G.Adj u w}`.
    -- Splitting `w ∈ Z` vs `w ∉ Z`:
    -- pairs with `w ∈ Z` are at most `z * (z - 1) = 2 * z.choose 2`, and unordered pairs in `Z` are counted twice!
    -- Wait: each unordered nonedge in `N(center i)` is counted AT MOST ONCE if it has 1 end in `Z` and TWICE if 2 ends in `Z`!
    -- So `∑_{u ∈ Z} #{w ∈ N(center i) : w ≠ u ∧ ¬ G.Adj u w} ≤ nonedges(N(center i)) + z.choose 2`!
    have hsum_nonedge : ∑ u ∈ Z, degOut G (Xi i) u ≤
        neighborhoodNonedgeCount G (center i) + z.choose 2 := by
      -- For each `u ∈ Z`, `degOut G (Xi i) u = #{w ∈ N(c_i) : w ≠ u ∧ ¬ G.Adj u w}`
      have hu_deg : ∀ u ∈ Z,
          degOut G (Xi i) u =
            ((G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card := by
        intro u hu
        have huN := hZ_sub_N hu
        have huc : G.Adj (center i) u := (G.mem_neighborFinset _ _).1 huN
        have hsum_d := degIn_add_degOut G hreg (Xi i) u
        have hc_notN : center i ∉ G.neighborFinset (center i) := by
          rw [G.mem_neighborFinset]; exact G.loopless.irrefl _
        have hX_deg : degIn G (Xi i) u =
            1 + ((G.neighborFinset (center i)).filter fun w => G.Adj u w).card := by
          unfold degIn
          have hfil : (Xi i).filter (G.Adj u) =
              insert (center i) ((G.neighborFinset (center i)).filter fun w => G.Adj u w) := by
            ext w
            simp only [Xi, X, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hw, hadj⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hw, hadj⟩
            · rintro (rfl | ⟨hw, hadj⟩)
              · exact ⟨Or.inl rfl, huc.symm⟩
              · exact ⟨Or.inr hw, hadj⟩
          rw [hfil, Finset.card_insert_of_notMem (fun h => hc_notN (Finset.mem_filter.1 h).1)]
          omega
        have hN_part : ((G.neighborFinset (center i)).filter fun w => G.Adj u w).card +
            ((G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card + 1 = d := by
          have hd1 : Disjoint ((G.neighborFinset (center i)).filter fun w => G.Adj u w)
              ((G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w) := by
            rw [Finset.disjoint_left]; intro w ha hb
            exact (Finset.mem_filter.1 hb).2.2 (Finset.mem_filter.1 ha).2
          have hu1 : ((G.neighborFinset (center i)).filter fun w => G.Adj u w) ∪
              ((G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w) =
              (G.neighborFinset (center i)).erase u := by
            ext w
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            by_cases hwu : w = u
            · subst hwu; simp
            · by_cases hadj : G.Adj u w <;> simp [hwu, hadj]
          rw [← Finset.card_union_of_disjoint hd1, hu1, Finset.card_erase_of_mem huN]
          have hcard : (G.neighborFinset (center i)).card = d := by
            rw [G.card_neighborFinset_eq_degree, hreg (center i)]
          have hpos : 0 < (G.neighborFinset (center i)).card := Finset.card_pos.2 ⟨u, huN⟩
          omega
        omega
      rw [Finset.sum_congr rfl hu_deg]
      -- Split each `w ∈ N(c_i)` into `w ∉ Z` and `w ∈ Z`
      have hsplit_w : ∀ u ∈ Z,
          ((G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w).card =
          ((G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w).card +
          (Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w).card := by
        intro u hu
        have hd1 : Disjoint ((G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w)
            (Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).1
        have hu1 : ((G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w) ∪
            (Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w) =
            (G.neighborFinset (center i)).filter fun w => w ≠ u ∧ ¬ G.Adj u w := by
          ext w
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases hwZ : w ∈ Z
          · have hwN := hZ_sub_N hwZ
            simp [hwZ, hwN]
          · have hwu : w ≠ u := fun h => hwZ (h ▸ hu)
            simp [hwZ, hwu]
        rw [← Finset.card_union_of_disjoint hd1, hu1]
      rw [Finset.sum_congr rfl hsplit_w, Finset.sum_add_distrib]
      -- Notice:
      -- Term 1 (`u ∈ Z, w ∈ N(c_i) \ Z, ¬ G.Adj u w`): maps injectively into nonedges with 1 end in `Z` (`NE₁`).
      -- Term 2 (`u ∈ Z, w ∈ Z, w ≠ u, ¬ G.Adj u w`): equals `2 * |NE₂|` (nonedges with both ends in `Z`)!
      -- Since `NE₁` and `NE₂` are disjoint subsets of `nonedges`, and `|NE₂| ≤ z.choose 2`:
      -- `Term 1 + Term 2 ≤ |NE₁| + 2 |NE₂| = (|NE₁| + |NE₂|) + |NE₂| ≤ nonedges + z.choose 2`!
      let NE : Finset (Sym2 (Fin N)) :=
        Finset.univ.filter fun e => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ x ∈ e, G.Adj (center i) x
      let NE1 := NE.filter fun e => (∃ u ∈ e, u ∈ Z) ∧ (∃ w ∈ e, w ∉ Z)
      let NE2 := NE.filter fun e => ∀ x ∈ e, x ∈ Z
      have hNE_disj : Disjoint NE1 NE2 := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases (Finset.mem_filter.1 h1).2.2 with ⟨w, hw, hwNot⟩
        exact hwNot ((Finset.mem_filter.1 h2).2 w hw)
      have hNE_sum : NE1.card + NE2.card ≤ neighborhoodNonedgeCount G (center i) := by
        have hne_eq : neighborhoodNonedgeCount G (center i) = NE.card := by
          unfold neighborhoodNonedgeCount; congr 1; ext e; simp [NE]
        rw [hne_eq, ← Finset.card_union_of_disjoint hNE_disj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      -- Bound Term 1 ≤ NE1.card
      have hterm1 : (∑ u ∈ Z, ((G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w).card) ≤
          NE1.card := by
        let P1 := Z.sigma (fun u => (G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w)
        have hP1 : P1.card = ∑ u ∈ Z, ((G.neighborFinset (center i)).filter fun w => w ∉ Z ∧ ¬ G.Adj u w).card :=
          Finset.card_sigma _ _
        rw [← hP1]
        refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
        · intro p hp
          obtain ⟨huZ, hwF⟩ := Finset.mem_sigma.1 hp
          obtain ⟨hwN, hwNot, hnotAdj⟩ := Finset.mem_filter.1 hwF
          have hne : p.1 ≠ p.2 := fun h => hwNot (h ▸ huZ)
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by rw [Sym2.mk_isDiag_iff]; exact hne,
            fun hm => hnotAdj (G.mem_edgeSet.1 hm),
            fun x hx => by
              rcases (by simpa [Sym2.mem_iff] using hx : x = p.1 ∨ x = p.2) with rfl | rfl
              · exact (G.mem_neighborFinset _ _).1 (hZ_sub_N huZ)
              · exact (G.mem_neighborFinset _ _).1 hwN⟩,
            ⟨p.1, Sym2.mem_mk_left _ _, huZ⟩, ⟨p.2, Sym2.mem_mk_right _ _, hwNot⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hu1 : p₁.1 ∈ Z := (Finset.mem_sigma.1 hp₁).1
          have hw2 : p₂.2 ∉ Z := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).2.1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · cases p₁; cases p₂; dsimp at h1 h2; subst h1; subst h2; rfl
          · exfalso; rw [h1] at hu1; exact hw2 hu1
      -- Bound Term 2 ≤ 2 * NE2.card
      have hterm2 : (∑ u ∈ Z, (Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w).card) ≤ 2 * NE2.card := by
        let P2 := Z.sigma (fun u => Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w)
        have hP2 : P2.card = ∑ u ∈ Z, (Z.filter fun w => w ≠ u ∧ ¬ G.Adj u w).card :=
          Finset.card_sigma _ _
        rw [← hP2]
        have hmaps : ∀ p ∈ P2, s(p.1, p.2) ∈ NE2 := by
          intro p hp
          obtain ⟨huZ, hwF⟩ := Finset.mem_sigma.1 hp
          obtain ⟨hwZ, hne, hnotAdj⟩ := Finset.mem_filter.1 hwF
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by rw [Sym2.mk_isDiag_iff]; exact hne.symm,
            fun hm => hnotAdj (G.mem_edgeSet.1 hm),
            fun x hx => by
              rcases (by simpa [Sym2.mem_iff] using hx : x = p.1 ∨ x = p.2) with rfl | rfl
              · exact (G.mem_neighborFinset _ _).1 (hZ_sub_N huZ)
              · exact (G.mem_neighborFinset _ _).1 (hZ_sub_N hwZ)⟩,
            fun x hx => by
              rcases (by simpa [Sym2.mem_iff] using hx : x = p.1 ∨ x = p.2) with rfl | rfl
              · exact huZ
              · exact hwZ⟩
        calc
          P2.card = ∑ e ∈ NE2, (P2.filter fun p => s(p.1, p.2) = e).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _e ∈ NE2, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ a b =>
              have hsub : P2.filter (fun p => s(p.1, p.2) = s(a, b)) ⊆ {⟨a, b⟩, ⟨b, a⟩} := by
                intro ⟨u, w⟩ hp
                have heq := (Finset.mem_filter.1 hp).2
                rw [Sym2.eq_iff] at heq
                simp only [Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq]
                exact heq
              exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          _ = 2 * NE2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      -- Bound NE2.card ≤ z.choose 2
      have hNE2_le : NE2.card ≤ z.choose 2 := by
        rw [← Finset.card_powersetCard 2 Z]
        refine Finset.card_le_card_of_injOn (fun e => Finset.univ.filter fun u : Fin N => u ∈ e) ?_ ?_
        · intro e he
          have he1 := Finset.mem_filter.1 he
          have hnd := (Finset.mem_filter.1 he1.1).2.1
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
            have hfil : (Finset.univ.filter fun u : Fin N => u ∈ s(a, b)) = {a, b} := by
              ext u; simp [Sym2.mem_iff]
            dsimp only
            rw [hfil, Finset.mem_coe, Finset.mem_powersetCard]
            refine ⟨?_, Finset.card_pair hab⟩
            intro u hu
            rcases Finset.mem_insert.1 hu with hua | hb
            · rw [hua]; exact he1.2 a (Sym2.mem_mk_left a b)
            · rw [Finset.mem_singleton.1 hb]; exact he1.2 b (Sym2.mem_mk_right a b)
        · intro e₁ he₁ e₂ he₂ heq
          have hnd1 := (Finset.mem_filter.1 (Finset.mem_filter.1 he₁).1).2.1
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              dsimp only at heq
              have hab1 : a₁ ≠ b₁ := by simpa [Sym2.mk_isDiag_iff] using hnd1
              have ha1 : a₁ ∈ s(a₂, b₂) := by
                have h : a₁ ∈ Finset.univ.filter (fun u : Fin N => u ∈ s(a₁, b₁)) := by simp [Sym2.mem_iff]
                rw [heq] at h; simpa using h
              have hb1 : b₁ ∈ s(a₂, b₂) := by
                have h : b₁ ∈ Finset.univ.filter (fun u : Fin N => u ∈ s(a₁, b₁)) := by simp [Sym2.mem_iff]
                rw [heq] at h; simpa using h
              simp only [Sym2.mem_iff] at ha1 hb1
              rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
              · exact absurd rfl hab1
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hab1
      omega
    -- Combine `t d z ≤ (ε₀ d² + z²) / 2` and `z ≤ (ε₀ / t) d` to get `z ≤ c₀ d`!
    have htdz : TCC4Params.t * (d : ℝ) * (z : ℝ) ≤ (p.ε₀ * ((d : ℝ) ^ 2) + (z : ℝ) ^ 2) / 2 := by
      have h1 : TCC4Params.t * (d : ℝ) * (z : ℝ) ≤ (∑ u ∈ Z, (degOut G (Xi i) u : ℝ)) := by
        calc
          TCC4Params.t * (d : ℝ) * (z : ℝ)
            = ∑ _u ∈ Z, TCC4Params.t * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ Z, (degOut G (Xi i) u : ℝ) := Finset.sum_le_sum hu_out
      have h2 : (∑ u ∈ Z, (degOut G (Xi i) u : ℝ)) ≤
          (neighborhoodNonedgeCount G (center i) : ℝ) + ((z.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nonedge
      have hne_c : (neighborhoodNonedgeCount G (center i) : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) / 2 := by
        have hns := hC_ns (center i) (hcenter_mem i)
        have hch := choose_two_le_sq_div_two d
        nlinarith [hns, hε_pos]
      have hzch := choose_two_le_sq_div_two z
      linarith
    have hz_sq : (z : ℝ) ^ 2 ≤ (p.ε₀ / TCC4Params.t) ^ 2 * ((d : ℝ) ^ 2) := by
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
      have h1 : (z : ℝ) ^ 2 ≤ (p.ε₀ / TCC4Params.t * (d : ℝ)) ^ 2 := by nlinarith
      linarith [show (p.ε₀ / TCC4Params.t * (d : ℝ)) ^ 2 = (p.ε₀ / TCC4Params.t) ^ 2 * ((d : ℝ) ^ 2) by ring]
    unfold TCC4Params.c₀
    have ht_pos : (0 : ℝ) < TCC4Params.t := by rw [ht_eq]; norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * TCC4Params.t)]
    nlinarith
  have hadd_le : ∀ i : Fin numBlocks, (((D i \ Xi i).card : ℕ) : ℝ) ≤ p.ε₀ / TCC4Params.a * (d : ℝ) := by
    intro i
    let W := D i \ Xi i
    have h1 : TCC4Params.a * (d : ℝ) * (W.card : ℝ) ≤ (∑ u ∈ W, (degIn G (Xi i) u : ℝ)) := by
      calc
        TCC4Params.a * (d : ℝ) * (W.card : ℝ)
          = ∑ _u ∈ W, TCC4Params.a * (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ W, (degIn G (Xi i) u : ℝ) :=
            Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu).1).2
    have h2 : ∑ u ∈ W, degIn G (Xi i) u ≤ cutCount G (Xi i) := by
      rw [cutCount_eq_sum_degOut G (Xi i), sum_degIn_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      unfold degIn degOut
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨huW, hadj⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_sdiff.1 huW).2, hadj⟩
    have h2R : (∑ u ∈ W, (degIn G (Xi i) u : ℝ)) ≤ (cutCount G (Xi i) : ℝ) := by exact_mod_cast h2
    have h3 := hX_cut (center i) (hC_ns _ (hcenter_mem i))
    have ha_pos : (0 : ℝ) < TCC4Params.a := by rw [ha_eq]; norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    nlinarith
  -- Assemble all block bounds
  have hblock_card_lo : ∀ i, ((d + 1 : ℕ) : ℝ) - p.c₀ * (d : ℝ) ≤ ((D i).card : ℝ) := by
    intro i
    have hsub : (Xi i).card ≤ (D i).card + (Xi i \ D i).card := by
      have h1 : Xi i ⊆ D i ∪ (Xi i \ D i) := fun u hu => by
        by_cases hD : u ∈ D i
        · exact Finset.mem_union_left _ hD
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hu, hD⟩)
      exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
    rw [hX_card (center i)] at hsub
    have hsubR : ((d + 1 : ℕ) : ℝ) ≤ ((D i).card : ℝ) + ((Xi i \ D i).card : ℝ) := by exact_mod_cast hsub
    linarith [hdel_le i]
  have hblock_card_hi : ∀ i,
      ((D i).card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ) := by
    intro i
    have hsub : (D i).card ≤ (Xi i).card + (D i \ Xi i).card := by
      have h1 : D i ⊆ Xi i ∪ (D i \ Xi i) := fun u hu => by
        by_cases hX : u ∈ Xi i
        · exact Finset.mem_union_left _ hX
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hu, hX⟩)
      exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
    rw [hX_card (center i)] at hsub
    have hsubR : ((D i).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) + ((D i \ Xi i).card : ℝ) := by exact_mod_cast hsub
    have hadd := hadd_le i
    have ha_pos : (0 : ℝ) < TCC4Params.a := by rw [ha_eq]; norm_num
    have hcoef : (0 : ℝ) ≤ p.ε₀ / TCC4Params.a := div_nonneg hε_pos.le ha_pos.le
    push_cast at hsubR ⊢
    nlinarith
  have hblock_min_deg : ∀ i, ∀ v ∈ D i,
      (TCC4Params.a - p.c₀) * (d : ℝ) ≤ (degIn G (D i) v : ℝ) := by
    intro i v hv
    have h1 : degIn G (Xi i) v ≤ degIn G (D i) v + (Xi i \ D i).card := by
      unfold degIn
      have hsub : (Xi i).filter (G.Adj v) ⊆ (D i).filter (G.Adj v) ∪ (Xi i \ D i) := by
        intro u hu
        obtain ⟨huX, hadj⟩ := Finset.mem_filter.1 hu
        by_cases huD : u ∈ D i
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huD, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨huX, huD⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1R : (degIn G (Xi i) v : ℝ) ≤ (degIn G (D i) v : ℝ) + ((Xi i \ D i).card : ℝ) := by
      exact_mod_cast h1
    have h2 : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi i) v : ℝ) := (Finset.mem_filter.1 hv).2
    linarith [hdel_le i]
  have hord_block_deg : ∀ i, ∀ v ∈ S,
      (degIn G (D i) v : ℝ) ≤ (TCC4Params.a + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ) := by
    intro i v hvS
    have hvNotD : v ∉ D i := Finset.disjoint_left.1 (hS_disj i) hvS
    have hlt : (degIn G (Xi i) v : ℝ) < TCC4Params.a * (d : ℝ) := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvNotD
      exact hvNotD
    have h1 : degIn G (D i) v ≤ degIn G (Xi i) v + (D i \ Xi i).card := by
      unfold degIn
      have hsub : (D i).filter (G.Adj v) ⊆ (Xi i).filter (G.Adj v) ∪ (D i \ Xi i) := by
        intro u hu
        obtain ⟨huD, hadj⟩ := Finset.mem_filter.1 hu
        by_cases huX : u ∈ Xi i
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huX, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨huD, huX⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1R : (degIn G (D i) v : ℝ) ≤ (degIn G (Xi i) v : ℝ) + ((D i \ Xi i).card : ℝ) := by
      exact_mod_cast h1
    have hadd := hadd_le i
    have ha_pos : (0 : ℝ) < TCC4Params.a := by rw [ha_eq]; norm_num
    have hcoef : (0 : ℝ) ≤ TCC4Params.a + p.ε₀ / TCC4Params.a := by positivity
    push_cast
    nlinarith
  -- 4. Cut bound `|∂D_i| ≤ K q²`
  have hcut_le : ∀ i, (cutCount G (D i) : ℝ) ≤ p.K * (((d + 1 : ℕ) : ℝ) ^ 2) := by
    intro i
    let Z := Xi i \ D i
    let W := D i \ Xi i
    let M := Xi i \ Z
    have hM_eq : M = Xi i ∩ D i := by
      ext u; simp only [M, Z, Finset.mem_sdiff, Finset.mem_inter]
      by_cases h1 : u ∈ Xi i <;> by_cases h2 : u ∈ D i <;> simp [h1, h2]
    have hMW_disj : Disjoint M W := by
      rw [hM_eq, Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).1
    have hMW_union : M ∪ W = D i := by
      ext u; rw [Finset.mem_union, hM_eq]
      simp only [W, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h1 : u ∈ Xi i <;> by_cases h2 : u ∈ D i <;> simp [h1, h2]
    -- Step A: adding `W` to `M` does not increase the cut
    have hstepA : cutCount G (D i) ≤ cutCount G M := by
      rw [← hMW_union]
      refine cutCount_union_le G hreg hMW_disj fun u hu => ?_
      have huD : u ∈ D i := (Finset.mem_sdiff.1 hu).1
      have hdeg_Xi : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi i) u : ℝ) := (Finset.mem_filter.1 huD).2
      have hsub : degIn G (Xi i) u ≤ degIn G M u + Z.card := by
        unfold degIn
        have hs : (Xi i).filter (G.Adj u) ⊆ M.filter (G.Adj u) ∪ Z := by
          intro w hw
          obtain ⟨hwX, hadj⟩ := Finset.mem_filter.1 hw
          by_cases hwZ : w ∈ Z
          · exact Finset.mem_union_right _ hwZ
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hwX, hwZ⟩, hadj⟩)
        exact le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)
      have hsubR : (degIn G (Xi i) u : ℝ) ≤ (degIn G M u : ℝ) + (Z.card : ℝ) := by exact_mod_cast hsub
      have hZ := hdel_le i
      have hreal : (d : ℝ) ≤ 2 * (degIn G M u : ℝ) := by
        rw [ha_eq] at hdeg_Xi; norm_num at hc0_le; nlinarith
      exact_mod_cast hreal
    -- Step B: deleting `Z` from `Xi i` increases cut by at most `(2 a - 1) d |Z|`
    have hstepB_int := cutCount_sdiff_le G hreg (Finset.sdiff_subset (s := Xi i) (t := D i))
    have hstepB : (cutCount G M : ℝ) ≤
        (cutCount G (Xi i) : ℝ) + (2 * TCC4Params.a - 1) * (d : ℝ) * (Z.card : ℝ) := by
      have hcast : (cutCount G M : ℝ) ≤
          (cutCount G (Xi i) : ℝ) + ∑ u ∈ Z, (2 * (degIn G (Xi i) u : ℝ) - (d : ℝ)) := by
        have h1 : (cutCount G M : ℤ) ≤
            (cutCount G (Xi i) : ℤ) + ∑ u ∈ Z, (2 * (degIn G (Xi i) u : ℤ) - (d : ℤ)) := hstepB_int
        exact_mod_cast h1
      have hsum : ∑ u ∈ Z, (2 * (degIn G (Xi i) u : ℝ) - (d : ℝ)) ≤
          (2 * TCC4Params.a - 1) * (d : ℝ) * (Z.card : ℝ) := by
        calc
          ∑ u ∈ Z, (2 * (degIn G (Xi i) u : ℝ) - (d : ℝ))
            ≤ ∑ _u ∈ Z, (2 * TCC4Params.a - 1) * (d : ℝ) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hnotD : u ∉ D i := (Finset.mem_sdiff.1 hu).2
                simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotD
                linarith
          _ = (2 * TCC4Params.a - 1) * (d : ℝ) * (Z.card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    have hstepA_R : (cutCount G (D i) : ℝ) ≤ (cutCount G M : ℝ) := by exact_mod_cast hstepA
    have hcut_X : (cutCount G (Xi i) : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) :=
      hX_cut (center i) (hC_ns _ (hcenter_mem i))
    have hZ : (Z.card : ℝ) ≤ p.c₀ * (d : ℝ) := hdel_le i
    have h2a1 : 0 ≤ 2 * TCC4Params.a - 1 := by rw [ha_eq]; norm_num
    have hKd2 : (cutCount G (D i) : ℝ) ≤ p.K * ((d : ℝ) ^ 2) := by
      unfold TCC4Params.K
      have hmul : (2 * TCC4Params.a - 1) * (d : ℝ) * (Z.card : ℝ) ≤
          (2 * TCC4Params.a - 1) * (d : ℝ) * (p.c₀ * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hZ (mul_nonneg h2a1 hd_pos.le)
      linarith
    have hKpos : 0 ≤ p.K := p.K_pos.le
    push_cast
    nlinarith only [hKd2, hKpos, hd_pos]
  -- 5. Interblock cut bound `e(D_i, D \ D_i) ≤ ε₀ q²`
  have hinterblock_le : ∀ i,
      ((G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ D i) ∧ (∃ v ∈ e, v ∉ D i ∧ v ∉ S)).card : ℝ) ≤
        p.ε₀ * (((d + 1 : ℕ) : ℝ) ^ 2) := by
    intro i
    let Yother : Finset (Fin N) := (Xi i).filter fun u => u ∉ D i ∧ u ∉ S
    let M' := Xi i \ Yother
    let W := D i \ Xi i
    -- Every `u ∈ Yother` belongs to some `D j` (`j ≠ i`), hence `d_{Xi i}(u) ≤ (t + τ) d < d / 2`
    have hY_small : ∀ u ∈ Yother, 2 * degIn G (Xi i) u ≤ d := by
      intro u hu
      obtain ⟨_, huNotDi, huNotS⟩ := Finset.mem_filter.1 hu
      have huDall : u ∈ Dall := by
        by_contra hnot
        exact huNotS (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hnot⟩)
      rcases Finset.mem_biUnion.1 huDall with ⟨j, _, huDj⟩
      have hne : i ≠ j := fun h => huNotDi (h ▸ huDj)
      have hj : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi j) u : ℝ) := (Finset.mem_filter.1 huDj).2
      have hov : ((Xi i ∩ Xi j).card : ℝ) ≤ TCC4Params.τ * (d : ℝ) :=
        hC_ov (center i) (hcenter_mem i) (center j) (hcenter_mem j) (fun h => hne (hcenter_inj h))
      -- `N(u) ∩ Xi i ⊆ (Xi i ∩ Xi j) ∪ (N(u) \ Xi j)`
      have hsub : degIn G (Xi i) u ≤ (Xi i ∩ Xi j).card + degOut G (Xi j) u := by
        unfold degIn degOut
        have hs : (Xi i).filter (G.Adj u) ⊆ (Xi i ∩ Xi j) ∪ Finset.univ.filter (fun w => w ∉ Xi j ∧ G.Adj u w) := by
          intro w hw
          obtain ⟨hwXi, hadj⟩ := Finset.mem_filter.1 hw
          by_cases hwXj : w ∈ Xi j
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hwXi, hwXj⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ w, hwXj, hadj⟩)
        exact le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)
      have hsum_j := degIn_add_degOut G hreg (Xi j) u
      have hreal : 2 * (degIn G (Xi i) u : ℝ) ≤ (d : ℝ) := by
        have h1 : (degIn G (Xi i) u : ℝ) ≤ ((Xi i ∩ Xi j).card : ℝ) + (degOut G (Xi j) u : ℝ) := by
          exact_mod_cast hsub
        have h2 : (degIn G (Xi j) u : ℝ) + (degOut G (Xi j) u : ℝ) = (d : ℝ) := by exact_mod_cast hsum_j
        rw [ha_eq] at hj
        rw [hτ_eq] at hov
        linarith
      exact_mod_cast hreal
    -- Step A: deleting `Yother` from `Xi i` does not increase the cut
    have hcut_M' : cutCount G M' ≤ cutCount G (Xi i) := by
      have hsubY : Yother ⊆ Xi i := Finset.filter_subset _ _
      have hint := cutCount_sdiff_le G hreg hsubY
      change (cutCount G M' : ℤ) ≤ _ at hint
      have hsum_nonpos : ∑ u ∈ Yother, (2 * (degIn G (Xi i) u : ℤ) - (d : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos fun u hu => ?_
        have hle := hY_small u hu
        omega
      omega
    -- Step B: adding `W = D i \ Xi i` to `M'` does not increase the cut
    have hM'W_disj : Disjoint M' W := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
    have hcut_A : cutCount G (M' ∪ W) ≤ cutCount G M' := by
      refine cutCount_union_le G hreg hM'W_disj fun u hu => ?_
      have huD : u ∈ D i := (Finset.mem_sdiff.1 hu).1
      have hdeg_Xi : TCC4Params.a * (d : ℝ) ≤ (degIn G (Xi i) u : ℝ) := (Finset.mem_filter.1 huD).2
      have hY_sub_Z : Yother ⊆ Xi i \ D i := fun w hw =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2.1⟩
      have hsub : degIn G (Xi i) u ≤ degIn G M' u + (Xi i \ D i).card := by
        unfold degIn
        have hs : (Xi i).filter (G.Adj u) ⊆ M'.filter (G.Adj u) ∪ (Xi i \ D i) := by
          intro w hw
          obtain ⟨hwX, hadj⟩ := Finset.mem_filter.1 hw
          by_cases hwY : w ∈ Yother
          · exact Finset.mem_union_right _ (hY_sub_Z hwY)
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hwX, hwY⟩, hadj⟩)
        exact le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)
      have hsubR : (degIn G (Xi i) u : ℝ) ≤ (degIn G M' u : ℝ) + ((Xi i \ D i).card : ℝ) := by
        exact_mod_cast hsub
      have hZ := hdel_le i
      have hreal : (d : ℝ) ≤ 2 * (degIn G M' u : ℝ) := by
        rw [ha_eq] at hdeg_Xi; norm_num at hc0_le; nlinarith
      exact_mod_cast hreal
    -- Every interblock edge of `D i` lies in `∂(M' ∪ W)`!
    have hinter_le : (G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ D i) ∧ (∃ v ∈ e, v ∉ D i ∧ v ∉ S)).card ≤ cutCount G (M' ∪ W) := by
      unfold cutCount
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨heG, ⟨u, hu, huD⟩, ⟨v, hv, hvNotD, hvNotS⟩⟩ := Finset.mem_filter.1 he
      refine Finset.mem_filter.2 ⟨heG, ⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
      · by_cases huX : u ∈ Xi i
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨huX, fun hY => (Finset.mem_filter.1 hY).2.1 huD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨huD, huX⟩)
      · intro hvA
        rcases Finset.mem_union.1 hvA with hvM' | hvW
        · have hvX : v ∈ Xi i := (Finset.mem_sdiff.1 hvM').1
          exact (Finset.mem_sdiff.1 hvM').2 (Finset.mem_filter.2 ⟨hvX, hvNotD, hvNotS⟩)
        · exact hvNotD (Finset.mem_sdiff.1 hvW).1
    have htotal : (G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ D i) ∧ (∃ v ∈ e, v ∉ D i ∧ v ∉ S)).card ≤ cutCount G (Xi i) :=
      le_trans hinter_le (le_trans hcut_A hcut_M')
    have htotalR : ((G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ D i) ∧ (∃ v ∈ e, v ∉ D i ∧ v ∉ S)).card : ℝ) ≤ (cutCount G (Xi i) : ℝ) := by
      exact_mod_cast htotal
    have hcut_X := hX_cut (center i) (hC_ns _ (hcenter_mem i))
    push_cast
    nlinarith only [htotalR, hcut_X, hε_pos, hd_pos]
  exact ⟨{
    numBlocks := numBlocks
    blockVerts := D
    S := S
    hblocks_disj := hblocks_disj
    hS_disj := hS_disj
    hcover := hcover
    hS_sparse := hS_sparse
    hblock_card_lo := hblock_card_lo
    hblock_card_hi := hblock_card_hi
    hblock_min_deg := hblock_min_deg
    hord_block_deg := hord_block_deg
    hcut_le := hcut_le
    hinterblock_le := hinterblock_le }⟩

end ReedBlocks

end TCC4.M1
