module

public import TCC4.Contracts

@[expose] public section

/-!
# Greedy Zero-Load Vertex Coloring (`q ≥ 2 Δ(G) + 1`)

Proves Part (4) of `TCC4.M1Stmt`: whenever `q ≥ 2 * G.maxDegree + 1`, any proper
edge coloring `φ : G.edgeSet → Fin q` has a proper vertex coloring
`f : Fin N → Fin q` with zero incoming load at every vertex.
-/

namespace TCC4.M1

open TCC4.SpecGate

/-- Greedy zero-load proper vertex coloring when `2 * G.maxDegree + 1 ≤ q`. -/
theorem greedy_zero_load_coloring (N q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q)
    (hq : 2 * G.maxDegree + 1 ≤ q)
    (_hφ : IsProperEdgeColoring G q φ) :
    ∃ f : Fin N → Fin q,
      IsProperVertexColoring G q f ∧ ∀ w : Fin N, incomingLoad G φ f w = 0 := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ f : Fin k → Fin q,
        (∀ (u v : Fin k), G.Adj (Fin.castLE hk u) (Fin.castLE hk v) → f u ≠ f v) ∧
        (∀ (u : Fin k) (w : Fin N) (h : G.Adj (Fin.castLE hk u) w),
          f u ≠ φ ⟨s(Fin.castLE hk u, w), G.mem_edgeSet.2 h⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
    | succ k ih =>
      intro hk
      have hk0 : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨f, hprop, hinc⟩ := ih hk0
      let v₀ : Fin N := ⟨k, hk⟩
      let adjPrev : Finset (Fin k) :=
        Finset.univ.filter fun u : Fin k => G.Adj (Fin.castLE hk0 u) v₀
      let forbAdj : Finset (Fin q) := adjPrev.image f
      let forbEdge : Finset (Fin q) :=
        (G.neighborFinset v₀).attach.image fun w =>
          φ ⟨s(v₀, w.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v₀ w.1).1 w.2)⟩
      have hcard_adjPrev : adjPrev.card ≤ (G.neighborFinset v₀).card := by
        refine Finset.card_le_card_of_injOn (fun u : Fin k => Fin.castLE hk0 u) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, adjPrev, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact (G.mem_neighborFinset v₀ _).2 hu.symm
        · intro u₁ _ u₂ _ h
          exact Fin.castLE_injective hk0 h
      have hdeg_le : (G.neighborFinset v₀).card ≤ G.maxDegree := by
        rw [G.card_neighborFinset_eq_degree]
        exact G.degree_le_maxDegree v₀
      have hcard_forbAdj : forbAdj.card ≤ G.maxDegree :=
        le_trans Finset.card_image_le (le_trans hcard_adjPrev hdeg_le)
      have hcard_forbEdge : forbEdge.card ≤ G.maxDegree := by
        calc
          forbEdge.card ≤ (G.neighborFinset v₀).attach.card := Finset.card_image_le
          _ = (G.neighborFinset v₀).card := Finset.card_attach
          _ ≤ G.maxDegree := hdeg_le
      have hcard_union : (forbAdj ∪ forbEdge).card < (Finset.univ : Finset (Fin q)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have hu := Finset.card_union_le forbAdj forbEdge
        omega
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
      have hc_notAdj : c ∉ forbAdj := fun h => hc_not (Finset.mem_union_left _ h)
      have hc_notEdge : c ∉ forbEdge := fun h => hc_not (Finset.mem_union_right _ h)
      let f' : Fin (k + 1) → Fin q := fun u =>
        if h : u.1 < k then f ⟨u.1, h⟩ else c
      refine ⟨f', ?_, ?_⟩
      · intro u v huv
        by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
        · simp only [f', hu, hv, dite_true]
          exact hprop ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
        · have hv_eq : Fin.castLE hk v = v₀ := Fin.ext (by simp [v₀]; omega)
          rw [hv_eq] at huv
          simp only [f', hu, hv, dite_true, dite_false]
          intro heq
          apply hc_notAdj
          refine Finset.mem_image.2 ⟨⟨u.1, hu⟩, ?_, heq⟩
          simp only [adjPrev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact huv
        · have hu_eq : Fin.castLE hk u = v₀ := Fin.ext (by simp [v₀]; omega)
          rw [hu_eq] at huv
          simp only [f', hu, hv, dite_true, dite_false]
          intro heq
          apply hc_notAdj
          refine Finset.mem_image.2 ⟨⟨v.1, hv⟩, ?_, heq.symm⟩
          simp only [adjPrev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact huv.symm
        · have hsame : Fin.castLE hk u = Fin.castLE hk v := Fin.ext (by simp; omega)
          rw [hsame] at huv
          exact absurd huv (G.loopless.irrefl _)
      · intro u w hadj
        by_cases hu : u.1 < k
        · simp only [f', hu, dite_true]
          exact hinc ⟨u.1, hu⟩ w hadj
        · have hu_eq : Fin.castLE hk u = v₀ := Fin.ext (by simp [v₀]; omega)
          simp only [f', hu, dite_false]
          intro heq
          apply hc_notEdge
          have hadj0 : G.Adj v₀ w := hu_eq ▸ hadj
          refine Finset.mem_image.2 ⟨⟨w, (G.mem_neighborFinset v₀ w).2 hadj0⟩, Finset.mem_attach _ _, ?_⟩
          have hedge : (⟨s(v₀, w), G.mem_edgeSet.2 hadj0⟩ : G.edgeSet) =
              ⟨s(Fin.castLE hk u, w), G.mem_edgeSet.2 hadj⟩ := by
            apply Subtype.ext
            simp [hu_eq]
          rw [hedge]
          exact heq.symm
  obtain ⟨f, hprop, hinc⟩ := hprefix N le_rfl
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    exact hprop u v huv
  · intro w
    unfold incomingLoad
    rw [Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hadj, heq⟩
    exact hinc x w hadj heq

end TCC4.M1
