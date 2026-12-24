import EntBuilt

/-!
# The theorem

`toric k` is the toric form of type `(3, 2k+1)` of Czech, Shuai, Wang and Zhang (arXiv:2309.15145, equation (4)) on tables on
the `2k+4` labels `Fin 3 ⊕ ZMod (2k+1)`; `glue α K` is the union of a set `α` of the three labels and a set `K` of edges.

The theorems are about TABLES (with strong subadditivity). That the bulk table is the entropy table of a quantum state is not proved here;
proved is that it is a finite sum of GHZ tables, Bell pairs and stars (`Built`, see `EntBuilt`).
That the toric form is nonnegative on all tables of minimal cuts is a theorem of the literature (arXiv:2309.15145); in this file it is only
the explicit hypothesis `hT` of `conjecture_two_fails`. It is proved in `EntToric`, where the theorem is stated without hypothesis.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

/-- The toric form of type `(3, 2k+1)`:
`∑ j ∑ i (S(a_i a_(i+1) e_j … e_(j+k-1)) - S(a_i e_j … e_(j+k-1))) - S(a_0 a_1 a_2)`. -/
def toric (k : ℕ) (S : Set (Fin 3 ⊕ ZMod (2 * k + 1)) → ℝ) : ℝ :=
  (∑ j : ZMod (2 * k + 1), ∑ i : Fin 3, (S (glue {i, i + 1} (arc k j)) - S (glue {i} (arc k j)))) - S (glue Set.univ ∅)

theorem toric_eq (k : ℕ) (S : Set (Fin 3 ⊕ ZMod (2 * k + 1)) → ℝ) : toric k S = theta (arc k) S := by
  exact (theta_apply (arc k) S).symm

/-- `n = ℓ + 1 + f` with `ℓ = 2k+1 ≥ 3` and `1 ≤ f ≤ 3ℓ`. There is a table `S` on `n + 2` bulk sites, with strong subadditivity, such that
every map of the sites to `n + 1` labels (`n` parties and the purifier) gives a table of minimal cuts of a weighted graph, and a graph
for which the toric form of type `(3, ℓ)` of the boundary table is -1. The map `ψ` puts the `n + 1` labels into the `ℓ + 3` groups
of the toric form. -/
theorem nine (n k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) (hf3 : f ≤ 3 * (2 * k + 1)) (hn : n = 2 * k + 1 + 1 + f) :
    ∃ S : Set (Fin (n + 2)) → ℝ, IsTable S ∧ Built S ∧
      (∀ φ : Fin (n + 2) → Fin (n + 1), IsRT (grouped φ S)) ∧
      ∃ (G : WGraph (Fin (n + 2) ⊕ Fin (n + 1))) (ψ : Fin (n + 1) → Fin 3 ⊕ ZMod (2 * k + 1)),
        Function.Surjective ψ ∧ toric k (grouped ψ (bdry G S)) = -1 := by
  have cL : Fintype.card (Fin 3 ⊕ ZMod (2 * k + 1)) = 2 * k + 4 := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
    omega
  have cT : Fintype.card (Fin 3 × ZMod (2 * k + 1)) = 3 * (2 * k + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have cV : Fintype.card ((Fin 3 ⊕ ZMod (2 * k + 1)) ⊕ Fin f) = n + 2 := by
    rw [Fintype.card_sum, cL, Fintype.card_fin]
    omega
  obtain ⟨τ⟩ : Nonempty (Fin f ↪ Fin 3 × ZMod (2 * k + 1)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [cT, Fintype.card_fin]
    exact hf3
  obtain ⟨j⟩ : Nonempty (Fin 3 ⊕ ZMod (2 * k + 1) ↪ Fin (n + 1)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [cL, Fintype.card_fin]
    omega
  have hj : Function.LeftInverse (Function.invFun j) j := Function.leftInverse_invFun j.injective
  obtain ⟨S, h1, h2, ⟨N, hN⟩, G, h3⟩ := main_general (arcFam k hk) τ j (Function.invFun j) τ.injective ⟨0, hf⟩ hj
    (by rw [cV, Fintype.card_fin]; omega)
  let e : (Fin 3 ⊕ ZMod (2 * k + 1)) ⊕ Fin f ≃ Fin (n + 2) := Fintype.equivFinOfCardEq cV
  refine ⟨grouped e S, h1.group e, ?_, fun φ => ?_, G.push (Sum.map e id), Function.invFun j, hj.surjective, ?_⟩
  · rw [hN]
    exact built_grouped e e.injective _ (built_bulk (arcFam k hk) τ N)
  · rw [grouped_comp]
    exact h2 _
  · rw [bdry_push e id e.injective, toric_eq]
    exact h3

/-- **For every `n ≥ 5`** there is a table on `n + 2` sites whose groupings to `n + 1` labels are all tables of minimal cuts, and a graph
for which the boundary table violates a toric inequality of type `(3, 2k+1)`, `2k+4 ≤ n+1`, by 1. -/
theorem table_for_every_n (n : ℕ) (hn : 5 ≤ n) :
    ∃ S : Set (Fin (n + 2)) → ℝ, IsTable S ∧ Built S ∧
      (∀ φ : Fin (n + 2) → Fin (n + 1), IsRT (grouped φ S)) ∧
      ∃ (G : WGraph (Fin (n + 2) ⊕ Fin (n + 1))) (k : ℕ) (ψ : Fin (n + 1) → Fin 3 ⊕ ZMod (2 * k + 1)),
        1 ≤ k ∧ Function.Surjective ψ ∧ toric k (grouped ψ (bdry G S)) = -1 := by
  obtain ⟨S, h1, hb, h2, G, ψ, h3, h4⟩ := nine n ((n - 3) / 2) (n - 2 - 2 * ((n - 3) / 2)) (by omega) (by omega) (by omega) (by omega)
  exact ⟨S, h1, hb, h2, G, _, ψ, by omega, h3, h4⟩

/-- The case of five parties: seven sites, six labels, the toric form of type `(3, 3)`. -/
theorem table_for_five : ∃ S : Set (Fin 7) → ℝ, IsTable S ∧ Built S ∧ (∀ φ : Fin 7 → Fin 6, IsRT (grouped φ S)) ∧
    ∃ (G : WGraph (Fin 7 ⊕ Fin 6)) (ψ : Fin 6 → Fin 3 ⊕ ZMod 3),
      Function.Surjective ψ ∧ toric 1 (grouped ψ (bdry G S)) = -1 := by
  exact nine 5 1 1 (by omega) (by omega) (by omega) (by omega)

/-- A linear inequality `0 ≤ q R` that is valid for all tables of minimal cuts on the labels `B`. -/
def Holographic {B : Type*} [Fintype B] (q : (Set B → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ R, IsRT R → 0 ≤ q R

/-- All holographic inequalities for `n` parties and the purifier hold for all groupings of the bulk table, and one of them fails for the
boundary table by 1, for every `n ≥ 5`. Hypothesis `hT`: the toric inequalities of type `(3, 2k+1)` are valid for tables of minimal cuts
(a theorem of the literature, arXiv:2309.15145). -/
theorem conjecture_two_fails
    (hT : ∀ k : ℕ, 1 ≤ k → ∀ R : Set (Fin 3 ⊕ ZMod (2 * k + 1)) → ℝ, IsRT R → 0 ≤ toric k R)
    (n : ℕ) (hn : 5 ≤ n) :
    ∃ (S : Set (Fin (n + 2)) → ℝ) (G : WGraph (Fin (n + 2) ⊕ Fin (n + 1))), IsTable S ∧ Built S ∧
      (∀ (φ : Fin (n + 2) → Fin (n + 1)) (q : (Set (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ), Holographic q → 0 ≤ q (grouped φ S)) ∧
      ∃ q : (Set (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ, Holographic q ∧ q (bdry G S) = -1 := by
  obtain ⟨S, h1, hb, h2, G, k, ψ, hk, _, h4⟩ := table_for_every_n n hn
  refine ⟨S, G, h1, hb, fun φ q hq => hq _ (h2 φ), (theta (arc k)).comp (grouped ψ), fun R hR => ?_, ?_⟩
  · rw [LinearMap.comp_apply, ← toric_eq]
    exact hT k hk _ (hR.group ψ)
  · rw [LinearMap.comp_apply, ← toric_eq]
    exact h4

end BulkEntropy
