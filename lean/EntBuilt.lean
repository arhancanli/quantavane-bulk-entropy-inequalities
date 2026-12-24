import EntMain

/-!
# The bulk table is a finite sum of GHZ tables, Bell pairs and stars

`Built S`: `S` is a finite sum of tables of three kinds: `ghzOn Q` (1 on the sets that divide `Q`), `bell x y`, and `starQ Q c`.
In the paper each of these is the entropy table, in units of `log p`, of a stabiliser state of qudits of dimension `p` (a GHZ state, a Bell
pair, the state of a Reed-Solomon code of length `2|Q|-1` with one qudit on each site of `Q` and `|Q|-1` further qudits on `c`).
That sentence is NOT proved here. Proved here: the bulk table of the theorem is `Built`, and tables that are `Built` have values in `ℕ`.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

section built
variable {V V' : Type*} [Fintype V] [Fintype V']

/-- The table of a GHZ state on the sites of `Q`: 1 on the sets with elements of `Q` on both sides. -/
def ghzOn {V : Type*} (Q : Set V) : Set V → ℝ := fun X => if Q ⊆ X ∨ Q ⊆ Xᶜ then 0 else 1

/-- Finite sums of GHZ tables, Bell pairs and stars. -/
inductive Built : (Set V → ℝ) → Prop
  | ghz (Q : Set V) : Built (ghzOn Q)
  | bell (x y : V) : Built (bell x y)
  | star (Q : Set V) (c : V) : Built (starQ Q c)
  | add (S T : Set V → ℝ) : Built S → Built T → Built (S + T)

theorem built_zero : Built (0 : Set V → ℝ) := by
  have h : (0 : Set V → ℝ) = ghzOn ∅ := by
    funext X
    exact (if_pos (Or.inl (Set.empty_subset X))).symm
  rw [h]
  exact Built.ghz ∅

theorem built_sum {ι : Type*} (s : Finset ι) (S : ι → Set V → ℝ) (h : ∀ i ∈ s, Built (S i)) : Built (∑ i ∈ s, S i) := by
  exact Finset.sum_induction S Built Built.add built_zero h

theorem built_smul (N : ℕ) (S : Set V → ℝ) (h : Built S) : Built ((N : ℝ) • S) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact built_zero
  | succ N ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact Built.add _ _ ih h

/-- The values are natural numbers. -/
theorem built_nat (S : Set V → ℝ) (h : Built S) (X : Set V) : ∃ m : ℕ, S X = m := by
  induction h with
  | ghz Q =>
    by_cases h : Q ⊆ X ∨ Q ⊆ Xᶜ
    · exact ⟨0, by rw [Nat.cast_zero]; exact if_pos h⟩
    · exact ⟨1, by rw [Nat.cast_one]; exact if_neg h⟩
  | bell x y =>
    by_cases h : (x ∈ X ↔ y ∈ X)
    · exact ⟨0, by rw [Nat.cast_zero]; exact if_pos h⟩
    · exact ⟨1, by rw [Nat.cast_one]; exact if_neg h⟩
  | star Q c =>
    have h1 : ∀ Y : Set V, ∃ m : ℕ, ((Q ∩ Y).ncard : ℝ) + (if c ∈ Y then ((Q.ncard - 1 : ℕ) : ℝ) else 0) = m := by
      intro Y
      by_cases h : c ∈ Y
      · exact ⟨(Q ∩ Y).ncard + (Q.ncard - 1), by rw [if_pos h, Nat.cast_add]⟩
      · exact ⟨(Q ∩ Y).ncard, by rw [if_neg h, add_zero]⟩
    obtain ⟨m, hm⟩ := h1 X
    obtain ⟨m', hm'⟩ := h1 Xᶜ
    refine ⟨min m m', ?_⟩
    unfold starQ starTab
    rw [wt_starQ, wt_starQ, hm, hm', Nat.cast_min]
  | add S T _ _ ih1 ih2 =>
    obtain ⟨m, hm⟩ := ih1
    obtain ⟨m', hm'⟩ := ih2
    exact ⟨m + m', by rw [Pi.add_apply, hm, hm', Nat.cast_add]⟩

theorem ghzOn_grouped (φ : V → V') (Q : Set V) : grouped φ (ghzOn Q) = ghzOn (φ '' Q) := by
  funext Y
  refine if_congr ?_ rfl rfl
  rw [Set.image_subset_iff, Set.image_subset_iff]
  exact Iff.rfl

theorem starQ_grouped (φ : V → V') (hφ : Function.Injective φ) (Q : Set V) (c : V) :
    grouped φ (starQ Q c) = starQ (φ '' Q) (φ c) := by
  funext Y
  have h1 : ∀ Y : Set V', (φ '' Q ∩ Y).ncard = (Q ∩ φ ⁻¹' Y).ncard := by
    intro Y
    rw [← Set.image_inter_preimage, Set.ncard_image_of_injective _ hφ]
  rw [grouped_apply]
  unfold starQ starTab
  rw [wt_starQ, wt_starQ, wt_starQ, wt_starQ, h1, h1, Set.ncard_image_of_injective _ hφ]
  rfl

theorem built_grouped (φ : V → V') (hφ : Function.Injective φ) (S : Set V → ℝ) (h : Built S) : Built (grouped φ S) := by
  induction h with
  | ghz Q =>
    rw [ghzOn_grouped]
    exact Built.ghz _
  | bell x y =>
    rw [bell_grouped]
    exact Built.bell _ _
  | star Q c =>
    rw [starQ_grouped φ hφ]
    exact Built.star _ _
  | add S T _ _ ih1 ih2 =>
    rw [map_add]
    exact Built.add _ _ ih1 ih2

end built

section bulk
variable {E ι : Type*} [Fintype E] [Fintype ι] (𝓜 : Fam E ι) {f : ℕ} (τ : Fin f → Fin 3 × E)

theorem inc_injective (i : Fin f) : Function.Injective (inc E i) := by
  rintro (x | x) (y | y) h
  · have h1 : x = y := Sum.inl.inj h
    rw [h1]
  · exact absurd h (by simp [inc])
  · exact absurd h (by simp [inc])
  · rfl

/-- The bulk table is one GHZ table on `L` and `N` copies of each null table. -/
theorem built_bulk (N : ℕ) : Built (bulk 𝓜 τ N) := by
  unfold bulk
  refine Built.add _ _ ?_ (built_smul N _ (built_sum _ _ fun p _ => ?_))
  · have h : ghzV E f = ghzOn (Set.range (Sum.inl : Fin 3 ⊕ E → (Fin 3 ⊕ E) ⊕ Fin f)) := by
      funext Y
      refine if_congr ?_ rfl rfl
      rw [or_comm, Set.range_subset_iff, Set.range_subset_iff, Set.eq_univ_iff_forall, Set.eq_empty_iff_forall_notMem]
      exact Iff.rfl
    rw [h]
    exact Built.ghz _
  · unfold fam
    split_ifs
    · refine built_grouped _ (inc_injective p.1) _ ?_
      rcases p.2 with g | g
      · exact Built.bell _ _
      · exact Built.star _ _
    · exact built_zero

end bulk
end BulkEntropy
