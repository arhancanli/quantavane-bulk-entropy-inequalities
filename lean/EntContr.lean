import EntThm

/-!
# Proof by contraction

The method of Bao, Nezami, Ooguri, Stoica, Sully and Walter (arXiv:1505.07839) for tables of minimal cuts (`contraction`): bit strings are
sets, `hd` is the Hamming distance, and a map that changes at most one bit if one bit is changed is a contraction (`hd_of_steps`).
The theorem `contraction` was proved in Lean before by Dayawansa, Petkov and Stapleton, see the README of this folder.
-/

noncomputable section
namespace BulkEntropy

open scoped Classical

theorem two_cut {P : Type*} [Fintype P] (G : WGraph P) (Y : Set P) :
    2 * G.cut Y = ∑ v : P × P, if (v.1 ∈ Y ↔ v.2 ∈ Y) then 0 else G.w v.1 v.2 := by
  have h : G.cut Y + G.cut Yᶜ = ∑ v : P × P, if (v.1 ∈ Y ↔ v.2 ∈ Y) then 0 else G.w v.1 v.2 := by
    unfold WGraph.cut
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : v.1 ∈ Y <;> by_cases h2 : v.2 ∈ Y <;> simp [h1, h2]
  rw [← h, WGraph.cut_compl]
  ring

section contr
variable {p q : Type*} [Fintype p] [Fintype q]

/-- The number of the elements in which two sets differ. -/
def hd (s s' : Set p) : ℝ := ∑ l, if (l ∈ s ↔ l ∈ s') then 0 else 1

theorem sum_hd (s s' : Set p) (w : ℝ) : ∑ l, (if (l ∈ s ↔ l ∈ s') then 0 else w) = w * hd s s' := by
  unfold hd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : (l ∈ s ↔ l ∈ s')
  · rw [if_pos h, if_pos h, mul_zero]
  · rw [if_neg h, if_neg h, mul_one]

theorem hd_self (s : Set p) : hd s s = 0 := by
  exact Finset.sum_eq_zero fun l _ => if_pos Iff.rfl

theorem hd_comm (s s' : Set p) : hd s s' = hd s' s := by
  exact Finset.sum_congr rfl fun l _ => if_congr Iff.comm rfl rfl

theorem hd_triangle (a b c : Set p) : hd a c ≤ hd a b + hd b c := by
  unfold hd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h1 : l ∈ a <;> by_cases h2 : l ∈ b <;> by_cases h3 : l ∈ c <;> simp [h1, h2, h3]

/-- A map that changes at most one bit if one bit is added is a contraction. -/
theorem hd_of_steps (f : Set p → Set q) (h : ∀ s l, hd (f s) (f (insert l s)) ≤ 1) (s s' : Set p) :
    hd (f s) (f s') ≤ hd s s' := by
  have chain : ∀ (D : Finset p) (u : Set p), hd (f u) (f (u ∪ ↑D)) ≤ (D.card : ℝ) := by
    intro D u
    induction D using Finset.induction_on with
    | empty => simp [hd_self]
    | insert a D ha ih =>
      have e : u ∪ ↑(insert a D) = insert a (u ∪ ↑D) := by
        rw [Finset.coe_insert, Set.union_insert]
      rw [e, Finset.card_insert_of_notMem ha, Nat.cast_succ]
      exact (hd_triangle _ (f (u ∪ ↑D)) _).trans (add_le_add ih (h _ _))
  have sub : ∀ u v : Set p, u ⊆ v → hd (f u) (f v) ≤ hd u v := by
    intro u v huv
    have h1 := chain (Finset.univ.filter fun l => l ∈ v ∧ l ∉ u) u
    have e : u ∪ ↑(Finset.univ.filter fun l => l ∈ v ∧ l ∉ u) = v := by
      ext l
      simp only [Set.mem_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · rintro (h2 | h2)
        · exact huv h2
        · exact h2.1
      · intro h2
        by_cases h3 : l ∈ u
        · exact Or.inl h3
        · exact Or.inr ⟨h2, h3⟩
    rw [e] at h1
    refine h1.trans_eq ?_
    unfold hd
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h2 : l ∈ u
    · have h3 := huv h2
      simp [h2, h3]
    · by_cases h3 : l ∈ v <;> simp [h2, h3]
  have h1 := sub (s ∩ s') s Set.inter_subset_left
  have h2 := sub (s ∩ s') s' Set.inter_subset_right
  have h3 := hd_triangle (f s) (f (s ∩ s')) (f s')
  have h5 := hd_comm (f s) (f (s ∩ s'))
  have h4 : hd (s ∩ s') s + hd (s ∩ s') s' = hd s s' := by
    unfold hd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases a1 : l ∈ s <;> by_cases a2 : l ∈ s' <;> simp [a1, a2]
  linarith

/-- Proof by contraction: `∑ R(Y r) ≤ ∑ R(X l)` for all tables of minimal cuts. -/
theorem contraction {B : Type*} [Fintype B] (X : p → Set B) (Y : q → Set B) (f : Set p → Set q)
    (hf : ∀ s s', hd (f s) (f s') ≤ hd s s') (hb : ∀ b r, r ∈ f {l | b ∈ X l} ↔ b ∈ Y r)
    (R : Set B → ℝ) (hR : IsRT R) : ∑ r, R (Y r) ≤ ∑ l, R (X l) := by
  obtain ⟨m, G, rfl⟩ := hR
  have h1 : ∀ l, ∃ W, bdry G (fun _ => 0) (X l) = G.cut (glue W (X l)) := fun l => exists_bdry0 G (X l)
  choose W hW using h1
  obtain ⟨s, hs⟩ : ∃ s : Fin m ⊕ B → Set p, ∀ v l, l ∈ s v ↔ v ∈ glue (W l) (X l) :=
    ⟨fun v => {l | v ∈ glue (W l) (X l)}, fun _ _ => Iff.rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : q → Set (Fin m ⊕ B), ∀ r v, v ∈ Z r ↔ r ∈ f (s v) :=
    ⟨fun r => {v | r ∈ f (s v)}, fun _ _ => Iff.rfl⟩
  have h2 : ∀ r, bdry G (fun _ => 0) (Y r) ≤ G.cut (Z r) := by
    intro r
    have e : glue (Sum.inl ⁻¹' Z r) (Y r) = Z r := by
      ext v
      rcases v with v | b
      · rw [inl_mem_glue]
        exact Iff.rfl
      · have e2 : s (Sum.inr b) = {l | b ∈ X l} := by
          ext l
          rw [hs, inr_mem_glue]
          exact Iff.rfl
        rw [inr_mem_glue, ← hb b r, hZ, e2]
    have h3 := bdry0_le G (Y r) (Sum.inl ⁻¹' Z r)
    rwa [e] at h3
  have e1 : 2 * ∑ r, G.cut (Z r) = ∑ v : (Fin m ⊕ B) × (Fin m ⊕ B), G.w v.1 v.2 * hd (f (s v.1)) (f (s v.2)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => two_cut G (Z r), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_hd]
    exact Finset.sum_congr rfl fun r _ => if_congr (iff_congr (hZ r v.1) (hZ r v.2)) rfl rfl
  have e2 : 2 * ∑ l, G.cut (glue (W l) (X l)) =
      ∑ v : (Fin m ⊕ B) × (Fin m ⊕ B), G.w v.1 v.2 * hd (s v.1) (s v.2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ => two_cut G (glue (W l) (X l)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_hd]
    exact Finset.sum_congr rfl fun l _ => if_congr (iff_congr (hs v.1 l).symm (hs v.2 l).symm) rfl rfl
  have h3 : 2 * ∑ r, G.cut (Z r) ≤ 2 * ∑ l, G.cut (glue (W l) (X l)) := by
    rw [e1, e2]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf _ _) (G.nonneg _ _)
  have h4 : ∑ r, bdry G (fun _ => 0) (Y r) ≤ ∑ r, G.cut (Z r) := Finset.sum_le_sum fun r _ => h2 r
  have h5 : ∑ l, bdry G (fun _ => 0) (X l) = ∑ l, G.cut (glue (W l) (X l)) := Finset.sum_congr rfl fun l _ => hW l
  linarith

end contr

end BulkEntropy
