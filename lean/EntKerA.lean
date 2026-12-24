import EntFam

/-!
# Part (a) of the kernel proposition

A linear form on tables on `L = Fin 3 ⊕ E` that is 0 on all tables `sepTab Q c` on which the toric form is 0 is a multiple of the toric form.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

section kerA
variable {E ι : Type*} [Fintype E] [Fintype ι] (𝓜 : Fam E ι)

/-- `G` is 0 on the tables `sepTab Q c` on which the toric form is 0. -/
def NullA (G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (Q : Set (Fin 3 ⊕ E)) (c : Fin 3 ⊕ E), Q.Nonempty → c ∉ Q → theta 𝓜.M (sepTab Q c) = 0 → G (sepTab Q c) = 0

variable {𝓜}

theorem suppA {G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ} (HG : NullA 𝓜 G) {X : Set (Fin 3 ⊕ E)} {c : Fin 3 ⊕ E}
    (h0 : co G X ≠ 0) (hX : X.Nonempty) (hc : c ∉ X) : ∃ Y, Side 𝓜 Y ∧ X ⊆ Y ∧ c ∉ Y := by
  by_contra hn
  apply h0
  refine co_eq_zero G c X hc fun Q hXQ hcQ => HG Q c (hX.mono hXQ) hcQ (theta_sep_zero 𝓜 Q c fun Y hY hQY => ?_)
  by_contra hcY
  exact hn ⟨Y, hY, hXQ.trans hQY, hcY⟩

theorem side_of_full {G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ} (HG : NullA 𝓜 G) {X : Set (Fin 3 ⊕ E)}
    (h0 : co G X ≠ 0) (hX : X ≠ Set.univ) (hf : Sum.inr ⁻¹' X = (Set.univ : Set E)) : Side 𝓜 X := by
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem X).1 hX
  have hall : ∀ e : E, Sum.inr e ∈ X := by
    intro e
    have h1 : e ∈ Sum.inr ⁻¹' X := by
      rw [hf]
      trivial
    exact h1
  obtain ⟨e0⟩ := 𝓜.nonemptyE
  obtain ⟨Y, hY, hXY, _⟩ := suppA HG h0 ⟨_, hall e0⟩ hc
  have hYu : Sum.inr ⁻¹' Y = (Set.univ : Set E) := by
    rw [Set.eq_univ_iff_forall]
    intro e
    exact hXY (hall e)
  rcases hY with rfl | rfl | ⟨hK, _, _⟩
  · exfalso
    have h2 := hXY (hall e0)
    rw [inr_mem_glue] at h2
    exact h2
  · right; left
    refine Set.Subset.antisymm hXY ?_
    rintro (i | e) h'
    · rw [inl_mem_glue] at h'
      exact absurd h' (Set.notMem_empty i)
    · exact hall e
  · rw [hYu] at hK
    exact absurd hK 𝓜.not_Mem_univ

theorem in_mem {G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ} (HG : NullA 𝓜 G) {X : Set (Fin 3 ⊕ E)}
    (h0 : co G X ≠ 0) (h1 : ∃ e, Sum.inr e ∈ X) (h2 : ∃ e, Sum.inr e ∉ X) :
    ∃ K, 𝓜.Mem K ∧ Sum.inr ⁻¹' X ⊆ K ∧ ∃ i, Sum.inl i ∉ X := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨c, hc⟩ := h2
  obtain ⟨Y, hY, hXY, hcY⟩ := suppA HG h0 ⟨_, he⟩ hc
  rcases hY with rfl | rfl | ⟨hK, _, ⟨i, hi⟩⟩
  · exfalso
    have h3 := hXY he
    rw [inr_mem_glue] at h3
    exact h3
  · exfalso
    apply hcY
    rw [inr_mem_glue]
    trivial
  · exact ⟨_, hK, fun x hx => hXY hx, ⟨i, fun h => hi (hXY h)⟩⟩

theorem side_of_ne {G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ} (HG : NullA 𝓜 G) {X : Set (Fin 3 ⊕ E)}
    (h0 : co G X ≠ 0) (hX0 : X ≠ ∅) (hX : X ≠ Set.univ) : Side 𝓜 X := by
  have h0' : co G Xᶜ ≠ 0 := by
    rwa [co_compl]
  by_cases h1 : ∃ e, Sum.inr e ∈ X
  · by_cases h2 : ∃ e, Sum.inr e ∉ X
    · obtain ⟨K, hK, hXK, hi⟩ := in_mem HG h0 h1 h2
      obtain ⟨e2, he2⟩ := h2
      obtain ⟨e1, he1⟩ := h1
      obtain ⟨K', hK', hXK', ⟨j, hj⟩⟩ := in_mem HG h0' ⟨e2, he2⟩ ⟨e1, fun h => h he1⟩
      have hj' : Sum.inl j ∈ X := by
        by_contra h
        exact hj h
      right; right
      refine ⟨?_, ⟨j, hj'⟩, hi⟩
      have hsub : K'ᶜ ⊆ Sum.inr ⁻¹' X := by
        intro e he
        by_contra h
        exact he (hXK' h)
      have c1 := 𝓜.Mem_card hK
      have c2 := 𝓜.Mem_card (𝓜.Mem_compl hK')
      by_cases h3 : K.ncard ≤ (Sum.inr ⁻¹' X : Set E).ncard
      · rw [Set.eq_of_subset_of_ncard_le hXK h3 (Set.toFinite _)]
        exact hK
      · have h4 : (Sum.inr ⁻¹' X : Set E).ncard ≤ (K'ᶜ).ncard := by
          omega
        rw [← Set.eq_of_subset_of_ncard_le hsub h4 (Set.toFinite _)]
        exact 𝓜.Mem_compl hK'
    · refine side_of_full HG h0 hX ?_
      rw [Set.eq_univ_iff_forall]
      intro e
      by_contra h
      exact h2 ⟨e, h⟩
  · have h3 : Side 𝓜 Xᶜ := by
      refine side_of_full HG h0' ?_ ?_
      · intro h
        apply hX0
        rw [← compl_compl X, h, Set.compl_univ]
      · rw [Set.eq_univ_iff_forall]
        intro e h
        exact h1 ⟨e, h⟩
    have h4 := side_compl 𝓜 h3
    rwa [compl_compl] at h4

/-! ## The two values that are needed -/

theorem sep_region (β α : Set (Fin 3)) (i : Fin 3) (m m' : ι) :
    sepTab (glue β (𝓜.M m)ᶜ) (Sum.inl i) (glue α (𝓜.M m')) = if m' = m ∧ β ⊆ αᶜ ∧ i ∈ α then 1 else 0 := by
  unfold sepTab
  refine if_congr ?_ rfl rfl
  rw [glue_compl, glue_subset_glue, glue_subset_glue, inl_mem_glue, 𝓜.compl_subset_iff]
  constructor
  · rintro (⟨⟨_, h1⟩, _⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact absurd h1 (𝓜.compl_not_subset m m')
    · exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact Or.inr ⟨⟨h2, h1⟩, h3⟩

theorem sep_regionA (β : Set (Fin 3)) (i : Fin 3) (m : ι) :
    sepTab (glue β (𝓜.M m)ᶜ) (Sum.inl i) (glue Set.univ ∅) = if β = ∅ then 1 else 0 := by
  unfold sepTab
  refine if_congr ?_ rfl rfl
  rw [glue_compl, glue_subset_glue, glue_subset_glue, inl_mem_glue, Set.compl_univ, Set.compl_empty,
    Set.subset_empty_iff, Set.subset_empty_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨⟨h1, _⟩, _⟩)
    · exact absurd (Set.mem_univ i) h2
    · exact h1
  · intro h
    exact Or.inr ⟨⟨h, Set.subset_univ _⟩, Set.mem_univ i⟩

theorem theta_val (β : Set (Fin 3)) (i : Fin 3) (m : ι) :
    theta 𝓜.M (sepTab (glue β (𝓜.M m)ᶜ) (Sum.inl i)) =
      (∑ i' : Fin 3, ((if β ⊆ ({i', i' + 1} : Set (Fin 3))ᶜ ∧ i ∈ ({i', i' + 1} : Set (Fin 3)) then (1 : ℝ) else 0) -
        (if β ⊆ ({i'} : Set (Fin 3))ᶜ ∧ i ∈ ({i'} : Set (Fin 3)) then 1 else 0))) - if β = ∅ then 1 else 0 := by
  rw [theta_apply, sep_regionA]
  congr 1
  rw [Fintype.sum_eq_single m]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [sep_region, sep_region]
    simp only [true_and]
  · intro m' hm
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [sep_region, sep_region, if_neg (fun h => hm h.1), if_neg (fun h => hm h.1), sub_zero]

theorem theta_val1 (i : Fin 3) (m : ι) : theta 𝓜.M (sepTab (glue ∅ (𝓜.M m)ᶜ) (Sum.inl i)) = 0 := by
  rw [theta_val, Fin.sum_univ_three]
  rcases fin3 i with rfl | rfl | rfl <;> norm_num

theorem theta_val2 (i j : Fin 3) (hij : i ≠ j) (m : ι) :
    theta 𝓜.M (sepTab (glue {j} (𝓜.M m)ᶜ) (Sum.inl i)) = 0 := by
  rw [theta_val, Fin.sum_univ_three]
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | norm_num [Set.singleton_subset_iff]

/-- The sides that contain the complement of `M m` and miss a label. -/
theorem side_super {X : Set (Fin 3 ⊕ E)} (hX : Side 𝓜 X) {m : ι} (hm : ∀ e, e ∉ 𝓜.M m → Sum.inr e ∈ X) :
    X = glue ∅ Set.univ ∨ (Sum.inr ⁻¹' X = (𝓜.M m)ᶜ ∧ (∃ i, Sum.inl i ∈ X) ∧ ∃ i, Sum.inl i ∉ X) := by
  rcases hX with rfl | h | ⟨⟨m', h1 | h1⟩, h2, h3⟩
  · exfalso
    obtain ⟨e, he⟩ := 𝓜.compl_nonempty m
    have h := hm e he
    rw [inr_mem_glue] at h
    exact h
  · exact Or.inl h
  · exfalso
    apply 𝓜.compl_not_subset m m'
    rw [← h1]
    exact fun e he => hm e he
  · refine Or.inr ⟨?_, h2, h3⟩
    have h4 : (𝓜.M m)ᶜ ⊆ (𝓜.M m')ᶜ := by
      rw [← h1]
      exact fun e he => hm e he
    rw [h1, (𝓜.compl_subset_iff m m').1 h4]

theorem ext_glue {X : Set (Fin 3 ⊕ E)} {α : Set (Fin 3)} {K : Set E} (h1 : Sum.inr ⁻¹' X = K)
    (h2 : ∀ i, Sum.inl i ∈ X ↔ i ∈ α) : X = glue α K := by
  ext x
  rcases x with i | e
  · rw [inl_mem_glue, h2]
  · rw [inr_mem_glue, ← h1]
    rfl

theorem mem_glue_compl {α : Set (Fin 3)} {m : ι} {X : Set (Fin 3 ⊕ E)} (h : glue α (𝓜.M m)ᶜ ⊆ X) :
    ∀ e, e ∉ 𝓜.M m → Sum.inr e ∈ X := by
  intro e he
  exact h ((inr_mem_glue _ _ _).2 he)

variable {G : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ} (HG : NullA 𝓜 G) (hE : co G (glue ∅ Set.univ) = 0)
include HG hE

/-- The coefficient of a single label with the complement of `M m` is 0. -/
theorem single_zero (m : ι) (l i j : Fin 3) (hli : i ≠ l) (hlj : j ≠ l) (hij : i ≠ j) (hall : ∀ x, x = l ∨ x = i ∨ x = j) :
    co G (glue {l} (𝓜.M m)ᶜ) = 0 := by
  obtain ⟨e0, he0⟩ := 𝓜.compl_nonempty m
  have a1 : G (sepTab (glue ∅ (𝓜.M m)ᶜ) (Sum.inl i)) = 0 :=
    HG _ _ ⟨Sum.inr e0, (inr_mem_glue _ _ _).2 he0⟩ (by simp) (theta_val1 i m)
  have a2 : G (sepTab (glue {j} (𝓜.M m)ᶜ) (Sum.inl i)) = 0 :=
    HG _ _ ⟨Sum.inr e0, (inr_mem_glue _ _ _).2 he0⟩ (by simpa using hij) (theta_val2 i j hij m)
  rw [apply_sepTab] at a1 a2
  have a3 := congrArg₂ (· - ·) a1 a2
  simp only [← Finset.sum_sub_distrib, sub_zero] at a3
  rw [Fintype.sum_eq_single (glue {l} (𝓜.M m)ᶜ)] at a3
  · have p1 : glue ∅ (𝓜.M m)ᶜ ⊆ glue {l} (𝓜.M m)ᶜ ∧ Sum.inl i ∉ glue {l} (𝓜.M m)ᶜ := by
      refine ⟨glue_subset_glue.2 ⟨Set.empty_subset _, subset_rfl⟩, ?_⟩
      rw [inl_mem_glue]
      exact hli
    have p2 : ¬ (glue {j} (𝓜.M m)ᶜ ⊆ glue {l} (𝓜.M m)ᶜ ∧ Sum.inl i ∉ glue {l} (𝓜.M m)ᶜ) := by
      rintro ⟨h1, _⟩
      have h2 := h1 ((inl_mem_glue _ _ _).2 (Set.mem_singleton j))
      rw [inl_mem_glue] at h2
      exact hlj h2
    rwa [if_pos p1, if_neg p2, sub_zero] at a3
  · intro X hX
    by_cases h0 : co G X = 0
    · rw [h0, ite_self, ite_self, sub_zero]
    by_cases hi : Sum.inl i ∈ X
    · rw [if_neg (fun h => h.2 hi), if_neg (fun h => h.2 hi), sub_zero]
    by_cases hN : glue ∅ (𝓜.M m)ᶜ ⊆ X
    · by_cases hj : Sum.inl j ∈ X
      · have h2 : glue {j} (𝓜.M m)ᶜ ⊆ X := by
          rintro (x | e) hx
          · rw [inl_mem_glue] at hx
            have h3 : x = j := hx
            rw [h3]
            exact hj
          · exact mem_glue_compl hN e ((inr_mem_glue _ _ _).1 hx)
        rw [if_pos ⟨hN, hi⟩, if_pos ⟨h2, hi⟩, sub_self]
      · exfalso
        have hs : Side 𝓜 X := by
          refine side_of_ne HG h0 ?_ ?_
          · rintro rfl
            exact Set.notMem_empty _ (mem_glue_compl hN e0 he0)
          · rintro rfl
            exact hi (Set.mem_univ _)
        rcases side_super hs (mem_glue_compl hN) with h1 | ⟨h1, ⟨x, hx⟩, _⟩
        · rw [h1] at h0
          exact h0 hE
        · apply hX
          refine ext_glue h1 fun y => ?_
          rcases hall x with h5 | h5 | h5
          · rw [h5] at hx
            constructor
            · intro hy
              rcases hall y with h6 | h6 | h6
              · exact h6
              · rw [h6] at hy
                exact absurd hy hi
              · rw [h6] at hy
                exact absurd hy hj
            · intro hy
              have h7 : y = l := hy
              rw [h7]
              exact hx
          · rw [h5] at hx
            exact absurd hx hi
          · rw [h5] at hx
            exact absurd hx hj
    · have p2 : ¬ (glue {j} (𝓜.M m)ᶜ ⊆ X ∧ Sum.inl i ∉ X) := by
        rintro ⟨h1, _⟩
        exact hN (fun x hx => h1 (glue_subset_glue.2 ⟨Set.empty_subset _, subset_rfl⟩ hx))
      rw [if_neg (fun h => hN h.1), if_neg p2, sub_zero]

/-- The coefficient of a pair of labels with the complement of `M m` is 0. -/
theorem pair_zero (m : ι) (l i j : Fin 3) (hli : i ≠ l) (hlj : j ≠ l) (hij : i ≠ j) (hall : ∀ x, x = l ∨ x = i ∨ x = j) :
    co G (glue {j, l} (𝓜.M m)ᶜ) = 0 := by
  obtain ⟨e0, he0⟩ := 𝓜.compl_nonempty m
  have a0 : co G (glue {j} (𝓜.M m)ᶜ) = 0 := by
    refine single_zero HG hE m j i l hij hlj.symm hli fun x => ?_
    rcases hall x with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have a2 : G (sepTab (glue {j} (𝓜.M m)ᶜ) (Sum.inl i)) = 0 :=
    HG _ _ ⟨Sum.inr e0, (inr_mem_glue _ _ _).2 he0⟩ (by simpa using hij) (theta_val2 i j hij m)
  rw [apply_sepTab, Fintype.sum_eq_single (glue {j, l} (𝓜.M m)ᶜ)] at a2
  · have p1 : glue {j} (𝓜.M m)ᶜ ⊆ glue {j, l} (𝓜.M m)ᶜ ∧ Sum.inl i ∉ glue {j, l} (𝓜.M m)ᶜ := by
      refine ⟨glue_subset_glue.2 ⟨fun x hx => Or.inl hx, subset_rfl⟩, ?_⟩
      rw [inl_mem_glue]
      rintro (h | h)
      · exact hij h
      · exact hli h
    rwa [if_pos p1] at a2
  · intro X hX
    by_cases h : glue {j} (𝓜.M m)ᶜ ⊆ X ∧ Sum.inl i ∉ X
    · rw [if_pos h]
      by_contra h0
      have hj : Sum.inl j ∈ X := h.1 ((inl_mem_glue _ _ _).2 rfl)
      have hs : Side 𝓜 X := by
        refine side_of_ne HG h0 ?_ ?_
        · rintro rfl
          exact Set.notMem_empty _ hj
        · rintro rfl
          exact h.2 (Set.mem_univ _)
      rcases side_super hs (mem_glue_compl h.1) with h1 | ⟨h1, _, _⟩
      · rw [h1, inl_mem_glue] at hj
        exact hj
      · by_cases hl : Sum.inl l ∈ X
        · apply hX
          refine ext_glue h1 fun y => ?_
          rcases hall y with rfl | rfl | rfl
          · exact ⟨fun _ => Or.inr rfl, fun _ => hl⟩
          · constructor
            · intro hy
              exact absurd hy h.2
            · rintro (hy | hy)
              · exact absurd hy hij
              · exact absurd hy hli
          · exact ⟨fun _ => Or.inl rfl, fun _ => hj⟩
        · apply h0
          have hXj : X = glue {j} (𝓜.M m)ᶜ := by
            refine ext_glue h1 fun y => ?_
            rcases hall y with rfl | rfl | rfl
            · exact ⟨fun hy => absurd hy hl, fun hy => absurd (Eq.symm hy) hlj⟩
            · exact ⟨fun hy => absurd hy h.2, fun hy => absurd hy hij⟩
            · exact ⟨fun _ => rfl, fun _ => hj⟩
          rw [hXj]
          exact a0
    · rw [if_neg h]

theorem compl_side_zero (m : ι) (X : Set (Fin 3 ⊕ E)) (h1 : Sum.inr ⁻¹' X = (𝓜.M m)ᶜ) (h2 : ∃ i, Sum.inl i ∈ X)
    (h3 : ∃ i, Sum.inl i ∉ X) : co G X = 0 := by
  have s : ∀ l : Fin 3, co G (glue {l} (𝓜.M m)ᶜ) = 0 := by
    intro l
    refine single_zero HG hE m l (l + 1) (l + 2) ?_ ?_ ?_ ?_ <;> rcases fin3 l with rfl | rfl | rfl <;> decide
  have p : ∀ l : Fin 3, co G (glue {l + 1, l + 2} (𝓜.M m)ᶜ) = 0 := by
    intro l
    refine pair_zero HG hE m (l + 2) l (l + 1) ?_ ?_ ?_ ?_ <;> rcases fin3 l with rfl | rfl | rfl <;> decide
  by_cases a0 : Sum.inl 0 ∈ X <;> by_cases a1 : Sum.inl 1 ∈ X <;> by_cases a2 : Sum.inl 2 ∈ X
  · obtain ⟨i, hi⟩ := h3
    rcases fin3 i with rfl | rfl | rfl
    · exact absurd a0 hi
    · exact absurd a1 hi
    · exact absurd a2 hi
  · rw [ext_glue (α := {2 + 1, 2 + 2}) h1 fun y => ?_]
    · exact p 2
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · rw [ext_glue (α := {1 + 1, 1 + 2}) h1 fun y => ?_]
    · exact p 1
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · rw [ext_glue (α := {0}) h1 fun y => ?_]
    · exact s 0
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · rw [ext_glue (α := {0 + 1, 0 + 2}) h1 fun y => ?_]
    · exact p 0
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · rw [ext_glue (α := {1}) h1 fun y => ?_]
    · exact s 1
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · rw [ext_glue (α := {2}) h1 fun y => ?_]
    · exact s 2
    · rcases fin3 y with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · obtain ⟨i, hi⟩ := h2
    rcases fin3 i with rfl | rfl | rfl
    · exact absurd hi a0
    · exact absurd hi a1
    · exact absurd hi a2

/-- Part (a): all coefficients are 0 if the one of `E` is 0. -/
theorem kerA (X : Set (Fin 3 ⊕ E)) (hX0 : X ≠ ∅) (hX : X ≠ Set.univ) : co G X = 0 := by
  by_contra h0
  rcases side_of_ne HG h0 hX0 hX with h | h | ⟨⟨m, h1 | h1⟩, h2, h3⟩
  · apply h0
    rw [h, ← co_compl, glue_compl, Set.compl_univ, Set.compl_empty]
    exact hE
  · apply h0
    rw [h]
    exact hE
  · apply h0
    rw [← co_compl]
    obtain ⟨i, hi⟩ := h2
    obtain ⟨j, hj⟩ := h3
    refine compl_side_zero HG hE m Xᶜ ?_ ⟨j, hj⟩ ⟨i, fun h => h hi⟩
    rw [Set.preimage_compl, h1]
  · exact h0 (compl_side_zero HG hE m X h1 h2 h3)

end kerA
end BulkEntropy
