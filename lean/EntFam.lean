import EntForm

/-!
# The toric form for an abstract family of sets, and one free site

`Fam E ι` is a family of `2k+1` different `k`-element sets `M m` in a set `E` with `2k+1` elements, `k ≥ 1`, such that each element is
in `k` of them and different elements are separated by one of them. The arcs of length `k` of a cycle are such a family (`EntArc`).
`theta M` is the toric form on tables on `L = Fin 3 ⊕ E`; `J M t` is the form with one more site `b = Sum.inr ()` that joins a set if the
set contains at least two elements of the triple `t`; the triple is given by the third label `t.1 : Fin 3` (the partner, not in the
triple) and the edge `t.2 : E`.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

/-- The properties of the arcs that are used. -/
structure Fam (E ι : Type*) [Fintype E] [Fintype ι] where
  k : ℕ
  /-- the sets -/
  M : ι → Set E
  one_le : 1 ≤ k
  cardE : Fintype.card E = 2 * k + 1
  card : ∀ m, (M m).ncard = k
  inj : Function.Injective M
  deg : ∀ c, ∑ m, (if c ∈ M m then (-1 : ℝ) else 1) = 1
  sep : ∀ c d, c ≠ d → ∃ m, c ∈ M m ∧ d ∉ M m

theorem fin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
  decide

section fam
variable {E ι : Type*} [Fintype E] [Fintype ι]

/-- The toric form: `∑ m ∑ i (S(a_i a_(i+1) M_m) - S(a_i M_m)) - S(a_0 a_1 a_2)`. -/
def theta (M : ι → Set E) : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ :=
  (∑ m, ∑ i : Fin 3, ((LinearMap.proj (glue {i, i + 1} (M m)) : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ) -
    (LinearMap.proj (glue {i} (M m)) : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ))) -
    (LinearMap.proj (glue Set.univ ∅) : (Set (Fin 3 ⊕ E) → ℝ) →ₗ[ℝ] ℝ)

theorem theta_apply (M : ι → Set E) (S : Set (Fin 3 ⊕ E) → ℝ) :
    theta M S = (∑ m, ∑ i : Fin 3, (S (glue {i, i + 1} (M m)) - S (glue {i} (M m)))) - S (glue Set.univ ∅) := by
  simp only [theta, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.proj_apply]

/-- The free site joins `X` if `X` contains at least two elements of the triple. -/
def joins (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : Prop :=
  (Sum.inl (t.1 + 1) ∈ X ∧ Sum.inl (t.1 + 2) ∈ X) ∨
    (Sum.inr t.2 ∈ X ∧ (Sum.inl (t.1 + 1) ∈ X ∨ Sum.inl (t.1 + 2) ∈ X))

theorem joins_compl (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : joins t Xᶜ ↔ ¬ joins t X := by
  unfold joins
  simp only [Set.mem_compl_iff]
  tauto

theorem joins_mono (t : Fin 3 × E) {X Y : Set (Fin 3 ⊕ E)} (h : X ⊆ Y) (hX : joins t X) : joins t Y := by
  rcases hX with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h h1, h h2⟩
  · exact Or.inr ⟨h h1, Or.inl (h h2)⟩
  · exact Or.inr ⟨h h1, Or.inr (h h2)⟩

/-- `X` with the free site, if it joins. -/
def hat (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : Set ((Fin 3 ⊕ E) ⊕ Unit) := glue X {_u | joins t X}

theorem inl_mem_hat (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) (x : Fin 3 ⊕ E) : Sum.inl x ∈ hat t X ↔ x ∈ X := by
  simp [hat]

theorem inr_mem_hat (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) (u : Unit) : Sum.inr u ∈ hat t X ↔ joins t X := by
  simp [hat]

theorem hat_compl (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : (hat t X)ᶜ = hat t Xᶜ := by
  ext x
  rcases x with x | u
  · simp only [Set.mem_compl_iff, inl_mem_hat]
  · simp only [Set.mem_compl_iff, inr_mem_hat, joins_compl]

theorem hat_inj (t : Fin 3 × E) {X Y : Set (Fin 3 ⊕ E)} (h : hat t X = hat t Y) : X = Y := by
  ext x
  rw [← inl_mem_hat t X, h, inl_mem_hat]

/-- The toric form with the free site added to the sets that it joins. -/
def J (M : ι → Set E) (t : Fin 3 × E) : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ :=
  (theta M).comp (LinearMap.funLeft ℝ ℝ (hat t))

theorem J_apply (M : ι → Set E) (t : Fin 3 × E) (S : Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) :
    J M t S = theta M (fun X => S (hat t X)) := rfl

/-! ## Values on Bell pairs -/

theorem inner_aa (i j : Fin 3) (K : Set E) : ∑ i' : Fin 3, (bell (Sum.inl i) (Sum.inl j) (glue {i', i' + 1} K) -
    bell (Sum.inl i) (Sum.inl j) (glue {i'} K)) = 0 := by
  rw [Fin.sum_univ_three]
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;> norm_num [bell]

theorem inner_ae (i : Fin 3) (c : E) (K : Set E) : ∑ i' : Fin 3, (bell (Sum.inl i) (Sum.inr c) (glue {i', i' + 1} K) -
    bell (Sum.inl i) (Sum.inr c) (glue {i'} K)) = if c ∈ K then -1 else 1 := by
  rw [Fin.sum_univ_three]
  by_cases hc : c ∈ K <;> rcases fin3 i with rfl | rfl | rfl <;> norm_num [bell, hc]

theorem inner_ba (r j : Fin 3) (e : E) (hj : j ≠ r) (K : Set E) :
    ∑ i' : Fin 3, (bell (Sum.inr ()) (Sum.inl (Sum.inl j)) (hat (r, e) (glue {i', i' + 1} K)) -
      bell (Sum.inr ()) (Sum.inl (Sum.inl j)) (hat (r, e) (glue {i'} K))) = 0 := by
  rw [Fin.sum_univ_three]
  by_cases he : e ∈ K <;> rcases fin3 r with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hj
    | norm_num [bell, hat, joins, he]

theorem inner_be (r : Fin 3) (e c : E) (K : Set E) :
    ∑ i' : Fin 3, (bell (Sum.inr ()) (Sum.inl (Sum.inr c)) (hat (r, e) (glue {i', i' + 1} K)) -
      bell (Sum.inr ()) (Sum.inl (Sum.inr c)) (hat (r, e) (glue {i'} K))) = if c ∈ K then -1 else 1 := by
  rw [Fin.sum_univ_three]
  by_cases he : e ∈ K <;> by_cases hc : c ∈ K <;> rcases fin3 r with rfl | rfl | rfl <;>
    norm_num [bell, hat, joins, he, hc]

variable (𝓜 : Fam E ι)

/-- The toric form is 0 on all Bell pairs. -/
theorem theta_bell (x y : Fin 3 ⊕ E) : theta 𝓜.M (bell x y) = 0 := by
  have ae : ∀ (i : Fin 3) (c : E), theta 𝓜.M (bell (Sum.inl i) (Sum.inr c)) = 0 := by
    intro i c
    rw [theta_apply]
    simp only [inner_ae]
    rw [𝓜.deg c]
    norm_num [bell]
  rcases x with i | c <;> rcases y with j | d
  · rw [theta_apply]
    simp only [inner_aa]
    norm_num [bell]
  · exact ae i d
  · rw [bell_comm]
    exact ae j c
  · rw [theta_apply]
    norm_num [bell]

theorem J_bell_inl (t : Fin 3 × E) (x y : Fin 3 ⊕ E) : J 𝓜.M t (bell (Sum.inl x) (Sum.inl y)) = 0 := by
  have h : (fun X => bell (Sum.inl x) (Sum.inl y) (hat t X)) = bell x y := by
    ext X
    exact if_congr (iff_congr (inl_mem_hat t X x) (inl_mem_hat t X y)) rfl rfl
  rw [J_apply, h, theta_bell]

theorem J_bell_b (t : Fin 3 × E) (x : Fin 3 ⊕ E) (hx : x ≠ Sum.inl t.1) :
    J 𝓜.M t (bell (Sum.inr ()) (Sum.inl x)) = 0 := by
  obtain ⟨r, e⟩ := t
  rw [J_apply, theta_apply]
  rcases x with j | c
  · have hj : j ≠ r := fun h => hx (by rw [h])
    simp only [inner_ba r j e hj]
    norm_num [bell, hat, joins]
  · simp only [inner_be r e c]
    rw [𝓜.deg c]
    norm_num [bell, hat, joins]

/-- `J` is 0 on all Bell pairs, except on the one of the free site and its partner. -/
theorem J_bell (t : Fin 3 × E) (x y : (Fin 3 ⊕ E) ⊕ Unit) (h1 : ¬ (x = Sum.inr () ∧ y = Sum.inl (Sum.inl t.1)))
    (h2 : ¬ (y = Sum.inr () ∧ x = Sum.inl (Sum.inl t.1))) : J 𝓜.M t (bell x y) = 0 := by
  rcases x with x | u <;> rcases y with y | v
  · exact J_bell_inl 𝓜 t x y
  · rw [bell_comm]
    exact J_bell_b 𝓜 t x fun h => h2 ⟨rfl, by rw [h]⟩
  · exact J_bell_b 𝓜 t y fun h => h1 ⟨rfl, by rw [h]⟩
  · have h : bell (Sum.inr u) (Sum.inr v) = (0 : Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) := by
      ext X
      exact if_pos Iff.rfl
    rw [h, map_zero]

/-! ## Sides -/

/-- `K` is one of the sets `M m` or a complement of one. -/
def Fam.Mem (K : Set E) : Prop := ∃ m, K = 𝓜.M m ∨ K = (𝓜.M m)ᶜ

theorem Fam.Mem_compl {K : Set E} (h : 𝓜.Mem K) : 𝓜.Mem Kᶜ := by
  obtain ⟨m, h | h⟩ := h
  · exact ⟨m, Or.inr (by rw [h])⟩
  · exact ⟨m, Or.inl (by rw [h, compl_compl])⟩

theorem Fam.card_compl (m : ι) : ((𝓜.M m)ᶜ).ncard = 𝓜.k + 1 := by
  have h := Set.ncard_add_ncard_compl (𝓜.M m) (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card, 𝓜.cardE, 𝓜.card] at h
  omega

theorem Fam.Mem_card {K : Set E} (h : 𝓜.Mem K) : 𝓜.k ≤ K.ncard ∧ K.ncard ≤ 𝓜.k + 1 := by
  obtain ⟨m, rfl | rfl⟩ := h
  · rw [𝓜.card]
    omega
  · rw [𝓜.card_compl]
    omega

theorem Fam.not_Mem_univ : ¬ 𝓜.Mem Set.univ := by
  intro h
  have h1 := (𝓜.Mem_card h).2
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, 𝓜.cardE] at h1
  have h2 := 𝓜.one_le
  omega

theorem Fam.not_Mem_empty : ¬ 𝓜.Mem ∅ := by
  intro h
  have h1 := (𝓜.Mem_card h).1
  rw [Set.ncard_empty] at h1
  have h2 := 𝓜.one_le
  omega

theorem Fam.compl_not_subset (m m' : ι) : ¬ (𝓜.M m)ᶜ ⊆ 𝓜.M m' := by
  intro h
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  rw [𝓜.card, 𝓜.card_compl] at h1
  omega

theorem Fam.compl_subset_iff (m m' : ι) : (𝓜.M m)ᶜ ⊆ (𝓜.M m')ᶜ ↔ m' = m := by
  constructor
  · intro h
    apply 𝓜.inj
    exact Set.eq_of_subset_of_ncard_le (Set.compl_subset_compl.1 h) (by rw [𝓜.card, 𝓜.card]) (Set.toFinite _)
  · rintro rfl
    exact subset_rfl

theorem Fam.M_nonempty (m : ι) : (𝓜.M m).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  exact 𝓜.not_Mem_empty ⟨m, Or.inl h.symm⟩

theorem Fam.compl_nonempty (m : ι) : ((𝓜.M m)ᶜ).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  exact 𝓜.not_Mem_empty ⟨m, Or.inr h.symm⟩

theorem Fam.nonemptyE {E ι : Type*} [Fintype E] [Fintype ι] (𝓜 : Fam E ι) : Nonempty E := by
  rw [← Fintype.card_pos_iff, 𝓜.cardE]
  omega

/-- The sides of the toric form: its regions and their complements. -/
def Side (X : Set (Fin 3 ⊕ E)) : Prop :=
  X = glue Set.univ ∅ ∨ X = glue ∅ Set.univ ∨
    (𝓜.Mem (Sum.inr ⁻¹' X) ∧ (∃ i, Sum.inl i ∈ X) ∧ ∃ i, Sum.inl i ∉ X)

theorem side_compl {X : Set (Fin 3 ⊕ E)} (h : Side 𝓜 X) : Side 𝓜 Xᶜ := by
  rcases h with rfl | rfl | ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩
  · right; left
    rw [glue_compl, Set.compl_univ, Set.compl_empty]
  · left
    rw [glue_compl, Set.compl_univ, Set.compl_empty]
  · right; right
    exact ⟨𝓜.Mem_compl h1, ⟨j, hj⟩, ⟨i, fun h => h hi⟩⟩

theorem side_region (α : Set (Fin 3)) (h1 : ∃ i, i ∈ α) (h2 : ∃ i, i ∉ α) (m : ι) : Side 𝓜 (glue α (𝓜.M m)) := by
  right; right
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  refine ⟨⟨m, Or.inl (inr_preimage_glue _ _)⟩, ⟨i, (inl_mem_glue _ _ _).2 hi⟩, ⟨j, fun h => hj ((inl_mem_glue _ _ _).1 h)⟩⟩

theorem pair_ne (i : Fin 3) : i + 2 ∉ ({i, i + 1} : Set (Fin 3)) := by
  rcases fin3 i with rfl | rfl | rfl <;> simp

theorem single_ne (i : Fin 3) : i + 1 ∉ ({i} : Set (Fin 3)) := by
  rcases fin3 i with rfl | rfl | rfl <;> simp

theorem theta_eq_zero_of (S : Set (Fin 3 ⊕ E) → ℝ) (h : ∀ X, Side 𝓜 X → S X = 0) : theta 𝓜.M S = 0 := by
  rw [theta_apply, h _ (Or.inl rfl), sub_zero]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (side_region 𝓜 {i, i + 1} ⟨i, Set.mem_insert _ _⟩ ⟨i + 2, pair_ne i⟩ m),
    h _ (side_region 𝓜 {i} ⟨i, rfl⟩ ⟨i + 1, single_ne i⟩ m), sub_zero]

theorem theta_sep_zero (Q : Set (Fin 3 ⊕ E)) (c : Fin 3 ⊕ E) (h : ∀ Y, Side 𝓜 Y → Q ⊆ Y → c ∈ Y) :
    theta 𝓜.M (sepTab Q c) = 0 := by
  refine theta_eq_zero_of 𝓜 _ fun X hX => if_neg ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h2 (h X hX h1)
  · exact h Xᶜ (side_compl 𝓜 hX) h1 h2

theorem J_sep_zero (t : Fin 3 × E) (Q : Set ((Fin 3 ⊕ E) ⊕ Unit)) (c : (Fin 3 ⊕ E) ⊕ Unit)
    (h : ∀ Y, Side 𝓜 Y → Q ⊆ hat t Y → c ∈ hat t Y) : J 𝓜.M t (sepTab Q c) = 0 := by
  rw [J_apply]
  refine theta_eq_zero_of 𝓜 _ fun X hX => if_neg ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h2 (h X hX h1)
  · rw [hat_compl] at h1
    have h4 := h Xᶜ (side_compl 𝓜 hX) h1
    rw [← hat_compl] at h4
    exact h4 h2

end fam
end BulkEntropy
