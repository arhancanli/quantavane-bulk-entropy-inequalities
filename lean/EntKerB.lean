import EntKerA

/-!
# Part (b) of the kernel proposition, and its use for united sites

A linear form `F` on tables on `L ∪ {b}` that is 0 on the Bell pairs and stars on which `J` is 0 is a combination of `J` and `I(b : r)`,
`r` the partner of `b`. This is used in the form `kerB`: the coefficient of `F` at every set `X` that contains an element of `L` other
than `r`, and misses one, is `s` times the coefficient of `J`, with a number `s` that depends only on the restriction of `F` to `L`.
`key1`, `key2`: the GHZ table on `L` is in the span of the null tables after two sites are united (dual form).
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

section kerB
variable {E ι : Type*} [Fintype E] [Fintype ι] (𝓜 : Fam E ι)

/-- `G` is 0 on the tables `sepTab Q c` on which `J` is 0, except if `Q`, `c` contain the free site and its partner. -/
def NullJ (t : Fin 3 × E) (G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (Q : Set ((Fin 3 ⊕ E) ⊕ Unit)) (c : (Fin 3 ⊕ E) ⊕ Unit), Q.Nonempty → c ∉ Q → J 𝓜.M t (sepTab Q c) = 0 →
    ¬ (c = Sum.inr () ∧ Sum.inl (Sum.inl t.1) ∈ Q) → ¬ (c = Sum.inl (Sum.inl t.1) ∧ Sum.inr () ∈ Q) →
    G (sepTab Q c) = 0

variable {𝓜}

/-- It is enough that `G` is 0 on the Bell pairs and stars on which `J` is 0. -/
theorem nullJ_of {t : Fin 3 × E} {G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ}
    (h1 : ∀ x y, J 𝓜.M t (bell x y) = 0 → G (bell x y) = 0)
    (h2 : ∀ Q c, J 𝓜.M t (starQ Q c) = 0 → G (starQ Q c) = 0) : NullJ 𝓜 t G := by
  intro Q c hQ hc hJ n1 n2
  have hb : ∀ q, q ∈ Q → J 𝓜.M t (bell q c) = 0 := by
    intro q hq
    refine J_bell 𝓜 t q c ?_ ?_
    · rintro ⟨h3, h4⟩
      exact n2 ⟨h4, by rw [← h3]; exact hq⟩
    · rintro ⟨h3, h4⟩
      exact n1 ⟨h3, by rw [← h4]; exact hq⟩
  have hs : ∀ F : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ, (∀ q, q ∈ Q → F (bell q c) = 0) →
      F (sepTab Q c) = - F (starQ Q c) := by
    intro F hF
    rw [sepTab_eq Q c hQ hc, map_sub, map_sum, Finset.sum_eq_zero, zero_sub]
    intro q _
    by_cases hq : q ∈ Q
    · rw [if_pos hq, hF q hq]
    · rw [if_neg hq, map_zero]
  rw [hs _ hb, neg_eq_zero] at hJ
  rw [hs G fun q hq => h1 q c (hb q hq), h2 Q c hJ, neg_zero]

theorem suppJ {t : Fin 3 × E} {G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ} (HG : NullJ 𝓜 t G)
    {X : Set ((Fin 3 ⊕ E) ⊕ Unit)} {c : (Fin 3 ⊕ E) ⊕ Unit} (h0 : co G X ≠ 0) (hX : X.Nonempty) (hc : c ∉ X)
    (n1 : c ≠ Sum.inr ()) (n2 : c ≠ Sum.inl (Sum.inl t.1)) : ∃ Y, Side 𝓜 Y ∧ X ⊆ hat t Y ∧ c ∉ hat t Y := by
  by_contra hn
  apply h0
  refine co_eq_zero G c X hc fun Q hXQ hcQ => HG Q c (hX.mono hXQ) hcQ
    (J_sep_zero 𝓜 t Q c fun Y hY hQY => ?_) (fun h => n1 h.1) (fun h => n2 h.1)
  by_contra hcY
  exact hn ⟨Y, hY, hXQ.trans hQY, hcY⟩

/-- Coefficients of the restriction to tables on `L`. -/
theorem co_inl (G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ) (X : Set (Fin 3 ⊕ E)) :
    co (G.comp (grouped Sum.inl)) X = co G (glue X ∅) + co G (glue X Set.univ) := by
  have h : ∀ Z : Set (Fin 3 ⊕ E), grouped (Sum.inl : Fin 3 ⊕ E → (Fin 3 ⊕ E) ⊕ Unit) (dl Z) =
      dl (glue Z ∅) + dl (glue Z Set.univ) := by
    intro Z
    ext Y
    have hY : Y = glue (Sum.inl ⁻¹' Y) (Sum.inr ⁻¹' Y) := (glue_eta Y).symm
    rw [Pi.add_apply, grouped_apply]
    unfold dl
    by_cases hu : () ∈ (Sum.inr ⁻¹' Y : Set Unit)
    · have h1 : (Sum.inr ⁻¹' Y : Set Unit) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        rintro ⟨⟩
        exact hu
      have h2 : ¬ (Y = glue Z ∅) := by
        intro h3
        rw [h3, inr_preimage_glue] at hu
        exact hu
      rw [if_neg h2, zero_add]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h3
        rw [hY, h1, h3]
      · intro h3
        rw [h3, inl_preimage_glue]
    · have h1 : (Sum.inr ⁻¹' Y : Set Unit) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨⟩
        exact hu
      have h2 : ¬ (Y = glue Z Set.univ) := by
        intro h3
        rw [h3, inr_preimage_glue] at hu
        exact hu trivial
      rw [if_neg h2, add_zero]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h3
        rw [hY, h1, h3]
      · intro h3
        rw [h3, inl_preimage_glue]
  unfold co
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, h, map_add, map_add, glue_compl, glue_compl, Set.compl_univ,
    Set.compl_empty]
  ring

theorem joins_insert (t : Fin 3 × E) (Z : Set (Fin 3 ⊕ E)) : joins t (insert (Sum.inl t.1) Z) ↔ joins t Z := by
  have h1 : t.1 + 1 ≠ t.1 := by
    rcases fin3 t.1 with h | h | h <;> rw [h] <;> decide
  have h2 : t.1 + 2 ≠ t.1 := by
    rcases fin3 t.1 with h | h | h <;> rw [h] <;> decide
  simp [joins, h1, h2]

theorem joins_nonempty {t : Fin 3 × E} {Z : Set (Fin 3 ⊕ E)} (h : joins t Z) : Z.Nonempty := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨_, h1⟩
  · exact ⟨_, h1⟩

section core
variable {t : Fin 3 × E} {G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ} (HG : NullJ 𝓜 t G)
  (hin : ∀ X : Set (Fin 3 ⊕ E), X ≠ ∅ → X ≠ Set.univ → co G (glue X ∅) + co G (glue X Set.univ) = 0)

theorem PQ (G : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ) (X : Set (Fin 3 ⊕ E)) :
    co G (glue Xᶜ ∅) = co G (glue X Set.univ) := by
  rw [← co_compl G (glue X Set.univ), glue_compl, Set.compl_univ]

include HG in
theorem c3 (Z : Set (Fin 3 ⊕ E)) (hr : Sum.inl t.1 ∉ Z) (hj : joins t Z) :
    co G (glue Z ∅) + co G (glue (insert (Sum.inl t.1) Z) ∅) = 0 := by
  have h1 : glue (insert (Sum.inl t.1) Z) (∅ : Set Unit) = insert (Sum.inl (Sum.inl t.1)) (glue Z ∅) := by
    ext x
    rcases x with x | u <;> simp
  rw [h1]
  refine co_pair G (Sum.inr ()) (Sum.inl (Sum.inl t.1)) (by simp) _ (by simp) (by simpa using hr) fun Q hQ hbQ hrQ => ?_
  obtain ⟨z, hz⟩ := joins_nonempty hj
  refine HG Q _ ⟨_, hQ ((inl_mem_glue _ _ _).2 hz)⟩ hbQ (J_sep_zero 𝓜 t Q _ fun Y _ hQY => ?_) (fun h => hrQ h.2) (fun h => ?_)
  · rw [inr_mem_hat]
    refine joins_mono t (fun x hx => ?_) hj
    exact (inl_mem_hat t Y x).1 (hQY (hQ ((inl_mem_glue _ _ _).2 hx)))
  · exact absurd h.1 (by simp)

theorem compl_insert_ne (r : Fin 3 ⊕ E) (Z : Set (Fin 3 ⊕ E)) (hZ : Z ≠ {r}ᶜ) (hr : r ∉ Z) :
    insert r Z ≠ Set.univ := by
  intro h
  apply hZ
  ext x
  constructor
  · intro hx hxr
    have h2 : x = r := hxr
    rw [h2] at hx
    exact hr hx
  · intro hx
    have h2 : x ∈ insert r Z := by
      rw [h]
      trivial
    rcases h2 with h3 | h3
    · exact absurd h3 hx
    · exact h3

theorem insert_compl_insert (r : Fin 3 ⊕ E) (Z : Set (Fin 3 ⊕ E)) (hr : r ∉ Z) : insert r (insert r Z)ᶜ = Zᶜ := by
  ext x
  by_cases h : x = r
  · subst h
    simp [hr]
  · simp [h]

include HG hin in
theorem c4 (Z : Set (Fin 3 ⊕ E)) (hr : Sum.inl t.1 ∉ Z) (h0 : Z ≠ ∅) (h1 : Z ≠ {Sum.inl t.1}ᶜ) :
    co G (glue Z ∅) + co G (glue (insert (Sum.inl t.1) Z) ∅) = 0 := by
  by_cases hj : joins t Z
  · exact c3 HG Z hr hj
  · have hj' : joins t (insert (Sum.inl t.1) Z)ᶜ := by
      rw [joins_compl, joins_insert]
      exact hj
    have h2 := c3 HG (insert (Sum.inl t.1) Z)ᶜ (fun h => h (Set.mem_insert _ _)) hj'
    rw [insert_compl_insert _ _ hr, PQ, PQ] at h2
    have h3 := hin Z h0 (fun h => hr (by rw [h]; trivial))
    have h4 := hin (insert (Sum.inl t.1) Z) (Set.insert_nonempty _ _).ne_empty (compl_insert_ne _ Z h1 hr)
    linarith

include HG hin in
theorem c5 (Z : Set (Fin 3 ⊕ E)) (hr : Sum.inl t.1 ∉ Z) (h0 : Z ≠ ∅) (h1 : Z ≠ {Sum.inl t.1}ᶜ) (he : Sum.inr t.2 ∉ Z) :
    co G (glue Z ∅) = 0 := by
  by_contra hu
  have h2 := c4 HG hin Z hr h0 h1
  have h4 := hin (insert (Sum.inl t.1) Z) (Set.insert_nonempty _ _).ne_empty (compl_insert_ne _ Z h1 hr)
  have n1 : co G (glue (insert (Sum.inl t.1) Z) Set.univ) ≠ 0 := by
    intro h
    apply hu
    linarith
  have n2 : co G (glue Zᶜ Set.univ) ≠ 0 := by
    rw [← PQ, compl_compl]
    exact hu
  -- a side that contains `Z`, the partner and `b` and misses the edge of the triple is `A ∪ b`
  obtain ⟨Y, hY, hXY, hcY⟩ := suppJ HG (c := Sum.inl (Sum.inr t.2)) n1
    ⟨Sum.inr (), (inr_mem_glue _ _ _).2 trivial⟩ (by simpa using he) (by simp) (by simp)
  have hbY : joins t Y := (inr_mem_hat t Y ()).1 (hXY ((inr_mem_glue _ _ _).2 trivial))
  have hrY : Sum.inl t.1 ∈ Y :=
    (inl_mem_hat t Y _).1 (hXY ((inl_mem_glue _ _ _).2 (Set.mem_insert _ _)))
  have heY : Sum.inr t.2 ∉ Y := fun h => hcY ((inl_mem_hat t Y _).2 h)
  have hA : ∀ i : Fin 3, Sum.inl i ∈ Y := by
    intro i
    rcases hbY with ⟨h5, h6⟩ | ⟨h5, _⟩
    · have h7 : i = t.1 ∨ i = t.1 + 1 ∨ i = t.1 + 2 := by
        generalize t.1 = r
        revert i r
        decide
      rcases h7 with h | h | h <;> rw [h] <;> assumption
    · exact absurd h5 heY
  have hY2 : Y = glue Set.univ ∅ := by
    rcases hY with h | h | ⟨_, _, ⟨i, hi⟩⟩
    · exact h
    · exfalso
      apply heY
      rw [h, inr_mem_glue]
      trivial
    · exact absurd (hA i) hi
  have hZE : ∀ e : E, Sum.inr e ∉ Z := by
    intro e h
    have h5 := (inl_mem_hat t Y _).1 (hXY ((inl_mem_glue _ _ _).2 (Set.mem_insert_of_mem _ h)))
    rw [hY2, inr_mem_glue] at h5
    exact h5
  -- no side contains `E` and the partner
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 h0
  have hzr : z ≠ Sum.inl t.1 := fun h => hr (by rw [← h]; exact hz)
  obtain ⟨Y', hY', hXY', _⟩ := suppJ HG (c := Sum.inl z) n2
    ⟨Sum.inr (), (inr_mem_glue _ _ _).2 trivial⟩ (by simpa using hz) (by simp) (by simpa using hzr)
  have hsub : ∀ x, x ∉ Z → x ∈ Y' := fun x hx => (inl_mem_hat t Y' x).1 (hXY' ((inl_mem_glue _ _ _).2 hx))
  obtain ⟨e0⟩ := 𝓜.nonemptyE
  rcases hY' with h | h | ⟨h, _, _⟩
  · have h5 := hsub _ (hZE e0)
    rw [h, inr_mem_glue] at h5
    exact h5
  · have h5 := hsub _ hr
    rw [h, inl_mem_glue] at h5
    exact h5
  · have h6 : Sum.inr ⁻¹' Y' = (Set.univ : Set E) := by
      rw [Set.eq_univ_iff_forall]
      intro e
      exact hsub _ (hZE e)
    rw [h6] at h
    exact 𝓜.not_Mem_univ h

include HG hin in
theorem c6 (Z : Set (Fin 3 ⊕ E)) (hr : Sum.inl t.1 ∉ Z) (h0 : Z ≠ ∅) (h1 : Z ≠ {Sum.inl t.1}ᶜ) : co G (glue Z ∅) = 0 := by
  by_cases he : Sum.inr t.2 ∈ Z
  · have h2 := c4 HG hin Z hr h0 h1
    have h4 := hin (insert (Sum.inl t.1) Z) (Set.insert_nonempty _ _).ne_empty (compl_insert_ne _ Z h1 hr)
    have h5 : co G (glue (insert (Sum.inl t.1) Z)ᶜ ∅) = 0 := by
      refine c5 HG hin _ (fun h => h (Set.mem_insert _ _)) ?_ ?_ (fun h => h (Set.mem_insert_of_mem _ he))
      · intro h
        apply compl_insert_ne _ Z h1 hr
        rw [← compl_compl (insert (Sum.inl t.1) Z), h, Set.compl_empty]
      · intro h
        have h6 := compl_injective h
        apply h0
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have h7 : x ∈ ({Sum.inl t.1} : Set (Fin 3 ⊕ E)) := by
          rw [← h6]
          exact Set.mem_insert_of_mem _ hx
        have h8 : x = Sum.inl t.1 := h7
        rw [h8] at hx
        exact hr hx
    rw [PQ] at h5
    linarith
  · exact c5 HG hin Z hr h0 h1 he

/-- The set contains an element of `L` other than the partner, and misses one. -/
def Mixed (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : Prop :=
  (∃ x, x ≠ Sum.inl t.1 ∧ x ∈ X) ∧ ∃ x, x ≠ Sum.inl t.1 ∧ x ∉ X

include HG hin in
theorem c7 (X : Set (Fin 3 ⊕ E)) (hX : Mixed t X) (K : Set Unit) : co G (glue X K) = 0 := by
  obtain ⟨⟨x, hxr, hx⟩, ⟨y, hyr, hy⟩⟩ := hX
  have hP : co G (glue X ∅) = 0 := by
    by_cases hr : Sum.inl t.1 ∈ X
    · have a1 : Sum.inl t.1 ∉ X \ {Sum.inl t.1} := fun h => h.2 rfl
      have a2 : X \ {Sum.inl t.1} ≠ ∅ := by
        intro h
        have h2 : x ∈ X \ {Sum.inl t.1} := ⟨hx, hxr⟩
        rw [h] at h2
        exact h2
      have a3 : X \ {Sum.inl t.1} ≠ {Sum.inl t.1}ᶜ := by
        intro h
        have h2 : y ∈ ({Sum.inl t.1} : Set (Fin 3 ⊕ E))ᶜ := hyr
        rw [← h] at h2
        exact hy h2.1
      have h2 := c4 HG hin _ a1 a2 a3
      rw [c6 HG hin _ a1 a2 a3, zero_add, Set.insert_sdiff_self_of_mem hr] at h2
      exact h2
    · refine c6 HG hin X hr ?_ ?_
      · rintro rfl
        exact hx
      · rintro rfl
        exact hy hyr
  by_cases hu : () ∈ K
  · have h1 : K = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      rintro ⟨⟩
      exact hu
    have h2 := hin X (by rintro rfl; exact hx) (by rintro rfl; exact hy trivial)
    rw [h1]
    linarith
  · have h1 : K = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨⟩
      exact hu
    rw [h1]
    exact hP

end core

/-! ## Coefficients of the toric form and of `J` -/

theorem theta_dl_zero (X : Set (Fin 3 ⊕ E)) (h1 : X ≠ glue Set.univ ∅)
    (h2 : ∀ (m : ι) (α : Set (Fin 3)), X ≠ glue α (𝓜.M m)) : theta 𝓜.M (dl X) = 0 := by
  rw [theta_apply]
  unfold dl
  rw [if_neg (fun h => h1 h.symm), sub_zero]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (fun h => h2 m _ h.symm), if_neg (fun h => h2 m _ h.symm), sub_zero]

theorem co_theta_A : co (theta 𝓜.M) (glue Set.univ ∅) = -1 := by
  have h1 : theta 𝓜.M (dl (glue Set.univ ∅)) = -1 := by
    rw [theta_apply]
    unfold dl
    rw [if_pos rfl, Finset.sum_eq_zero, zero_sub]
    intro m _
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : ∀ α : Set (Fin 3), ¬ (glue α (𝓜.M m) = glue Set.univ ∅) := fun α h =>
      (𝓜.M_nonempty m).ne_empty (glue_inj.1 h).2
    rw [if_neg (h _), if_neg (h _), sub_zero]
  have h2 : theta 𝓜.M (dl (glue Set.univ ∅)ᶜ) = 0 := by
    rw [glue_compl, Set.compl_univ, Set.compl_empty]
    refine theta_dl_zero _ (fun h => ?_) (fun m α h => ?_)
    · haveI := 𝓜.nonemptyE
      exact (Set.univ_nonempty (α := E)).ne_empty (glue_inj.1 h).2
    · exact 𝓜.not_Mem_univ ⟨m, Or.inl (glue_inj.1 h).2⟩
  unfold co
  rw [h1, h2, add_zero]

theorem co_theta_E : co (theta 𝓜.M) (glue ∅ Set.univ) = -1 := by
  rw [← co_compl, glue_compl, Set.compl_univ, Set.compl_empty]
  exact co_theta_A

theorem co_theta_single (i : Fin 3) (m : ι) : co (theta 𝓜.M) (glue {i} (𝓜.M m)) = -1 := by
  have hp : ∀ i' : Fin 3, ({i', i' + 1} : Set (Fin 3)) ≠ {i} := by
    intro i' h
    have a1 : i' ∈ ({i} : Set (Fin 3)) := by
      rw [← h]
      exact Set.mem_insert _ _
    have a2 : i' + 1 ∈ ({i} : Set (Fin 3)) := by
      rw [← h]
      exact Set.mem_insert_of_mem _ rfl
    have a3 : i' = i := a1
    have a4 : i' + 1 = i := a2
    rw [← a3] at a4
    revert a4
    rcases fin3 i' with h | h | h <;> rw [h] <;> decide
  have h1 : theta 𝓜.M (dl (glue {i} (𝓜.M m))) = -1 := by
    rw [theta_apply]
    unfold dl
    have g1 : ¬ ((glue Set.univ ∅ : Set (Fin 3 ⊕ E)) = glue {i} (𝓜.M m)) := fun h =>
      (𝓜.M_nonempty m).ne_empty (glue_inj.1 h).2.symm
    have g2 : ∀ m', m' ≠ m → ∑ i' : Fin 3, ((if glue {i', i' + 1} (𝓜.M m') = glue {i} (𝓜.M m) then (1 : ℝ) else 0) -
        (if glue {i'} (𝓜.M m') = glue {i} (𝓜.M m) then 1 else 0)) = 0 := by
      intro m' hm
      refine Finset.sum_eq_zero fun i' _ => ?_
      rw [if_neg (fun h => hm (𝓜.inj (glue_inj.1 h).2)), if_neg (fun h => hm (𝓜.inj (glue_inj.1 h).2)), sub_zero]
    have g3 : ∀ i', i' ≠ i → ((if glue {i', i' + 1} (𝓜.M m) = glue {i} (𝓜.M m) then (1 : ℝ) else 0) -
        (if glue {i'} (𝓜.M m) = glue {i} (𝓜.M m) then 1 else 0)) = 0 := by
      intro i' hi
      rw [if_neg (fun h => hp i' (glue_inj.1 h).1),
        if_neg (fun h => hi (Set.singleton_injective (glue_inj.1 h).1)), sub_zero]
    rw [if_neg g1, sub_zero, Fintype.sum_eq_single m g2, Fintype.sum_eq_single i g3,
      if_neg (fun h => hp i (glue_inj.1 h).1), if_pos rfl, zero_sub]
  have h2 : theta 𝓜.M (dl (glue {i} (𝓜.M m))ᶜ) = 0 := by
    rw [glue_compl]
    refine theta_dl_zero _ (fun h => ?_) (fun m' α h => ?_)
    · exact (𝓜.compl_nonempty m).ne_empty (glue_inj.1 h).2
    · exact 𝓜.compl_not_subset m m' (glue_inj.1 h).2.subset
  unfold co
  rw [h1, h2, add_zero]

theorem co_J_hat (t : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) : co (J 𝓜.M t) (hat t X) = co (theta 𝓜.M) X := by
  have h : ∀ Z, J 𝓜.M t (dl (hat t Z)) = theta 𝓜.M (dl Z) := by
    intro Z
    rw [J_apply]
    congr 1
    ext Y
    exact if_congr ⟨fun h => hat_inj t h, fun h => by rw [h]⟩ rfl rfl
  unfold co
  rw [hat_compl, h, h]

theorem co_J_zero (t t' : Fin 3 × E) (X : Set (Fin 3 ⊕ E)) (h1 : joins t' X) (h2 : ¬ joins t X) :
    co (J 𝓜.M t) (hat t' X) = 0 := by
  have h : ∀ Z, ¬ (joins t' Z ↔ joins t Z) → J 𝓜.M t (dl (hat t' Z)) = 0 := by
    intro Z hZ
    rw [J_apply]
    have h3 : (fun Y => dl (hat t' Z) (hat t Y)) = (0 : Set (Fin 3 ⊕ E) → ℝ) := by
      ext Y
      refine if_neg fun h4 => hZ ?_
      have h5 : Y = Z := by
        ext x
        rw [← inl_mem_hat t Y, h4, inl_mem_hat]
      rw [← inr_mem_hat t' Z (), ← h4, inr_mem_hat, h5]
    rw [h3, map_zero]
  unfold co
  rw [hat_compl, h X (fun h3 => h2 (h3.1 h1)), h Xᶜ, add_zero]
  rw [joins_compl, joins_compl]
  intro h3
  exact h3.2 h2 h1

/-! ## The proposition -/

/-- Minus the coefficient of `E` in the restriction of `F` to tables on `L`. -/
def slope (F : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ) : ℝ := -co (F.comp (grouped Sum.inl)) (glue ∅ Set.univ)

theorem co_sub_smul {W : Type*} [Fintype W] (F G : (Set W → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) (X : Set W) :
    co (F - s • G) X = co F X - s * co G X := by
  unfold co
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem J_inl (t : Fin 3 × E) (S : Set (Fin 3 ⊕ E) → ℝ) : J 𝓜.M t (grouped Sum.inl S) = theta 𝓜.M S := by
  rw [J_apply]
  congr 1
  ext X
  show S (Sum.inl ⁻¹' (hat t X)) = S X
  congr 1
  ext x
  exact inl_mem_hat t X x

theorem sepTab_inl (Q : Set (Fin 3 ⊕ E)) (c : Fin 3 ⊕ E) :
    grouped (Sum.inl : Fin 3 ⊕ E → (Fin 3 ⊕ E) ⊕ Unit) (sepTab Q c) = sepTab (Sum.inl '' Q) (Sum.inl c) := by
  ext Y
  refine if_congr ?_ rfl rfl
  rw [Set.image_subset_iff, Set.image_subset_iff]
  exact Iff.rfl

theorem inl_zero {t : Fin 3 × E} {F : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ} (HF : NullJ 𝓜 t F)
    (X : Set (Fin 3 ⊕ E)) (h0 : X ≠ ∅) (h1 : X ≠ Set.univ) :
    co (F.comp (grouped Sum.inl)) X = slope F * co (theta 𝓜.M) X := by
  have HG : NullA 𝓜 (F.comp (grouped Sum.inl) - slope F • theta 𝓜.M) := by
    intro Q c hQ hc h
    rw [LinearMap.sub_apply, LinearMap.smul_apply, h, smul_zero, sub_zero, LinearMap.comp_apply, sepTab_inl]
    refine HF _ _ (hQ.image _) ?_ ?_ ?_ ?_
    · rintro ⟨x, hx, hxc⟩
      rw [Sum.inl.inj hxc] at hx
      exact hc hx
    · rw [← sepTab_inl, J_inl, h]
    · rintro ⟨h2, _⟩
      exact absurd h2 (by simp)
    · rintro ⟨_, ⟨x, _, hx⟩⟩
      exact absurd hx (by simp)
  have hE : co (F.comp (grouped Sum.inl) - slope F • theta 𝓜.M) (glue ∅ Set.univ) = 0 := by
    rw [co_sub_smul, co_theta_E]
    unfold slope
    ring
  have h2 := kerA HG hE X h0 h1
  rw [co_sub_smul] at h2
  linarith

/-- Part (b), in the form that is used. -/
theorem kerB {t : Fin 3 × E} {F : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ} (HF : NullJ 𝓜 t F)
    (X : Set (Fin 3 ⊕ E)) (hX : Mixed t X) (K : Set Unit) :
    co F (glue X K) = slope F * co (J 𝓜.M t) (glue X K) := by
  have HG : NullJ 𝓜 t (F - slope F • J 𝓜.M t) := by
    intro Q c hQ hc h n1 n2
    rw [LinearMap.sub_apply, LinearMap.smul_apply, h, smul_zero, sub_zero]
    exact HF Q c hQ hc h n1 n2
  have e : (J 𝓜.M t).comp (grouped Sum.inl) = theta 𝓜.M := by
    apply LinearMap.ext
    intro S
    rw [LinearMap.comp_apply, J_inl]
  have hin : ∀ X : Set (Fin 3 ⊕ E), X ≠ ∅ → X ≠ Set.univ →
      co (F - slope F • J 𝓜.M t) (glue X ∅) + co (F - slope F • J 𝓜.M t) (glue X Set.univ) = 0 := by
    intro X h0 h1
    have h2 := inl_zero HF X h0 h1
    rw [co_inl, ← e, co_inl] at h2
    rw [co_sub_smul, co_sub_smul]
    linarith
  have h3 := c7 HG hin X hX K
  rw [co_sub_smul] at h3
  linarith

/-! ## United sites -/

/-- The GHZ table: 1 on all sets except the empty set and the whole set. -/
def ghz {W : Type*} : Set W → ℝ := fun X => if X = ∅ ∨ X = Set.univ then 0 else 1

theorem ghz_compl {W : Type*} (X : Set W) : ghz Xᶜ = ghz X := by
  refine if_congr ?_ rfl rfl
  rw [Set.compl_empty_iff, Set.compl_univ_iff]
  exact or_comm

/-- The hypothesis that a form vanishes on the Bell pairs and stars on which `J` is 0, after the map `ρ`. -/
def NullAfter (𝓜 : Fam E ι) {B : Type*} (t : Fin 3 × E) (ρ : (Fin 3 ⊕ E) ⊕ Unit → B) (F' : (Set B → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y, J 𝓜.M t (bell x y) = 0 → F' (grouped ρ (bell x y)) = 0) ∧
    ∀ Q c, J 𝓜.M t (starQ Q c) = 0 → F' (grouped ρ (starQ Q c)) = 0

theorem NullAfter.nullJ {B : Type*} {t : Fin 3 × E} {ρ : (Fin 3 ⊕ E) ⊕ Unit → B} {F' : (Set B → ℝ) →ₗ[ℝ] ℝ}
    (h : NullAfter 𝓜 t ρ F') : NullJ 𝓜 t (F'.comp (grouped ρ)) := by
  exact nullJ_of (fun x y hxy => h.1 x y hxy) (fun Q c hQc => h.2 Q c hQc)

/-- If the slope is 0, the form is 0 on the GHZ table. -/
theorem ghz_zero {t : Fin 3 × E} {F : (Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ) →ₗ[ℝ] ℝ} (HF : NullJ 𝓜 t F) (hs : slope F = 0) :
    F (grouped Sum.inl ghz) = 0 := by
  have h1 := two_mul_apply (F.comp (grouped Sum.inl)) (ghz : Set (Fin 3 ⊕ E) → ℝ) ghz_compl
  rw [Finset.sum_eq_zero, LinearMap.comp_apply] at h1
  · linarith
  · intro X _
    by_cases h : X = ∅ ∨ X = Set.univ
    · have h2 : ghz X = 0 := if_pos h
      rw [h2, zero_mul]
    · rw [inl_zero HF X (fun h2 => h (Or.inl h2)) (fun h2 => h (Or.inr h2)), hs, zero_mul, mul_zero]

/-- After `u` and `v` are united, the coefficient at a set that separates them is 0. -/
theorem co_sep {W B : Type*} [Fintype W] (ρ : W → B) (F' : (Set B → ℝ) →ₗ[ℝ] ℝ) {u v : W} (h : ρ u = ρ v) (X : Set W)
    (hu : u ∈ X) (hv : v ∉ X) : co (F'.comp (grouped ρ)) X = 0 := by
  have h1 : ∀ Z : Set W, ¬ (u ∈ Z ↔ v ∈ Z) → grouped ρ (dl Z) = 0 := by
    intro Z hZ
    ext Y
    refine if_neg fun h2 => hZ ?_
    rw [← h2, Set.mem_preimage, Set.mem_preimage, h]
  unfold co
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1 X (fun h2 => hv (h2.1 hu)), h1 Xᶜ (fun h2 => h2.2 hv hu), map_zero,
    add_zero]

/-- Every two sites of `L ∪ {b}` are separated by a region of `J` with coefficient -1 that is `Mixed`. -/
theorem separated (𝓜 : Fam E ι) (t : Fin 3 × E) (u v : (Fin 3 ⊕ E) ⊕ Unit) (h : u ≠ v) :
    ∃ X, co (theta 𝓜.M) X = -1 ∧ Mixed t X ∧ ((u ∈ hat t X ∧ v ∉ hat t X) ∨ (v ∈ hat t X ∧ u ∉ hat t X)) := by
  have mixA : Mixed t (glue Set.univ ∅ : Set (Fin 3 ⊕ E)) := by
    obtain ⟨e⟩ := 𝓜.nonemptyE
    refine ⟨⟨Sum.inl (t.1 + 1), ?_, ?_⟩, ⟨Sum.inr e, by simp, by simp⟩⟩
    · intro h2
      have h3 := Sum.inl.inj h2
      revert h3
      rcases fin3 t.1 with h | h | h <;> rw [h] <;> decide
    · simp
  have mixS : ∀ i m, Mixed t (glue {i} (𝓜.M m)) := by
    intro i m
    obtain ⟨e, he⟩ := 𝓜.M_nonempty m
    obtain ⟨e', he'⟩ := 𝓜.compl_nonempty m
    exact ⟨⟨Sum.inr e, by simp, by simpa using he⟩, ⟨Sum.inr e', by simp, by simpa using he'⟩⟩
  have jA : joins t (glue Set.univ ∅) := by
    left
    simp
  -- an edge against a label or the free site: the region `A ∪ b`
  have ea : ∀ (e : E) (w : (Fin 3 ⊕ E) ⊕ Unit), (∀ e', w ≠ Sum.inl (Sum.inr e')) →
      w ∈ hat t (glue Set.univ ∅ : Set (Fin 3 ⊕ E)) ∧ Sum.inl (Sum.inr e) ∉ hat t (glue Set.univ ∅ : Set (Fin 3 ⊕ E)) := by
    intro e w hw
    refine ⟨?_, ?_⟩
    · rcases w with (i | e') | u
      · rw [inl_mem_hat, inl_mem_glue]
        trivial
      · exact absurd rfl (hw e')
      · rw [inr_mem_hat]
        exact jA
    · rw [inl_mem_hat, inr_mem_glue]
      exact fun h => h
  -- a label against the free site
  have ab : ∀ i : Fin 3, ∃ m, Sum.inl (Sum.inl i) ∈ hat t (glue {i} (𝓜.M m)) ∧ Sum.inr () ∉ hat t (glue {i} (𝓜.M m)) := by
    intro i
    have h1 : ∃ e, e ≠ t.2 := by
      by_contra hn
      have h2 : Fintype.card E ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        by_contra hab
        apply hn
        by_cases ha : a = t.2
        · exact ⟨b, fun hb => hab (by rw [ha, hb])⟩
        · exact ⟨a, ha⟩
      have h3 := 𝓜.cardE
      have h4 := 𝓜.one_le
      omega
    obtain ⟨e, he⟩ := h1
    obtain ⟨m, _, hm⟩ := 𝓜.sep e t.2 he
    refine ⟨m, ?_, ?_⟩
    · rw [inl_mem_hat, inl_mem_glue]
      rfl
    · rw [inr_mem_hat]
      rintro (⟨h2, h3⟩ | ⟨h2, _⟩)
      · rw [inl_mem_glue] at h2 h3
        have h4 : t.1 + 1 = i := h2
        have h5 : t.1 + 2 = i := h3
        rw [← h5] at h4
        revert h4
        rcases fin3 t.1 with h | h | h <;> rw [h] <;> decide
      · rw [inr_mem_glue] at h2
        exact hm h2
  obtain ⟨m0, _⟩ : ∃ m : ι, True := by
    obtain ⟨m, _⟩ := ab 0
    exact ⟨m, trivial⟩
  rcases u with (i | e) | u <;> rcases v with (j | e') | v
  · refine ⟨glue {i} (𝓜.M m0), co_theta_single i m0, mixS i m0, Or.inl ⟨?_, ?_⟩⟩
    · rw [inl_mem_hat, inl_mem_glue]
      rfl
    · rw [inl_mem_hat, inl_mem_glue]
      intro h2
      have h3 : j = i := h2
      exact h (by rw [h3])
  · exact ⟨_, co_theta_A, mixA, Or.inl (ea e' _ (by simp))⟩
  · obtain ⟨m, hm⟩ := ab i
    exact ⟨_, co_theta_single i m, mixS i m, Or.inl hm⟩
  · exact ⟨_, co_theta_A, mixA, Or.inr (ea e _ (by simp))⟩
  · have hee : e ≠ e' := fun h2 => h (by rw [h2])
    obtain ⟨m, h1, h2⟩ := 𝓜.sep e e' hee
    refine ⟨glue {0} (𝓜.M m), co_theta_single 0 m, mixS 0 m, Or.inl ⟨?_, ?_⟩⟩
    · rw [inl_mem_hat, inr_mem_glue]
      exact h1
    · rw [inl_mem_hat, inr_mem_glue]
      exact h2
  · exact ⟨_, co_theta_A, mixA, Or.inr (ea e _ (by simp))⟩
  · obtain ⟨m, hm⟩ := ab j
    exact ⟨_, co_theta_single j m, mixS j m, Or.inr hm⟩
  · exact ⟨_, co_theta_A, mixA, Or.inl (ea e' _ (by simp))⟩
  · exact absurd rfl h

/-- Two sites of `L ∪ {b}` are united. -/
theorem key1 {B : Type*} (t : Fin 3 × E) (ρ : (Fin 3 ⊕ E) ⊕ Unit → B) (F' : (Set B → ℝ) →ₗ[ℝ] ℝ)
    (h : NullAfter 𝓜 t ρ F') (u v : (Fin 3 ⊕ E) ⊕ Unit) (huv : u ≠ v) (hρ : ρ u = ρ v) :
    F' (grouped ρ (grouped Sum.inl ghz)) = 0 := by
  obtain ⟨X, h1, h2, h3⟩ := separated 𝓜 t u v huv
  have h4 : co (F'.comp (grouped ρ)) (hat t X) = 0 := by
    rcases h3 with h3 | h3
    · exact co_sep ρ F' hρ _ h3.1 h3.2
    · exact co_sep ρ F' hρ.symm _ h3.1 h3.2
  have h5 : co (F'.comp (grouped ρ)) (hat t X) = slope (F'.comp (grouped ρ)) * co (J 𝓜.M t) (hat t X) :=
    kerB h.nullJ X h2 _
  rw [h4, co_J_hat, h1] at h5
  exact ghz_zero h.nullJ (by linarith)

/-- Two free sites with different triples are united. -/
theorem key2 {B : Type*} (t t' : Fin 3 × E) (htt : t ≠ t') (ρ : (Fin 3 ⊕ E) ⊕ Unit → B) (F' : (Set B → ℝ) →ₗ[ℝ] ℝ)
    (h : NullAfter 𝓜 t ρ F') (h' : NullAfter 𝓜 t' ρ F') : F' (grouped ρ (grouped Sum.inl ghz)) = 0 := by
  have key : ∃ (i : Fin 3) (m : ι), joins t' (glue {i} (𝓜.M m)) ∧ ¬ joins t (glue {i} (𝓜.M m)) := by
    have n1 : ∀ r : Fin 3, r + 1 ≠ r ∧ r + 2 ≠ r ∧ r + 1 ≠ r + 2 := by
      decide
    by_cases hr : t.1 = t'.1
    · have he : t'.2 ≠ t.2 := fun h2 => htt (Prod.ext hr h2.symm)
      obtain ⟨m, h1, h2⟩ := 𝓜.sep t'.2 t.2 he
      refine ⟨t'.1 + 1, m, ?_, ?_⟩
      · right
        exact ⟨(inr_mem_glue _ _ _).2 h1, Or.inl ((inl_mem_glue _ _ _).2 rfl)⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, _⟩)
        · rw [inl_mem_glue] at h3 h4
          have h5 : t.1 + 1 = t'.1 + 1 := h3
          have h6 : t.1 + 2 = t'.1 + 1 := h4
          exact (n1 t.1).2.2 (h5.trans h6.symm)
        · exact h2 ((inr_mem_glue _ _ _).1 h3)
    · have h1 : ∃ e, e ≠ t'.2 := by
        by_contra hn
        have h2 : Fintype.card E ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro a b
          by_contra hab
          apply hn
          by_cases ha : a = t'.2
          · exact ⟨b, fun hb => hab (by rw [ha, hb])⟩
          · exact ⟨a, ha⟩
        have h3 := 𝓜.cardE
        have h4 := 𝓜.one_le
        omega
      obtain ⟨e, he⟩ := h1
      obtain ⟨m, hm, _⟩ := 𝓜.sep t'.2 e he.symm
      refine ⟨t.1, m, ?_, ?_⟩
      · right
        refine ⟨(inr_mem_glue _ _ _).2 hm, ?_⟩
        have h7 : ∀ r r' : Fin 3, r ≠ r' → r' + 1 = r ∨ r' + 2 = r := by
          decide
        rcases h7 _ _ hr with h2 | h2
        · exact Or.inl ((inl_mem_glue _ _ _).2 h2)
        · exact Or.inr ((inl_mem_glue _ _ _).2 h2)
      · rintro (⟨h3, _⟩ | ⟨_, h3 | h3⟩)
        · rw [inl_mem_glue] at h3
          exact (n1 t.1).1 h3
        · rw [inl_mem_glue] at h3
          exact (n1 t.1).1 h3
        · rw [inl_mem_glue] at h3
          exact (n1 t.1).2.1 h3
  obtain ⟨i, m, h1, h2⟩ := key
  obtain ⟨e, he⟩ := 𝓜.M_nonempty m
  obtain ⟨e', he'⟩ := 𝓜.compl_nonempty m
  have mix : ∀ t : Fin 3 × E, Mixed t (glue {i} (𝓜.M m)) := fun t =>
    ⟨⟨Sum.inr e, by simp, by simpa using he⟩, ⟨Sum.inr e', by simp, by simpa using he'⟩⟩
  have h4 : co (F'.comp (grouped ρ)) (hat t' (glue {i} (𝓜.M m))) =
      slope (F'.comp (grouped ρ)) * co (J 𝓜.M t) (hat t' (glue {i} (𝓜.M m))) := kerB h.nullJ _ (mix t) _
  have h5 : co (F'.comp (grouped ρ)) (hat t' (glue {i} (𝓜.M m))) =
      slope (F'.comp (grouped ρ)) * co (J 𝓜.M t') (hat t' (glue {i} (𝓜.M m))) := kerB h'.nullJ _ (mix t') _
  rw [co_J_zero t t' _ h1 h2, mul_zero] at h4
  rw [h4, co_J_hat, co_theta_single] at h5
  exact ghz_zero h.nullJ (by linarith)

end kerB
end BulkEntropy
