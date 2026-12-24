import EntDefs

/-!
# Linear forms on tables

`co F X` is the coefficient of `S X + S Xᶜ` of a linear form `F`, `sepTab Q c` is the table which is 1 on the sets that separate
`Q` from `c`. The coefficients of a form follow from its values on these tables (`co_eq_zero`, `co_pair`).
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

section forms
variable {W : Type*} [Fintype W]

/-- The function which is 1 at `X` and 0 elsewhere. -/
def dl (X : Set W) : Set W → ℝ := fun Y => if Y = X then 1 else 0

/-- The coefficient of a set and its complement in a linear form. -/
def co (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (X : Set W) : ℝ := F (dl X) + F (dl Xᶜ)

/-- The table which is 1 on the sets with `Q` on one side and `c` on the other side. -/
def sepTab (Q : Set W) (c : W) : Set W → ℝ :=
  fun X => if (Q ⊆ X ∧ c ∉ X) ∨ (Q ⊆ Xᶜ ∧ c ∈ X) then 1 else 0

theorem apply_eq (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (S : Set W → ℝ) : F S = ∑ X, S X * F (dl X) := by
  have h : S = ∑ X, S X • dl X := by
    ext Y
    rw [Finset.sum_apply, Fintype.sum_eq_single Y]
    · simp [dl]
    · intro X hX
      simp [dl, hX.symm]
  have h2 : F S = F (∑ X, S X • dl X) := congrArg F h
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [map_smul, smul_eq_mul]

theorem sum_compl (g : Set W → ℝ) : ∑ X, g Xᶜ = ∑ X, g X := by
  exact Equiv.sum_comp (Function.Involutive.toPerm (compl : Set W → Set W) compl_involutive) g

theorem co_compl (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (X : Set W) : co F Xᶜ = co F X := by
  unfold co
  rw [compl_compl, add_comm]

theorem two_mul_apply (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (S : Set W → ℝ) (hS : ∀ X, S Xᶜ = S X) :
    2 * F S = ∑ X, S X * co F X := by
  have h1 : ∑ X, S X * F (dl Xᶜ) = F S := by
    rw [apply_eq F S, ← sum_compl (fun X => S X * F (dl X))]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hS]
  unfold co
  simp only [mul_add]
  rw [Finset.sum_add_distrib, h1, ← apply_eq F S]
  ring

theorem apply_sepTab (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (Q : Set W) (c : W) :
    F (sepTab Q c) = ∑ X, if Q ⊆ X ∧ c ∉ X then co F X else 0 := by
  have h1 : (∑ X, if Q ⊆ X ∧ c ∉ X then co F X else 0) =
      (∑ X, if Q ⊆ X ∧ c ∉ X then F (dl X) else 0) + ∑ X, if Q ⊆ X ∧ c ∉ X then F (dl Xᶜ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases h : Q ⊆ X ∧ c ∉ X
    · rw [if_pos h, if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  have h2 : (∑ X, if Q ⊆ X ∧ c ∉ X then F (dl Xᶜ) else 0) =
      ∑ X : Set W, if Q ⊆ Xᶜ ∧ c ∉ Xᶜ then F (dl X) else 0 := by
    rw [← sum_compl (fun X : Set W => if Q ⊆ Xᶜ ∧ c ∉ Xᶜ then F (dl X) else 0)]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [compl_compl]
  rw [h1, h2, apply_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hc : c ∈ X
  · have hc' : c ∉ Xᶜ := fun h => h hc
    by_cases hq : Q ⊆ Xᶜ
    · simp [sepTab, hc, hq]
    · simp [sepTab, hc, hq]
  · have hc' : c ∈ Xᶜ := hc
    by_cases hq : Q ⊆ X
    · simp [sepTab, hc, hq]
    · simp [sepTab, hc, hq]

/-- A coefficient is 0 if the form is 0 on all `sepTab Q c`, `Q ⊇ X`, for one `c` outside `X`. -/
theorem co_eq_zero (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (c : W) (X : Set W) (hc : c ∉ X)
    (h : ∀ Q, X ⊆ Q → c ∉ Q → F (sepTab Q c) = 0) : co F X = 0 := by
  have key : ∀ n : ℕ, ∀ X : Set W, Xᶜ.ncard ≤ n → c ∉ X →
      (∀ Q, X ⊆ Q → c ∉ Q → F (sepTab Q c) = 0) → co F X = 0 := by
    intro n
    induction n with
    | zero =>
      intro X hn hc _
      exfalso
      have h0 : Xᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
      have h1 : c ∈ Xᶜ := hc
      rw [h0] at h1
      exact h1
    | succ n ih =>
      intro X hn hc h
      have h0 := h X subset_rfl hc
      rw [apply_sepTab, Fintype.sum_eq_single X] at h0
      · rwa [if_pos ⟨subset_rfl, hc⟩] at h0
      · intro Y hY
        by_cases hq : X ⊆ Y ∧ c ∉ Y
        · rw [if_pos hq]
          refine ih Y ?_ hq.2 fun Q hQ hcQ => h Q (hq.1.trans hQ) hcQ
          have h3 : Yᶜ ⊂ Xᶜ := by
            refine ⟨Set.compl_subset_compl.2 hq.1, fun h4 => hY ?_⟩
            exact Set.Subset.antisymm (Set.compl_subset_compl.1 h4) hq.1
          have h5 := Set.ncard_lt_ncard h3 (Set.toFinite _)
          omega
        · rw [if_neg hq]
  exact key _ X le_rfl hc h

/-- `Y` with `p` added or taken away. -/
def tog (p : W) (Y : Set W) : Set W := if p ∈ Y then Y \ {p} else insert p Y

theorem tog_tog (p : W) (Y : Set W) : tog p (tog p Y) = Y := by
  unfold tog
  by_cases h : p ∈ Y
  · rw [if_pos h, if_neg (fun h1 => h1.2 rfl)]
    exact Set.insert_sdiff_self_of_mem h
  · rw [if_neg h, if_pos (Set.mem_insert p Y)]
    exact Set.insert_sdiff_self_of_notMem h

theorem sum_pair (p : W) (g : Set W → ℝ) :
    ∑ Y, g Y = ∑ Y, if p ∈ Y then 0 else g Y + g (insert p Y) := by
  have h1 : ∑ Y, g Y = (∑ Y, if p ∈ Y then g Y else 0) + ∑ Y, if p ∈ Y then 0 else g Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : p ∈ Y
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  have h2 : (∑ Y, if p ∈ Y then g Y else 0) = ∑ Y, if p ∈ Y then 0 else g (insert p Y) := by
    have h3 := Equiv.sum_comp (Function.Involutive.toPerm (tog p) (tog_tog p))
      (fun Y : Set W => if p ∈ Y then g Y else 0)
    rw [← h3]
    refine Finset.sum_congr rfl fun Y _ => ?_
    show (if p ∈ tog p Y then g (tog p Y) else 0) = _
    by_cases h : p ∈ Y
    · have h4 : p ∉ tog p Y := by
        unfold tog
        rw [if_pos h]
        exact fun h1 => h1.2 rfl
      rw [if_neg h4, if_pos h]
    · have h5 : tog p Y = insert p Y := if_neg h
      rw [h5, if_pos (Set.mem_insert p Y), if_neg h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases h : p ∈ Y
  · rw [if_pos h, if_pos h, if_pos h, add_zero]
  · rw [if_neg h, if_neg h, if_neg h, add_comm]

/-- The same for the sum of two coefficients, with a further element `p` that is in none of the sets `Q`. -/
theorem co_pair (F : (Set W → ℝ) →ₗ[ℝ] ℝ) (c p : W) (hpc : p ≠ c) (X : Set W) (hc : c ∉ X) (hp : p ∉ X)
    (h : ∀ Q, X ⊆ Q → c ∉ Q → p ∉ Q → F (sepTab Q c) = 0) : co F X + co F (insert p X) = 0 := by
  have key : ∀ n : ℕ, ∀ X : Set W, Xᶜ.ncard ≤ n → c ∉ X → p ∉ X →
      (∀ Q, X ⊆ Q → c ∉ Q → p ∉ Q → F (sepTab Q c) = 0) → co F X + co F (insert p X) = 0 := by
    intro n
    induction n with
    | zero =>
      intro X hn hc _ _
      exfalso
      have h0 : Xᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
      have h1 : c ∈ Xᶜ := hc
      rw [h0] at h1
      exact h1
    | succ n ih =>
      intro X hn hc hp h
      have h0 := h X subset_rfl hc hp
      have ins : ∀ Y : Set W, p ∉ Y → ((X ⊆ insert p Y ∧ c ∉ insert p Y) ↔ (X ⊆ Y ∧ c ∉ Y)) := by
        intro Y _
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, fun h3 => h2 (Set.mem_insert_of_mem p h3)⟩
          rcases h1 hx with h4 | h4
          · rw [h4] at hx
            exact absurd hx hp
          · exact h4
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => Set.mem_insert_of_mem p (h1 hx), fun h3 => ?_⟩
          rcases h3 with h4 | h4
          · exact hpc h4.symm
          · exact h2 h4
      rw [apply_sepTab, sum_pair p, Fintype.sum_eq_single X] at h0
      · rwa [if_neg hp, if_pos ⟨subset_rfl, hc⟩, if_pos ((ins X hp).2 ⟨subset_rfl, hc⟩)] at h0
      · intro Y hY
        by_cases hpY : p ∈ Y
        · rw [if_pos hpY]
        · rw [if_neg hpY]
          by_cases hq : X ⊆ Y ∧ c ∉ Y
          · rw [if_pos hq, if_pos ((ins Y hpY).2 hq)]
            refine ih Y ?_ hq.2 hpY fun Q hQ hcQ hpQ => h Q (hq.1.trans hQ) hcQ hpQ
            have h3 : Yᶜ ⊂ Xᶜ := by
              refine ⟨Set.compl_subset_compl.2 hq.1, fun h4 => hY ?_⟩
              exact Set.Subset.antisymm (Set.compl_subset_compl.1 h4) hq.1
            have h5 := Set.ncard_lt_ncard h3 (Set.toFinite _)
            omega
          · rw [if_neg hq, if_neg (fun h1 => hq ((ins Y hpY).1 h1)), add_zero]
  exact key _ X le_rfl hc hp h

/-- The star with weight 1 on the elements of `Q` and weight `|Q| - 1` on `c`. -/
def starQ (Q : Set W) (c : W) : Set W → ℝ :=
  starTab (fun b => (if b ∈ Q then 1 else 0) + (if b = c then ((Q.ncard - 1 : ℕ) : ℝ) else 0))

theorem isRT_starQ (Q : Set W) (c : W) : IsRT (starQ Q c) := by
  refine isRT_starTab _ fun b => ?_
  refine add_nonneg ?_ ?_
  · split_ifs <;> norm_num
  · split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem sum_ind (Z : Set W) : (∑ b, if b ∈ Z then (1 : ℝ) else 0) = (Z.ncard : ℝ) := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

theorem wt_starQ (Q : Set W) (c : W) (X : Set W) :
    wt (fun b => (if b ∈ Q then 1 else 0) + (if b = c then ((Q.ncard - 1 : ℕ) : ℝ) else 0)) X =
      ((Q ∩ X).ncard : ℝ) + if c ∈ X then ((Q.ncard - 1 : ℕ) : ℝ) else 0 := by
  rw [wt_add]
  congr 1
  · rw [← sum_ind]
    unfold wt
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : b ∈ X <;> by_cases h2 : b ∈ Q <;> simp [h1, h2]
  · unfold wt
    rw [Fintype.sum_eq_single c]
    · simp
    · intro b hb
      simp [hb]

/-- `sepTab Q c` is a sum of Bell pairs minus a star. -/
theorem sepTab_eq (Q : Set W) (c : W) (hQ : Q.Nonempty) (hc : c ∉ Q) :
    sepTab Q c = (∑ q, if q ∈ Q then bell q c else 0) - starQ Q c := by
  ext X
  have hn : 1 ≤ Q.ncard := (Set.ncard_pos (Set.toFinite _)).2 hQ
  have h1 : (Q ∩ X).ncard + (Q ∩ Xᶜ).ncard = Q.ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard Q X (Set.toFinite _)
    rwa [Set.sdiff_eq] at h
  have h2 : ((Q ∩ X).ncard : ℝ) + ((Q ∩ Xᶜ).ncard : ℝ) = ((Q.ncard - 1 : ℕ) : ℝ) + 1 := by
    rw [← Nat.cast_add, h1, ← Nat.cast_succ]
    congr 1
    omega
  have hz : ∀ Z : Set W, Q ∩ Z = ∅ ↔ Q ⊆ Zᶜ := by
    intro Z
    constructor
    · intro h x hx hxZ
      have h3 : x ∈ Q ∩ Z := ⟨hx, hxZ⟩
      rw [h] at h3
      exact h3
    · intro h
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hxZ⟩
      exact h hx hxZ
  have hs : (∑ q, if q ∈ Q then bell q c else 0) X = if c ∈ X then ((Q ∩ Xᶜ).ncard : ℝ) else ((Q ∩ X).ncard : ℝ) := by
    rw [Finset.sum_apply]
    by_cases hcX : c ∈ X
    · rw [if_pos hcX, ← sum_ind]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h3 : q ∈ Q <;> by_cases h4 : q ∈ X <;> simp [bell, hcX, h3, h4]
    · rw [if_neg hcX, ← sum_ind]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h3 : q ∈ Q <;> by_cases h4 : q ∈ X <;> simp [bell, hcX, h3, h4]
  rw [Pi.sub_apply, hs]
  unfold starQ starTab
  rw [wt_starQ, wt_starQ]
  have zero_or : ∀ n : ℕ, n = 0 ∨ (1 : ℝ) ≤ (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  have hm : (0 : ℝ) ≤ ((Q.ncard - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hcX : c ∈ X
  · have hcX' : c ∉ Xᶜ := fun h => h hcX
    rw [if_pos hcX, if_pos hcX, if_neg hcX', add_zero]
    rcases zero_or (Q ∩ X).ncard with h3 | h3
    · have h4 : Q ⊆ Xᶜ := (hz X).1 ((Set.ncard_eq_zero (Set.toFinite _)).1 h3)
      have h5 : sepTab Q c X = 1 := if_pos (Or.inr ⟨h4, hcX⟩)
      rw [h3, Nat.cast_zero, zero_add] at h2 ⊢
      rw [h5, min_eq_left (by linarith)]
      linarith
    · have h5 : sepTab Q c X = 0 := by
        refine if_neg ?_
        rintro (⟨_, h6⟩ | ⟨h6, _⟩)
        · exact h6 hcX
        · rw [(Set.ncard_eq_zero (Set.toFinite _)).2 ((hz X).2 h6)] at h3
          norm_num at h3
      rw [h5, min_eq_right (by linarith), sub_self]
  · have hcX' : c ∈ Xᶜ := hcX
    rw [if_neg hcX, if_neg hcX, if_pos hcX', add_zero]
    rcases zero_or (Q ∩ Xᶜ).ncard with h3 | h3
    · have h4 : Q ⊆ X := by
        have h := (hz Xᶜ).1 ((Set.ncard_eq_zero (Set.toFinite _)).1 h3)
        rwa [compl_compl] at h
      have h5 : sepTab Q c X = 1 := if_pos (Or.inl ⟨h4, hcX⟩)
      rw [h3, Nat.cast_zero] at h2 ⊢
      rw [h5, zero_add, min_eq_right (by linarith)]
      linarith
    · have h5 : sepTab Q c X = 0 := by
        refine if_neg ?_
        rintro (⟨h6, _⟩ | ⟨_, h6⟩)
        · have h7 : Q ∩ Xᶜ = ∅ := (hz Xᶜ).2 (by rwa [compl_compl])
          rw [(Set.ncard_eq_zero (Set.toFinite _)).2 h7] at h3
          norm_num at h3
        · exact hcX h6
      rw [h5, min_eq_left (by linarith), sub_self]

theorem bell_grouped {W' : Type*} (φ : W → W') (x y : W) : grouped φ (bell x y) = bell (φ x) (φ y) := by
  ext Y
  exact if_congr Iff.rfl rfl rfl

end forms

/-- Duality: a vector on which all linear forms vanish that vanish on the `v i` is in the span of the `v i`. -/
theorem mem_span_of_dual {ι M : Type*} [AddCommGroup M] [Module ℝ M] (v : ι → M) (x : M)
    (h : ∀ f : M →ₗ[ℝ] ℝ, (∀ i, f (v i) = 0) → f x = 0) : x ∈ Submodule.span ℝ (Set.range v) := by
  by_contra hx
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine hf (h f fun i => ?_)
  have h1 : f (v i) ∈ (Submodule.span ℝ (Set.range v)).map f :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  rw [hp] at h1
  exact (Submodule.mem_bot ℝ).1 h1

end BulkEntropy
