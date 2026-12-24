import EntContr

/-!
# The toric inequalities, and the theorem without hypothesis

The inequalities (4) of Czech, Shuai, Wang and Zhang (arXiv:2309.15145), for `m = 2a+1`, `n = 2k+1`:
`∑ S(A_i⁺ B_j⁻) ≥ ∑ S(A_i⁻ B_j⁻) + S(A)`, `A_i⁺` the arc of length `a+1`, `A_i⁻` and `B_j⁻` the arcs of length `a` and `k`.
The inequalities and the contraction map are theirs: one marked vertex in each component that does not wrap the torus, and a parity bit. Which
vertex is marked is free (Supplement C there, and arXiv:2501.17222, Section 3.2); the first one in a fixed order, as here, is the choice in
Section 3.1 of arXiv:2501.17222. The published proofs that we have read count loops; here the
condition is checked with linear equations. For a set `s` of cells `(j, i)` let `KK s` be the
space of the functions `g` on the torus of cells with `g(j, i+1) + g(j, i) = 0` for `(j, i) ∉ s` (`rowF`) and
`g(j+k+1, i+a+1) + g(j+k, i+a+1) = 0` for `(j, i) ∈ s` (`colF`). The map sends `s` to the set of the leading positions of `KK s`, and the
last bit is a parity. That this is the same map is not proved in Lean, and nothing below uses it.
The map is a contraction because `∑ rowF f * colF g = ∑ colF f * rowF g` (`sympl`): on the functions that obey all equations
except the one of the cell `l`, the two forms `rowF l`, `colF l` are proportional.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

/-! ## Leading positions -/

section lead
variable {v : Type*} (e : v → ℕ)

/-- The leading positions of the functions in `K`. -/
def lead (K : Set (v → ℝ)) : Set v := {x | ∃ g, g ∈ K ∧ g x ≠ 0 ∧ ∀ u, e u < e x → g u = 0}

theorem lead_mono {K K' : Set (v → ℝ)} (h : K ⊆ K') : lead e K ⊆ lead e K' := by
  rintro x ⟨g, hg, h1⟩
  exact ⟨g, h hg, h1⟩

theorem lead_supp (T : Set v) (K : Set (v → ℝ)) (hK : ∀ g, g ∈ K ↔ ∀ x, x ∉ T → g x = 0) : lead e K = T := by
  ext x
  constructor
  · rintro ⟨g, hg, h1, _⟩
    by_contra hx
    exact h1 ((hK g).1 hg x hx)
  · intro hx
    refine ⟨fun u => if u = x then 1 else 0, (hK _).2 fun y hy => if_neg fun h => hy (by rw [h]; exact hx), ?_,
      fun u hu => if_neg fun h => ?_⟩
    · show (if x = x then (1 : ℝ) else 0) ≠ 0
      rw [if_pos rfl]
      exact one_ne_zero
    · rw [h] at hu
      exact lt_irrefl _ hu

/-- One more linear equation removes at most one leading position. -/
theorem lead_drop (he : Function.Injective e) {K0 K : Set (v → ℝ)}
    (h0 : ∀ g1, g1 ∈ K0 → ∀ g2, g2 ∈ K0 → ∀ c : ℝ, g1 - c • g2 ∈ K0) (r : (v → ℝ) →ₗ[ℝ] ℝ)
    (hK : ∀ g, g ∈ K ↔ g ∈ K0 ∧ r g = 0) :
    lead e K = lead e K0 ∨ ∃ x, x ∉ lead e K ∧ lead e K0 = insert x (lead e K) := by
  have lt : ∀ x1 x2, x1 ∈ lead e K0 → x2 ∈ lead e K0 → x1 ∉ lead e K → x2 ∉ lead e K → ¬ e x1 < e x2 := by
    rintro x1 x2 ⟨g1, hg1, a1, b1⟩ ⟨g2, hg2, a2, b2⟩ n1 n2 hlt
    have r2 : r g2 ≠ 0 := fun h => n2 ⟨g2, (hK _).2 ⟨hg2, h⟩, a2, b2⟩
    apply n1
    refine ⟨g1 - (r g1 / r g2) • g2, (hK _).2 ⟨h0 _ hg1 _ hg2 _, ?_⟩, ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ r2, sub_self]
    · have h5 := b2 x1 hlt
      simp only [Pi.sub_apply, Pi.smul_apply, h5, smul_zero, sub_zero]
      exact a1
    · intro u hu
      simp only [Pi.sub_apply, Pi.smul_apply, b1 u hu, b2 u (hu.trans hlt), smul_zero, sub_zero]
  have sub : lead e K ⊆ lead e K0 := lead_mono e fun g hg => ((hK g).1 hg).1
  by_cases h : lead e K0 ⊆ lead e K
  · left
    exact Set.Subset.antisymm sub h
  · right
    obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 h
    refine ⟨x, hxn, ?_⟩
    ext y
    constructor
    · intro hy
      by_cases hyn : y ∈ lead e K
      · exact Or.inr hyn
      · left
        rcases lt_trichotomy (e y) (e x) with h1 | h1 | h1
        · exact absurd h1 (lt y x hy hx hyn hxn)
        · exact he h1
        · exact absurd h1 (lt x y hx hy hxn hyn)
    · rintro (h1 | h1)
      · rw [h1]
        exact hx
      · exact sub h1

/-- Two spaces cut out of `K0` by proportional forms: their sets of leading positions are equal, or differ by one element. -/
theorem lead_step (he : Function.Injective e) {K0 K K' : Set (v → ℝ)}
    (h0 : ∀ g1, g1 ∈ K0 → ∀ g2, g2 ∈ K0 → ∀ c : ℝ, g1 - c • g2 ∈ K0) (r c : (v → ℝ) →ₗ[ℝ] ℝ)
    (hrc : ∀ f, f ∈ K0 → ∀ g, g ∈ K0 → r f * c g = c f * r g)
    (hK : ∀ g, g ∈ K ↔ g ∈ K0 ∧ r g = 0) (hK' : ∀ g, g ∈ K' ↔ g ∈ K0 ∧ c g = 0) :
    lead e K = lead e K' ∨ (∃ x, x ∉ lead e K ∧ lead e K' = insert x (lead e K)) ∨
      ∃ x, x ∉ lead e K' ∧ lead e K = insert x (lead e K') := by
  by_cases hr : ∀ g, g ∈ K0 → r g = 0
  · have e1 : K = K0 := by
      ext g
      rw [hK]
      exact ⟨fun h => h.1, fun h => ⟨h, hr g h⟩⟩
    rw [e1]
    rcases lead_drop e he h0 c hK' with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  by_cases hc : ∀ g, g ∈ K0 → c g = 0
  · have e1 : K' = K0 := by
      ext g
      rw [hK']
      exact ⟨fun h => h.1, fun h => ⟨h, hc g h⟩⟩
    rw [e1]
    rcases lead_drop e he h0 r hK with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  left
  obtain ⟨g1, h1, r1⟩ : ∃ g, g ∈ K0 ∧ r g ≠ 0 := by
    by_contra h
    exact hr fun g hg => by_contra fun h2 => h ⟨g, hg, h2⟩
  obtain ⟨g2, h2, c2⟩ : ∃ g, g ∈ K0 ∧ c g ≠ 0 := by
    by_contra h
    exact hc fun g hg => by_contra fun h2 => h ⟨g, hg, h2⟩
  have e1 : K = K' := by
    ext g
    rw [hK, hK']
    constructor
    · rintro ⟨hg, h3⟩
      refine ⟨hg, ?_⟩
      have h4 := hrc g hg g1 h1
      rw [h3, zero_mul] at h4
      rcases mul_eq_zero.1 h4.symm with h5 | h5
      · exact h5
      · exact absurd h5 r1
    · rintro ⟨hg, h3⟩
      refine ⟨hg, ?_⟩
      have h4 := hrc g hg g2 h2
      rw [h3, zero_mul] at h4
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact h5
      · exact absurd h5 c2
  rw [e1]

end lead

/-! ## The two families of equations -/

section grid

/-- The cells `(j, i)` of the torus. -/
abbrev Cell (a k : ℕ) := ZMod (2 * k + 1) × ZMod (2 * a + 1)

variable {a k : ℕ}

theorem two_add_one_zero (n : ℕ) : (n : ZMod (2 * n + 1)) + n + 1 = 0 := by
  have h := ZMod.natCast_self (2 * n + 1)
  push_cast at h
  linear_combination h

/-- `g(j, i+1) + g(j, i)`. -/
def rowF (v : Cell a k) : (Cell a k → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (v + ((0, 1) : Cell a k)) : (Cell a k → ℝ) →ₗ[ℝ] ℝ) +
    (LinearMap.proj (v + ((0, 0) : Cell a k)) : (Cell a k → ℝ) →ₗ[ℝ] ℝ)

/-- `g(j+k+1, i+a+1) + g(j+k, i+a+1)`. -/
def colF (v : Cell a k) : (Cell a k → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (v + (((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1) : Cell a k)) : (Cell a k → ℝ) →ₗ[ℝ] ℝ) +
    (LinearMap.proj (v + (((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1) : Cell a k)) : (Cell a k → ℝ) →ₗ[ℝ] ℝ)

theorem rowF_apply (v : Cell a k) (g : Cell a k → ℝ) :
    rowF v g = g (v + ((0, 1) : Cell a k)) + g (v + ((0, 0) : Cell a k)) := rfl

theorem colF_apply (v : Cell a k) (g : Cell a k → ℝ) :
    colF v g = g (v + (((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1) : Cell a k)) +
      g (v + (((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1) : Cell a k)) := rfl

theorem sum_shift (f g : Cell a k → ℝ) (p q p' q' : Cell a k) (h : q - p = q' - p') :
    ∑ v, f (v + p) * g (v + q) = ∑ v, f (v + p') * g (v + q') := by
  have key : ∀ p q : Cell a k, ∑ v, f (v + p) * g (v + q) = ∑ v, f v * g (v + (q - p)) := by
    intro p q
    have h1 := Equiv.sum_comp (Equiv.addRight p) (fun v => f v * g (v + (q - p)))
    rw [← h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    show _ = f (v + p) * g (v + p + (q - p))
    rw [show v + p + (q - p) = v + q by abel]
  rw [key p q, key p' q', h]

/-- The symmetry behind the contraction. -/
theorem sympl (f g : Cell a k → ℝ) : ∑ v, rowF v f * colF v g = ∑ v, colF v f * rowF v g := by
  have hk := two_add_one_zero k
  have ha := two_add_one_zero a
  have s1 := sum_shift f g ((0, 0) : Cell a k) ((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1)
    ((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1) (0, 1)
    (Prod.ext (by show (k : ZMod (2 * k + 1)) - 0 = 0 - ((k : ZMod (2 * k + 1)) + 1); linear_combination hk)
      (by show ((a : ZMod (2 * a + 1)) + 1) - 0 = 1 - ((a : ZMod (2 * a + 1)) + 1); linear_combination ha))
  have s2 := sum_shift f g ((0, 1) : Cell a k) ((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1)
    ((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1) (0, 0)
    (Prod.ext (by show (k : ZMod (2 * k + 1)) - 0 = 0 - ((k : ZMod (2 * k + 1)) + 1); linear_combination hk)
      (by show ((a : ZMod (2 * a + 1)) + 1) - 1 = 0 - ((a : ZMod (2 * a + 1)) + 1); linear_combination ha))
  have s3 := sum_shift f g ((0, 0) : Cell a k) ((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1)
    ((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1) (0, 1)
    (Prod.ext (by show ((k : ZMod (2 * k + 1)) + 1) - 0 = 0 - (k : ZMod (2 * k + 1)); linear_combination hk)
      (by show ((a : ZMod (2 * a + 1)) + 1) - 0 = 1 - ((a : ZMod (2 * a + 1)) + 1); linear_combination ha))
  have s4 := sum_shift f g ((0, 1) : Cell a k) ((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1)
    ((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1) (0, 0)
    (Prod.ext (by show ((k : ZMod (2 * k + 1)) + 1) - 0 = 0 - (k : ZMod (2 * k + 1)); linear_combination hk)
      (by show ((a : ZMod (2 * a + 1)) + 1) - 1 = 0 - ((a : ZMod (2 * a + 1)) + 1); linear_combination ha))
  simp only [rowF_apply, colF_apply, add_mul, mul_add, Finset.sum_add_distrib]
  linarith

/-- The equation of the cell `v`. -/
def con (s : Set (Cell a k)) (v : Cell a k) : (Cell a k → ℝ) →ₗ[ℝ] ℝ := if v ∈ s then colF v else rowF v

/-- The functions that obey all equations. -/
def KK (s : Set (Cell a k)) : Set (Cell a k → ℝ) := {g | ∀ v, con s v g = 0}

theorem mem_KK (s : Set (Cell a k)) (g : Cell a k → ℝ) : g ∈ KK s ↔ ∀ v, con s v g = 0 := Iff.rfl

theorem con_in {s : Set (Cell a k)} {v : Cell a k} (h : v ∈ s) : con s v = colF v := by
  exact if_pos h

theorem con_out {s : Set (Cell a k)} {v : Cell a k} (h : v ∉ s) : con s v = rowF v := by
  exact if_neg h

/-- An injective numbering of the cells. -/
def enc (v : Cell a k) : ℕ := (Fintype.equivFin (Cell a k) v : ℕ)

theorem enc_inj : Function.Injective (enc : Cell a k → ℕ) := by
  intro x y h
  exact (Fintype.equivFin (Cell a k)).injective (Fin.ext h)

/-- The leading positions of `KK s`. -/
def MM (s : Set (Cell a k)) : Set (Cell a k) := lead enc (KK s)

theorem MM_step (s : Set (Cell a k)) (l : Cell a k) (hl : l ∉ s) :
    MM s = MM (insert l s) ∨ (∃ x, x ∉ MM s ∧ MM (insert l s) = insert x (MM s)) ∨
      ∃ x, x ∉ MM (insert l s) ∧ MM s = insert x (MM (insert l s)) := by
  have hins : ∀ v, v ≠ l → con (insert l s) v = con s v := by
    intro v hv
    by_cases h : v ∈ s
    · rw [con_in h, con_in (Set.mem_insert_of_mem l h)]
    · rw [con_out h, con_out]
      rintro (h2 | h2)
      · exact hv h2
      · exact h h2
  refine lead_step enc enc_inj (K0 := {g | ∀ v, v ≠ l → con s v g = 0}) ?_ (rowF l) (colF l) ?_ ?_ ?_
  · intro g1 h1 g2 h2 c v hv
    rw [map_sub, map_smul, h1 v hv, h2 v hv, smul_zero, sub_zero]
  · intro f hf g hg
    have h1 := sympl f g
    have h2 : ∑ v, (rowF v f * colF v g - colF v f * rowF v g) = rowF l f * colF l g - colF l f * rowF l g := by
      refine Fintype.sum_eq_single l fun v hv => ?_
      have a1 := hf v hv
      have a2 := hg v hv
      by_cases h : v ∈ s
      · rw [con_in h] at a1 a2
        rw [a1, a2]
        ring
      · rw [con_out h] at a1 a2
        rw [a1, a2]
        ring
    rw [Finset.sum_sub_distrib] at h2
    linarith
  · intro g
    constructor
    · intro h
      refine ⟨fun v _ => h v, ?_⟩
      rw [← con_out hl]
      exact h l
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v = l
      · rw [hv, con_out hl]
        exact h2
      · exact h1 v hv
  · intro g
    constructor
    · intro h
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [← hins v hv]
        exact h v
      · rw [← con_in (Set.mem_insert l s)]
        exact h l
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v = l
      · rw [hv, con_in (Set.mem_insert l s)]
        exact h2
      · rw [hins v hv]
        exact h1 v hv

/-- The contraction map; `none` is the bit of the region `A`. -/
def fT (s : Set (Cell a k)) : Set (Option (Cell a k)) :=
  {r | (r = none ∧ Odd (s.ncard + (MM s).ncard)) ∨ ∃ v, v ∈ MM s ∧ r = some v}

theorem none_mem_fT (s : Set (Cell a k)) : none ∈ fT s ↔ Odd (s.ncard + (MM s).ncard) := by
  simp [fT]

theorem some_mem_fT (s : Set (Cell a k)) (v : Cell a k) : some v ∈ fT s ↔ v ∈ MM s := by
  constructor
  · rintro (⟨h, _⟩ | ⟨w, hw, h⟩)
    · exact absurd h (Option.some_ne_none v)
    · rw [Option.some.inj h]
      exact hw
  · intro h
    exact Or.inr ⟨v, h, rfl⟩

theorem hd_insert_le {p : Type*} [Fintype p] (s : Set p) (x : p) : hd s (insert x s) ≤ 1 := by
  unfold hd
  rw [Fintype.sum_eq_single x]
  · split_ifs <;> norm_num
  · intro y hy
    refine if_pos ?_
    rw [Set.mem_insert_iff]
    exact ⟨Or.inr, fun h => h.resolve_left hy⟩

theorem fT_step (s : Set (Cell a k)) (l : Cell a k) : hd (fT s) (fT (insert l s)) ≤ 1 := by
  by_cases hl : l ∈ s
  · rw [Set.insert_eq_of_mem hl, hd_self]
    exact zero_le_one
  have hN : (insert l s).ncard = s.ncard + 1 := Set.ncard_insert_of_notMem hl (Set.toFinite _)
  have h1 : hd (fT s) (fT (insert l s)) =
      (if (Odd (s.ncard + (MM s).ncard) ↔ Odd ((insert l s).ncard + (MM (insert l s)).ncard)) then 0 else 1) +
        hd (MM s) (MM (insert l s)) := by
    unfold hd
    rw [Fintype.sum_option]
    congr 1
    · exact if_congr (iff_congr (none_mem_fT s) (none_mem_fT _)) rfl rfl
    · exact Finset.sum_congr rfl fun v _ => if_congr (iff_congr (some_mem_fT s v) (some_mem_fT _ v)) rfl rfl
  rw [h1, hN]
  rcases MM_step s l hl with h | ⟨x, hx, h⟩ | ⟨x, hx, h⟩
  · rw [← h, hd_self, add_zero]
    split_ifs <;> norm_num
  · have h2 : (MM (insert l s)).ncard = (MM s).ncard + 1 := by
      rw [h]
      exact Set.ncard_insert_of_notMem hx (Set.toFinite _)
    rw [if_pos (by rw [h2, Nat.odd_iff, Nat.odd_iff]; omega), zero_add, h]
    exact hd_insert_le _ _
  · have h2 : (MM s).ncard = (MM (insert l s)).ncard + 1 := by
      rw [h]
      exact Set.ncard_insert_of_notMem hx (Set.toFinite _)
    rw [if_pos (by rw [h2, Nat.odd_iff, Nat.odd_iff]; omega), zero_add, hd_comm, h]
    exact hd_insert_le _ _

/-! ## The labels -/

/-- The arc `{i, i+1, …, i+a}` of length `a + 1` in the cycle of length `2a+1`. -/
def arcS (a : ℕ) (i : ZMod (2 * a + 1)) : Set (ZMod (2 * a + 1)) := {x | (x - i).val < a + 1}

theorem mem_arcS (i x : ZMod (2 * a + 1)) : x ∈ arcS a i ↔ (x - i).val < a + 1 := Iff.rfl

theorem val_shift (n : ℕ) (x : ZMod (2 * n + 1)) (c : ℕ) (hc : c ≤ 2 * n) :
    (x + c).val = if x.val + c < 2 * n + 1 then x.val + c else x.val + c - (2 * n + 1) := by
  have hcv : ((c : ℕ) : ZMod (2 * n + 1)).val = c := ZMod.val_cast_of_lt (by omega)
  split_ifs with h
  · rw [ZMod.val_add_of_lt (by rw [hcv]; exact h), hcv]
  · have h1 := ZMod.val_add_val_of_le (a := x) (b := (c : ZMod (2 * n + 1))) (by rw [hcv]; omega)
    rw [hcv] at h1
    omega

/-- A function on an odd cycle that changes its sign at each step is 0. -/
theorem alt_zero (n : ℕ) (h : ZMod (2 * n + 1) → ℝ) (hh : ∀ x, h (x + 1) + h x = 0) (x : ZMod (2 * n + 1)) : h x = 0 := by
  have it : ∀ m : ℕ, h (x + m) = (-1) ^ m * h x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hh (x + m)
      rw [Nat.cast_succ, ← add_assoc, pow_succ]
      rw [ih] at h1
      linarith
  have h1 := it (2 * n + 1)
  rw [ZMod.natCast_self, add_zero, Odd.neg_one_pow ⟨n, rfl⟩] at h1
  linarith

/-- The long arc and the opposite short arc are complements. -/
theorem arcS_iff (p i : ZMod (2 * a + 1)) : p ∈ arcS a i ↔ p ∉ arc a (i + ((a : ZMod (2 * a + 1)) + 1)) := by
  have ha := two_add_one_zero a
  have h1 : p - (i + ((a : ZMod (2 * a + 1)) + 1)) = (p - i) + (a : ZMod (2 * a + 1)) := by
    linear_combination -ha
  have h2 := val_shift a (p - i) a (by omega)
  have h3 := ZMod.val_lt (p - i)
  rw [mem_arcS, mem_arc, h1, h2]
  split_ifs <;> omega

theorem arc_next (p i : ZMod (2 * a + 1)) (h : p ∉ arcS a i) : p ∉ arc a i ∧ p ∉ arc a (i + 1) := by
  rw [mem_arcS] at h
  have h3 := ZMod.val_lt (p - i)
  have h4 : ((1 : ℕ) : ZMod (2 * a + 1)).val = 1 := ZMod.val_cast_of_lt (by omega)
  have h5 : (p - (i + 1)).val = (p - i).val - 1 := by
    have h6 : p - (i + 1) = (p - i) - ((1 : ℕ) : ZMod (2 * a + 1)) := by
      rw [Nat.cast_one]
      ring
    rw [h6, ZMod.val_sub (by rw [h4]; omega), h4]
  rw [mem_arc, mem_arc, h5]
  omega

theorem KK_A (p : ZMod (2 * a + 1)) (g : Cell a k → ℝ) :
    g ∈ KK {l : Cell a k | p ∈ arcS a l.2} ↔ ∀ v, v ∉ {v : Cell a k | p ∈ arc a v.2} → g v = 0 := by
  have ha := two_add_one_zero a
  constructor
  · rintro h ⟨j, i⟩ hv
    refine alt_zero k (fun j => g (j, i)) (fun j' => ?_) j
    have h1 : ((j' - k, i - (a + 1)) : Cell a k) ∈ {l : Cell a k | p ∈ arcS a l.2} := by
      show p ∈ arcS a (i - (a + 1))
      rw [arcS_iff, sub_add_cancel]
      exact hv
    have h2 := h (j' - k, i - (a + 1))
    rw [con_in h1, colF_apply] at h2
    have e1 : ((j' - k, i - (a + 1)) : Cell a k) + ((k : ZMod (2 * k + 1)) + 1, (a : ZMod (2 * a + 1)) + 1) = (j' + 1, i) :=
      Prod.ext (by show j' - k + ((k : ZMod (2 * k + 1)) + 1) = j' + 1; ring)
        (by show i - ((a : ZMod (2 * a + 1)) + 1) + ((a : ZMod (2 * a + 1)) + 1) = i; ring)
    have e2 : ((j' - k, i - (a + 1)) : Cell a k) + ((k : ZMod (2 * k + 1)), (a : ZMod (2 * a + 1)) + 1) = (j', i) :=
      Prod.ext (by show j' - k + (k : ZMod (2 * k + 1)) = j'; ring)
        (by show i - ((a : ZMod (2 * a + 1)) + 1) + ((a : ZMod (2 * a + 1)) + 1) = i; ring)
    rw [e1, e2] at h2
    exact h2
  · intro h v
    by_cases hv : v ∈ {l : Cell a k | p ∈ arcS a l.2}
    · have h1 : p ∉ arc a (v.2 + ((a : ZMod (2 * a + 1)) + 1)) := (arcS_iff p v.2).1 hv
      rw [con_in hv, colF_apply, h _ h1, h _ h1, add_zero]
    · obtain ⟨h1, h2⟩ := arc_next p v.2 hv
      have h3 : p ∉ arc a (v.2 + 0) := by
        rw [add_zero]
        exact h1
      rw [con_out hv, rowF_apply, h _ h2, h _ h3, add_zero]

theorem KK_E (q : ZMod (2 * k + 1)) (g : Cell a k → ℝ) :
    g ∈ KK {l : Cell a k | q ∈ arc k l.1} ↔ ∀ v, v ∉ {l : Cell a k | q ∈ arc k l.1} → g v = 0 := by
  have hk := two_add_one_zero k
  constructor
  · rintro h ⟨j, i⟩ hv
    refine alt_zero a (fun i => g (j, i)) (fun i' => ?_) i
    have h2 := h (j, i')
    rw [con_out (show ((j, i') : Cell a k) ∉ {l : Cell a k | q ∈ arc k l.1} from hv), rowF_apply] at h2
    have e1 : ((j, i') : Cell a k) + (0, 1) = (j, i' + 1) := Prod.ext (add_zero j) rfl
    have e2 : ((j, i') : Cell a k) + (0, 0) = (j, i') := Prod.ext (add_zero j) (add_zero i')
    rw [e1, e2] at h2
    exact h2
  · intro h v
    by_cases hv : v ∈ {l : Cell a k | q ∈ arc k l.1}
    · have hv' : (q - v.1).val < k := hv
      have h1 : q ∉ arc k (v.1 + ((k : ZMod (2 * k + 1)) + 1)) := by
        have e1 : q - (v.1 + ((k : ZMod (2 * k + 1)) + 1)) = (q - v.1) + (k : ZMod (2 * k + 1)) := by
          linear_combination -hk
        rw [mem_arc, e1, val_shift k _ k (by omega)]
        split_ifs <;> omega
      have h2 : q ∉ arc k (v.1 + (k : ZMod (2 * k + 1))) := by
        have e1 : q - (v.1 + (k : ZMod (2 * k + 1))) = (q - v.1) + ((k + 1 : ℕ) : ZMod (2 * k + 1)) := by
          push_cast
          linear_combination -hk
        rw [mem_arc, e1, val_shift k _ (k + 1) (by omega)]
        split_ifs <;> omega
      rw [con_in hv, colF_apply, h _ h1, h _ h2, add_zero]
    · have h3 : q ∉ arc k (v.1 + 0) := by
        rw [add_zero]
        exact hv
      rw [con_out hv, rowF_apply, h _ h3, h _ h3, add_zero]

theorem MM_A (p : ZMod (2 * a + 1)) : MM {l : Cell a k | p ∈ arcS a l.2} = {v : Cell a k | p ∈ arc a v.2} := by
  exact lead_supp enc _ _ (KK_A p)

theorem MM_E (q : ZMod (2 * k + 1)) : MM {l : Cell a k | q ∈ arc k l.1} = {l : Cell a k | q ∈ arc k l.1} := by
  exact lead_supp enc _ _ (KK_E q)

theorem odd_A (p : ZMod (2 * a + 1)) :
    Odd ({l : Cell a k | p ∈ arcS a l.2}.ncard + {v : Cell a k | p ∈ arc a v.2}.ncard) := by
  have h1 : (fun v : Cell a k => v + (0, (a : ZMod (2 * a + 1)) + 1)) '' {l : Cell a k | p ∈ arcS a l.2} =
      {v : Cell a k | p ∈ arc a v.2}ᶜ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (arcS_iff p v.2).1 hv
    · intro hw
      refine ⟨w - (0, (a : ZMod (2 * a + 1)) + 1), ?_, sub_add_cancel _ _⟩
      show p ∈ arcS a (w.2 - ((a : ZMod (2 * a + 1)) + 1))
      rw [arcS_iff, sub_add_cancel]
      exact hw
  have h2 := Set.ncard_image_of_injective {l : Cell a k | p ∈ arcS a l.2}
    (add_left_injective ((0, (a : ZMod (2 * a + 1)) + 1) : Cell a k))
  rw [h1] at h2
  have h3 := Set.ncard_add_ncard_compl {v : Cell a k | p ∈ arc a v.2} (Set.toFinite _) (Set.toFinite _)
  rw [← h2, add_comm, h3, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
  exact Odd.mul ⟨k, rfl⟩ ⟨a, rfl⟩

/-- The left hand regions `A_i⁺ B_j⁻`. -/
def XX (l : Cell a k) : Set (ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) := glue (arcS a l.2) (arc k l.1)

/-- The right hand regions `A_i⁻ B_j⁻` and `A`. -/
def YY (r : Option (Cell a k)) : Set (ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) :=
  match r with
  | none => glue Set.univ ∅
  | some l => glue (arc a l.2) (arc k l.1)

theorem fT_label (b : ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) (r : Option (Cell a k)) :
    r ∈ fT {l | b ∈ XX l} ↔ b ∈ YY r := by
  rcases b with p | q
  · have e : {l : Cell a k | (Sum.inl p : ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) ∈ XX l} = {l : Cell a k | p ∈ arcS a l.2} := by
      ext l
      exact inl_mem_glue _ _ _
    rw [e]
    rcases r with _ | v
    · rw [none_mem_fT, MM_A]
      exact iff_of_true (odd_A p) ((inl_mem_glue _ _ _).2 trivial)
    · rw [some_mem_fT, MM_A]
      exact (inl_mem_glue (arc a v.2) (arc k v.1) p).symm
  · have e : {l : Cell a k | (Sum.inr q : ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) ∈ XX l} = {l : Cell a k | q ∈ arc k l.1} := by
      ext l
      exact inr_mem_glue _ _ _
    rw [e]
    rcases r with _ | v
    · rw [none_mem_fT, MM_E]
      refine iff_of_false ?_ (fun h => (inr_mem_glue _ _ _).1 h)
      rw [Nat.odd_iff]
      omega
    · rw [some_mem_fT, MM_E]
      exact (inr_mem_glue (arc a v.2) (arc k v.1) q).symm

/-- **The toric inequalities** of type `(2a+1, 2k+1)` for tables of minimal cuts. -/
theorem toric_general (a k : ℕ) (R : Set (ZMod (2 * a + 1) ⊕ ZMod (2 * k + 1)) → ℝ) (hR : IsRT R) :
    (∑ j, ∑ i, R (glue (arc a i) (arc k j))) + R (glue Set.univ ∅) ≤ ∑ j, ∑ i, R (glue (arcS a i) (arc k j)) := by
  have h1 := contraction XX YY fT (hd_of_steps fT fT_step) fT_label R hR
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [add_comm]
  exact h1

end grid

/-! ## Type `(3, 2k+1)`, and the theorem -/

/-- The three labels as elements of `ZMod 3`. -/
def c3m (i : Fin 3) : ZMod (2 * 1 + 1) := ((i : ℕ) : ZMod (2 * 1 + 1))

theorem c3m_bij : Function.Bijective c3m := by
  decide +kernel

theorem c3m_pair : ∀ i x : Fin 3, (c3m x - c3m i).val < 1 + 1 ↔ x = i ∨ x = i + 1 := by
  decide +kernel

theorem c3m_single : ∀ i x : Fin 3, (c3m x - c3m i).val < 1 ↔ x = i := by
  decide +kernel

/-- The toric form of type `(3, 2k+1)` is nonnegative on tables of minimal cuts. -/
theorem toric_nonneg (k : ℕ) (R : Set (Fin 3 ⊕ ZMod (2 * k + 1)) → ℝ) (hR : IsRT R) : 0 ≤ toric k R := by
  have h := toric_general 1 k (grouped (Sum.map c3m id) R) (hR.group _)
  have s1 : ∀ i, c3m ⁻¹' (arcS 1 (c3m i)) = {i, i + 1} := by
    intro i
    ext x
    exact c3m_pair i x
  have s2 : ∀ i, c3m ⁻¹' (arc 1 (c3m i)) = {i} := by
    intro i
    ext x
    exact c3m_single i x
  have r : ∀ F : ZMod (2 * 1 + 1) → ℝ, ∑ i, F i = ∑ i : Fin 3, F (c3m i) := fun F => (c3m_bij.sum_comp F).symm
  have e1 : ∀ j, ∑ i, grouped (Sum.map c3m id) R (glue (arc 1 i) (arc k j)) = ∑ i : Fin 3, R (glue {i} (arc k j)) := by
    intro j
    rw [r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grouped_apply, preimage_map_glue, s2, Set.preimage_id]
  have e2 : ∀ j, ∑ i, grouped (Sum.map c3m id) R (glue (arcS 1 i) (arc k j)) = ∑ i : Fin 3, R (glue {i, i + 1} (arc k j)) := by
    intro j
    rw [r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grouped_apply, preimage_map_glue, s1, Set.preimage_id]
  have e3 : grouped (Sum.map c3m id) R (glue Set.univ ∅) = R (glue Set.univ ∅) := by
    rw [grouped_apply, preimage_map_glue, Set.preimage_univ, Set.preimage_empty]
  simp only [e1, e2, e3] at h
  unfold toric
  simp only [Finset.sum_sub_distrib]
  linarith

/-- **Conjecture 2 of Akers, Hernandez-Cuenca and Rath, for tables, is false for every `n ≥ 5`.** There are a table `S` on `n + 2` bulk
sites (with strong subadditivity, a finite sum of GHZ tables, Bell pairs and stars) and a weighted graph on the sites and the `n + 1` labels
(`n` parties and the purifier) such that every linear inequality that is valid for all tables of minimal cuts on the labels holds for every
grouping of `S`, and one of these inequalities fails for the boundary table, by 1. No hypothesis. -/
theorem conjecture_two_false (n : ℕ) (hn : 5 ≤ n) :
    ∃ (S : Set (Fin (n + 2)) → ℝ) (G : WGraph (Fin (n + 2) ⊕ Fin (n + 1))), IsTable S ∧ Built S ∧
      (∀ (φ : Fin (n + 2) → Fin (n + 1)) (q : (Set (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ), Holographic q → 0 ≤ q (grouped φ S)) ∧
      ∃ q : (Set (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ, Holographic q ∧ q (bdry G S) = -1 := by
  exact conjecture_two_fails (fun k _ R hR => toric_nonneg k R hR) n hn

end BulkEntropy
