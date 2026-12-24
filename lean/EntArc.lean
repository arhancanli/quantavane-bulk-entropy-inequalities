import EntFam

/-!
# The arcs of the cycle

`arc k j = {j, j+1, …, j+k-1}` in `ZMod (2k+1)`; these sets form a family `Fam`.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

/-- The arc `{j, j+1, …, j+k-1}` of length `k` in the cycle of length `2k+1`. -/
def arc (k : ℕ) (j : ZMod (2 * k + 1)) : Set (ZMod (2 * k + 1)) := {x | (x - j).val < k}

theorem mem_arc (k : ℕ) (j x : ZMod (2 * k + 1)) : x ∈ arc k j ↔ (x - j).val < k := Iff.rfl

theorem ncard_val_lt (k : ℕ) (f : ZMod (2 * k + 1) → ZMod (2 * k + 1)) (hf : Function.Involutive f) :
    {x | (f x).val < k}.ncard = k := by
  have h : {x | (f x).val < k} = (fun s : ℕ => f (s : ZMod (2 * k + 1))) '' (Finset.range k : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro hx
      refine ⟨(f x).val, hx, ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact hf x
    · rintro ⟨s, hs, rfl⟩
      rw [hf, ZMod.val_cast_of_lt (by omega)]
      exact hs
  have hi : Set.InjOn (fun s : ℕ => f (s : ZMod (2 * k + 1))) (Finset.range k : Set ℕ) := by
    intro s hs s' hs' hss
    simp only [Finset.coe_range, Set.mem_Iio] at hs hs'
    have h1 : (s : ZMod (2 * k + 1)) = (s' : ZMod (2 * k + 1)) := hf.injective hss
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h2
  rw [h, hi.ncard_image, Set.ncard_coe_finset, Finset.card_range]

theorem arc_card (k : ℕ) (j : ZMod (2 * k + 1)) : (arc k j).ncard = k := by
  have h2 : (fun x : ZMod (2 * k + 1) => x + j) '' {x | x.val < k} = arc k j := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, mem_arc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [add_sub_cancel_right]
    · intro hx
      exact ⟨x - j, hx, sub_add_cancel x j⟩
  rw [← h2, Set.ncard_image_of_injective _ (add_left_injective j)]
  exact ncard_val_lt k id (fun _ => rfl)

theorem arc_inj (k : ℕ) (hk : 1 ≤ k) : Function.Injective (arc k) := by
  intro j j' h
  by_contra hne
  have h1 : j ∈ arc k j := by
    rw [mem_arc, sub_self, ZMod.val_zero]
    omega
  have h2 : j' ∈ arc k j' := by
    rw [mem_arc, sub_self, ZMod.val_zero]
    omega
  rw [h, mem_arc] at h1
  rw [← h, mem_arc] at h2
  have h4 : j - j' ≠ 0 := sub_ne_zero.2 hne
  have h5 := ZMod.neg_val (j - j')
  rw [if_neg h4, neg_sub] at h5
  have h6 := ZMod.val_lt (j - j')
  omega

theorem arc_deg (k : ℕ) (c : ZMod (2 * k + 1)) : ∑ j, (if c ∈ arc k j then (-1 : ℝ) else 1) = 1 := by
  obtain ⟨A, hA⟩ : ∃ A : Set (ZMod (2 * k + 1)), A = {j | (c - j).val < k} := ⟨_, rfl⟩
  have hm : ∀ j, c ∈ arc k j ↔ j ∈ A := by
    intro j
    rw [hA]
    exact Iff.rfl
  have hn : A.ncard = k := by
    rw [hA]
    exact ncard_val_lt k (fun j => c - j) (fun j => sub_sub_cancel c j)
  have h1 : ∑ j, (if c ∈ arc k j then (-1 : ℝ) else 1) =
      ∑ j : ZMod (2 * k + 1), (1 - 2 * (if j ∈ A then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ A
    · rw [if_pos ((hm j).2 h), if_pos h]
      norm_num
    · rw [if_neg (fun h2 => h ((hm j).1 h2)), if_neg h]
      norm_num
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind, hn]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem arc_sep (k : ℕ) (hk : 1 ≤ k) (c d : ZMod (2 * k + 1)) (h : c ≠ d) : ∃ j, c ∈ arc k j ∧ d ∉ arc k j := by
  by_cases h1 : (d - c).val < k
  · refine ⟨c - ((k - 1 : ℕ) : ZMod (2 * k + 1)), ?_, ?_⟩
    · rw [mem_arc, sub_sub_cancel, ZMod.val_cast_of_lt (by omega)]
      omega
    · have h2 : d - (c - ((k - 1 : ℕ) : ZMod (2 * k + 1))) = (d - c) + ((k - 1 : ℕ) : ZMod (2 * k + 1)) := by
        ring
      have h3 : (((k - 1 : ℕ) : ZMod (2 * k + 1))).val = k - 1 := ZMod.val_cast_of_lt (by omega)
      have h4 : 0 < (d - c).val := by
        rw [ZMod.val_pos]
        exact sub_ne_zero.2 h.symm
      rw [mem_arc, h2, ZMod.val_add_of_lt (by omega), h3]
      omega
  · refine ⟨c, ?_, h1⟩
    rw [mem_arc, sub_self, ZMod.val_zero]
    omega

/-- The arcs are a family with the properties used in the proof. -/
def arcFam (k : ℕ) (hk : 1 ≤ k) : Fam (ZMod (2 * k + 1)) (ZMod (2 * k + 1)) where
  k := k
  M := arc k
  one_le := hk
  cardE := ZMod.card _
  card := arc_card k
  inj := arc_inj k hk
  deg := arc_deg k
  sep := arc_sep k hk

end BulkEntropy
