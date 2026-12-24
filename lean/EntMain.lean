import EntKerB
import EntArc

/-!
# The bulk table, the graph, and the theorem

`fam` is the finite family of the null tables of `J M (τ i)`, `i : Fin f`, each on `L ∪ {b_i}` with the other free sites isolated.
`bulk N = ghz + N ∑ fam`. After every map of the sites that is not injective the bulk table is a table of minimal cuts, if `N` is large
(`exists_N`). `boundary_value`: a graph for which the toric form of the boundary table is -1.
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

section main
variable {E ι : Type*} [Fintype E] [Fintype ι] (𝓜 : Fam E ι) {f : ℕ} (τ : Fin f → Fin 3 × E)

/-- The sites `L ∪ {b_i}` among all sites. -/
def inc (E : Type*) {f : ℕ} (i : Fin f) : (Fin 3 ⊕ E) ⊕ Unit → (Fin 3 ⊕ E) ⊕ Fin f := Sum.map id (fun _ => i)

/-- Pairs `(x, y)` for the Bell pairs, pairs `(Q, c)` for the stars. -/
abbrev Gen (E : Type*) := (((Fin 3 ⊕ E) ⊕ Unit) × ((Fin 3 ⊕ E) ⊕ Unit)) ⊕ (Set ((Fin 3 ⊕ E) ⊕ Unit) × ((Fin 3 ⊕ E) ⊕ Unit))

/-- Bell pairs and stars on `L ∪ {b}`. -/
def gen (g : Gen E) : Set ((Fin 3 ⊕ E) ⊕ Unit) → ℝ :=
  match g with
  | Sum.inl p => bell p.1 p.2
  | Sum.inr p => starQ p.1 p.2

theorem isRT_gen (g : Gen E) : IsRT (gen g) := by
  rcases g with p | p
  · exact isRT_bell _ _
  · exact isRT_starQ _ _

/-- The null tables, as tables on all sites (0 for the Bell pairs and stars that are not null). -/
def fam (p : Fin f × Gen E) : Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ :=
  if J 𝓜.M (τ p.1) (gen p.2) = 0 then grouped (inc E p.1) (gen p.2) else 0

theorem isRT_fam (p : Fin f × Gen E) : IsRT (fam 𝓜 τ p) := by
  unfold fam
  split_ifs
  · exact (isRT_gen p.2).group _
  · exact IsRT.zero

/-- The GHZ table on `L`, all free sites isolated. -/
def ghzV (E : Type*) (f : ℕ) : Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ := grouped Sum.inl ghz

/-- The bulk table. -/
def bulk (N : ℕ) : Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ := ghzV E f + (N : ℝ) • ∑ p, fam 𝓜 τ p

/-- Step 1: after two sites are united the GHZ table is a real combination of the null tables. -/
theorem in_span {B : Type*} (hτ : Function.Injective τ) (i0 : Fin f) (φ : (Fin 3 ⊕ E) ⊕ Fin f → B)
    (hφ : ¬ Function.Injective φ) :
    ∃ c : Fin f × Gen E → ℝ, ∑ p, c p • grouped φ (fam 𝓜 τ p) = grouped φ (ghzV E f) := by
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (mem_span_of_dual (fun p => grouped φ (fam 𝓜 τ p)) (grouped φ (ghzV E f)) fun F' hF => ?_)
  have hn : ∀ i : Fin f, NullAfter 𝓜 (τ i) (φ ∘ inc E i) F' := by
    intro i
    refine ⟨fun x y hxy => ?_, fun Q c hQc => ?_⟩
    · have h1 := hF (i, Sum.inl (x, y))
      have h2 : fam 𝓜 τ (i, Sum.inl (x, y)) = grouped (inc E i) (bell x y) := if_pos hxy
      rw [h2] at h1
      exact h1
    · have h1 := hF (i, Sum.inr (Q, c))
      have h2 : fam 𝓜 τ (i, Sum.inr (Q, c)) = grouped (inc E i) (starQ Q c) := if_pos hQc
      rw [h2] at h1
      exact h1
  have hg : ∀ i : Fin f, grouped φ (ghzV E f) = grouped (φ ∘ inc E i) (grouped Sum.inl ghz) := by
    intro i
    funext Y
    rfl
  have fin1 : ∀ i : Fin f, ∀ u v : (Fin 3 ⊕ E) ⊕ Unit, u ≠ v → φ (inc E i u) = φ (inc E i v) →
      F' (grouped φ (ghzV E f)) = 0 := by
    intro i u v huv h
    rw [hg i]
    exact key1 (τ i) (φ ∘ inc E i) F' (hn i) u v huv h
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, φ x = φ y ∧ x ≠ y := by
    by_contra h
    apply hφ
    intro x y hxy
    by_contra hne
    exact h ⟨x, y, hxy, hne⟩
  rcases x with x | i <;> rcases y with y | j
  · exact fin1 i0 (Sum.inl x) (Sum.inl y) (fun h => hne (by rw [Sum.inl.inj h])) hxy
  · exact fin1 j (Sum.inl x) (Sum.inr ()) (by simp) hxy
  · exact fin1 i (Sum.inr ()) (Sum.inl y) (by simp) hxy
  · have hij : i ≠ j := fun h => hne (by rw [h])
    have h1 : φ ∘ inc E i = φ ∘ inc E j := by
      funext u
      rcases u with u | u
      · rfl
      · exact hxy
    have h2 := hn j
    rw [← h1] at h2
    rw [hg i]
    exact key2 (τ i) (τ j) (fun h => hij (hτ h)) (φ ∘ inc E i) F' (hn i) h2

/-- Step 2: for large `N` every grouping of the bulk table to fewer labels is a table of minimal cuts. -/
theorem exists_N {B : Type*} [Fintype B] (hτ : Function.Injective τ) (i0 : Fin f) :
    ∃ N : ℕ, ∀ φ : (Fin 3 ⊕ E) ⊕ Fin f → B, ¬ Function.Injective φ → IsRT (grouped φ (bulk 𝓜 τ N)) := by
  have h1 : ∀ φ : {φ : (Fin 3 ⊕ E) ⊕ Fin f → B // ¬ Function.Injective φ},
      ∃ c : Fin f × Gen E → ℝ, ∑ p, c p • grouped φ.1 (fam 𝓜 τ p) = grouped φ.1 (ghzV E f) :=
    fun φ => in_span 𝓜 τ hτ i0 φ.1 φ.2
  choose c hc using h1
  obtain ⟨M0, hM0⟩ := Finite.exists_le
    (fun x : {φ : (Fin 3 ⊕ E) ⊕ Fin f → B // ¬ Function.Injective φ} × (Fin f × Gen E) => - c x.1 x.2)
  obtain ⟨N, hN⟩ := exists_nat_ge M0
  refine ⟨N, fun φ hφ => ?_⟩
  have h2 : grouped φ (bulk 𝓜 τ N) = ∑ p, (c ⟨φ, hφ⟩ p + N) • grouped φ (fam 𝓜 τ p) := by
    unfold bulk
    rw [map_add, map_smul, map_sum, ← hc ⟨φ, hφ⟩, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_smul]
  rw [h2]
  refine IsRT.sum _ _ fun p _ => ((isRT_fam 𝓜 τ p).group φ).smul _ ?_
  have h3 : - c ⟨φ, hφ⟩ p ≤ M0 := hM0 (⟨φ, hφ⟩, p)
  linarith

/-! ## The axioms of a table -/

theorem isTable_ghz {W : Type*} [Nonempty W] : IsTable (ghz : Set W → ℝ) := by
  have nn : ∀ X : Set W, 0 ≤ (ghz X : ℝ) ∧ (ghz X : ℝ) ≤ 1 := by
    intro X
    unfold ghz
    split_ifs <;> norm_num
  refine ⟨if_pos (Or.inl rfl), ghz_compl, fun X Y => ?_⟩
  by_cases hX : X = ∅
  · rw [hX, Set.empty_inter, Set.empty_union]
  by_cases hY : Y = ∅
  · rw [hY, Set.inter_empty, Set.union_empty, add_comm]
  by_cases hX' : X = Set.univ
  · rw [hX', Set.univ_inter, Set.univ_union, add_comm]
  by_cases hY' : Y = Set.univ
  · rw [hY', Set.inter_univ, Set.union_univ]
  have h1 : (ghz X : ℝ) = 1 := if_neg (fun h => h.elim hX hX')
  have h2 : (ghz Y : ℝ) = 1 := if_neg (fun h => h.elim hY hY')
  rw [h1, h2]
  exact add_le_add (nn _).2 (nn _).2

theorem isTable_bulk (N : ℕ) : IsTable (bulk 𝓜 τ N) := by
  unfold bulk
  refine IsTable.add ?_ (IsTable.smul ?_ _ (Nat.cast_nonneg N))
  · exact isTable_ghz.group _
  · exact (IsRT.sum _ _ fun p _ => isRT_fam 𝓜 τ p).isTable

/-! ## The boundary -/

/-- `X` with the free sites that join `X`. -/
def hatV (X : Set (Fin 3 ⊕ E)) : Set ((Fin 3 ⊕ E) ⊕ Fin f) := glue X {i | joins (τ i) X}

theorem inc_preimage_hatV (X : Set (Fin 3 ⊕ E)) (i : Fin f) : inc E i ⁻¹' (hatV τ X) = hat (τ i) X := by
  ext x
  rcases x with x | u
  · show Sum.inl x ∈ hatV τ X ↔ _
    rw [inl_mem_hat]
    simp [hatV]
  · show Sum.inr i ∈ hatV τ X ↔ _
    rw [inr_mem_hat]
    simp [hatV]

theorem theta_ghz : theta 𝓜.M (ghz : Set (Fin 3 ⊕ E) → ℝ) = -1 := by
  have h1 : ∀ X : Set (Fin 3 ⊕ E), (∃ x, x ∈ X) → (∃ x, x ∉ X) → (ghz X : ℝ) = 1 := by
    rintro X ⟨x, hx⟩ ⟨y, hy⟩
    refine if_neg ?_
    rintro (h | h)
    · rw [h] at hx
      exact hx
    · rw [h] at hy
      exact hy trivial
  obtain ⟨e⟩ := 𝓜.nonemptyE
  rw [theta_apply, h1 _ ⟨Sum.inl 0, by simp⟩ ⟨Sum.inr e, by simp⟩, Finset.sum_eq_zero, zero_sub]
  intro m _
  obtain ⟨a, ha⟩ := 𝓜.M_nonempty m
  obtain ⟨b, hb⟩ := 𝓜.compl_nonempty m
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h1 _ ⟨Sum.inr a, (inr_mem_glue _ _ _).2 ha⟩ ⟨Sum.inr b, fun h => hb ((inr_mem_glue _ _ _).1 h)⟩,
    h1 _ ⟨Sum.inr a, (inr_mem_glue _ _ _).2 ha⟩ ⟨Sum.inr b, fun h => hb ((inr_mem_glue _ _ _).1 h)⟩, sub_self]

/-- A table on all sites, read at the sets `hatV τ X`. -/
def atHat : (Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ) →ₗ[ℝ] (Set (Fin 3 ⊕ E) → ℝ) := LinearMap.funLeft ℝ ℝ (hatV τ)

/-- The toric form on the bulk table, each free site joined to the sets that it joins. -/
theorem theta_bulk (N : ℕ) : theta 𝓜.M (fun X => bulk 𝓜 τ N (hatV τ X)) = -1 := by
  have h1 : (fun X => bulk 𝓜 τ N (hatV τ X)) = atHat τ (bulk 𝓜 τ N) := rfl
  have h2 : atHat τ (ghzV E f) = ghz := by
    funext X
    show ghz (Sum.inl ⁻¹' (hatV τ X)) = ghz X
    unfold hatV
    rw [inl_preimage_glue]
  have h3 : ∀ p, theta 𝓜.M (atHat τ (fam 𝓜 τ p)) = 0 := by
    intro p
    by_cases h : J 𝓜.M (τ p.1) (gen p.2) = 0
    · have h4 : fam 𝓜 τ p = grouped (inc E p.1) (gen p.2) := if_pos h
      rw [h4, ← h, J_apply]
      congr 1
      funext X
      show gen p.2 (inc E p.1 ⁻¹' (hatV τ X)) = _
      rw [inc_preimage_hatV]
    · have h4 : fam 𝓜 τ p = 0 := if_neg h
      rw [h4, map_zero, map_zero]
  rw [h1]
  unfold bulk
  rw [map_add, map_add, h2, theta_ghz, map_smul, map_smul, map_sum, map_sum, Finset.sum_eq_zero fun p _ => h3 p,
    smul_zero, add_zero]

/-- The number of the three edges of a free site that are cut; `p` says on which side the free site is. -/
def kap (t : Fin 3 × E) (p : Prop) (X : Set (Fin 3 ⊕ E)) : ℝ :=
  (if (p ↔ Sum.inl (t.1 + 1) ∈ X) then 0 else 1) + (if (p ↔ Sum.inl (t.1 + 2) ∈ X) then 0 else 1) +
    (if (p ↔ Sum.inr t.2 ∈ X) then 0 else 1)

theorem kap_nonneg (t : Fin 3 × E) (p : Prop) (X : Set (Fin 3 ⊕ E)) : 0 ≤ kap t p X := by
  unfold kap
  split_ifs <;> norm_num

theorem kap_le (t : Fin 3 × E) (p : Prop) (X : Set (Fin 3 ⊕ E)) : kap t p X ≤ 3 := by
  unfold kap
  split_ifs <;> norm_num

/-- On the side that the free site does not join at least one more edge is cut. -/
theorem kap_lt (t : Fin 3 × E) (p : Prop) (X : Set (Fin 3 ⊕ E)) (h : ¬ (p ↔ joins t X)) :
    kap t (joins t X) X + 1 ≤ kap t p X := by
  unfold joins at h
  unfold kap joins
  by_cases h0 : p <;> by_cases h1 : Sum.inl (t.1 + 1) ∈ X <;> by_cases h2 : Sum.inl (t.1 + 2) ∈ X <;>
    by_cases h4 : Sum.inr t.2 ∈ X <;>
    first
    | (exfalso; apply h; simp [h0, h1, h2, h4]; done)
    | norm_num [h0, h1, h2, h4]

theorem theta_kap (t : Fin 3 × E) : theta 𝓜.M (fun X => kap t (joins t X) X) = 0 := by
  have n1 : t.1 + 1 ≠ t.1 ∧ t.1 + 2 ≠ t.1 := by
    rcases fin3 t.1 with h | h | h <;> rw [h] <;> decide
  have h1 : (fun X => kap t (joins t X) X) =
      (fun X => bell (Sum.inr ()) (Sum.inl (Sum.inl (t.1 + 1))) (hat t X)) +
      (fun X => bell (Sum.inr ()) (Sum.inl (Sum.inl (t.1 + 2))) (hat t X)) +
      (fun X => bell (Sum.inr ()) (Sum.inl (Sum.inr t.2)) (hat t X)) := by
    funext X
    have e : ∀ x, bell (Sum.inr ()) (Sum.inl x) (hat t X) = if (joins t X ↔ x ∈ X) then (0 : ℝ) else 1 := fun x =>
      if_congr (iff_congr (inr_mem_hat t X ()) (inl_mem_hat t X x)) rfl rfl
    show _ = bell (Sum.inr ()) (Sum.inl (Sum.inl (t.1 + 1))) (hat t X) +
      bell (Sum.inr ()) (Sum.inl (Sum.inl (t.1 + 2))) (hat t X) + bell (Sum.inr ()) (Sum.inl (Sum.inr t.2)) (hat t X)
    rw [e, e, e]
    rfl
  rw [h1, map_add, map_add, ← J_apply, ← J_apply, ← J_apply,
    J_bell_b 𝓜 t _ (fun h => n1.1 (Sum.inl.inj h)), J_bell_b 𝓜 t _ (fun h => n1.2 (Sum.inl.inj h)),
    J_bell_b 𝓜 t _ (by simp)]
  norm_num

variable {B : Type*} [Fintype B] (j : Fin 3 ⊕ E → B) (ψ : B → Fin 3 ⊕ E) (hψ : ∀ x, ψ (j x) = x)

/-- The weights: each site of `L` to its own label (`C`), each free site to the labels of its triple (`lam`). -/
def wts (C lam : ℝ) (v : (Fin 3 ⊕ E) ⊕ Fin f) (b : B) : ℝ :=
  match v with
  | Sum.inl x => if b = j x then C else 0
  | Sum.inr i => ((if b = j (Sum.inl ((τ i).1 + 1)) then lam else 0) + (if b = j (Sum.inl ((τ i).1 + 2)) then lam else 0)) +
      (if b = j (Sum.inr (τ i).2) then lam else 0)

theorem wts_nonneg {C lam : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ lam) (v : (Fin 3 ⊕ E) ⊕ Fin f) (b : B) : 0 ≤ wts τ j C lam v b := by
  have h : ∀ (p : Prop) (a : ℝ), 0 ≤ a → 0 ≤ (if p then a else 0) := by
    intro p a ha
    split_ifs
    · exact ha
    · exact le_rfl
  rcases v with x | i
  · exact h _ _ hC
  · exact add_nonneg (add_nonneg (h _ _ hl) (h _ _ hl)) (h _ _ hl)

theorem sum_one (p : Prop) (X : Set B) (b0 : B) (a : ℝ) :
    ∑ b, (if (p ↔ b ∈ X) then 0 else (if b = b0 then a else 0)) = a * (if (p ↔ b0 ∈ X) then 0 else 1) := by
  rw [Fintype.sum_eq_single b0]
  · by_cases h : (p ↔ b0 ∈ X)
    · rw [if_pos h, if_pos h, mul_zero]
    · rw [if_neg h, if_neg h, if_pos rfl, mul_one]
  · intro b hb
    rw [if_neg hb, ite_self]

include hψ in
theorem cut_wts {C lam : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ lam) (W : Set ((Fin 3 ⊕ E) ⊕ Fin f)) (X : Set (Fin 3 ⊕ E)) :
    (WGraph.bip (wts τ j C lam) (wts_nonneg τ j hC hl)).cut (glue W (ψ ⁻¹' X)) =
      C * (∑ x, if (Sum.inl x ∈ W ↔ x ∈ X) then 0 else 1) + lam * ∑ i, kap (τ i) (Sum.inr i ∈ W) X := by
  have hm : ∀ x, (j x ∈ ψ ⁻¹' X) ↔ x ∈ X := by
    intro x
    rw [Set.mem_preimage, hψ]
  rw [WGraph.cut_bip, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h := sum_one (Sum.inl x ∈ W) (ψ ⁻¹' X) (j x) C
    have e : (if (Sum.inl x ∈ W ↔ j x ∈ ψ ⁻¹' X) then (0 : ℝ) else 1) = if (Sum.inl x ∈ W ↔ x ∈ X) then 0 else 1 :=
      if_congr (iff_congr Iff.rfl (hm x)) rfl rfl
    rw [e] at h
    exact h
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ e, ∑ b, (if (Sum.inr i ∈ W ↔ b ∈ ψ ⁻¹' X) then 0 else (if b = j e then lam else 0)) =
        lam * (if (Sum.inr i ∈ W ↔ e ∈ X) then 0 else 1) := by
      intro e
      rw [sum_one]
      have e' : (if (Sum.inr i ∈ W ↔ j e ∈ ψ ⁻¹' X) then (0 : ℝ) else 1) = if (Sum.inr i ∈ W ↔ e ∈ X) then 0 else 1 :=
        if_congr (iff_congr Iff.rfl (hm e)) rfl rfl
      rw [e']
    unfold kap
    rw [mul_add, mul_add, ← h, ← h, ← h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (Sum.inr i ∈ W ↔ b ∈ ψ ⁻¹' X)
    · simp only [if_pos hb, add_zero]
    · simp only [if_neg hb]
      first
      | done
      | rfl

include hψ in
/-- Step 4: a graph for which the toric form of the grouped boundary table is that of the bulk table. -/
theorem boundary_value (S : Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ) :
    ∃ G : WGraph (((Fin 3 ⊕ E) ⊕ Fin f) ⊕ B),
      theta 𝓜.M (grouped ψ (bdry G S)) = theta 𝓜.M (fun X => S (hatV τ X)) := by
  obtain ⟨M0, hM0⟩ := Finite.exists_le (fun X => |S X|)
  have hMn : 0 ≤ M0 := (abs_nonneg _).trans (hM0 ∅)
  have hC : (0 : ℝ) ≤ 2 * M0 + 2 * M0 * (3 * f) := by positivity
  have hl : (0 : ℝ) ≤ 2 * M0 := by positivity
  refine ⟨WGraph.bip (wts τ j _ _) (wts_nonneg τ j hC hl), ?_⟩
  have hmin : ∀ X, grouped ψ (bdry (WGraph.bip (wts τ j _ _) (wts_nonneg τ j hC hl)) S) X =
      S (hatV τ X) + 2 * M0 * ∑ i, kap (τ i) (joins (τ i) X) X := by
    intro X
    rw [grouped_apply]
    have b1 : ∀ Y, -M0 ≤ S Y ∧ S Y ≤ M0 := fun Y => abs_le.1 (hM0 Y)
    have k0 : ∀ W : Set ((Fin 3 ⊕ E) ⊕ Fin f), 0 ≤ ∑ i, kap (τ i) (Sum.inr i ∈ W) X :=
      fun W => Finset.sum_nonneg fun i _ => kap_nonneg _ _ _
    have k3 : ∑ i, kap (τ i) (joins (τ i) X) X ≤ 3 * f := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin f) _ => kap_le (τ i) (joins (τ i) X) X
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    have hk : ∀ i, kap (τ i) (Sum.inr i ∈ hatV τ X) X = kap (τ i) (joins (τ i) X) X := by
      intro i
      have h : (Sum.inr i ∈ hatV τ X) = joins (τ i) X := by
        simp [hatV]
      rw [h]
    apply le_antisymm
    · refine (bdry_le _ S _ (hatV τ X)).trans_eq ?_
      rw [cut_wts τ j ψ hψ hC hl]
      have z : (∑ x, if (Sum.inl x ∈ hatV τ X ↔ x ∈ X) then (0 : ℝ) else 1) = 0 := by
        refine Finset.sum_eq_zero fun x _ => if_pos ?_
        simp [hatV]
      simp only [hk]
      rw [z, mul_zero, zero_add]
    · refine le_bdry _ S _ fun W => ?_
      rw [cut_wts τ j ψ hψ hC hl]
      by_cases hW : ∀ x, (Sum.inl x ∈ W ↔ x ∈ X)
      · have z : (∑ x, if (Sum.inl x ∈ W ↔ x ∈ X) then (0 : ℝ) else 1) = 0 :=
          Finset.sum_eq_zero fun x _ => if_pos (hW x)
        rw [z, mul_zero, zero_add]
        by_cases hj : ∀ i, (Sum.inr i ∈ W ↔ joins (τ i) X)
        · have e1 : W = hatV τ X := by
            ext x
            rcases x with x | i
            · rw [hW x]
              simp [hatV]
            · rw [hj i]
              simp [hatV]
          have e2 : ∀ i, kap (τ i) (Sum.inr i ∈ W) X = kap (τ i) (joins (τ i) X) X := by
            intro i
            rw [propext (hj i)]
          simp only [e2]
          rw [e1]
        · obtain ⟨i0, hi0⟩ : ∃ i, ¬ (Sum.inr i ∈ W ↔ joins (τ i) X) := by
            by_contra h
            apply hj
            intro i
            by_contra h2
            exact h ⟨i, h2⟩
          have k1 : ∑ i, kap (τ i) (joins (τ i) X) X + 1 ≤ ∑ i, kap (τ i) (Sum.inr i ∈ W) X := by
            have k2 : ∀ i, kap (τ i) (joins (τ i) X) X + (if i = i0 then 1 else 0) ≤ kap (τ i) (Sum.inr i ∈ W) X := by
              intro i
              by_cases h : (Sum.inr i ∈ W ↔ joins (τ i) X)
              · have h5 : i ≠ i0 := by
                  rintro rfl
                  exact hi0 h
                rw [if_neg h5, add_zero, propext h]
              · have h6 := kap_lt (τ i) _ X h
                have h7 : (if i = i0 then (1 : ℝ) else 0) ≤ 1 := by
                  split_ifs <;> norm_num
                linarith
            have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin f) _ => k2 i
            have s1 : (∑ i : Fin f, if i = i0 then (1 : ℝ) else 0) = 1 := by
              simp
            rw [Finset.sum_add_distrib, s1] at h
            exact h
          have h8 := mul_le_mul_of_nonneg_left k1 hl
          have h9 := b1 (hatV τ X)
          have h10 := b1 W
          linarith
      · obtain ⟨x0, hx0⟩ : ∃ x, ¬ (Sum.inl x ∈ W ↔ x ∈ X) := by
          by_contra h
          apply hW
          intro x
          by_contra h2
          exact h ⟨x, h2⟩
        have k1 : (1 : ℝ) ≤ ∑ x, if (Sum.inl x ∈ W ↔ x ∈ X) then (0 : ℝ) else 1 := by
          have nn : ∀ x : Fin 3 ⊕ E, (0 : ℝ) ≤ if (Sum.inl x ∈ W ↔ x ∈ X) then (0 : ℝ) else 1 := by
            intro x
            split_ifs <;> norm_num
          have h : (if (Sum.inl x0 ∈ W ↔ x0 ∈ X) then (0 : ℝ) else 1) ≤
              ∑ x, if (Sum.inl x ∈ W ↔ x ∈ X) then (0 : ℝ) else 1 :=
            Finset.single_le_sum (f := fun x => if (Sum.inl x ∈ W ↔ x ∈ X) then (0 : ℝ) else 1)
              (fun x _ => nn x) (Finset.mem_univ x0)
          rwa [if_neg hx0] at h
        have h8 := mul_le_mul_of_nonneg_left k1 hC
        have h9 := mul_le_mul_of_nonneg_left k3 hl
        have h10 := mul_nonneg hl (k0 W)
        have h11 := b1 (hatV τ X)
        have h12 := b1 W
        linarith
  have e1 : grouped ψ (bdry (WGraph.bip (wts τ j _ _) (wts_nonneg τ j hC hl)) S) =
      (fun X => S (hatV τ X)) + (2 * M0) • ∑ i, fun X => kap (τ i) (joins (τ i) X) X := by
    funext X
    rw [hmin X, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [e1, map_add, map_smul, map_sum, Finset.sum_eq_zero fun i _ => theta_kap 𝓜 (τ i), smul_zero, add_zero]

/-- All steps together, for sites `L ∪ {b_1, …, b_f}` and any set of labels with a copy of `L` and fewer labels than sites. -/
theorem main_general (hτ : Function.Injective τ) (i0 : Fin f) (hj : ∀ x, ψ (j x) = x)
    (hcard : Fintype.card B < Fintype.card ((Fin 3 ⊕ E) ⊕ Fin f)) :
    ∃ S : Set ((Fin 3 ⊕ E) ⊕ Fin f) → ℝ, IsTable S ∧ (∀ φ : (Fin 3 ⊕ E) ⊕ Fin f → B, IsRT (grouped φ S)) ∧
      (∃ N, S = bulk 𝓜 τ N) ∧
      ∃ G : WGraph (((Fin 3 ⊕ E) ⊕ Fin f) ⊕ B), theta 𝓜.M (grouped ψ (bdry G S)) = -1 := by
  obtain ⟨N, hN⟩ := exists_N 𝓜 τ (B := B) hτ i0
  refine ⟨bulk 𝓜 τ N, isTable_bulk 𝓜 τ N, fun φ => hN φ fun h => ?_, ⟨N, rfl⟩, ?_⟩
  · exact absurd (Fintype.card_le_of_injective φ h) (not_le.2 hcard)
  · obtain ⟨G, hG⟩ := boundary_value 𝓜 τ j ψ hj (bulk 𝓜 τ N)
    exact ⟨G, hG.trans (theta_bulk 𝓜 τ N)⟩

end main
end BulkEntropy
