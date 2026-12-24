import Mathlib

/-!
# Tables, groupings, weighted graphs, minimal cuts

* a table on a finite set `M` of sites is a function on the subsets of `M` (`IsTable`: value 0 on the empty set, the same value
  on a set and its complement, strong subadditivity);
* `grouped φ S` is the table `Y ↦ S (φ ⁻¹' Y)` of the groups of the map `φ`;
* `bdry G S` is the boundary table `X ↦ min over W of S W + cut (W ∪ X)` for a graph `G` with weights on the vertices `V ⊕ B`
  (bulk sites and boundary labels);
* `IsRT R`: `R` is the table of minimal cuts of a finite weighted graph (the case `S = 0`).
-/

noncomputable section
open scoped Classical
namespace BulkEntropy

/-- Tables with strong subadditivity. -/
structure IsTable {M : Type*} (S : Set M → ℝ) : Prop where
  empty : S ∅ = 0
  compl : ∀ X, S Xᶜ = S X
  ssa : ∀ X Y, S (X ∩ Y) + S (X ∪ Y) ≤ S X + S Y

/-- The grouped table `Y ↦ S (φ ⁻¹' Y)`, as a linear map in `S`. -/
def grouped {M N : Type*} (φ : M → N) : (Set M → ℝ) →ₗ[ℝ] (Set N → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun Y : Set N => φ ⁻¹' Y)

theorem grouped_apply {M N : Type*} (φ : M → N) (S : Set M → ℝ) (Y : Set N) :
    grouped φ S Y = S (φ ⁻¹' Y) := rfl

theorem grouped_comp {M N P : Type*} (φ : M → N) (ψ : N → P) (S : Set M → ℝ) :
    grouped ψ (grouped φ S) = grouped (ψ ∘ φ) S := rfl

/-- The set of vertices `W ∪ X`, `W` a set of bulk sites, `X` a set of boundary labels. -/
def glue {V B : Type*} (W : Set V) (X : Set B) : Set (V ⊕ B) := Sum.inl '' W ∪ Sum.inr '' X

section glue
variable {V B V' B' : Type*}

@[simp] theorem inl_mem_glue (W : Set V) (X : Set B) (v : V) : Sum.inl v ∈ glue W X ↔ v ∈ W := by
  simp [glue]

@[simp] theorem inr_mem_glue (W : Set V) (X : Set B) (b : B) : Sum.inr b ∈ glue W X ↔ b ∈ X := by
  simp [glue]

theorem glue_eta (Y : Set (V ⊕ B)) : glue (Sum.inl ⁻¹' Y) (Sum.inr ⁻¹' Y) = Y := by
  ext x
  rcases x with v | b <;> simp

theorem inl_preimage_glue (W : Set V) (X : Set B) : Sum.inl ⁻¹' (glue W X) = W := by
  ext v
  simp

theorem inr_preimage_glue (W : Set V) (X : Set B) : Sum.inr ⁻¹' (glue W X) = X := by
  ext v
  simp

theorem glue_compl (W : Set V) (X : Set B) : (glue W X)ᶜ = glue Wᶜ Xᶜ := by
  ext x
  rcases x with v | b <;> simp

theorem glue_inter (W W' : Set V) (X X' : Set B) : glue (W ∩ W') (X ∩ X') = glue W X ∩ glue W' X' := by
  ext x
  rcases x with v | b <;> simp

theorem glue_union (W W' : Set V) (X X' : Set B) : glue (W ∪ W') (X ∪ X') = glue W X ∪ glue W' X' := by
  ext x
  rcases x with v | b <;> simp

theorem glue_empty : glue (∅ : Set V) (∅ : Set B) = ∅ := by
  simp [glue]

theorem glue_inj {W W' : Set V} {X X' : Set B} : glue W X = glue W' X' ↔ W = W' ∧ X = X' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← inl_preimage_glue W X, h, inl_preimage_glue]
    · rw [← inr_preimage_glue W X, h, inr_preimage_glue]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem glue_subset_glue {W W' : Set V} {X X' : Set B} : glue W X ⊆ glue W' X' ↔ W ⊆ W' ∧ X ⊆ X' := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun b hb => ?_⟩
    · exact (inl_mem_glue W' X' v).1 (h ((inl_mem_glue W X v).2 hv))
    · exact (inr_mem_glue W' X' b).1 (h ((inr_mem_glue W X b).2 hb))
  · rintro ⟨h1, h2⟩ x hx
    rcases x with v | b
    · exact (inl_mem_glue W' X' v).2 (h1 ((inl_mem_glue W X v).1 hx))
    · exact (inr_mem_glue W' X' b).2 (h2 ((inr_mem_glue W X b).1 hx))

theorem preimage_map_glue (j : V → V') (φ : B → B') (W : Set V') (X : Set B') :
    Sum.map j φ ⁻¹' (glue W X) = glue (j ⁻¹' W) (φ ⁻¹' X) := by
  ext x
  rcases x with v | b <;> simp

end glue

/-- Weights `w x y ≥ 0` on the pairs of vertices. -/
structure WGraph (P : Type*) where
  /-- the weight of the edge between two vertices -/
  w : P → P → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x

namespace WGraph
variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The weight of the edges between `Y` and its complement. -/
def cut (G : WGraph P) (Y : Set P) : ℝ :=
  ∑ p : P × P, if p.1 ∈ Y ∧ p.2 ∉ Y then G.w p.1 p.2 else 0

theorem cut_nonneg (G : WGraph P) (Y : Set P) : 0 ≤ G.cut Y := by
  unfold cut
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact G.nonneg _ _
  · exact le_rfl

theorem cut_empty (G : WGraph P) : G.cut ∅ = 0 := by
  simp [cut]

theorem cut_compl (G : WGraph P) (Y : Set P) : G.cut Yᶜ = G.cut Y := by
  unfold cut
  refine Fintype.sum_equiv (Equiv.prodComm P P) _ _ fun p => ?_
  show _ = (if p.2 ∈ Y ∧ p.1 ∉ Y then G.w p.2 p.1 else 0)
  rw [G.symm p.1 p.2]
  by_cases h1 : p.1 ∈ Y <;> by_cases h2 : p.2 ∈ Y <;> simp [h1, h2]

theorem cut_submod (G : WGraph P) (Y Z : Set P) : G.cut (Y ∩ Z) + G.cut (Y ∪ Z) ≤ G.cut Y + G.cut Z := by
  unfold cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hw := G.nonneg p.1 p.2
  by_cases h1 : p.1 ∈ Y <;> by_cases h2 : p.2 ∈ Y <;> by_cases h3 : p.1 ∈ Z <;> by_cases h4 : p.2 ∈ Z <;>
    simp [h1, h2, h3, h4] <;> linarith

/-- The graph on `Q` in which the edges of `G` are moved along `j`. -/
def push (j : P → Q) (G : WGraph P) : WGraph Q where
  w x y := ∑ p : P × P, if j p.1 = x ∧ j p.2 = y then G.w p.1 p.2 else 0
  nonneg x y := by
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact G.nonneg _ _
    · exact le_rfl
  symm x y := by
    refine Fintype.sum_equiv (Equiv.prodComm P P) _ _ fun p => ?_
    show _ = (if j p.2 = y ∧ j p.1 = x then G.w p.2 p.1 else 0)
    rw [G.symm p.1 p.2]
    exact if_congr and_comm rfl rfl

theorem cut_push (j : P → Q) (G : WGraph P) (Y : Set Q) : (G.push j).cut Y = G.cut (j ⁻¹' Y) := by
  have h : ∀ q : Q × Q, (if q.1 ∈ Y ∧ q.2 ∉ Y then (G.push j).w q.1 q.2 else 0) =
      ∑ p : P × P, (if q = (j p.1, j p.2) then (if q.1 ∈ Y ∧ q.2 ∉ Y then G.w p.1 p.2 else 0) else 0) := by
    intro q
    by_cases hq : q.1 ∈ Y ∧ q.2 ∉ Y
    · rw [if_pos hq]
      show (∑ p : P × P, if j p.1 = q.1 ∧ j p.2 = q.2 then G.w p.1 p.2 else 0) = _
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [if_pos hq]
      refine if_congr ?_ rfl rfl
      rw [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    · rw [if_neg hq]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      rw [if_neg hq, ite_self]
  have h2 : (G.push j).cut Y = ∑ q : Q × Q, ∑ p : P × P,
      (if q = (j p.1, j p.2) then (if q.1 ∈ Y ∧ q.2 ∉ Y then G.w p.1 p.2 else 0) else 0) :=
    Finset.sum_congr rfl fun q _ => h q
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single (j p.1, j p.2) fun q hq => if_neg hq, if_pos rfl]
  rfl

/-- The sum of two graphs on the same vertices. -/
def add (G H : WGraph P) : WGraph P where
  w x y := G.w x y + H.w x y
  nonneg x y := add_nonneg (G.nonneg x y) (H.nonneg x y)
  symm x y := congrArg₂ (· + ·) (G.symm x y) (H.symm x y)

theorem cut_add (G H : WGraph P) (Y : Set P) : (G.add H).cut Y = G.cut Y + H.cut Y := by
  unfold cut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 ∈ Y ∧ p.2 ∉ Y
  · rw [if_pos h, if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

/-- The graph with all weights multiplied by `c ≥ 0`. -/
def smul (c : ℝ) (hc : 0 ≤ c) (G : WGraph P) : WGraph P where
  w x y := c * G.w x y
  nonneg x y := mul_nonneg hc (G.nonneg x y)
  symm x y := congrArg (c * ·) (G.symm x y)

theorem cut_smul (c : ℝ) (hc : 0 ≤ c) (G : WGraph P) (Y : Set P) : (G.smul c hc).cut Y = c * G.cut Y := by
  unfold cut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 ∈ Y ∧ p.2 ∉ Y
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, mul_zero]

/-- The graph with edges of weight `u v b` between `v : V` and `b : B` and no other edges. -/
def bip {V B : Type*} (u : V → B → ℝ) (hu : ∀ v b, 0 ≤ u v b) : WGraph (V ⊕ B) where
  w x y := match x, y with
    | Sum.inl v, Sum.inr b => u v b
    | Sum.inr b, Sum.inl v => u v b
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 0
  nonneg x y := by
    rcases x with v | b <;> rcases y with v' | b'
    · exact le_rfl
    · exact hu _ _
    · exact hu _ _
    · exact le_rfl
  symm x y := by
    rcases x with v | b <;> rcases y with v' | b' <;> rfl

theorem cut_bip {V B : Type*} [Fintype V] [Fintype B] (u : V → B → ℝ) (hu : ∀ v b, 0 ≤ u v b)
    (W : Set V) (X : Set B) :
    (bip u hu).cut (glue W X) = ∑ v, ∑ b, if (v ∈ W ↔ b ∈ X) then 0 else u v b := by
  have ll : ∀ v v', (bip u hu).w (Sum.inl v) (Sum.inl v') = 0 := fun _ _ => rfl
  have lr : ∀ v b, (bip u hu).w (Sum.inl v) (Sum.inr b) = u v b := fun _ _ => rfl
  have rl : ∀ b v, (bip u hu).w (Sum.inr b) (Sum.inl v) = u v b := fun _ _ => rfl
  have rr : ∀ b b', (bip u hu).w (Sum.inr b) (Sum.inr b') = 0 := fun _ _ => rfl
  have e : (bip u hu).cut (glue W X) = (∑ v, ∑ b, if v ∈ W ∧ b ∉ X then u v b else 0) +
      ∑ b, ∑ v, if b ∈ X ∧ v ∉ W then u v b else 0 := by
    unfold cut
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, inl_mem_glue, inr_mem_glue, ll, lr, rl, rr, ite_self,
      Finset.sum_const_zero, zero_add, add_zero]
  have e2 : (∑ b, ∑ v, if b ∈ X ∧ v ∉ W then u v b else 0) =
      ∑ v, ∑ b, if b ∈ X ∧ v ∉ W then u v b else 0 := Finset.sum_comm
  rw [e, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : v ∈ W <;> by_cases h2 : b ∈ X <;> simp [h1, h2]

end WGraph

section boundary
variable {V V' B B' : Type*} [Fintype V] [Fintype V'] [Fintype B] [Fintype B']

/-- The boundary table: the minimum over all sets `W` of bulk sites of `S W + cut (W ∪ X)`. -/
def bdry (G : WGraph (V ⊕ B)) (S : Set V → ℝ) : Set B → ℝ :=
  fun X => ⨅ W : Set V, (S W + G.cut (glue W X))

/-- `R` is the table of minimal cuts of a finite weighted graph whose vertices are the labels and `m` further vertices. -/
def IsRT (R : Set B → ℝ) : Prop :=
  ∃ (m : ℕ) (G : WGraph (Fin m ⊕ B)), R = bdry G (fun _ => 0)

theorem bdry_le (G : WGraph (V ⊕ B)) (S : Set V → ℝ) (X : Set B) (W : Set V) :
    bdry G S X ≤ S W + G.cut (glue W X) := by
  exact ciInf_le (f := fun W : Set V => S W + G.cut (glue W X)) (Set.finite_range _).bddBelow W

theorem exists_bdry (G : WGraph (V ⊕ B)) (S : Set V → ℝ) (X : Set B) :
    ∃ W, bdry G S X = S W + G.cut (glue W X) := by
  obtain ⟨W, hW⟩ := exists_eq_ciInf_of_finite (f := fun W : Set V => S W + G.cut (glue W X))
  exact ⟨W, hW.symm⟩

theorem le_bdry (G : WGraph (V ⊕ B)) (S : Set V → ℝ) (X : Set B) {a : ℝ}
    (h : ∀ W, a ≤ S W + G.cut (glue W X)) : a ≤ bdry G S X := by
  exact le_ciInf h

theorem bdry0_le (G : WGraph (V ⊕ B)) (X : Set B) (W : Set V) :
    bdry G (fun _ => 0) X ≤ G.cut (glue W X) := by
  exact (bdry_le G (fun _ => 0) X W).trans_eq (zero_add _)

theorem exists_bdry0 (G : WGraph (V ⊕ B)) (X : Set B) :
    ∃ W, bdry G (fun _ => 0) X = G.cut (glue W X) := by
  obtain ⟨W, hW⟩ := exists_bdry G (fun _ => 0) X
  exact ⟨W, hW.trans (zero_add _)⟩

theorem le_bdry0 (G : WGraph (V ⊕ B)) (X : Set B) {a : ℝ}
    (h : ∀ W, a ≤ G.cut (glue W X)) : a ≤ bdry G (fun _ => 0) X := by
  exact le_bdry G _ X fun W => (h W).trans_eq (zero_add _).symm

/-- New names for the bulk sites and a grouping of the labels. -/
theorem bdry_push (e : V → V') (φ : B → B') (he : Function.Injective e) (G : WGraph (V ⊕ B))
    (S : Set V → ℝ) : bdry (G.push (Sum.map e φ)) (grouped e S) = grouped φ (bdry G S) := by
  ext X
  have h : ∀ W : Set V', grouped e S W + (G.push (Sum.map e φ)).cut (glue W X) =
      S (e ⁻¹' W) + G.cut (glue (e ⁻¹' W) (φ ⁻¹' X)) := by
    intro W
    rw [WGraph.cut_push, preimage_map_glue, grouped_apply]
  rw [grouped_apply]
  apply le_antisymm
  · obtain ⟨W, hW⟩ := exists_bdry G S (φ ⁻¹' X)
    have h2 := bdry_le (G.push (Sum.map e φ)) (grouped e S) X (e '' W)
    rw [h, Set.preimage_image_eq W he, ← hW] at h2
    exact h2
  · refine le_bdry _ _ _ fun W => ?_
    rw [h]
    exact bdry_le G S (φ ⁻¹' X) (e ⁻¹' W)

theorem isRT_of (G : WGraph (V ⊕ B)) : IsRT (bdry G (fun _ => 0)) := by
  refine ⟨Fintype.card V, G.push (Sum.map (Fintype.equivFin V) id), ?_⟩
  have h := bdry_push (Fintype.equivFin V) (id : B → B) (Fintype.equivFin V).injective G (fun _ => 0)
  exact h.symm

theorem IsRT.group {R : Set B → ℝ} (h : IsRT R) (φ : B → B') : IsRT (grouped φ R) := by
  obtain ⟨m, G, rfl⟩ := h
  have h := bdry_push (id : Fin m → Fin m) φ Function.injective_id G (fun _ => 0)
  rw [← h]
  exact isRT_of _

theorem IsRT.zero : IsRT (0 : Set B → ℝ) := by
  let G : WGraph (Fin 0 ⊕ B) := ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hG : ∀ Y, G.cut Y = 0 := by
    intro Y
    unfold WGraph.cut
    exact Finset.sum_eq_zero fun p _ => ite_self _
  refine ⟨0, G, ?_⟩
  ext X
  apply le_antisymm
  · exact le_bdry0 G X fun W => G.cut_nonneg _
  · exact (bdry0_le G X ∅).trans_eq (hG _)

theorem IsRT.add {R R' : Set B → ℝ} (h : IsRT R) (h' : IsRT R') : IsRT (R + R') := by
  obtain ⟨m1, G1, rfl⟩ := h
  obtain ⟨m2, G2, rfl⟩ := h'
  let G : WGraph ((Fin m1 ⊕ Fin m2) ⊕ B) :=
    (G1.push (Sum.map Sum.inl id)).add (G2.push (Sum.map Sum.inr id))
  have hc : ∀ W X, G.cut (glue W X) = G1.cut (glue (Sum.inl ⁻¹' W) X) + G2.cut (glue (Sum.inr ⁻¹' W) X) := by
    intro W X
    show ((G1.push (Sum.map Sum.inl id)).add (G2.push (Sum.map Sum.inr id))).cut (glue W X) = _
    rw [WGraph.cut_add, WGraph.cut_push, WGraph.cut_push, preimage_map_glue, preimage_map_glue,
      Set.preimage_id]
  have e : bdry G1 (fun _ => 0) + bdry G2 (fun _ => 0) = bdry G (fun _ => 0) := by
    ext X
    apply le_antisymm
    · refine le_bdry0 G X fun W => ?_
      rw [hc]
      exact add_le_add (bdry0_le G1 X _) (bdry0_le G2 X _)
    · obtain ⟨W1, h1⟩ := exists_bdry0 G1 X
      obtain ⟨W2, h2⟩ := exists_bdry0 G2 X
      have h3 := bdry0_le G X (glue W1 W2)
      rw [hc, inl_preimage_glue, inr_preimage_glue, ← h1, ← h2] at h3
      exact h3
  rw [e]
  exact isRT_of G

theorem IsRT.smul {R : Set B → ℝ} (h : IsRT R) (c : ℝ) (hc : 0 ≤ c) : IsRT (c • R) := by
  obtain ⟨m, G, rfl⟩ := h
  refine ⟨m, G.smul c hc, ?_⟩
  ext X
  show c * bdry G (fun _ => 0) X = _
  apply le_antisymm
  · refine le_bdry0 _ X fun W => ?_
    rw [WGraph.cut_smul]
    exact mul_le_mul_of_nonneg_left (bdry0_le G X W) hc
  · obtain ⟨W, h1⟩ := exists_bdry0 G X
    refine (bdry0_le _ X W).trans_eq ?_
    rw [WGraph.cut_smul, h1]

theorem IsRT.sum {ι : Type*} (s : Finset ι) (R : ι → Set B → ℝ) (h : ∀ i ∈ s, IsRT (R i)) :
    IsRT (∑ i ∈ s, R i) := by
  exact Finset.sum_induction R IsRT (fun _ _ => IsRT.add) IsRT.zero h

/-- Minimal cuts obey the axioms of a table, strong subadditivity included. -/
theorem IsRT.isTable {R : Set B → ℝ} (h : IsRT R) : IsTable R := by
  obtain ⟨m, G, rfl⟩ := h
  have key : ∀ X, bdry G (fun _ => 0) Xᶜ ≤ bdry G (fun _ => 0) X := by
    intro X
    obtain ⟨W, hW⟩ := exists_bdry0 G X
    refine (bdry0_le G Xᶜ Wᶜ).trans_eq ?_
    rw [← glue_compl, WGraph.cut_compl, hW]
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine (bdry0_le G ∅ ∅).trans_eq ?_
      rw [glue_empty, WGraph.cut_empty]
    · exact le_bdry0 G ∅ fun W => G.cut_nonneg _
  · intro X
    apply le_antisymm (key X)
    have h2 := key Xᶜ
    rwa [compl_compl] at h2
  · intro X Y
    obtain ⟨W1, h1⟩ := exists_bdry0 G X
    obtain ⟨W2, h2⟩ := exists_bdry0 G Y
    have h3 := bdry0_le G (X ∩ Y) (W1 ∩ W2)
    have h4 := bdry0_le G (X ∪ Y) (W1 ∪ W2)
    rw [glue_inter] at h3
    rw [glue_union] at h4
    have h5 := G.cut_submod (glue W1 X) (glue W2 Y)
    linarith

end boundary

section tables
variable {M N : Type*}

theorem IsTable.group {S : Set M → ℝ} (h : IsTable S) (φ : M → N) : IsTable (grouped φ S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [grouped_apply, Set.preimage_empty, h.empty]
  · intro X
    rw [grouped_apply, grouped_apply, Set.preimage_compl, h.compl]
  · intro X Y
    simp only [grouped_apply, Set.preimage_inter, Set.preimage_union]
    exact h.ssa _ _

theorem IsTable.add {S T : Set M → ℝ} (h : IsTable S) (h' : IsTable T) : IsTable (S + T) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [h.empty, h'.empty]
  · intro X
    simp [h.compl, h'.compl]
  · intro X Y
    have h1 := h.ssa X Y
    have h2 := h'.ssa X Y
    simp only [Pi.add_apply]
    linarith

theorem IsTable.smul {S : Set M → ℝ} (h : IsTable S) (c : ℝ) (hc : 0 ≤ c) : IsTable (c • S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [h.empty]
  · intro X
    simp [h.compl]
  · intro X Y
    have h1 := mul_le_mul_of_nonneg_left (h.ssa X Y) hc
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith

end tables

section stars
variable {B : Type*} [Fintype B]

/-- The total weight of the elements of `X`. -/
def wt (v : B → ℝ) (X : Set B) : ℝ := ∑ b, if b ∈ X then v b else 0

/-- The table of a star with weights `v`: the smaller one of the weights of `X` and its complement. -/
def starTab (v : B → ℝ) : Set B → ℝ := fun X => min (wt v X) (wt v Xᶜ)

theorem isRT_starTab (v : B → ℝ) (hv : ∀ b, 0 ≤ v b) : IsRT (starTab v) := by
  let G : WGraph (Unit ⊕ B) := WGraph.bip (fun _ => v) (fun _ => hv)
  have hc : ∀ (W : Set Unit) (X : Set B), G.cut (glue W X) = if () ∈ W then wt v Xᶜ else wt v X := by
    intro W X
    have h0 : G.cut (glue W X) = ∑ u : Unit, ∑ b, if (u ∈ W ↔ b ∈ X) then 0 else v b :=
      WGraph.cut_bip _ _ W X
    rw [h0, Fintype.sum_unique]
    show (∑ b, if (() ∈ W ↔ b ∈ X) then 0 else v b) = _
    by_cases h : () ∈ W
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ X <;> simp [h, hb]
    · rw [if_neg h]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ X <;> simp [h, hb]
  have e : starTab v = bdry G (fun _ => 0) := by
    ext X
    apply le_antisymm
    · refine le_bdry0 G X fun W => ?_
      rw [hc]
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    · refine le_min ?_ ?_
      · refine (bdry0_le G X ∅).trans_eq ?_
        rw [hc, if_neg (Set.notMem_empty _)]
      · refine (bdry0_le G X Set.univ).trans_eq ?_
        rw [hc, if_pos (Set.mem_univ _)]
  rw [e]
  exact isRT_of G

/-- The table of a Bell pair: 1 on the sets that separate `x` and `y`. -/
def bell {B : Type*} (x y : B) : Set B → ℝ := fun X => if (x ∈ X ↔ y ∈ X) then 0 else 1

theorem bell_comm {B : Type*} (x y : B) : bell x y = bell y x := by
  ext X
  exact if_congr Iff.comm rfl rfl

theorem wt_single (x : B) (X : Set B) : wt (fun b => if b = x then 1 else 0) X = if x ∈ X then 1 else 0 := by
  unfold wt
  rw [Fintype.sum_eq_single x]
  · simp
  · intro b hb
    simp [hb]

theorem wt_add (v w : B → ℝ) (X : Set B) : wt (fun b => v b + w b) X = wt v X + wt w X := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b ∈ X
  · simp only [if_pos h]
  · simp only [if_neg h, add_zero]

theorem isRT_bell (x y : B) : IsRT (bell x y) := by
  have e : bell x y = starTab (fun b => (if b = x then 1 else 0) + (if b = y then 1 else 0)) := by
    ext X
    unfold starTab
    rw [wt_add, wt_add, wt_single, wt_single, wt_single, wt_single]
    unfold bell
    by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ X <;> norm_num [h1, h2, min_def]
  rw [e]
  refine isRT_starTab _ fun b => ?_
  split_ifs <;> norm_num

end stars

end BulkEntropy
