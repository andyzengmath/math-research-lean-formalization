module

public import GlobalResolutions.Prism
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

@[expose] public section

/-!
# The normalized prism for simplicial sets

Lemma 8.1 with constant additive coefficients. The face and degeneracy identities
come from the combinatorial homotopy induced by a map of cylinders. Restricting
the cylinder itself to a consecutive block of vertices gives the two cuts of the
Alexander–Whitney product.
-/

open CategoryTheory
open scoped Simplicial

universe u

namespace GlobalResolutions.Prism

variable {X Y : SSet.{u}} {f g : X ⟶ Y} {A : Type*} [AddCommGroup A]

/-- The positive-degree prism on simplicial cochains with values in an additive group. -/
noncomputable def prismCochain (H : SSet.Homotopy f g) {n : ℕ}
    (α : Y _⦋n + 1⦌ → A) : X _⦋n⦌ → A :=
  fun x => prism fun i : Fin (n + 1) => α (H.toSimplicialObjectHomotopy.h i x)

/-- The differential using inner faces only. -/
def innerCochain {n : ℕ} (α : X _⦋n⦌ → A) : X _⦋n + 1⦌ → A :=
  fun x => inner fun j : Fin n => α (X.δ j.castSucc.succ x)

/-- A positive-degree cochain is normalized when it vanishes on all degeneracies. -/
def Normalized {n : ℕ} (α : X _⦋n + 1⦌ → A) : Prop :=
  ∀ (j : Fin (n + 1)) (x : X _⦋n⦌), α (X.σ j x) = 0

/-- The term `P δ` for a cochain in degree zero. -/
theorem prismCochain_inner_zero (H : SSet.Homotopy f g) (α : Y _⦋0⦌ → A) :
    prismCochain H (innerCochain α) = 0 := by
  funext x
  simp [prismCochain, innerCochain]

/-- The prism anticommutes with the inner differential in every positive degree. -/
theorem inner_prismCochain (H : SSet.Homotopy f g) {n : ℕ} (α : Y _⦋n + 1⦌ → A) :
    innerCochain (prismCochain H α) + prismCochain H (innerCochain α) = 0 := by
  funext x
  let h := H.toSimplicialObjectHomotopy
  refine inner_prism (n := n)
    (fun i j => α (h.h i (X.δ j.castSucc.succ x)))
    (fun i j => α (Y.δ j.castSucc.succ (h.h i x))) ?_ ?_ ?_
  · intro i j hij
    have e := ConcreteCategory.congr_hom
      (h.h_succ_comp_δ_castSucc_of_lt j.castSucc.succ i (Fin.succ_le_castSucc_iff.mpr hij)) x
    simp only [types_comp_apply] at e
    exact congrArg α e
  · intro i j hij
    have e := ConcreteCategory.congr_hom
      (h.h_castSucc_comp_δ_succ_of_lt j.castSucc.succ i (Fin.castSucc_lt_succ_iff.mpr hij)) x
    simp only [types_comp_apply] at e
    exact congrArg α e
  · intro i
    have e := ConcreteCategory.congr_hom (h.h_succ_comp_δ_castSucc_succ i) x
    simp only [types_comp_apply] at e
    exact congrArg α e

/-- Each prism simplex of a degenerate input is itself degenerate. -/
theorem prismCochain_normalized (H : SSet.Homotopy f g) {n : ℕ}
    (α : Y _⦋n + 2⦌ → A) (hα : Normalized α) : Normalized (prismCochain H α) := by
  intro j x
  unfold prismCochain prism
  refine Fintype.sum_eq_zero _ fun i => ?_
  dsimp only
  suffices α (H.toSimplicialObjectHomotopy.h i (X.σ j x)) = 0 by rw [this, smul_zero]
  rcases le_or_gt i j.castSucc with hij | hij
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr
      (Fin.lt_last_iff_ne_last.mp (hij.trans_lt j.castSucc_lt_last))
    have e := H.toSimplicialObjectHomotopy.h_comp_σ_succ_of_lt j k
      (Fin.castSucc_le_castSucc_iff.mp hij)
    have ex := ConcreteCategory.congr_hom e x
    simp only [types_comp_apply] at ex
    rw [← ex, hα]
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.zero_le _).trans_lt hij))
    have e := H.toSimplicialObjectHomotopy.h_comp_σ_castSucc_of_le j k
      (Fin.castSucc_lt_succ_iff.mp hij)
    have ex := ConcreteCategory.congr_hom e x
    simp only [types_comp_apply] at ex
    rw [← ex, hα]

/-- Inclusion of the consecutive vertices `k, …, k+m`. -/
def sliceMap {n : ℕ} (k m : ℕ) (h : k + m ≤ n) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun j := ⟨k + j.val, by omega⟩
      monotone' := fun _ _ hj => Nat.add_le_add_left hj _ }

/-- Restriction of an `n`-simplex to the consecutive vertices `k, …, k+m`. -/
def slice {n : ℕ} (k m : ℕ) (h : k + m ≤ n) (x : X _⦋n⦌) : X _⦋m⦌ :=
  X.map (sliceMap k m h).op x

lemma slice_naturality {n : ℕ} (f : X ⟶ Y) (k m : ℕ) (h : k + m ≤ n)
    (x : X _⦋n⦌) : slice k m h (f.app _ x) = f.app _ (slice k m h x) := by
  exact (f.naturality_apply (sliceMap k m h).op x).symm

lemma slice_slice {n : ℕ} (k m : ℕ) (h : k + m ≤ n) (l p : ℕ) (hl : l + p ≤ m)
    (x : X _⦋n⦌) :
    slice l p hl (slice k m h x) = slice (k + l) p (by omega) x := by
  have he : sliceMap l p hl ≫ sliceMap k m h = sliceMap (k + l) p (by omega : k + l + p ≤ n) := by
    ext i
    exact (Nat.add_assoc _ _ _).symm
  unfold slice
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, he]

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- The signed Alexander–Whitney product. The explicit degree equality permits
both bracketings of sums of simplicial degrees. -/
def cochainProduct {p r n : ℕ} (q : ℤ) (μ : A →+ B →+ C)
    (α : X _⦋p⦌ → A) (β : X _⦋r⦌ → B) (h : p + r = n) : X _⦋n⦌ → C :=
  fun x => koszul (q * r) • μ (α (slice 0 p (by omega) x)) (β (slice p r h.le x))

/-- In the cylinder definition of the prism, the interval coordinate is zero
through vertex `i` and one thereafter. -/
theorem prismSimplex_eq (H : SSet.Homotopy f g) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    H.toSimplicialObjectHomotopy.h i x =
      H.h.app _ (X.σ i x, SSet.stdSimplex.objMk₁ i.succ.castSucc) := by
  rfl

private lemma predAbove_val {n : ℕ} (i : Fin (n + 1)) (t : Fin (n + 2)) :
    (i.predAbove t).val = if i.val < t.val then t.val - 1 else t.val := by
  by_cases h : i.val < t.val
  · rw [ite_eq_left h, Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred]
  · rw [ite_eq_right h, Fin.predAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.coe_castPred]

/-- A block ending at or before `i` lies over time zero. -/
lemma slice_prism_before (H : SSet.Homotopy f g) {n k m : ℕ}
    (i : Fin (n + 1)) (hi : k + m ≤ i.val) (x : X _⦋n⦌) :
    slice k m (by omega) (H.toSimplicialObjectHomotopy.h i x) =
      f.app _ (slice k m (by omega) x) := by
  have e : sliceMap k m (by omega : k + m ≤ n + 1) ≫ SimplexCategory.σ i =
      sliceMap k m (by omega : k + m ≤ n) := by
    ext t
    change Fin (m + 1) at t
    change (i.predAbove ⟨k + t.val, by omega⟩).val = k + t.val
    rw [predAbove_val, ite_eq_right (by dsimp; omega)]
  rw [prismSimplex_eq, slice_naturality]
  simp only [← H.h₀]
  apply congrArg (H.h.app _)
  refine Prod.ext ?_ ?_
  · change slice k m (by omega) (X.σ i x) = slice k m (by omega) x
    unfold slice SimplicialObject.σ
    rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e]
  · ext t : 1
    change SSet.stdSimplex.objMk₁.{u} i.succ.castSucc
      ⟨k + t.val, by omega⟩ = 0
    rw [SSet.stdSimplex.objMk₁_apply_eq_zero_iff]
    change k + t.val < i.val + 1
    omega

/-- A block strictly after `i` lies over time one. -/
lemma slice_prism_after (H : SSet.Homotopy f g) {n k m : ℕ}
    (i : Fin (n + 1)) (hi : i.val ≤ k) (h : k + m ≤ n) (x : X _⦋n⦌) :
    slice (k + 1) m (by omega) (H.toSimplicialObjectHomotopy.h i x) =
      g.app _ (slice k m h x) := by
  have e : sliceMap (k + 1) m (by omega : k + 1 + m ≤ n + 1) ≫ SimplexCategory.σ i =
      sliceMap k m h := by
    ext t
    change Fin (m + 1) at t
    change (i.predAbove ⟨k + 1 + t.val, by omega⟩).val = k + t.val
    rw [predAbove_val, ite_eq_left (by dsimp; omega)]
    dsimp
    omega
  rw [prismSimplex_eq, slice_naturality]
  simp only [← H.h₁]
  apply congrArg (H.h.app _)
  refine Prod.ext ?_ ?_
  · change slice (k + 1) m (by omega) (X.σ i x) = slice k m h x
    unfold slice SimplicialObject.σ
    rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e]
  · ext t : 1
    change SSet.stdSimplex.objMk₁.{u} i.succ.castSucc
      ⟨k + 1 + t.val, by omega⟩ = 1
    rw [SSet.stdSimplex.objMk₁_apply_eq_one_iff]
    change i.val + 1 ≤ k + 1 + t.val
    omega

/-- A block containing the transition restricts to the corresponding smaller prism. -/
lemma slice_prism_crossing (H : SSet.Homotopy f g) {n k m : ℕ}
    (i : Fin (n + 1)) (j : Fin (m + 1)) (hi : i.val = k + j.val)
    (h : k + m ≤ n) (x : X _⦋n⦌) :
    slice k (m + 1) (by omega) (H.toSimplicialObjectHomotopy.h i x) =
      H.toSimplicialObjectHomotopy.h j (slice k m h x) := by
  have e : sliceMap k (m + 1) (by omega : k + (m + 1) ≤ n + 1) ≫ SimplexCategory.σ i =
      SimplexCategory.σ j ≫ sliceMap k m h := by
    ext t
    change Fin (m + 2) at t
    change (i.predAbove ⟨k + t.val, by omega⟩).val = k + (j.predAbove t).val
    rw [predAbove_val, predAbove_val]
    dsimp
    split_ifs <;> omega
  rw [prismSimplex_eq, prismSimplex_eq, slice_naturality]
  apply congrArg (H.h.app _)
  refine Prod.ext ?_ ?_
  · change slice k (m + 1) (by omega) (X.σ i x) = X.σ j (slice k m h x)
    unfold slice SimplicialObject.σ
    rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e,
      op_comp, Functor.map_comp, types_comp_apply]
  · ext t : 1
    change SSet.stdSimplex.objMk₁.{u} i.succ.castSucc
      ⟨k + t.val, by omega⟩ = SSet.stdSimplex.objMk₁.{u} j.succ.castSucc t
    rw [SSet.stdSimplex.objMk₁_apply, SSet.stdSimplex.objMk₁_apply]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- Precomposition on simplicial cochains. -/
def pullbackCochain {n : ℕ} (f : X ⟶ Y) (α : Y _⦋n⦌ → A) : X _⦋n⦌ → A :=
  fun x => α (f.app _ x)

private lemma prism_cast {p n : ℕ} (h : p = n) (a : Fin n → A) :
    prism a = prism (fun i : Fin p => a (i.cast h)) := by
  subst n
  rfl

open MonoidalCategory in
/-- A commuting map of cylinders pulls the prism back term by term. -/
theorem prismCochain_naturality {X' Y' : SSet.{u}} {f' g' : X' ⟶ Y'}
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (comm : H'.h ≫ v = u ▷ Δ[1] ≫ H.h) {n : ℕ} (α : Y _⦋n + 1⦌ → A) :
    prismCochain H' (pullbackCochain v α) = pullbackCochain u (prismCochain H α) := by
  funext x
  unfold prismCochain pullbackCochain
  congr 1
  funext i
  rw [prismSimplex_eq, prismSimplex_eq]
  let z : (X' ⊗ Δ[1]) _⦋n + 1⦌ := (X'.σ i x, SSet.stdSimplex.objMk₁ i.succ.castSucc)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app comm (Opposite.op ⦋n + 1⦌)) z
  simp only [NatTrans.comp_app, types_comp_apply, z] at e
  rw [e]
  change α (H.h.app _ (u.app _ (X'.σ i x), SSet.stdSimplex.objMk₁ i.succ.castSucc)) = _
  rw [SSet.σ_naturality_apply]

/-- The signed prism product rule for two positive simplicial degrees.
Here `q` is the internal degree of the front factor, and `p+1+q` is its total degree. -/
theorem prismCochain_product (H : SSet.Homotopy f g) {p r n : ℕ}
    (q : ℤ) (μ : A →+ B →+ C) (α : Y _⦋p + 1⦌ → A) (β : Y _⦋r + 1⦌ → B)
    (h : p + 1 + (r + 1) = n + 1) :
    prismCochain H (cochainProduct q μ α β h) =
      cochainProduct (n := n) q μ (prismCochain H α) (pullbackCochain g β) (by omega) +
      koszul ((p + 1 : ℕ) + q) •
        cochainProduct (n := n) q μ (pullbackCochain f α) (prismCochain H β) (by omega) := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, cochainProduct, pullbackCochain, prismCochain]
  rw [prism_cast h]
  refine prism_product q
    (μ.flip (β (g.app _ (slice p (r + 1) (by omega) x))))
    (μ (α (f.app _ (slice 0 (p + 1) (by omega) x))))
    (fun i : Fin (p + 1) => α (H.toSimplicialObjectHomotopy.h i (slice 0 p (by omega) x)))
    (fun j : Fin (r + 1) => β (H.toSimplicialObjectHomotopy.h j (slice (p + 1) r (by omega) x)))
    _ ?_ ?_
  · intro i
    let j := (Fin.castAdd (r + 1) i).cast h
    rw [slice_prism_crossing H (k := 0) j i (by simp [j]) (by omega),
      slice_prism_after H (k := p) (m := r + 1) j (by simp [j]; omega) (by omega)]
    rfl
  · intro j
    let i := (Fin.natAdd (p + 1) j).cast h
    rw [slice_prism_before H (k := 0) (m := p + 1) i (by simp [i]),
      slice_prism_crossing H (k := p + 1) i j (by simp [i]) (by omega)]

/-- A degree-zero front factor leaves only the time-zero term. -/
theorem prismCochain_product_left_zero (H : SSet.Homotopy f g) {r : ℕ}
    (q : ℤ) (μ : A →+ B →+ C) (α : Y _⦋0⦌ → A) (β : Y _⦋r + 1⦌ → B) :
    prismCochain H (cochainProduct q μ α β (Nat.zero_add (r + 1))) =
      koszul q • cochainProduct q μ (pullbackCochain f α) (prismCochain H β)
        (Nat.zero_add r) := by
  funext x
  simp only [Pi.smul_apply, cochainProduct, pullbackCochain, prismCochain, prism,
    map_sum, map_zsmul, Finset.smul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [slice_prism_before H (k := 0) (m := 0) i (by omega),
    slice_prism_crossing H (k := 0) i i (by simp) (by omega),
    Nat.cast_succ, mul_add, mul_one, add_comm (q * _), koszul_add, mul_smul,
    smul_comm ((-1 : ℤ) ^ i.val) (koszul q),
    smul_comm ((-1 : ℤ) ^ i.val) (koszul (q * r))]

/-- A degree-zero back factor leaves only the time-one term. -/
theorem prismCochain_product_right_zero (H : SSet.Homotopy f g) {p : ℕ}
    (q : ℤ) (μ : A →+ B →+ C) (α : Y _⦋p + 1⦌ → A) (β : Y _⦋0⦌ → B) :
    prismCochain H (cochainProduct q μ α β rfl) =
      cochainProduct q μ (prismCochain H α) (pullbackCochain g β) rfl := by
  funext x
  simp only [cochainProduct, pullbackCochain, prismCochain, Nat.cast_zero,
    mul_zero, koszul_zero, one_smul]
  let atEnd := μ.flip (β (g.app _ (slice p 0 (by omega) x)))
  change _ = atEnd (prism _)
  rw [map_prism]
  congr 1
  funext i
  rw [slice_prism_crossing H (k := 0) i i (by simp) (by omega),
    slice_prism_after H (k := p) (m := 0) i (by omega) (by omega)]
  rfl

end GlobalResolutions.Prism
