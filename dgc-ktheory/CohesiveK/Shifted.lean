module

public import CohesiveK.Bounded

/-!
# One-form connections on complexes, stalks and shifts

When only one-forms occur, the connection respects the grading and the
differential. Its flatness equation in each degree is the same ordered relation
as in degree zero. A two-term identity complex gives the shift relation.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w}
  {A : Positive k ι J} {V : Type u} [AddCommGroup V] [Module k V]

/-- The positive component associated to a family of one-form coefficients. -/
def linearPart (A : Positive k ι J) (C : Cubic.Twist k) (X : ι → Module.End k C.V) :
    C.V →ₗ[k] C.V ⊗[k] A.P :=
  ∑ i, ((TensorProduct.mk k C.V A.P).flip (A.oneForm i)).comp (C.sign.comp (X i))

theorem linearPart_apply (C : Cubic.Twist k) (X : ι → Module.End k C.V) (x : C.V) :
    linearPart A C X x = ∑ i, C.sign (X i x) ⊗ₜ[k] A.oneForm i := by
  simp [linearPart, LinearMap.sum_apply]

theorem linearPart_coeff (C : Cubic.Twist k) (X : ι → Module.End k C.V) (x : C.V) (i : ι) :
    A.component (.inl i) (linearPart A C X x) = C.sign (X i x) := by
  classical
  simp [linearPart_apply, Positive.oneForm, Basis.coord_apply, Finsupp.single_apply]

theorem linearPart_higher (C : Cubic.Twist k) (X : ι → Module.End k C.V) (x : C.V) (j : J) :
    A.component (.inr j) (linearPart A C X x) = 0 := by
  classical
  simp [linearPart_apply, Positive.oneForm, Basis.coord_apply]

theorem relation_iff (A : Positive k ι J) (X : ι → Module.End k V) :
    (∀ r ∈ A.equations, FreeAlgebra.lift k X r = 0) ↔ ∀ x,
      (∑ i, X i x ⊗ₜ[k] A.d (A.oneForm i)) +
        (∑ i, ∑ j, X i (X j x) ⊗ₜ[k] A.mul (A.oneForm i) (A.oneForm j)) = 0 := by
  unfold Positive.equations
  rw [← Point.curvature_eq_zero_iff, ← Point.flat_iff, Point.Flat, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, Point.square, A.d₁_basis, A.μ₁_basis, LinearMap.zero_apply]

theorem linearPart_flat_iff (A : Positive k ι J) (C : Cubic.Twist k)
    (X : ι → Module.End k C.V) (hd : ∀ i x, C.δ (X i x) = X i (C.δ x))
    (hs : ∀ i x, C.sign (X i x) = X i (C.sign x)) :
    A.Integrable C (linearPart A C X) ↔ ∀ r ∈ A.equations, FreeAlgebra.lift k X r = 0 := by
  rw [relation_iff]
  apply forall_congr'
  intro x
  have anti (y) : C.δ (C.sign y) = -C.sign (C.δ y) := by rw [C.sign_δ, neg_neg]
  have prod (i j : ι) : C.sign (X i (C.sign (X j x))) = X i (X j x) := by
    rw [hs, C.sign_sq]
  simp only [linearPart_apply, map_sum, A.onForms_tmul, A.right_tmul, anti, hd, prod,
    C.sign_sq, neg_tmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← add_assoc, ← add_assoc, add_neg_cancel, zero_add, Finset.sum_comm]

/-- Coefficients placed in a single degree. -/
abbrev stalkComplex (n : ℤ) (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : Cubic.Twist.Complexes k :=
  ⟨Cubic.Twist.stalk n (Cubic.Flat.scalar k false V), rfl, rfl⟩

/-- Place the same representation in one specified degree. -/
abbrev stalk (n : ℤ) (M : A.Heart) : Bounded A where
  C := stalkComplex (k := k) n M.V
  θ := linearPart A (stalkComplex (k := k) n M.V).val M.X
  degree a i x hx := by
    cases a with
    | inl a =>
      rw [linearPart_coeff]
      simp only [Positive.drop, dropBy, Nat.cast_zero, sub_zero]
      exact Cubic.Twist.sign_mem (A := (stalkComplex (k := k) n M.V).val) (n := i)
        (v := M.X a x) (Cubic.Twist.axis_map (M.X a) hx)
    | inr j =>
      rw [linearPart_higher]
      exact zero_mem _
  flat := (linearPart_flat_iff _ _ _ (fun a x ↦ (map_zero (M.X a)).symm)
    (fun a x ↦ (map_smul (M.X a) ((-1 : k) ^ n) x).symm)).mpr M.rel

theorem stalk_X (n : ℤ) (M : A.Heart) (a : ι) (x : M.V) :
    (stalk n M).X a x = M.X a x := by
  rw [X_apply]
  change (stalk n M).M.sign (A.component (.inl a) (linearPart A (stalk n M).M M.X x)) = _
  rw [linearPart_coeff, Cubic.Twist.sign_sq]

theorem linearPart_map {C D : Cubic.Twist k} {f : C.V →ₗ[k] D.V}
    {X : ι → Module.End k C.V} {Y : ι → Module.End k D.V}
    (hf : Cubic.Twist.Strict C D f) (h : ∀ i x, Y i (f x) = f (X i x)) (x : C.V) :
    linearPart A D Y (f x) = f.rTensor A.P (linearPart A C X x) := by
  simp only [linearPart_apply, map_sum, rTensor_tmul, h, hf.sign]

theorem stalk_map (n : ℤ) {M N : A.Heart} {f : M.V →ₗ[k] N.V} (h : M.Hom N f) :
    Strict (stalk n M) (stalk n N) f := by
  have g : Cubic.Twist.Strict (stalk n M).M (stalk n N).M f :=
    chain (C := (stalk n M).C) (D := (stalk n N).C)
      (fun _ _ hx ↦ Cubic.Twist.axis_map f hx) (fun _ ↦ (map_zero f).symm)
  exact ⟨g, linearPart_map (A := A) (C := (stalk n M).M) (D := (stalk n N).M)
    (f := f) (X := M.X) (Y := N.X) g h⟩

theorem stalk_exact (n : ℤ) {M N L : A.Heart} (h : Rep.ShortExact M N L) :
    ShortExact (stalk n M) (stalk n N) (stalk n L) := by
  obtain ⟨i, p, hi, hp, inj, he, surj⟩ := h
  exact ⟨i, p, stalk_map n hi, stalk_map n hp, inj, he, surj⟩

/-- The map on K₀ induced by the unshifted flat connections. -/
def inclusion (A : Positive k ι J) : Rep.K₀ A.equations →+ K₀ A :=
  (Rep.relations _).descend (fun M ↦ cls (stalk 0 M))
    (fun _ _ _ h ↦ (stalk_exact 0 h).add) (fun _ h ↦ False.elim h)

@[simp] theorem inclusion_cls (M : A.Heart) :
    inclusion A (Rep.cls M) = cls (stalk 0 M) :=
  (Rep.relations _).descend_cls _ _ _ _

end CohesiveK.Bounded
