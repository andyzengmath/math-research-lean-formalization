module

public import GlobalResolutions.BalancedModule

@[expose] public section

/-!
# Differentials and homogeneous maps of right modules

All operators are real linear. The Leibniz rules include the differential of a
degree-zero scalar. A morphism of degree m has ordinary right linearity even
when m is odd.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M N : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {α : RingGrade A} {β : RingGrade B}

/-- A differential `d` on the graded algebra `A`: a real linear map of degree one with `d ∘ d = 0`
and the graded Leibniz rule `d (x y) = d x · y + (-1) ^ |x| x · d y`. -/
structure Differential (α : RingGrade A) where
  /-- The real linear map `d`. -/
  toLinearMap : A →ₗ[ℝ] A
  degree : ∀ {i : ℤ} {x : A}, x ∈ α.grade.part i → toLinearMap x ∈ α.grade.part (i + 1)
  square : ∀ x, toLinearMap (toLinearMap x) = 0
  leibniz : ∀ {i : ℤ} {x : A}, x ∈ α.grade.part i → ∀ y,
    toLinearMap (x * y) = toLinearMap x * y + koszul i • (x * toLinearMap y)

/-- The homomorphism `f` of graded algebras commutes with the differentials. -/
def ScalarMap.Commutes (f : ScalarMap α β) (d : Differential α) (e : Differential β) : Prop :=
  ∀ a, f.hom (d.toLinearMap a) = e.toLinearMap (f.hom a)

/-- A flat connection on the graded right module `V` over the dg algebra `(A, d)`: a real linear map
`D` of degree one with `D ∘ D = 0` and `D (x · a) = D x · a + (-1) ^ |x| x · d a`. -/
structure Connection (V : Right α M) (d : Differential α) where
  /-- The real linear map `D`. -/
  toLinearMap : M →ₗ[ℝ] M
  degree : ∀ {i : ℤ} {x : M}, x ∈ V.grade.part i → toLinearMap x ∈ V.grade.part (i + 1)
  square : ∀ x, toLinearMap (toLinearMap x) = 0
  leibniz : ∀ {i : ℤ} {x : M}, x ∈ V.grade.part i → ∀ a,
    toLinearMap (V.act x a) = V.act (toLinearMap x) a + koszul i • V.act x (d.toLinearMap a)

/-- The real linear map `F` from `V` to `W` is right linear and homogeneous of degree `m`. There is
no sign in the formula `F (x · a) = F x · a`. -/
structure Morphism (V : Right α M) (W : Right α N) (m : ℤ) (F : M →ₗ[ℝ] N) : Prop where
  degree : ∀ {i : ℤ} {x : M}, x ∈ V.grade.part i → F x ∈ W.grade.part (i + m)
  linear : ∀ x a, F (V.act x a) = W.act (F x) a

end GlobalResolutions.Kernel.Balanced
