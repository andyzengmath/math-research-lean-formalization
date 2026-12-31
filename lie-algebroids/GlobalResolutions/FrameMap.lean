module

public import GlobalResolutions.FrameCoordinates
public import GlobalResolutions.FrameExtension

@[expose] public section

/-!
# Evaluating a linear map in two frames

Source and target may have different finite free presentations, even for
the identity of one module.
-/

open scoped Matrix.Norms.Operator TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {A M N L : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    {m n l a b c : ℕ}

/-- From the source columns into its free presentation, across the
evaluated map between presentations, then into the target rows. -/
def inFrames (χ : A →+* ℝ) (r : (Fin m → A) →ₗ[A] M) (i : N →ₗ[A] Fin n → A)
    (C : Matrix (Fin m) (Fin a) ℝ) (D : Matrix (Fin b) (Fin n) ℝ) (f : M →ₗ[A] N) :
    Matrix (Fin b) (Fin a) ℝ :=
  D * (LinearMap.toMatrix' (i.comp (f.comp r))).map χ * C

theorem extends_inFrames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {χ : E → A →+* ℝ}
    (r : (Fin m → A) →ₗ[A] M) (i : N →ₗ[A] Fin n → A)
    {C : E → Matrix (Fin m) (Fin a) ℝ} {D : E → Matrix (Fin b) (Fin n) ℝ}
    (f : M →ₗ[A] N) (hs : ∀ u, Extends S (fun z => χ z u)) (hc : Extends S C)
    (hd : Extends S D) :
    Extends S (fun z => inFrames (χ z) r i (C z) (D z) f) :=
  (hd.matrix_mul (extends_matrix fun j k => hs (i (f (r (Pi.single k 1))) j))).matrix_mul hc

variable {χ : A →+* ℝ} {i : M →ₗ[A] Fin m → A} {r : (Fin m → A) →ₗ[A] M}
    {j : N →ₗ[A] Fin n → A} {s : (Fin n → A) →ₗ[A] N} {k : L →ₗ[A] Fin l → A}
    {C : Matrix (Fin m) (Fin a) ℝ} {D : Matrix (Fin a) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin b) ℝ} {H : Matrix (Fin b) (Fin n) ℝ}
    {R : Matrix (Fin c) (Fin l) ℝ}

theorem inFrames_id (h : C * D = χ.mapMatrix (projection i r)) (h' : D * C = 1) :
    inFrames χ r i C D LinearMap.id = 1 := by
  rw [inFrames, LinearMap.id_comp, ← projection, ← RingHom.mapMatrix_apply, ← h,
    ← Matrix.mul_assoc, h', Matrix.one_mul, h']

/-- The intermediate projection cancels even when the two outside frames
have unrelated ambient dimensions. -/
theorem inFrames_comp (f : M →ₗ[A] N) (g : N →ₗ[A] L)
    (h : s.comp j = LinearMap.id) (hp : B * H = χ.mapMatrix (projection j s)) :
    inFrames χ s k B R g * inFrames χ r j C H f = inFrames χ r k C R (g.comp f) := by
  have e : (k.comp (g.comp s)).comp (j.comp s) = k.comp (g.comp s) := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc s j s, h,
      LinearMap.id_comp]
  have e' : (k.comp (g.comp s)).comp (j.comp (f.comp r)) = k.comp ((g.comp f).comp r) := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ j s, h,
      LinearMap.id_comp, LinearMap.comp_assoc r]
  rw [inFrames, inFrames, inFrames, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ B, hp, RingHom.mapMatrix_apply, projection,
    Matrix.mul_assoc R, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, e,
    Matrix.mul_assoc R, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, e']

theorem inFrames_inverse {j : M →ₗ[A] Fin n → A} {s : (Fin n → A) →ₗ[A] M}
    (hi : r.comp i = LinearMap.id) (hj : s.comp j = LinearMap.id)
    (hp : C * D = χ.mapMatrix (projection i r)) (hp' : D * C = 1)
    (hq : B * H = χ.mapMatrix (projection j s)) (hq' : H * B = 1) :
    inFrames χ s i B D LinearMap.id * inFrames χ r j C H LinearMap.id = 1 ∧
    inFrames χ r j C H LinearMap.id * inFrames χ s i B D LinearMap.id = 1 := by
  constructor
  · rw [inFrames_comp _ _ hj hq, LinearMap.id_comp, inFrames_id hp hp']
  · rw [inFrames_comp _ _ hi hp, LinearMap.id_comp, inFrames_id hq hq']

private theorem evaluated_mulVec (χ : A →+* ℝ) (f : (Fin m → A) →ₗ[A] Fin n → A)
    (v : Fin m → A) :
    ((LinearMap.toMatrix' f).map χ).mulVec (χ ∘ v) = χ ∘ f v := by
  funext a
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec, Function.comp_apply]

/-- The matrix represents base change on the whole tensor fiber. In particular
the transition for the identity map compares coordinates on the same fiber. -/
theorem inFrames_apply [Algebra A ℝ] (f : M →ₗ[A] N)
    {e : (ℝ ⊗[A] M) ≃ₗ[ℝ] (Fin a → ℝ)} {e' : (ℝ ⊗[A] N) ≃ₗ[ℝ] (Fin b → ℝ)}
    (hi : r.comp i = LinearMap.id)
    (hp : C * D = (algebraMap A ℝ).mapMatrix (projection i r))
    (he : ∀ v, e (1 ⊗ₜ[A] v) = D.mulVec (algebraMap A ℝ ∘ i v))
    (he' : ∀ v, e' (1 ⊗ₜ[A] v) = H.mulVec (algebraMap A ℝ ∘ j v))
    (w : ℝ ⊗[A] M) :
    (inFrames (algebraMap A ℝ) r j C H f).mulVec (e w) = e' (f.baseChange ℝ w) := by
  have hr (v : M) : r (i v) = v := LinearMap.congr_fun hi v
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, Matrix.mulVec_add, hx, hy, map_add, map_add]
  | tmul t v =>
    have ht : t ⊗ₜ[A] v = t • ((1 : ℝ) ⊗ₜ[A] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, map_smul, map_smul, Matrix.mulVec_smul, LinearMap.baseChange_tmul,
      he, he', inFrames, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ C, hp,
      RingHom.mapMatrix_apply, projection, evaluated_mulVec, LinearMap.comp_apply, hr,
      ← Matrix.mulVec_mulVec, evaluated_mulVec, LinearMap.comp_apply,
      LinearMap.comp_apply, hr]

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
