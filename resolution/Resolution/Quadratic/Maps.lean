module

public import Resolution.Quadratic.Identities

/-!
# Maps between the dg Lie algebroids of quadratic forms

Let `φ : R → S` be a homomorphism between rings of functions, for example the restriction to a
smaller open set, the passage to germs, or the composition with a map of bundles. A map `T` of free
modules that is linear over `φ` induces a homomorphism of the exterior algebras. If `T` is
compatible with the fibre coordinates, with the forms and with the derivatives in the fibre
directions, then this homomorphism commutes with the differentials, the brackets and the anchors of
Proposition 9.3.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped Matrix

namespace Resolution

/-! ### The homomorphism of exterior algebras -/

section ExteriorHom

variable {R S M N : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N] {φ : R →+* S}

/-- The homomorphism of exterior algebras that is induced by a map which is linear over a
homomorphism `φ` of rings. -/
def exteriorHom (T : M →ₛₗ[φ] N) : ExteriorAlgebra R M →+* ExteriorAlgebra S N :=
  letI : Algebra R (ExteriorAlgebra S N) :=
    ((algebraMap S (ExteriorAlgebra S N)).comp φ).toAlgebra' fun r x ↦ Algebra.commutes (φ r) x
  (ExteriorAlgebra.lift R (A := ExteriorAlgebra S N) ⟨
    { toFun v := ExteriorAlgebra.ι S (T v)
      map_add' v w := by rw [map_add, map_add]
      map_smul' r v := by
        rw [map_smulₛₗ, map_smul, Algebra.smul_def]
        rfl },
    fun v ↦ ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

variable (T : M →ₛₗ[φ] N)

theorem exteriorHom_algebraMap (r : R) :
    exteriorHom T (algebraMap R (ExteriorAlgebra R M) r) =
      algebraMap S (ExteriorAlgebra S N) (φ r) := by
  let : Algebra R (ExteriorAlgebra S N) :=
    ((algebraMap S (ExteriorAlgebra S N)).comp φ).toAlgebra' fun r x ↦ Algebra.commutes (φ r) x
  exact AlgHom.commutes (ExteriorAlgebra.lift R (A := ExteriorAlgebra S N) _) r

@[simp] theorem exteriorHom_ι (v : M) :
    exteriorHom T (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι S (T v) := by
  let : Algebra R (ExteriorAlgebra S N) :=
    ((algebraMap S (ExteriorAlgebra S N)).comp φ).toAlgebra' fun r x ↦ Algebra.commutes (φ r) x
  exact ExteriorAlgebra.lift_ι_apply R (A := ExteriorAlgebra S N) _ _ v

theorem exteriorHom_smul (r : R) (x : ExteriorAlgebra R M) :
    exteriorHom T (r • x) = φ r • exteriorHom T x := by
  rw [Algebra.smul_def, map_mul, exteriorHom_algebraMap, ← Algebra.smul_def]

theorem exteriorHom_ιMulti {k : ℕ} (u : Fin k → M) :
    exteriorHom T (ExteriorAlgebra.ιMulti R k u) = ExteriorAlgebra.ιMulti S k fun i ↦ T (u i) := by
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  exact congrArg (fun f ↦ (List.ofFn f).prod) (funext fun i ↦ exteriorHom_ι T (u i))

theorem exteriorHom_mem {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    exteriorHom T x ∈ ⋀[S]^k N := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [exteriorHom_ιMulti]
    exact ExteriorAlgebra.ιMulti_range S k ⟨_, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [exteriorHom_smul]
    exact Submodule.smul_mem _ _ hx

/-- For linear maps this is the map of exterior algebras of mathlib. -/
theorem exteriorHom_eq_map {M' : Type} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')
    (x : ExteriorAlgebra R M) : exteriorHom f x = ExteriorAlgebra.map f x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [exteriorHom_algebraMap, RingHom.id_apply, AlgHom.commutes]
  | ι v => rw [exteriorHom_ι, ExteriorAlgebra.map_apply_ι]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The construction is compatible with the composition of maps. -/
theorem exteriorHom_exteriorHom {Q P : Type} [CommRing Q] [AddCommGroup P] [Module Q P]
    {ψ : S →+* Q} (T' : N →ₛₗ[ψ] P) (x : ExteriorAlgebra R M) :
    exteriorHom T' (exteriorHom T x) = exteriorHom (φ := ψ.comp φ)
      { toFun v := T' (T v)
        map_add' v w := by rw [map_add, map_add]
        map_smul' r v := by rw [map_smulₛₗ, map_smulₛₗ, RingHom.comp_apply] } x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [exteriorHom_algebraMap, RingHom.comp_apply]
  | ι v => simp only [exteriorHom_ι, LinearMap.coe_mk, AddHom.coe_mk]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If two covectors correspond to each other, that is, `g (T v) = φ (f v)` for all `v`, then the
homomorphism of exterior algebras commutes with the contractions with `f` and `g`. -/
theorem contractLeft_exteriorHom {f : Module.Dual R M} {g : Module.Dual S N}
    (h : ∀ v, g (T v) = φ (f v)) (x : ExteriorAlgebra R M) :
    contractLeft g (exteriorHom T x) = exteriorHom T (contractLeft f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine (congrArg _ (exteriorHom_algebraMap T r)).trans ?_
    rw [contractLeft_algebraMap, contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have hv : exteriorHom T (ι 0 v) = ι 0 (T v) := exteriorHom_ι T v
    rw [contractLeft_ι_mul, map_sub, exteriorHom_smul, RingHom.map_mul, RingHom.map_mul, hv,
      contractLeft_ι_mul, hx, h]

private theorem involute_exteriorHom (x : ExteriorAlgebra R M) :
    involute (exteriorHom T x) = exteriorHom T (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine (congrArg _ (exteriorHom_algebraMap T r)).trans ?_
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (exteriorHom_algebraMap T r).symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have hv : exteriorHom T (ι 0 v) = ι 0 (T v) := exteriorHom_ι T v
    rw [map_mul, map_mul, map_mul, map_mul, hv, hx, involute_ι, involute_ι, map_neg, hv]

/-- The component of degree zero of the image is the image under `φ` of the component of degree
zero. -/
private theorem algebraMapInv_exteriorHom (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (exteriorHom T x) = φ (ExteriorAlgebra.algebraMapInv x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [exteriorHom_algebraMap, ExteriorAlgebra.algebraMap_leftInverse _ _]
  | ι v => simp [ExteriorAlgebra.algebraMapInv]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The component of degree one of the image is the image under `T` of the component of degree
one. -/
theorem ιInv_exteriorHom (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ιInv (exteriorHom T x) = T (ExteriorAlgebra.ιInv x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine (congrArg _ (exteriorHom_algebraMap T r)).trans ?_
    exact (ιInv_scalar _).trans ((congrArg T (ιInv_scalar r)).trans (map_zero T)).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | ι_mul x v hx =>
    have hv : exteriorHom T (ι 0 v) = ExteriorAlgebra.ι S (T v) := exteriorHom_ι T v
    rw [map_mul, hv, ιInv_ι_mul, algebraMapInv_exteriorHom, ← map_smulₛₗ]
    exact congrArg T (ιInv_ι_mul v x).symm

end ExteriorHom

/-! ### Maps of free modules -/

section Free

variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} {n m : ℕ}
  (T : (Fin n → R) →ₛₗ[φ] (Fin m → S))

/-- The matrix entries `T(eₖ)ᵢ` determine the map. -/
theorem semilinear_apply (v : Fin n → R) (i : Fin m) :
    T v i = ∑ k, φ (v k) * T (Pi.single k 1) i := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The contraction of the image of an exterior element with a coordinate. -/
private theorem lower_exteriorHom (i : Fin m) (x : ExteriorAlgebra R (Fin n → R)) :
    lower i (exteriorHom T x) = ∑ k, T (Pi.single k 1) i • exteriorHom T (lower k x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine (congrArg _ (exteriorHom_algebraMap T r)).trans ?_
    simp only [lower, contractLeft_algebraMap, map_zero, smul_zero, Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  | ι_mul x v hx =>
    have hv : exteriorHom T (ι 0 v) = ι 0 (T v) := exteriorHom_ι T v
    rw [lower] at hx ⊢
    simp only [lower, map_mul, hv, contractLeft_ι_mul, hx, map_sub, exteriorHom_smul,
      LinearMap.proj_apply, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]
    congr 1
    rw [semilinear_apply T v i, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]

/-- If two forms correspond to each other, then so do the brackets that are defined by them. -/
private theorem bigBracket_exteriorHom {B : Matrix (Fin n) (Fin n) R}
    {B' : Matrix (Fin m) (Fin m) S}
    (h : ∀ k l, φ (B k l) = T (Pi.single k 1) ⬝ᵥ B' *ᵥ T (Pi.single l 1))
    (x y : ExteriorAlgebra R (Fin n → R)) :
    bigBracket B' (exteriorHom T x) (exteriorHom T y) = exteriorHom T (bigBracket B x y) := by
  have left (i j : Fin m) : B' i j • (involute (lower i (exteriorHom T x)) *
      lower j (exteriorHom T y)) = ∑ k, ∑ l, (T (Pi.single k 1) i * (B' i j *
        T (Pi.single l 1) j)) • (exteriorHom T (involute (lower k x)) *
          exteriorHom T (lower l y)) := by
    simp only [lower_exteriorHom, map_sum, map_smul, involute_exteriorHom, Finset.sum_mul_sum,
      smul_mul_smul_comm, Finset.smul_sum, smul_smul, mul_left_comm]
  have right (k l : Fin n) : exteriorHom T (B k l • (involute (lower k x) * lower l y)) =
      ∑ i, ∑ j, (T (Pi.single k 1) i * (B' i j * T (Pi.single l 1) j)) •
        (exteriorHom T (involute (lower k x)) * exteriorHom T (lower l y)) := by
    rw [exteriorHom_smul, map_mul, h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_smul]
  simp only [bigBracket_apply, map_sum, left, right]
  simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x' : Fin m × Fin m) (y' : Fin n × Fin n) ↦ (T (Pi.single y'.1 1) x'.1 *
      (B' x'.1 x'.2 * T (Pi.single y'.2 1) x'.2)) • (exteriorHom T (involute (lower y'.1 x)) *
        exteriorHom T (lower y'.2 y)))

/-- Let two derivations correspond to each other, and let the second one annihilate the matrix
entries of `T`. Then their actions on the coefficients of exterior elements correspond to each
other. -/
private theorem onCoefficients_exteriorHom {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] [Algebra 𝕜 S]
    {X : Derivation 𝕜 R R} {Y : Derivation 𝕜 S S} (h : ∀ r, Y (φ r) = φ (X r))
    (const : ∀ k i, Y (T (Pi.single k 1) i) = 0) (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients Y (exteriorHom T x) = exteriorHom T (onCoefficients X x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [exteriorHom_algebraMap, onCoefficients_scalar, onCoefficients_scalar, h,
      exteriorHom_algebraMap]
  | ι v =>
    rw [exteriorHom_ι, onCoefficients_ι, onCoefficients_ι, exteriorHom_ι]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [semilinear_apply T v i, semilinear_apply T, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [h, const, mul_comm]
  | mul x y hx hy =>
    rw [map_mul, onCoefficients_mul, onCoefficients_mul, hx, hy, map_add, map_mul, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map of the exterior elements without components of degree zero and one that is induced by
`T`. -/
def tailMap : exteriorTail R n →ₛₗ[φ] exteriorTail S m where
  toFun x := ⟨exteriorHom T x, by
    refine Submodule.iSup_induction _ (motive := fun x ↦ exteriorHom T x ∈ exteriorTail S m) x.2
      (fun i x hx ↦ ?_) ?_ fun x y hx hy ↦ ?_
    · exact exteriorPower_le_exteriorTail S m (Nat.le_add_left 2 i) (exteriorHom_mem T hx)
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy⟩
  map_add' x y := Subtype.ext (map_add (exteriorHom T) _ _)
  map_smul' r x := Subtype.ext (exteriorHom_smul T r _)

@[simp] theorem coe_tailMap (x : exteriorTail R n) :
    (tailMap T x : ExteriorAlgebra S (Fin m → S)) = exteriorHom T x := rfl

/-- The image of a product of vectors is the product of their images. -/
theorem tailMap_wedge {k : ℕ} (u : Fin (k + 2) → Fin n → R) :
    tailMap T (wedge u) = wedge fun i ↦ T (u i) :=
  Subtype.ext (exteriorHom_ιMulti T u)

end Free

/-! ### Maps of strict dg Lie algebroids -/

/-- A map of strict dg Lie algebroids over a homomorphism `φ` of the rings of functions: the usual
notion of a morphism of Lie–Rinehart algebras, for graded modules with a differential. It has the
direction of the pull-back of functions. It is linear over `φ`, preserves the degrees, and commutes
with the differentials, the brackets and the anchors. It is not required that `φ` is linear over
`𝕜`. -/
structure StrictDGLieAlgebroid.IsMap {𝕜 R S L L' : Type} [CommRing 𝕜] [CommRing R] [CommRing S]
    [Algebra 𝕜 R] [Algebra 𝕜 S] [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module S L']
    (A : StrictDGLieAlgebroid 𝕜 R L) (A' : StrictDGLieAlgebroid 𝕜 S L') {φ : R →+* S}
    (Φ : L →ₛₗ[φ] L') : Prop where
  mem_part : ∀ {i a}, a ∈ A.part i → Φ a ∈ A'.part i
  map_d : ∀ a, Φ (A.d a) = A'.d (Φ a)
  map_bracket : ∀ a b, Φ (A.bracket a b) = A'.bracket (Φ a) (Φ b)
  map_anchor : ∀ a r, φ (A.anchor a r) = A'.anchor (Φ a) (φ r)

/-! ### Maps of quadratic data -/

namespace QuadraticData

variable {𝕜 R S : Type} [CommRing 𝕜] [CommRing R] [CommRing S] [Algebra 𝕜 R] [Algebra 𝕜 S]
  {φ : R →+* S} {n m : ℕ}

/-- A map `T` of the free modules, linear over a homomorphism `φ` of the rings of functions, is
compatible with two sets of data: it takes the vector of the fibre coordinates to the vector of the
fibre coordinates, it preserves the forms, and the derivative along `eₖ` corresponds to the one
along `T eₖ`. The components of `T eₖ` are constant along the fibres. -/
structure IsMap (A : QuadraticData 𝕜 R n) (A' : QuadraticData 𝕜 S m)
    (T : (Fin n → R) →ₛₗ[φ] (Fin m → S)) : Prop where
  map_coordinate : T A.coordinate = A'.coordinate
  map_form : ∀ k l, φ (A.form k l) = T (Pi.single k 1) ⬝ᵥ A'.form *ᵥ T (Pi.single l 1)
  map_vertical : ∀ k r, φ (A.vertical k r) = A'.field (T (Pi.single k 1)) (φ r)
  vertical_eq_zero : ∀ i k j, A'.vertical i (T (Pi.single k 1) j) = 0

namespace IsMap

variable {A : QuadraticData 𝕜 R n} {A' : QuadraticData 𝕜 S m} {T : (Fin n → R) →ₛₗ[φ] (Fin m → S)}
  (h : A.IsMap A' T)
include h

/-- The map preserves the values of the forms. -/
theorem map_dotProduct (u v : Fin n → R) :
    T u ⬝ᵥ A'.form *ᵥ T v = φ (u ⬝ᵥ A.form *ᵥ v) := by
  have expand (w : Fin n → R) : T w = ∑ k, φ (w k) • T (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smulₛₗ]
  rw [expand u, expand v]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, ← h.map_form]
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The covectors `B(ξ, ·)` correspond to each other. -/
private theorem covector_gradient (v : Fin n → R) :
    covector A'.gradient (T v) = φ (covector A.gradient v) := by
  have (T : Type) [CommRing T] [Algebra 𝕜 T] {n : ℕ} (D : QuadraticData 𝕜 T n) (v : Fin n → T) :
      covector D.gradient v = v ⬝ᵥ D.form *ᵥ D.coordinate := by
    rw [covector_apply]
    rfl
  rw [this, this, ← h.map_coordinate, h.map_dotProduct]

theorem map_field (v : Fin n → R) (r : R) : A'.field (T v) (φ r) = φ (A.field v r) := by
  rw [field_apply, field_apply, map_sum]
  simp only [semilinear_apply T v, map_mul, h.map_vertical, field_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

theorem map_contraction (x : ExteriorAlgebra R (Fin n → R)) :
    A'.contraction (exteriorHom T x) = exteriorHom T (A.contraction x) :=
  contractLeft_exteriorHom T h.covector_gradient x

theorem map_differential (x : ExteriorAlgebra R (Fin n → R)) :
    A'.differential (exteriorHom T x) = exteriorHom T (A.differential x) := by
  simp only [differential, LinearMap.sub_apply, LinearMap.comp_apply, h.map_contraction, map_sub,
    ιInv_exteriorHom, exteriorHom_ι]

theorem map_anchor (x : ExteriorAlgebra R (Fin n → R)) (r : R) :
    A'.anchor (exteriorHom T x) (φ r) = φ (A.anchor x r) := by
  have (T : Type) [CommRing T] [Algebra 𝕜 T] {n : ℕ} (D : QuadraticData 𝕜 T n)
      (x : ExteriorAlgebra T (Fin n → T)) :
      D.anchor x = D.field (ExteriorAlgebra.ιInv (D.contraction x)) := rfl
  rw [this, this, h.map_contraction, ιInv_exteriorHom, h.map_field]

theorem map_bracket (x y : ExteriorAlgebra R (Fin n → R)) :
    A'.bracket (exteriorHom T x) (exteriorHom T y) = exteriorHom T (A.bracket x y) := by
  have const (x : ExteriorAlgebra S (Fin m → S)) (k : Fin n) (i : Fin m) :
      A'.anchor x (T (Pi.single k 1) i) = 0 := by
    refine (A'.field_apply _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [h.vertical_eq_zero, mul_zero]
  rw [bracket_apply, bracket_apply, bigBracket_exteriorHom T h.map_form,
    onCoefficients_exteriorHom T (h.map_anchor x) (const _),
    onCoefficients_exteriorHom T (h.map_anchor y) (const _), map_sub, map_add]

/-- A map of quadratic data gives a map of the dg Lie algebroids. -/
theorem algebroid : A.algebroid.IsMap A'.algebroid (tailMap T) where
  mem_part {i a} ha := by
    change exteriorHom T a ∈ ⋀[S]^(i + 2) (Fin m → S)
    exact exteriorHom_mem T ha
  map_d a := Subtype.ext (h.map_differential a).symm
  map_bracket a b := Subtype.ext (h.map_bracket a b).symm
  map_anchor a r := (h.map_anchor a r).symm

end IsMap

end QuadraticData

end Resolution
