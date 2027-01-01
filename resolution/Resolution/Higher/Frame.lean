module

public import Resolution.Euler.Anchor
public import Resolution.Higher.Grading
public import Resolution.Perfection.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Frames of derivations on the tube

A smooth vector field on an open set defines a derivation of the algebra of the smooth functions on
this set (`alongFieldOn`).

The constant frame of the tube consists of the fields of a basis of the parameter space and of the
normal coordinate fields. It acts by derivations on the smooth functions on the open sets of the
tube, and on the polynomials in the normal variables whose coefficients are smooth functions of the
parameters. These derivations commute and are linearly independent. On the polynomials they have the
weights `0` for the parameters and `-1` for the normal variables. They also give the Lie bracket of
two vector fields whose coefficients in the constant frame are such polynomials.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

/-! ### Derivatives of smooth functions on an open set -/

section Directional

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X} {Y : X → X}

/-- If `g` extends `f`, then at the points of the open set `U` it has the same derivative as the
extension of `f` by zero. -/
theorem fderiv_extend {f : U → ℝ} {g : X → ℝ} (h : ∀ x : U, g x = f x) (x : U) :
    fderiv ℝ (extend f) x = fderiv ℝ g x := by
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with z hz
  exact (extend_of_mem f hz).trans (h ⟨z, hz⟩).symm

/-- The derivative of a smooth function on an open set along a vector field that is smooth on this
set. -/
def alongFieldFun (hY : ContDiffOn ℝ ∞ Y U) (f : smoothOn U) : smoothOn U :=
  ⟨fun x ↦ fderiv ℝ (extend f.1) x (Y x), fun x ↦ fderiv ℝ (extend f.1) x (Y x),
    ((contDiffOn_extend f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply hY, fun _ ↦ rfl⟩

/-- The extension by zero of a smooth function is differentiable at the points of the open set. -/
theorem differentiableAt_extend (f : smoothOn U) (x : U) : DifferentiableAt ℝ (extend f.1) x :=
  ((contDiffOn_extend f).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)

private theorem alongFieldFun_add (hY : ContDiffOn ℝ ∞ Y U) (f g : smoothOn U) :
    alongFieldFun hY (f + g) = alongFieldFun hY f + alongFieldFun hY g := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change fderiv ℝ (extend (f + g).1) x (Y x) = _
  rw [fderiv_extend (g := fun z ↦ extend f.1 z + extend g.1 z)
    (fun z ↦ by simp),
    fderiv_fun_add (differentiableAt_extend f x) (differentiableAt_extend g x)]
  rfl

private theorem alongFieldFun_smul (hY : ContDiffOn ℝ ∞ Y U) (r : ℝ) (f : smoothOn U) :
    alongFieldFun hY (r • f) = r • alongFieldFun hY f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change fderiv ℝ (extend (r • f).1) x (Y x) = _
  rw [fderiv_extend (g := fun z ↦ r • extend f.1 z)
    (fun z ↦ by simp),
    fderiv_fun_const_smul (differentiableAt_extend f x)]
  rfl

private theorem alongFieldFun_mul (hY : ContDiffOn ℝ ∞ Y U) (f g : smoothOn U) :
    alongFieldFun hY (f * g) = f • alongFieldFun hY g + g • alongFieldFun hY f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change fderiv ℝ (extend (f * g).1) x (Y x) = _
  rw [fderiv_extend (g := fun z ↦ extend f.1 z * extend g.1 z)
    (fun z ↦ by simp),
    fderiv_fun_mul (differentiableAt_extend f x) (differentiableAt_extend g x),
    extend_coe, extend_coe]
  rfl

/-- The derivation of the algebra of smooth functions on `U` along a vector field that is smooth
on `U`. -/
def alongFieldOn (hY : ContDiffOn ℝ ∞ Y U) : Derivation ℝ (smoothOn U) (smoothOn U) :=
  Derivation.mk' ⟨⟨alongFieldFun hY, by exact alongFieldFun_add hY⟩,
    by exact alongFieldFun_smul hY⟩ (by exact alongFieldFun_mul hY)

/-- The derivation is the usual derivative of any function that extends the given one. -/
theorem alongFieldOn_apply (hY : ContDiffOn ℝ ∞ Y U) {f : smoothOn U} {g : X → ℝ}
    (h : ∀ x : U, g x = f.1 x) (x : U) : (alongFieldOn hY f).1 x = fderiv ℝ g x (Y x) :=
  congrArg (· (Y x)) (fderiv_extend h x)

/-- The derivation along a combination of vector fields whose coefficients are smooth functions
on `U`. -/
theorem alongFieldOn_eq_sum {ι : Type} [Fintype ι] {Z : ι → X → X}
    (hZ : ∀ i, ContDiffOn ℝ ∞ (Z i) U) (hY : ContDiffOn ℝ ∞ Y U) {f : ι → smoothOn U}
    (h : ∀ x : U, Y x = ∑ i, (f i).1 x • Z i x) :
    alongFieldOn hY = ∑ i, f i • alongFieldOn (hZ i) := by
  refine Derivation.ext fun g ↦ Subtype.ext (funext fun x ↦ ?_)
  have value : (∑ i, f i • alongFieldOn (hZ i) g).1 x =
      ∑ i, (f i).1 x * fderiv ℝ (extend g.1) x (Z i x) :=
    map_sum (evalAt x : smoothOn U →+* ℝ) _ _
  rw [_root_.sum_apply]
  refine Eq.trans ?_ value.symm
  rw [alongFieldOn_apply hY (g := extend g.1) (extend_coe g.1), h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

/-- The derivation along the product of a vector field with a function. -/
theorem alongFieldOn_smul {Z : X → X} (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U)
    {f : smoothOn U} (h : ∀ x : U, Z x = f.1 x • Y x) :
    alongFieldOn hZ = f • alongFieldOn hY := by
  refine (alongFieldOn_eq_sum (ι := Unit) (Z := fun _ ↦ Y) (fun _ ↦ hY) hZ (f := fun _ ↦ f)
    fun x ↦ ?_).trans (by simp)
  simpa using h x

/-- The derivations along two vector fields commute if the bracket of the fields vanishes on the
open set. -/
theorem alongFieldOn_comm {Z : X → X} (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U)
    (h : ∀ x : U, lieBracket ℝ Y Z x = 0) : ⁅alongFieldOn hY, alongFieldOn hZ⁆ = 0 := by
  refine Derivation.ext fun f ↦ (Derivation.commutator_apply f).trans
    (sub_eq_zero.mpr (Subtype.ext (funext fun x ↦ ?_)))
  have near := U.isOpen.mem_nhds x.2
  have eq := fderiv_apply_lieBracket ((contDiffOn_extend f).contDiffAt near) (by simp)
    ((hY.contDiffAt near).differentiableAt (by simp))
    ((hZ.contDiffAt near).differentiableAt (by simp))
  rw [h, map_zero] at eq
  rw [alongFieldOn_apply hY (g := fun z ↦ fderiv ℝ (extend f.1) z (Z z)) fun _ ↦ rfl,
    alongFieldOn_apply hZ (g := fun z ↦ fderiv ℝ (extend f.1) z (Y z)) fun _ ↦ rfl]
  exact sub_eq_zero.mp eq.symm

variable (U) in
/-- The derivative in the constant direction `v`, as a derivation of the algebra of smooth functions
on `U`. -/
def directional (v : X) : Derivation ℝ (smoothOn U) (smoothOn U) :=
  alongFieldOn (Y := fun _ ↦ v) contDiffOn_const

/-- The derivation is the usual derivative of any function that extends the given one. -/
theorem directional_apply (v : X) {f : smoothOn U} {g : X → ℝ} (h : ∀ x : U, g x = f.1 x) (x : U) :
    (directional U v f).1 x = fderiv ℝ g x v :=
  alongFieldOn_apply contDiffOn_const h x

theorem lie_directional (v w : X) : ⁅directional U v, directional U w⁆ = 0 :=
  alongFieldOn_comm _ _ fun x ↦ by simp [lieBracket]

end Directional

/-! ### Derivations of the coefficients of polynomials -/

section Coefficientwise

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c : ℕ}

/-- A derivation `d` of the coefficients as a derivation of the polynomials that vanishes on the
variables. -/
def coefficientwise (d : Derivation k S S) :
    Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S) :=
  Derivation.mk'
    { toFun := AddMonoidAlgebra.map (d : S →ₗ[k] S).toAddMonoidHom
      map_add' := AddMonoidAlgebra.map_add _
      map_smul' := fun r P ↦ MvPolynomial.ext _ _ fun l ↦ d.map_smul r (P.coeff l) }
    fun P Q ↦ MvPolynomial.ext _ _ fun l ↦ by
      change d ((P * Q).coeff l) = _
      rw [smul_eq_mul, smul_eq_mul, mul_comm Q, AddMonoidAlgebra.coeff_add, add_apply,
        coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (Q.coeff x.2)]
      rfl

theorem coeff_coefficientwise (d : Derivation k S S) (P : MvPolynomial (Fin c) S)
    (l : Fin c →₀ ℕ) : (coefficientwise d P).coeff l = d (P.coeff l) := rfl

end Coefficientwise

/-! ### The constant frame -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}

variable (V c) in
/-- The constant frame of the tube as derivations of the polynomials with smooth coefficients: the
derivatives of the coefficients in the directions of the basis `β`, and the partial derivatives in
the normal variables. -/
def polyFrame (β : Module.Basis (Fin e) ℝ E) :
    Fin (e + c) → Derivation ℝ (Poly V c) (Poly V c) :=
  Fin.append (fun i ↦ coefficientwise (directional V (β i)))
    fun j ↦ (pderiv j).restrictScalars ℝ

/-- The constant frame of the tube as derivations of the smooth functions on an open set `U` of the
tube. -/
def smoothFrame (β : Module.Basis (Fin e) ℝ E) (U : Opens (E × Coord c)) :
    Fin (e + c) → Derivation ℝ (smoothOn U) (smoothOn U) :=
  fun a ↦ directional U (frame β a)

variable (β : Module.Basis (Fin e) ℝ E)

section Tube

variable {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V)

/-- A constant polynomial `b` defines the function `(s, y) ↦ b s` on the tube. -/
theorem toSmooth_C_apply (b : smoothOn V) (x : U) :
    (toSmooth hU (C b)).1 x = b.1 ⟨x.1.1, hU x x.2⟩ := by
  rw [toSmooth_apply, value_of_mem _ (hU x x.2), fibre, map_C, eval_C]
  rfl

/-- The derivative of a function of the parameters in the direction `v` is its derivative in the
direction of the first component of `v`. -/
theorem directional_toSmooth_C_apply (v : E × Coord c) (b : smoothOn V) (x : U) :
    (directional U v (toSmooth hU (C b))).1 x = (directional V v.1 b).1 ⟨x.1.1, hU x x.2⟩ := by
  rw [directional_apply v (g := fun z ↦ extend b.1 z.1) fun z ↦
    (extend_of_mem b.1 (hU z z.2)).trans (toSmooth_C_apply hU b z).symm]
  have := (differentiableAt_extend b ⟨x.1.1, hU x x.2⟩).hasFDerivAt.comp x.1 hasFDerivAt_fst
  exact congrArg (· v) this.fderiv

/-- The derivative of a normal coordinate in the direction `v` is the corresponding component of
`v`. -/
theorem directional_toSmooth_X_apply (v : E × Coord c) (j : Fin c) (x : U) :
    (directional U v (toSmooth hU (X j))).1 x = v.2 j := by
  rw [directional_apply v (g := fun z ↦ z.2 j) fun z ↦ by
    rw [toSmooth_apply, value_of_mem _ (hU z z.2), fibre, map_X, eval_X]]
  exact fderiv_coordinate j x.1 v

end Tube

/-- The constant frame acts on the functions of the parameters by the derivatives in the directions
of its components in the parameter space. -/
private theorem frame_polyFrame_C (a : Fin (e + c)) (b : smoothOn V) :
    polyFrame V c β a (C b) = C (directional V (frame (c := c) β a).1 b) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
  · rw [frame, polyFrame, Fin.append_left, Fin.append_left]
    refine MvPolynomial.ext _ _ fun l ↦ ?_
    rw [coeff_coefficientwise, coeff_C, coeff_C, apply_ite (directional V (β i)), map_zero]
  · rw [frame, polyFrame, Fin.append_right, Fin.append_right,
      show directional V (0, Pi.single i 1).1 b = 0 from Subtype.ext (funext fun _ ↦ map_zero _),
      map_zero]
    exact pderiv_C

/-- The constant frame maps the normal coordinates to its normal components. -/
private theorem frame_polyFrame_X (a : Fin (e + c)) (j : Fin c) :
    polyFrame V c β a (X j) = C (algebraMap ℝ _ ((frame β a).2 j)) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
  · rw [frame, polyFrame, Fin.append_left, Fin.append_left]
    refine MvPolynomial.ext _ _ fun l ↦ ?_
    rw [coeff_coefficientwise, coeff_X, apply_ite (directional V (β i)), Derivation.map_one_eq_zero,
      map_zero, ite_self]
    simp
  · rw [frame, polyFrame, Fin.append_right, Fin.append_right]
    change pderiv i (X j) = C (algebraMap ℝ _ ((Pi.single i 1 : Coord c) j))
    obtain rfl | ne := eq_or_ne j i
    · rw [pderiv_X_self, Pi.single_eq_same, map_one, map_one]
    · rw [pderiv_X_of_ne ne, Pi.single_eq_of_ne ne, map_zero, map_zero]

/-- The functions defined by polynomials have the derivatives that are given by the derivations of
the polynomials. -/
theorem smoothFrame_toSmooth {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V) (a : Fin (e + c))
    (P : Poly V c) : smoothFrame β U a (toSmooth hU P) = toSmooth hU (polyFrame V c β a P) := by
  have add (P Q : Poly V c) : toSmooth hU (P + Q) = toSmooth hU P + toSmooth hU Q :=
    (toSmooth hU).toRingHom.map_add P Q
  have coordinate (j : Fin c) :
      smoothFrame β U a (toSmooth hU (X j)) = toSmooth hU (polyFrame V c β a (X j)) := by
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [smoothFrame, directional_toSmooth_X_apply, frame_polyFrame_X, toSmooth_C_apply]
    rfl
  induction P using MvPolynomial.induction_on with
  | C b =>
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [smoothFrame, directional_toSmooth_C_apply, frame_polyFrame_C, toSmooth_C_apply]
  | add P Q hP hQ => rw [add, map_add, map_add, add, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, add, hP, coordinate, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul]

theorem lie_smoothFrame (U : Opens (E × Coord c)) (a b : Fin (e + c)) :
    ⁅smoothFrame β U a, smoothFrame β U b⁆ = 0 :=
  lie_directional _ _

/-- Derivations are linearly independent if there are elements on which they take the values of the
unit matrix. -/
private theorem frame_linearIndependent_of_dual {ι k R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing k] [CommRing R] [Algebra k R] {D : ι → Derivation k R R} (t : ι → R)
    (h : ∀ a b, D a (t b) = if a = b then 1 else 0) : LinearIndependent R D := by
  refine Fintype.linearIndependent_iff.mpr fun u hu b ↦ ?_
  have := congrArg (· (t b)) hu
  simpa [_root_.sum_apply, h] using this

/-- The coordinates of the constant frame in the parameter space are entries of the unit matrix. -/
private theorem frame_repr_frame (a : Fin (e + c)) (i : Fin e) :
    β.repr (frame (c := c) β a).1 i = if a = Fin.castAdd c i then 1 else 0 := by
  induction a using Fin.addCases with
  | left k => simp [frame, Finsupp.single_apply, eq_comm]
  | right k =>
    have : Fin.natAdd e k ≠ Fin.castAdd c i := by simp [Fin.ext_iff]; omega
    simp [frame, this]

/-- The normal coordinates of the constant frame are entries of the unit matrix. -/
private theorem frame_snd_frame (a : Fin (e + c)) (j : Fin c) :
    (frame β a).2 j = if a = Fin.natAdd e j then 1 else 0 := by
  induction a using Fin.addCases with
  | left k =>
    have : Fin.castAdd c k ≠ Fin.natAdd e j := by simp [Fin.ext_iff]; omega
    simp [frame, this]
  | right k => simp [frame, Pi.single_apply, eq_comm]

variable (V c) in
/-- There are polynomials, the coordinates of the parameters and the normal coordinates, on which
the constant frame takes the values of the unit matrix. -/
private theorem frame_exists_dual :
    ∃ t : Fin (e + c) → Poly V c, ∀ a b, polyFrame V c β a (t b) = if a = b then 1 else 0 := by
  have := β.finiteDimensional_of_finite
  let l (i : Fin e) : E →L[ℝ] ℝ := (β.coord i).toContinuousLinearMap
  let x (i : Fin e) : smoothOn V := ⟨fun s ↦ l i s, l i, (l i).contDiff.contDiffOn, fun _ ↦ rfl⟩
  have hx (v : E) (i : Fin e) : directional V v (x i) = algebraMap ℝ _ (β.repr v i) := by
    refine Subtype.ext (funext fun s ↦ ?_)
    rw [directional_apply v (g := l i) fun _ ↦ rfl, (l i).fderiv]
    rfl
  have entry (p : Prop) [Decidable p] :
      C (algebraMap ℝ (smoothOn V) (if p then 1 else 0)) = (if p then 1 else 0 : Poly V c) := by
    split_ifs
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]
  refine ⟨Fin.append (fun i ↦ C (x i)) X, fun a b ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
  · rw [Fin.append_left, frame_polyFrame_C, hx, frame_repr_frame, entry]
  · rw [Fin.append_right, frame_polyFrame_X, frame_snd_frame, entry]

theorem linearIndependent_smoothFrame (U : Opens (E × Coord c)) :
    LinearIndependent (smoothOn U) (smoothFrame β U) := by
  obtain ⟨t, ht⟩ := frame_exists_dual ⊤ c β
  have hU : ∀ x ∈ U, x.1 ∈ (⊤ : Opens E) := fun _ _ ↦ Opens.mem_top _
  refine frame_linearIndependent_of_dual (fun b ↦ toSmooth hU (t b)) fun a b ↦ ?_
  rw [smoothFrame_toSmooth, ht]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- A polynomial with smooth coefficients is determined by the function that it defines on the
tube. -/
private theorem frame_toSmooth_injective :
    Function.Injective (toSmooth (V := V) (U := ⟨_, isOpen_tube V c⟩) fun _ hx ↦ hx) := by
  refine fun P Q h ↦ fibre_ext fun s ↦ MvPolynomial.funext fun y ↦ ?_
  have := congrFun (congrArg Subtype.val h) ⟨((s : E), y), s.2⟩
  rwa [toSmooth_apply, toSmooth_apply, value_of_mem _ s.2, value_of_mem _ s.2] at this

/-- The constant frame commutes, is independent, and has the weights `0` for the parameters and `-1`
for the normal variables. -/
theorem isWeightedFrame_polyFrame : IsWeightedFrame (frameWeight e c) (polyFrame V c β) where
  comm a b := by
    refine Derivation.ext fun P ↦ (Derivation.commutator_apply P).trans
      (sub_eq_zero.mpr (frame_toSmooth_injective ?_))
    rw [← smoothFrame_toSmooth, ← smoothFrame_toSmooth, ← smoothFrame_toSmooth,
      ← smoothFrame_toSmooth]
    exact sub_eq_zero.mp ((Derivation.commutator_apply _).symm.trans
      (DFunLike.congr_fun (lie_smoothFrame β _ a b) _))
  independent := by
    obtain ⟨t, ht⟩ := frame_exists_dual V c β
    exact frame_linearIndependent_of_dual t ht
  mem a d P hP l h := by
    induction a using Fin.addCases with
    | left i =>
      rw [frameWeight, Fin.append_left, add_zero]
      rw [polyFrame, Fin.append_left, coeff_coefficientwise] at h
      exact hP l fun e ↦ h (by rw [e, map_zero])
    | right j =>
      rw [frameWeight, Fin.append_right]
      rw [polyFrame, Fin.append_right, Derivation.restrictScalars_apply, coeff_pderiv] at h
      have := hP _ (left_ne_zero_of_mul h)
      rw [map_add, Finsupp.degree_single] at this
      push_cast at this
      omega

/-! ### Vector fields and their brackets -/

/-- The vector field on the tube whose coefficients in the constant frame are the entries of the
column `j` of the matrix `A`. -/
def columnField {n : ℕ} (A : Matrix (Fin (e + c)) (Fin n) (Poly V c)) (j : Fin n)
    (x : E × Coord c) : E × Coord c :=
  ∑ a, value (A a j) x • frame β a

/-- The derivatives of the function defined by a polynomial along the constant frame are given by
the derivations of the polynomials. -/
private theorem frame_fderiv_value (a : Fin (e + c)) (P : Poly V c) {x : E × Coord c}
    (hx : x.1 ∈ V) : fderiv ℝ (value P) x (frame β a) = value (polyFrame V c β a P) x := by
  have := smoothFrame_toSmooth β (U := ⟨_, isOpen_tube V c⟩) (fun _ hx ↦ hx) a P
  exact (directional_apply (frame β a) (fun _ ↦ rfl) ⟨x, hx⟩).symm.trans
    (congrFun (congrArg Subtype.val this) ⟨x, hx⟩)

/-- The derivative of a combination of the constant frame in the direction of another one. -/
private theorem frame_fderiv_sum (u v : Fin (e + c) → Poly V c) {x : E × Coord c} (hx : x.1 ∈ V) :
    fderiv ℝ (fun z ↦ ∑ a, value (v a) z • frame β a) x (∑ b, value (u b) x • frame β b) =
      ∑ a, (∑ b, value (u b) x * value (polyFrame V c β b (v a)) x) • frame β a := by
  have h (a : Fin (e + c)) := ((smoothNear_value (v a) ⟨x.1, hx⟩ x.2).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt.smul_const (frame β a)
  rw [(HasFDerivAt.fun_sum fun a _ ↦ h a).fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, map_sum]
  simp only [map_smul, smul_eq_mul, frame_fderiv_value β _ _ hx]

/-- The bracket of two fields whose coefficients in the constant frame are polynomials with smooth
coefficients. -/
theorem lieBracket_sum_value_smul_frame (u v : Fin (e + c) → Poly V c) {x : E × Coord c}
    (hx : x.1 ∈ V) :
    lieBracket ℝ (fun z ↦ ∑ a, value (u a) z • frame β a)
        (fun z ↦ ∑ a, value (v a) z • frame β a) x =
      ∑ a, value (frameBracket (polyFrame V c β) u v a) x • frame β a := by
  rw [lieBracket, frame_fderiv_sum β u v hx, frame_fderiv_sum β v u hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sub_smul, ← Finset.sum_sub_distrib, frameBracket]
  simp only [value_of_mem _ hx, map_sum, map_sub, map_mul]

end Resolution
