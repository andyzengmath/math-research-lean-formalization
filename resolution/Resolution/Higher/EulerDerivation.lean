module

public import Resolution.Higher.EulerField
public import Resolution.Higher.SmoothSlots

/-!
# The Euler field on the smooth functions on a tube

Let `U` be an open set of the tube. The Euler field `∑ y_j ∂_{y_j}` acts on the smooth functions on
`U` as a derivation (`eulerDerivation`, `eulerDerivation_eq_sum`).

* `eulerDerivation_smoothFrame`: the commutators with the constant frame are given by the weights
  of the frame.
* `taylorComponent_eulerDerivation`: the Euler field multiplies the homogeneous normal Taylor
  polynomial of degree `d` by `d`.
* `eulerDerivation_eq_smul_iff`: let `U` contain the zero section and the segments that join its
  points to the zero section. Then the smooth functions with `E f = d f` are exactly the functions
  that are defined by homogeneous polynomials of degree `d` in the normal variables with smooth
  coefficients. In particular they are zero if `d` is negative.
-/

@[expose] public section

noncomputable section

open DirectSum MvPolynomial TopologicalSpace
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e : ℕ}
  {U : Opens (E × Coord c)}

/-! ### The derivation -/

variable (U) in
/-- The Euler field `∑ y_j ∂_{y_j}` as a derivation of the algebra of smooth functions on an open
set `U` of the tube. -/
def eulerDerivation : Derivation ℝ (smoothOn U) (smoothOn U) :=
  alongFieldOn (Y := euler) contDiff_euler.contDiffOn

/-- The value at `(s, y)` is the derivative of the function in the direction `(0, y)`. -/
theorem eulerDerivation_apply {f : smoothOn U} {g : E × Coord c → ℝ} (h : ∀ x : U, g x = f.1 x)
    (x : U) : (eulerDerivation U f).1 x = fderiv ℝ g x (euler x) :=
  alongFieldOn_apply _ h x

/-- The normal coordinates as smooth functions on `U`. -/
private theorem toSmooth_X_apply (hU : ∀ x ∈ U, x.1 ∈ V) (j : Fin c) (x : U) :
    (toSmooth hU (X j)).1 x = x.1.2 j := by
  rw [toSmooth_apply, value_of_mem _ (hU x x.2), fibre, map_X, eval_X]

/-- The Euler field in coordinates. -/
theorem eulerDerivation_eq_sum (hU : ∀ x ∈ U, x.1 ∈ V) (f : smoothOn U) :
    eulerDerivation U f = ∑ j, toSmooth hU (X j) * directional U (0, Pi.single j 1) f := by
  have h := alongFieldOn_eq_sum (U := U)
    (Z := fun (j : Fin c) (_ : E × Coord c) ↦ ((0, Pi.single j 1) : E × Coord c))
    (fun _ ↦ contDiffOn_const) contDiff_euler.contDiffOn (f := fun j ↦ toSmooth hU (X j))
    fun x ↦ by
      simp only [toSmooth_X_apply]
      exact vertical_eq_sum x.1.2
  refine (congrArg (· f) h).trans ?_
  rw [_root_.sum_apply]
  rfl

/-- The commutator of the Euler field with a derivative in a constant direction. -/
private theorem directional_eulerDerivation (hU : ∀ x ∈ U, x.1 ∈ V) (v : E × Coord c)
    (f : smoothOn U) : directional U v (eulerDerivation U f) =
      eulerDerivation U (directional U v f) + directional U (0, v.2) f := by
  have comm (w : E × Coord c) :
      directional U v (directional U w f) = directional U w (directional U v f) :=
    sub_eq_zero.1 ((Derivation.commutator_apply f).symm.trans
      (congrArg (· f) (lie_directional (U := U) v w)))
  have coordinate (j : Fin c) :
      directional U v (toSmooth hU (X j)) = algebraMap ℝ (smoothOn U) (v.2 j) :=
    Subtype.ext (funext fun x ↦ directional_toSmooth_X_apply hU v j x)
  have vertical : directional U (0, v.2) f =
      ∑ j, algebraMap ℝ (smoothOn U) (v.2 j) * directional U (0, Pi.single j 1) f := by
    refine Subtype.ext (funext fun x ↦ ?_)
    refine Eq.trans ?_ (map_sum (evalAt x : smoothOn U →+* ℝ) _ _).symm
    rw [directional_apply _ (extend_coe f.1), vertical_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  rw [eulerDerivation_eq_sum hU, eulerDerivation_eq_sum hU, map_sum, vertical,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Derivation.leibniz, comm, coordinate, smul_eq_mul, smul_eq_mul, mul_comm (directional U _ f)]

/-- **The commutators of the Euler field with the constant frame** are given by the weights of the
frame, which are `0` for the parameters and `-1` for the normal variables. -/
theorem eulerDerivation_smoothFrame (hU : ∀ x ∈ U, x.1 ∈ V) (β : Module.Basis (Fin e) ℝ E)
    (a : Fin (e + c)) (f : smoothOn U) :
    eulerDerivation U (smoothFrame β U a f) =
      smoothFrame β U a (eulerDerivation U f) + frameWeight e c a • smoothFrame β U a f := by
  rw [smoothFrame, directional_eulerDerivation hU, add_assoc, left_eq_add]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
  · rw [frame, frameWeight, Fin.append_left, Fin.append_left, zero_smul, add_zero]
    exact Subtype.ext (funext fun x ↦ map_zero _)
  · rw [frame, frameWeight, Fin.append_right, Fin.append_right, neg_smul, one_smul]
    exact add_neg_cancel _

variable [FiniteDimensional ℝ E]

/-- On the functions that are defined by polynomials the Euler field is the Euler operator for the
degrees of polynomials. -/
theorem eulerDerivation_toSmooth (hU : ∀ x ∈ U, x.1 ∈ V) (P : Poly V c) :
    eulerDerivation U (toSmooth hU P) =
      toSmooth hU (eulerOperator (polyPiece ℝ (smoothOn V) c) P) := by
  have normal (j : Fin c) : directional U (0, Pi.single j 1) (toSmooth hU P) =
      toSmooth hU (pderiv j P) := by
    have h := smoothFrame_toSmooth (Module.finBasis ℝ E) hU (Fin.natAdd _ j) P
    rwa [smoothFrame, frame, polyFrame, Fin.append_right, Fin.append_right] at h
  rw [eulerDerivation_eq_sum hU, eulerOperator_polyPiece, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [normal, map_mul]

theorem eulerDerivation_toSmooth_of_mem (hU : ∀ x ∈ U, x.1 ∈ V) {d : ℤ} {P : Poly V c}
    (hP : P ∈ polyPiece ℝ (smoothOn V) c d) :
    eulerDerivation U (toSmooth hU P) = d • toSmooth hU P := by
  rw [eulerDerivation_toSmooth, eulerOperator_of_mem hP, map_zsmul]

/-- **The Euler field and the Taylor polynomials.** The homogeneous normal Taylor polynomial of
degree `d` of `E f` is `d` times the one of `f`. -/
theorem taylorComponent_eulerDerivation (hU : ∀ x ∈ U, x.1 ∈ V)
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) (d : ℤ) (f : smoothOn U) :
    taylorComponent zero d (eulerDerivation U f) = d • taylorComponent zero d f := by
  have key (j : Fin c) :
      taylorComponent zero d (toSmooth hU (X j) * directional U (0, Pi.single j 1) f) =
        X j * pderiv j (taylorComponent zero d f) := by
    have hX : (X j : Poly V c) ∈ polyPiece ℝ (smoothOn V) c 1 := fun l hl ↦ by
      rw [coeff_X] at hl
      have : l = Finsupp.single j 1 := by
        by_contra h
        exact hl (ite_eq_right h)
      rw [this, Finsupp.degree_single, Nat.cast_one]
    have := taylorComponent_toSmooth_mul zero hU hX (d - 1) (directional U (0, Pi.single j 1) f)
    rwa [taylorComponent_directional_normal, sub_add_cancel, add_sub_cancel] at this
  rw [eulerDerivation_eq_sum hU, map_sum, Finset.sum_congr rfl fun j _ ↦ key j,
    ← eulerOperator_polyPiece (k := ℝ), eulerOperator_of_mem (taylorComponent_mem zero d f)]

/-! ### Homogeneous functions -/

omit [FiniteDimensional ℝ E] in
/-- A smooth function with `E f = -m f` for a natural number `m` vanishes if it vanishes on the zero
section, because `t ^ m f (s, t y)` is constant for `0 ≤ t ≤ 1`. -/
private theorem eq_zero_of_eulerDerivation_neg
    (star : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ U) {m : ℕ} {f : smoothOn U}
    (h : eulerDerivation U f = (-(m : ℤ)) • f) (h₀ : ∀ x : U, x.1.2 = 0 → f.1 x = 0) : f = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let g := extend f.1
  have line (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ g (x.1.1, t • x.1.2))
        (fderiv ℝ g (x.1.1, t • x.1.2) (0, x.1.2)) t := by
    have ray : HasDerivAt (fun t : ℝ ↦ (x.1.1, t • x.1.2)) ((0, x.1.2) : E × Coord c) t :=
      (hasDerivAt_const t x.1.1).prodMk (by simpa using (hasDerivAt_id t).smul_const x.1.2)
    exact (differentiableAt_extend f ⟨_, star x x.2 t ht⟩).hasFDerivAt.comp_hasDerivAt t ray
  have radial (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      t * fderiv ℝ g (x.1.1, t • x.1.2) (0, x.1.2) = -(m : ℝ) * g (x.1.1, t • x.1.2) := by
    have e := congrFun (congrArg Subtype.val h) ⟨_, star x x.2 t ht⟩
    rw [eulerDerivation_apply (extend_coe f.1)] at e
    have e' : (((-(m : ℤ)) • f).1 ⟨_, star x x.2 t ht⟩ : ℝ) =
        -(m : ℝ) * g (x.1.1, t • x.1.2) := by
      rw [show g (x.1.1, t • x.1.2) = f.1 ⟨_, star x x.2 t ht⟩ from extend_coe f.1 ⟨_, _⟩]
      have := map_zsmul (evalAt (⟨_, star x x.2 t ht⟩ : U) : smoothOn U →+* ℝ) (-(m : ℤ)) f
      refine this.trans ?_
      rw [zsmul_eq_mul]
      push_cast
      rfl
    rw [← e', ← e, ← smul_eq_mul, ← map_smul]
    simp [g, euler]
  have deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (hasDerivAt_pow m t).fun_mul (line t ht)
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ m * g (x.1.1, t • x.1.2)) one_pos
    (fun t ht ↦ (deriv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ (deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have vanish : (m : ℝ) * t ^ (m - 1) * g (x.1.1, t • x.1.2) +
      t ^ m * fderiv ℝ g (x.1.1, t • x.1.2) (0, x.1.2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left ht.1.ne'
    have := radial t (Set.Ioo_subset_Icc_self ht)
    cases m with
    | zero => simpa using this
    | succ m =>
      rw [Nat.add_sub_cancel]
      linear_combination t ^ (m + 1) * this
  have h₁ : g (x.1.1, (0 : ℝ) • x.1.2) = 0 := by
    have hx := star x x.2 0 (Set.left_mem_Icc.2 zero_le_one)
    exact (extend_coe f.1 ⟨_, hx⟩).trans (h₀ ⟨_, hx⟩ (zero_smul ℝ _))
  rw [(deriv t (Set.Ioo_subset_Icc_self ht)).deriv, vanish, h₁, mul_zero, sub_zero, sub_zero,
    div_one, one_pow, one_mul, one_smul] at e
  exact (extend_coe f.1 x).symm.trans e.symm

/-- A smooth function with `E f = d f` is zero if its Taylor series at the points of the zero
section vanish. -/
private theorem eq_zero_of_eulerDerivation (hU : ∀ x ∈ U, x.1 ∈ V)
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)
    (star : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ U) (n : ℕ) :
    ∀ {d : ℤ}, d ≤ n → ∀ {f : smoothOn U}, eulerDerivation U f = d • f →
      (∀ a, taylorComponent zero a f = 0) → f = 0 := by
  induction n with
  | zero =>
    intro d hd f hf flat
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = -m := ⟨d.natAbs, by omega⟩
    refine eq_zero_of_eulerDerivation_neg star hf fun x hx ↦ ?_
    have hs : x.1.1 ∈ V := hU x x.2
    have e := coeff_taylorComponent zero 0 f 0
    rw [flat, ite_eq_left (by simp)] at e
    have e' := coeff_taylor zero f ⟨_, hs⟩ (n := 0) Fin.elim0 (k := 0) (by simp)
    rw [← e] at e'
    simp only [iteratedFDeriv_zero_apply, FunLike.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, div_one] at e'
    rw [show x = ⟨(x.1.1, 0), by rw [← hx]; exact x.2⟩ from Subtype.ext (Prod.ext rfl hx),
      ← extend_coe f.1]
    exact e'.symm
  | succ n ih =>
    intro d hd f hf flat
    rcases hd.lt_or_eq with hd | rfl
    · exact ih (by omega) hf flat
    have deriv (j : Fin c) : directional U (0, Pi.single j 1) f = 0 := by
      refine ih (d := n) le_rfl ?_ fun a ↦ ?_
      · rw [eq_sub_of_add_eq (directional_eulerDerivation hU (0, Pi.single j 1) f).symm, hf,
          map_zsmul, sub_eq_iff_eq_add, Nat.cast_succ, add_smul, one_smul]
      · rw [taylorComponent_directional_normal, flat, map_zero]
    have h : ((n + 1 : ℕ) : ℤ) • f = 0 := by
      rw [← hf, eulerDerivation_eq_sum hU]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [deriv, mul_zero]
    have h' : ((n + 1 : ℕ) : ℝ) • f = 0 := by
      rw [← h, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.1 h').resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero)

/-- **Homogeneous smooth functions are polynomials.** Let `U` be an open set of the tube that
contains the zero section and the segments that join its points to the zero section. A smooth
function `f` on `U` satisfies `E f = d f`, where `E` is the Euler field, if and only if it is
defined by a homogeneous polynomial of degree `d` in the normal variables with smooth coefficients.
In particular it is zero if `d` is negative. -/
theorem eulerDerivation_eq_smul_iff (hU : ∀ x ∈ U, x.1 ∈ V)
    (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U)
    (star : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ U) {d : ℤ} {f : smoothOn U} :
    eulerDerivation U f = d • f ↔ ∃ P ∈ polyPiece ℝ (smoothOn V) c d, f = toSmooth hU P := by
  refine ⟨fun h ↦ ⟨taylorComponent zero d f, taylorComponent_mem zero d f, sub_eq_zero.1 ?_⟩, ?_⟩
  · have hP := taylorComponent_mem zero d f
    refine eq_zero_of_eulerDerivation hU zero star d.toNat (Int.self_le_toNat d) ?_ fun a ↦ ?_
    · rw [map_sub, h, eulerDerivation_toSmooth_of_mem hU hP, smul_sub]
    · rw [map_sub, taylorComponent_toSmooth]
      obtain rfl | ha := eq_or_ne d a
      · rw [decompose_of_mem_same _ hP, sub_self]
      · have e := taylorComponent_eulerDerivation hU zero a f
        rw [h, map_zsmul, ← sub_eq_zero, ← sub_smul] at e
        rw [decompose_of_mem_ne _ hP ha, sub_zero]
        have e' : ((d - a : ℤ) : ℝ) • taylorComponent zero a f = 0 := by
          rw [Int.cast_smul_eq_zsmul, e]
        exact (smul_eq_zero.1 e').resolve_left (Int.cast_ne_zero.2 (sub_ne_zero.2 ha))
  · rintro ⟨P, hP, rfl⟩
    exact eulerDerivation_toSmooth_of_mem hU hP

end Resolution
