module

public import Resolution.Quadratic.Foliation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Instances.Matrix

/-!
# The full module of tangent fields

Let `B` be a smooth family of quadratic forms. The vector fields that are tangent to the fibres of
the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))` are the vertical fields whose vector of components is annihilated
by the covector `B(ξ, ·)`. The fields of the quadratic-orbit foliation are those whose vector of
components is the contraction of a bivector with this covector. So the quotient of the module of all
tangent fields by the foliation is the first homology of the complex `⋀⁰ ← ⋀¹ ← ⋀² ← ⋯`, in which
all maps are contractions with this covector.

Let the corank of `B` be at most one. If the parameters at which `B` is nondegenerate are dense, all
components of the covector `B(ξ, ·)` form a regular family in a suitable frame, and the contraction
with this covector is exact in the exterior degree one as well. Then the quadratic-orbit foliation
consists of all tangent fields.

This density is also necessary. If `B` is degenerate at all parameters near `s`, the rows of the
adjugate matrix of `B` are the components of vertical fields that are tangent to the fibres near the
point `(s, 0)` of the zero section. All fields of the foliation vanish at this point, but one of the
fields given by the adjugate matrix does not. In particular the two modules differ for the constant
family with a degenerate value `B(s)`, also if they agree for `B`.

These are the statements of Remark 9.2 of the paper, except that the remark does not mention the
necessity of the density. Its formula for the first homology in terms of the Schur complement of `B`
is not proved here.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The first homology of the exterior complex -/

section Homology

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The homology in the exterior degree `k + 1` of the complex that consists of the exterior powers
of `M` and the contractions with `f`: the kernel of `⋀ᵏ⁺¹ M → ⋀ᵏ M` modulo the image of
`⋀ᵏ⁺² M → ⋀ᵏ⁺¹ M`. The first homology is the case `k = 0`. -/
abbrev contractHomology (f : Module.Dual R M) (k : ℕ) : Type :=
  LinearMap.ker (contract f k) ⧸
    (LinearMap.range (contract f (k + 1))).submoduleOf (LinearMap.ker (contract f k))

/-- The cycles of exterior degree one are the vectors that are annihilated by the covector. -/
theorem map_ker_contract_zero (f : Module.Dual R M) :
    (LinearMap.ker (contract f 0)).map (exteriorPower.oneEquiv R M).toLinearMap =
      LinearMap.ker f := by
  have same : (exteriorPower.zeroEquiv R M).toLinearMap ∘ₗ contract f 0 =
      f ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp [contract_ιMulti]
  rw [← LinearEquiv.ker_comp (exteriorPower.zeroEquiv R M), same, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective (exteriorPower.oneEquiv R M).surjective]

end Homology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)}

/-! ### Tangent fields for an arbitrary family of quadratic forms -/

/-- The module of all smooth vector fields that are tangent to the fibres of the map
`(s, ξ) ↦ (s, B(s)(ξ, ξ))`. Its stalk at a point consists of the germs of the smooth fields that
near this point are vertical and annihilate the quadratic form. -/
def quadraticTangentModule (B : Matrix (Fin n) (Fin n) (smoothOn V)) : FieldModule E n := fun p ↦
  { carrier := {g | ∃ Y : E × Coord n → E × Coord n, SmoothNear Y p ∧
      (Y : Germ (𝓝 p) (E × Coord n)) = g ∧
        ∀ᶠ x in 𝓝 p, (Y x).1 = 0 ∧ fderiv ℝ (value (quadraticForm B)) x (Y x) = 0}
    add_mem' := by
      rintro _ _ ⟨Y, sY, rfl, tY⟩ ⟨Z, sZ, rfl, tZ⟩
      refine ⟨fun x ↦ Y x + Z x, sY.add sZ, rfl, ?_⟩
      filter_upwards [tY, tZ] with x a b
      simp [a.1, a.2, b.1, b.2]
    zero_mem' := ⟨fun _ ↦ 0, .const 0, rfl, by simp⟩
    smul_mem' := by
      rintro a _ ⟨Y, sY, rfl, tY⟩
      obtain ⟨f, hf, rfl⟩ := exists_germAt a
      refine ⟨fun x ↦ f x • Y x, hf.smul sY, rfl, ?_⟩
      filter_upwards [tY] with x h
      simp [h.1, h.2] }

/-- The germ of a smooth vector field belongs to the module of tangent fields if and only if near
the given point the field is vertical and annihilates the quadratic form. -/
theorem mem_quadraticTangentModule_iff {Y : E × Coord n → E × Coord n} {p : E × Coord n}
    (sY : SmoothNear Y p) :
    (Y : Germ (𝓝 p) (E × Coord n)) ∈ quadraticTangentModule B p ↔
      ∀ᶠ x in 𝓝 p, (Y x).1 = 0 ∧ fderiv ℝ (value (quadraticForm B)) x (Y x) = 0 := by
  refine ⟨?_, fun h ↦ ⟨Y, sY, rfl, h⟩⟩
  rintro ⟨Z, -, eq, h⟩
  filter_upwards [Germ.coe_eq.mp eq, h] with x e hx using e ▸ hx

/-- A vertical field with smooth components annihilates the quadratic form near a point if and only
if the covector `B(ξ, ·)` annihilates the vector of the germs of its components. -/
private theorem kernel_germCovector_eq_zero_iff (sym : B.IsSymm) (s : V) (y : Coord n)
    {f : Fin n → E × Coord n → ℝ} (hf : ∀ i, SmoothNear (f i) ((s : E), y)) :
    germCovector B s y (fun i ↦ germAt (hf i)) = 0 ↔
      ∀ᶠ x in 𝓝 ((s : E), y), fderiv ℝ (value (quadraticForm B)) x (0, fun i ↦ f i x) = 0 := by
  have sum := sum_germAt (fun i ↦ (hf i).mul (smoothNear_value (gradient B i) s y)) Finset.univ
  refine (Eq.congr_left sum).trans ((germAt_eq_iff (hg := .const 0)).trans (eventually_congr ?_))
  filter_upwards [(isOpen_tube V n).mem_nhds s.2] with x hx
  rw [fderiv_value_quadraticForm sym ⟨x.1, hx⟩ x.2 fun i ↦ f i x]
  simp

/-- The tangent fields are the vertical fields whose vector of components is annihilated by the
covector `B(ξ, ·)`. -/
theorem quadraticTangentModule_eq_map (sym : B.IsSymm) (s : V) (y : Coord n) :
    quadraticTangentModule B ((s : E), y) =
      (LinearMap.ker (germCovector B s y)).map (verticalGerm ((s : E), y)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨Y, sY, rfl, tangent⟩
    have smooth (i : Fin n) : SmoothNear (fun x ↦ (Y x).2 i) ((s : E), y) :=
      SmoothNear.comp (f := fun z : E × Coord n ↦ z.2 i)
        (.of_contDiff (contDiff_pi.mp contDiff_snd i)) sY
    have vertical : Y =ᶠ[𝓝 ((s : E), y)] fun x ↦ (0, (Y x).2) :=
      tangent.mono fun x h ↦ Prod.ext h.1 rfl
    refine ⟨fun i ↦ germAt (smooth i), (kernel_germCovector_eq_zero_iff sym s y smooth).mpr ?_,
      (verticalGerm_germAt smooth).trans (Germ.coe_eq.mpr vertical.symm)⟩
    filter_upwards [tangent, vertical] with x h e
    exact e ▸ h.2
  · rintro _ ⟨z, hz, rfl⟩
    choose f hf eq using fun i ↦ exists_germAt (z i)
    obtain rfl : (fun i ↦ germAt (hf i)) = z := _root_.funext eq
    refine ⟨_, (SmoothNear.const 0).prodMk (SmoothNear.pi_iff.mpr hf),
      (verticalGerm_germAt hf).symm, ?_⟩
    filter_upwards [(kernel_germCovector_eq_zero_iff sym s y hf).mp hz] with x hx using ⟨rfl, hx⟩

/-- The fields of the quadratic-orbit foliation are the vertical fields whose vector of components
is the contraction of a bivector with the covector `B(ξ, ·)`. -/
theorem quadraticModule_eq_map (B : Matrix (Fin n) (Fin n) (smoothOn V)) (s : V) (y : Coord n) :
    quadraticModule B ((s : E), y) =
      (LinearMap.range ((exteriorPower.oneEquiv _ _).toLinearMap ∘ₗ
        contract (germCovector B s y) 1)).map (verticalGerm ((s : E), y)) := by
  rw [← range_quadraticAnchor, quadraticAnchor, LinearMap.range_comp]

/-- The fields of the quadratic-orbit foliation are tangent to the fibres. -/
theorem quadraticModule_le_quadraticTangentModule (sym : B.IsSymm) (s : V) (y : Coord n) :
    quadraticModule B ((s : E), y) ≤ quadraticTangentModule B ((s : E), y) := by
  rw [quadraticModule_eq_map, quadraticTangentModule_eq_map sym, ← map_ker_contract_zero,
    LinearMap.range_comp]
  refine Submodule.map_mono (Submodule.map_mono ?_)
  rintro _ ⟨z, rfl⟩
  exact contract_contract _ 0 z

/-- The isomorphism of the cycles of exterior degree one with the tangent fields. It takes a cycle
to the vertical field with the same components. -/
def quadraticCycleEquiv (sym : B.IsSymm) (s : V) (y : Coord n) :
    LinearMap.ker (contract (germCovector B s y) 0) ≃ₗ[SmoothGerm ((s : E), y)]
      quadraticTangentModule B ((s : E), y) :=
  (Submodule.equivMapOfInjective
    (verticalGerm ((s : E), y) ∘ₗ (exteriorPower.oneEquiv _ _).toLinearMap)
    ((verticalGerm_injective _).comp (exteriorPower.oneEquiv _ _).injective) _).trans
      (LinearEquiv.ofEq _ _ (by
        rw [Submodule.map_comp, map_ker_contract_zero, quadraticTangentModule_eq_map sym]))

/-- **The quotient by the foliation** (Remark 9.2). For every smooth family of quadratic forms the
quotient of the module of all tangent fields by the quadratic-orbit foliation is isomorphic to the
first homology of the exterior complex with the covector `B(ξ, ·)`, over the ring of smooth germs at
a point of the tube. The cycles are taken in the first exterior power. -/
def quadraticHomologyEquiv (sym : B.IsSymm) (s : V) (y : Coord n) :
    contractHomology (germCovector B s y) 0 ≃ₗ[SmoothGerm ((s : E), y)]
      quadraticTangentModule B ((s : E), y) ⧸
        (quadraticModule B ((s : E), y)).submoduleOf (quadraticTangentModule B ((s : E), y)) :=
  Submodule.Quotient.equiv _ _ (quadraticCycleEquiv sym s y) (by
    ext x
    obtain ⟨z, rfl⟩ := (quadraticCycleEquiv sym s y).surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_submoduleOf,
      Submodule.mem_submoduleOf, ← range_quadraticAnchor]
    exact exists_congr fun w ↦
      ((verticalGerm_injective _).comp (exteriorPower.oneEquiv _ _).injective).eq_iff.symm)

/-- The isomorphism takes the class of a cycle to the class of the vertical field with the same
components. -/
theorem quadraticHomologyEquiv_mk (sym : B.IsSymm) (s : V) (y : Coord n)
    (z : LinearMap.ker (contract (germCovector B s y) 0)) :
    quadraticHomologyEquiv sym s y (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ⟨verticalGerm _ (exteriorPower.oneEquiv _ _ z.1), (quadraticCycleEquiv sym s y z).2⟩ :=
  rfl

/-! ### Dense nondegenerate parameters -/

/-- If all rows of a square matrix except the last one are linearly independent, then some choice of
the last row makes the matrix invertible. -/
private theorem kernel_exists_det_updateRow_ne_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (indep : LinearIndependent ℝ fun i : Fin n ↦ A i.castSucc) :
    ∃ v, (A.updateRow (Fin.last n) v).det ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_snoc_of_lt_finrank indep (by simp)
  refine ⟨v, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ?_)).ne_zero⟩
  convert hv using 1
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [Matrix.row]
  · simp [Matrix.row]

/-- The cofactors of the last row of `A` form a vector that `A` takes to `det A` times the last
standard basis vector. -/
private theorem kernel_mulVec_cofactors (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) :
    A *ᵥ (A.updateRow (Fin.last n) v).adjugate.col (Fin.last n) =
      Pi.single (Fin.last n) A.det := by
  have same : (A.updateRow (Fin.last n) v).adjugate.col (Fin.last n) =
      A.adjugate.col (Fin.last n) := by
    funext j
    simp only [Matrix.col_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
  funext i
  rw [same]
  refine (congrFun (congrFun A.mul_adjugate i) (Fin.last n)).trans ?_
  simp [Matrix.one_apply, Pi.single_apply]

/-- A vector that is orthogonal to all rows of `A` except the last one is a multiple of the vector
of the cofactors of the last row. -/
private theorem kernel_eq_smul_cofactors {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {v ξ : Fin (n + 1) → ℝ} (ne : (A.updateRow (Fin.last n) v).det ≠ 0)
    (zero : ∀ i : Fin n, (A *ᵥ ξ) i.castSucc = 0) :
    ξ = ((v ⬝ᵥ ξ) / (A.updateRow (Fin.last n) v).det) •
      (A.updateRow (Fin.last n) v).adjugate.col (Fin.last n) := by
  have image : A.updateRow (Fin.last n) v *ᵥ ξ = Pi.single (Fin.last n) (v ⬝ᵥ ξ) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [Matrix.mulVec]
    · simpa [Matrix.mulVec, Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne] using zero i
  have key := congrArg ((A.updateRow (Fin.last n) v).adjugate *ᵥ ·) image
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single] at key
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ ne, key]
  ext j
  simp [mul_comm]

/-- The matrix of the values of smooth functions depends continuously on the parameter. -/
private theorem kernel_continuous_map_evalAt (A : Matrix (Fin n) (Fin n) (smoothOn V)) :
    Continuous fun t : V ↦ A.map (evalAt t) := by
  refine continuous_matrix fun i j ↦ ?_
  obtain ⟨g, hg, eq⟩ := (A i j).2
  exact hg.continuousOn.domRestrict.congr eq

/-- The components of the covector at a point of the tube are the components of a product of a
matrix and a vector. -/
private theorem kernel_value_gradient (A : Matrix (Fin n) (Fin n) (smoothOn V)) (i : Fin n) (t : V)
    (ξ : Coord n) : value (gradient A i) ((t : E), ξ) = (A.map (evalAt t) *ᵥ ξ) i :=
  value_gradient A i (x := ((t : E), ξ)) t.2

/-- Let the matrices `A(t)` be invertible for a dense set of parameters `t`. Then every common zero
of all components of the covector `A ξ` except the last one, over a parameter at which some choice
of the last row makes `A(t)` invertible, is a limit of such zeros at which the last component does
not vanish. -/
private theorem kernel_frequently_ne_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}
    (dense : Dense {t : V | (A.map (evalAt t)).det ≠ 0}) {v ξ : Coord (n + 1)} {t : V}
    (ne : ((A.map (evalAt t)).updateRow (Fin.last n) v).det ≠ 0)
    (zero : ∀ i : Fin n, value (gradient A i.castSucc) ((t : E), ξ) = 0) :
    ∃ᶠ q in 𝓝 ((t : E), ξ), (∀ i : Fin n, value (gradient A i.castSucc) q = 0) ∧
      value (gradient A (Fin.last n)) q ≠ 0 := by
  let w (t : V) : Coord (n + 1) :=
    ((A.map (evalAt t)).updateRow (Fin.last n) v).adjugate.col (Fin.last n)
  have cont : Continuous w := continuous_pi fun j ↦
    (((kernel_continuous_map_evalAt A).matrix_updateRow
      (Fin.last n) continuous_const).matrix_adjugate).matrix_elem j (Fin.last n)
  let φ (z : V × ℝ) : E × Coord (n + 1) := ((z.1 : E), z.2 • w z.1)
  have sφ : Continuous φ := by fun_prop
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ (t, r) = ((t : E), ξ) :=
    ⟨_, congrArg (Prod.mk (t : E)) (kernel_eq_smul_cofactors ne fun i ↦
      (kernel_value_gradient A _ t ξ).symm.trans (zero i)).symm⟩
  have often := mem_closure_iff_frequently.mp ((dense.prod (dense_compl_singleton (0 : ℝ))) (t, r))
  rw [← hr]
  refine sφ.continuousAt.tendsto.frequently (often.mono ?_)
  rintro ⟨t', r'⟩ ⟨ht, hr'⟩
  have value_eq (i : Fin (n + 1)) : value (gradient A i) (φ (t', r')) =
      r' * (Pi.single (Fin.last n) (A.map (evalAt t')).det : Coord (n + 1)) i := by
    rw [← kernel_mulVec_cofactors _ v]
    refine (kernel_value_gradient A i t' _).trans ?_
    rw [Matrix.mulVec_smul]
    rfl
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [value_eq, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, mul_zero]
  · rw [value_eq, Pi.single_eq_same]
    exact mul_ne_zero hr' ht

/-- A function whose germ belongs to the ideal generated by the germs of finitely many functions
vanishes at the common zeros of these functions near the point. -/
private theorem kernel_eventually_eq_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X} {x : Fin n → X → ℝ} (hx : ∀ l, SmoothNear (x l) p) {h : X → ℝ} (hh : SmoothNear h p)
    (mem : germAt hh ∈ Ideal.span (Set.range fun l ↦ germAt (hx l))) :
    ∀ᶠ q in 𝓝 p, (∀ l, x l q = 0) → h q = 0 := by
  let I : Ideal (SmoothGerm p) :=
    { carrier := {g | ∃ (f : X → ℝ) (hf : SmoothNear f p), germAt hf = g ∧
        ∀ᶠ q in 𝓝 p, (∀ l, x l q = 0) → f q = 0}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl, zf⟩ ⟨g, hg, rfl, zg⟩
        refine ⟨fun x ↦ f x + g x, hf.add hg, rfl, ?_⟩
        filter_upwards [zf, zg] with q a b c
        rw [a c, b c, add_zero]
      zero_mem' := ⟨fun _ ↦ 0, .const 0, rfl, .of_forall fun _ _ ↦ rfl⟩
      smul_mem' := by
        rintro a _ ⟨f, hf, rfl, zf⟩
        obtain ⟨g, hg, rfl⟩ := exists_germAt a
        refine ⟨fun x ↦ g x * f x, hg.mul hf, rfl, ?_⟩
        filter_upwards [zf] with q a c
        rw [a c, mul_zero] }
  have le : Ideal.span (Set.range fun l ↦ germAt (hx l)) ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨x l, hx l, rfl, .of_forall fun q hq ↦ hq l⟩
  obtain ⟨f, hf, eq, zero⟩ := le mem
  filter_upwards [germAt_eq_iff.mp eq, zero] with q e z c
  rw [← e, z c]

/-- Let the matrices `A(t)` be invertible for a dense set of parameters `t`, and let all rows of
`A(s)` except the last one be linearly independent. If the product of `k` and the last component of
the covector `A ξ` vanishes at the common zeros of the other components near a point over `s`, then
`k` vanishes at these zeros. -/
private theorem kernel_eventually_eq_zero_of_mul
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}
    (dense : Dense {t : V | (A.map (evalAt t)).det ≠ 0}) {s : V} {y : Coord (n + 1)}
    (indep : LinearIndependent ℝ fun (i : Fin n) j ↦ (A i.castSucc j).1 s)
    {k : E × Coord (n + 1) → ℝ} (hk : SmoothNear k ((s : E), y))
    (mul : ∀ᶠ q in 𝓝 ((s : E), y), (∀ i : Fin n, value (gradient A i.castSucc) q = 0) →
      k q * value (gradient A (Fin.last n)) q = 0) :
    ∀ᶠ q in 𝓝 ((s : E), y), (∀ i : Fin n, value (gradient A i.castSucc) q = 0) → k q = 0 := by
  obtain ⟨v, hv⟩ := kernel_exists_det_updateRow_ne_zero (A := A.map (evalAt s)) indep
  have open_det : ∀ᶠ e in 𝓝 (s : E), ∃ t : V, (t : E) = e ∧
      ((A.map (evalAt t)).updateRow (Fin.last n) v).det ≠ 0 := by
    rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq s, eventually_map]
    have cont := (((kernel_continuous_map_evalAt A).matrix_updateRow
      (Fin.last n) (continuous_const (y := v))).matrix_det).continuousAt (x := s)
    filter_upwards [cont.eventually_ne hv] with t ht using ⟨t, rfl, ht⟩
  filter_upwards [hk, mul.eventually_nhds,
    (continuous_fst.continuousAt (x := ((s : E), y))).eventually open_det]
  rintro ⟨_, ξ⟩ kq mq ⟨t, rfl, ht⟩ zero
  by_contra ne
  obtain ⟨q, ⟨zq, nq⟩, mq, kq⟩ := ((kernel_frequently_ne_zero dense ht zero).and_eventually
    (mq.and (kq.continuousAt.eventually_ne ne))).exists
  exact (mul_ne_zero kq nq) (mq zq)

/-- Let the matrices `A(t)` be invertible for a dense set of parameters `t`, and let all rows of
`A(s)` except the last one be linearly independent. If all components of the covector `A ξ` except
the last one vanish at a point over `s`, then all its components form a regular family in the ring
of smooth germs at this point. -/
private theorem kernel_isRegularFamily [FiniteDimensional ℝ E]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (smoothOn V)}
    (dense : Dense {t : V | (A.map (evalAt t)).det ≠ 0}) {s : V} {y : Coord (n + 1)}
    (indep : LinearIndependent ℝ fun (i : Fin n) j ↦ (A i.castSucc j).1 s)
    (zero : ∀ i : Fin n, value (gradient A i.castSucc) ((s : E), y) = 0) :
    IsRegularFamily fun i ↦ toGerm s y (gradient A i) := by
  have smooth (i : Fin (n + 1)) := smoothNear_value (gradient A i) s y
  have first : IsRegularFamily fun i : Fin n ↦ toGerm s y (gradient A i.castSucc) :=
    isRegularFamily_germ (fun i ↦ smooth i.castSucc) zero (linearIndependent_fderiv indep y)
  intro i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · intro a ha
    have initial : Set.Iio (Fin.last n) = Set.range Fin.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    rw [initial, ← Set.range_comp] at ha ⊢
    obtain ⟨k, hk, rfl⟩ := exists_germAt a
    exact germAt_mem_span_of_eq_zero (fun i : Fin n ↦ smooth i.castSucc) zero
      (linearIndependent_fderiv indep y) hk (kernel_eventually_eq_zero_of_mul dense indep hk
        (kernel_eventually_eq_zero (fun i : Fin n ↦ smooth i.castSucc)
          (hk.mul (smooth (Fin.last n))) ha))
  · intro a
    dsimp only
    rw [← Fin.image_castSucc_Iio, Set.image_image]
    exact first i a

/-- If the corank is at most one and the parameters at which `B` is nondegenerate are dense, the
contraction with `B(ξ, ·)` is exact over smooth germs also in the exterior degree one. -/
theorem germ_contract_exact_one [FiniteDimensional ℝ E] (hB : CorankLEOne B)
    (dense : Dense {s : V | (B.map (evalAt s)).det ≠ 0}) (s : V) (y : Coord n) :
    Function.Exact (contract (germCovector B s y) 1) (contract (germCovector B s y) 0) := by
  obtain _ | n := n
  · exact contract_exact_zero _ 0
  obtain ⟨B', indep, nondeg, adapted⟩ := exists_adapted_basis hB s
  obtain ⟨b, hb⟩ := adapted (toGerm s y)
  by_cases h : ∃ i : Fin n, value (gradient B' i.castSucc) ((s : E), y) ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine contract_exact_of_isUnit _ (v := b i.castSucc) ?_ 0
    rw [germCovector, hb]
    exact isUnit_toGerm hi
  · push Not at h
    let : Algebra ℚ (SmoothGerm ((s : E), y)) := (((toGerm s y).comp
      (MvPolynomial.C.comp (algebraMap ℝ (smoothOn V)))).comp (algebraMap ℚ ℝ)).toAlgebra
    refine IsRegularFamily.contract_exact (b := b) ?_ 0
    simp only [germCovector, hb]
    exact kernel_isRegularFamily (dense.mono fun t ht ↦ nondeg t ht) indep h

/-- **The full module of tangent fields** (Remark 9.2). Let `B` be a family of quadratic forms of
corank at most one, and let the parameters at which `B` is nondegenerate be dense. A smooth vector
field belongs to the quadratic-orbit foliation if and only if near the given point it is tangent to
the fibres of the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))`: it is vertical and annihilates the quadratic
form. -/
theorem mem_quadraticModule_iff [FiniteDimensional ℝ E] (sym : B.IsSymm) (hB : CorankLEOne B)
    (dense : Dense {s : V | (B.map (evalAt s)).det ≠ 0}) (s : V) (y : Coord n)
    {Y : E × Coord n → E × Coord n} (sY : SmoothNear Y ((s : E), y)) :
    (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∈ quadraticModule B ((s : E), y) ↔
      ∀ᶠ x in 𝓝 ((s : E), y), (Y x).1 = 0 ∧ fderiv ℝ (value (quadraticForm B)) x (Y x) = 0 := by
  rw [← mem_quadraticTangentModule_iff sY, quadraticModule_eq_map, LinearMap.range_comp,
    ← LinearMap.exact_iff.mp (germ_contract_exact_one hB dense s y), map_ker_contract_zero,
    quadraticTangentModule_eq_map sym]

/-! ### Necessity of the density -/

/-- The adjugate of a real matrix of corank at most one is not zero. -/
private theorem kernel_adjugate_ne_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : n + 1 ≤ A.rank + 1) : A.adjugate ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_of_corank hA
  obtain ⟨v, hv⟩ := kernel_exists_det_updateRow_ne_zero (A := (A * (Matrix.of b)ᵀ)ᵀ) hb
  intro zero
  refine hv ?_
  rw [← Matrix.cramer_transpose_apply, Matrix.transpose_transpose, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.adjugate_mul_distrib, zero, Matrix.mul_zero, Matrix.zero_mulVec, Pi.zero_apply]

/-- **Values at the radical** (Remark 9.2). Let `y` be a vector in the radical of `B(s)`. At the
point `(s, y)` the derivative of the quadratic form annihilates all vertical vectors, but all fields
of the quadratic-orbit foliation vanish. Under the hypotheses of `mem_quadraticModule_iff` these are
all fields that are tangent to the fibres. -/
theorem quadraticModule_radical (sym : B.IsSymm) {s : V} {y : Coord n}
    (hy : B.map (evalAt s) *ᵥ y = 0) :
    (∀ η : Coord n, fderiv ℝ (value (quadraticForm B)) ((s : E), y) (0, η) = 0) ∧
      ∀ Y : E × Coord n → E × Coord n,
        (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∈ quadraticModule B ((s : E), y) →
          Y ((s : E), y) = 0 := by
  have zero (i : Fin n) : value (gradient B i) ((s : E), y) = 0 :=
    (kernel_value_gradient B i s y).trans (congrFun hy i)
  refine ⟨fun η ↦ ?_, fun Y mem ↦ ?_⟩
  · simp [fderiv_value_quadraticForm sym, zero]
  · obtain ⟨f, -, eq⟩ := mem_generated_iff.mp mem
    rw [eq.eq_of_nhds]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [quadraticField, zero]

/-- **Constant corank one** (Remark 9.2). Let `B` be a family of quadratic forms of corank at most
one that are degenerate at all parameters near `s`, and let `y` be a vector in the radical of
`B(s)`, for example `y = 0`. Then near the point `(s, y)` there is a smooth vector field that is
tangent to the fibres of the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))` but does not belong to the
quadratic-orbit foliation. -/
theorem exists_tangent_notMem_quadraticModule (sym : B.IsSymm) (hB : CorankLEOne B) {s : V}
    (zero : ∀ᶠ t in 𝓝 s, (B.map (evalAt t)).det = 0) {y : Coord n}
    (hy : B.map (evalAt s) *ᵥ y = 0) :
    ∃ Y : E × Coord n → E × Coord n, SmoothNear Y ((s : E), y) ∧
      (∀ᶠ x in 𝓝 ((s : E), y), (Y x).1 = 0 ∧ fderiv ℝ (value (quadraticForm B)) x (Y x) = 0) ∧
      (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∉ quadraticModule B ((s : E), y) := by
  obtain _ | n := n
  · simpa using zero.self_of_nhds
  obtain ⟨j, i, ne⟩ : ∃ j i, (B.map (evalAt s)).adjugate j i ≠ 0 := by
    by_contra! h
    exact kernel_adjugate_ne_zero (hB s) (Matrix.ext h)
  have entry (t : V) (ξ : Coord (n + 1)) (i : Fin (n + 1)) :
      value (MvPolynomial.C (B.adjugate j i)) ((t : E), ξ) = (B.map (evalAt t)).adjugate j i :=
    (value_C _ t.2).trans (congrFun (congrFun (AlgHom.map_adjugate (evalAt t) B) j) i)
  -- the vertical field whose components are the entries of the row `j` of the adjugate
  refine ⟨fun x ↦ (0, fun i ↦ value (MvPolynomial.C (B.adjugate j i)) x),
    (SmoothNear.const 0).prodMk (SmoothNear.pi_iff.mpr fun i ↦ smoothNear_value _ s y), ?_,
    fun mem ↦ ne ?_⟩
  · have degenerate : ∀ᶠ e in 𝓝 (s : E), ∃ t : V, (t : E) = e ∧ (B.map (evalAt t)).det = 0 := by
      rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq s, eventually_map]
      filter_upwards [zero] with t ht using ⟨t, rfl, ht⟩
    filter_upwards [(continuous_fst.continuousAt (x := ((s : E), y))).eventually degenerate]
    rintro ⟨_, ξ⟩ ⟨t, rfl, ht⟩
    refine ⟨rfl, (fderiv_value_quadraticForm sym t ξ _).trans (mul_eq_zero_of_right 2 ?_)⟩
    simp only [entry, kernel_value_gradient]
    refine (congrFun (Matrix.mulVec_mulVec ξ (B.map (evalAt t)).adjugate _) j).trans ?_
    rw [Matrix.adjugate_mul, ht, zero_smul, Matrix.zero_mulVec, Pi.zero_apply]
  · rw [← entry s y]
    exact congrFun (congrArg Prod.snd ((quadraticModule_radical sym hy).2 _ mem)) i

/-- Let `B` be a family of quadratic forms of corank at most one that are degenerate at all
parameters near `s`. Over the ring of smooth germs at the point `(s, y)` the first homology of the
exterior complex with the covector `B(ξ, ·)` is different from zero if and only if `y` lies in the
radical of `B(s)`. -/
theorem nontrivial_contractHomology_iff (sym : B.IsSymm) (hB : CorankLEOne B) {s : V}
    (zero : ∀ᶠ t in 𝓝 s, (B.map (evalAt t)).det = 0) (y : Coord n) :
    Nontrivial (contractHomology (germCovector B s y) 0) ↔ B.map (evalAt s) *ᵥ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
  · rw [Submodule.Quotient.nontrivial_iff, ne_eq, Submodule.submoduleOf_eq_top] at h
    by_contra ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    refine h fun z hz ↦ (contract_exact_of_isUnit _ (v := Pi.single i 1) ?_ 0 z).mp hz
    have component : germCovector B s y (Pi.single i 1) = toGerm s y (gradient B i) := by
      simp [germCovector, Pi.single_apply]
    rw [component]
    exact isUnit_toGerm (by rwa [kernel_value_gradient])
  · rw [(quadraticHomologyEquiv sym s y).toEquiv.nontrivial_congr,
      Submodule.Quotient.nontrivial_iff, ne_eq, Submodule.submoduleOf_eq_top]
    obtain ⟨Y, sY, tangent, notMem⟩ := exists_tangent_notMem_quadraticModule sym hB zero hy
    exact fun le ↦ notMem (le ⟨Y, sY, rfl, tangent⟩)

/-- **Necessity of the density.** For a family of quadratic forms of corank at most one the
following are equivalent:

* at every point of the tube the quadratic-orbit foliation consists of all smooth fields that are
  tangent to the fibres of the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))`;
* this holds at every point of the zero section;
* the parameters at which `B` is nondegenerate are dense.

Remark 9.2 states that the last condition implies the first one. It does not state the converse. -/
theorem quadraticModule_eq_quadraticTangentModule_tfae [FiniteDimensional ℝ E] (sym : B.IsSymm)
    (hB : CorankLEOne B) :
    [∀ (s : V) (y : Coord n),
        quadraticModule B ((s : E), y) = quadraticTangentModule B ((s : E), y),
      ∀ s : V, quadraticModule B ((s : E), 0) = quadraticTangentModule B ((s : E), 0),
      Dense {s : V | (B.map (evalAt s)).det ≠ 0}].TFAE := by
  tfae_have 1 → 2 := fun h s ↦ h s 0
  tfae_have 2 → 3 := fun h ↦ by
    refine (interior_eq_empty_iff_dense_compl (s := {s : V | (B.map (evalAt s)).det = 0})).mp
      (Set.eq_empty_of_forall_notMem fun s hs ↦ ?_)
    obtain ⟨Y, sY, tangent, notMem⟩ := exists_tangent_notMem_quadraticModule sym hB
      (mem_interior_iff_mem_nhds.mp hs) (Matrix.mulVec_zero _)
    exact notMem ((h s).ge ⟨Y, sY, rfl, tangent⟩)
  tfae_have 3 → 1 := fun dense s y ↦ by
    refine le_antisymm (quadraticModule_le_quadraticTangentModule sym s y) ?_
    rintro _ ⟨Y, sY, rfl, tangent⟩
    exact (mem_quadraticModule_iff sym hB dense s y sY).mpr tangent
  tfae_finish

/-- **Specialization at a degenerate parameter** (Remark 9.2). Let `A` be a degenerate symmetric
real matrix, and let `y` be a vector in its radical, for example `y = 0`. For the constant family
with the value `A` the quadratic-orbit foliation is smaller than the module of all tangent fields at
every point `(s, y)`. This applies to the value `A = B(s)` of a family at a degenerate parameter,
also if the two modules agree for the family `B` itself. If the parameter space is a point, both
modules consist of fields on the fibre `ℝⁿ`. -/
theorem quadraticModule_lt_quadraticTangentModule {A : Matrix (Fin n) (Fin n) ℝ} (sym : A.IsSymm)
    (degenerate : A.det = 0) {y : Coord n} (hy : A *ᵥ y = 0) (s : V) :
    quadraticModule (A.map (algebraMap ℝ (smoothOn V))) ((s : E), y) <
      quadraticTangentModule (A.map (algebraMap ℝ (smoothOn V))) ((s : E), y) := by
  obtain ⟨v, ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr degenerate
  have sym' := sym.map (algebraMap ℝ (smoothOn V))
  refine (quadraticModule_le_quadraticTangentModule sym' s y).lt_of_not_ge fun le ↦ ?_
  -- the constant vertical field with the value `v` is tangent to the fibres
  have mem := le ⟨fun _ ↦ (0, v), .const _, rfl, ?_⟩
  · exact ne (congrArg Prod.snd ((quadraticModule_radical sym' (s := s) hy).2 _ mem))
  · filter_upwards [(isOpen_tube V n).mem_nhds s.2] with x hx
    refine ⟨rfl, (fderiv_value_quadraticForm sym' ⟨x.1, hx⟩ x.2 v).trans
      (mul_eq_zero_of_right 2 ?_)⟩
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg (v i * ·)
      (kernel_value_gradient _ i ⟨x.1, hx⟩ x.2)).trans ?_
    change v ⬝ᵥ (A *ᵥ x.2) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym.eq, hv, zero_dotProduct]

end Resolution
