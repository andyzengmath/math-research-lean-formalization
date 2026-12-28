module

public import Resolution.Quadratic.Foliation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Instances.Matrix

/-!
# The full module of tangent fields

Let `B` be a family of quadratic forms of corank at most one. If the parameters at which `B` is
nondegenerate are dense, all components of the covector `B(ξ, ·)` form a regular family in a
suitable frame, and the contraction with this covector is exact in the exterior degree one as well.
Then the quadratic-orbit foliation consists of all vector fields that are tangent to the fibres of
the map `(s, ξ) ↦ (s, B(s)(ξ, ξ))` (Remark 9.2 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)}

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

/-- The contraction takes a vector with `f v = 0`, considered as an element of the first exterior
power, to zero. -/
private theorem kernel_contract_oneEquiv_symm {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {f : Module.Dual R M} {v : M} (h : f v = 0) :
    contract f 0 ((exteriorPower.oneEquiv R M).symm v) = 0 := by
  have product : (exteriorPower.oneEquiv R M).symm v = exteriorPower.ιMulti R 1 fun _ ↦ v := by
    rw [LinearEquiv.symm_apply_eq, exteriorPower.oneEquiv_ιMulti]
  rw [product, contract_ιMulti]
  simp [h]

/-- The germ of a sum of smooth functions is the sum of their germs. -/
private theorem kernel_sum_germAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    {f : Fin n → X → ℝ} (hf : ∀ i, SmoothNear (f i) p) :
    ∑ i, germAt (hf i) = germAt (.sum fun i (_ : i ∈ Finset.univ) ↦ hf i) := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (map_sum (Germ.coeRingHom (𝓝 p)) f Finset.univ).symm.trans (congrArg _ ?_)
  funext x
  exact Finset.sum_apply _ _ _

/-- A vertical field that annihilates the quadratic form belongs to the module generated by the
fields `Xᵢⱼ`, if the parameters at which the form is nondegenerate are dense. -/
private theorem kernel_mem_quadraticModule [FiniteDimensional ℝ E] (sym : B.IsSymm)
    (hB : CorankLEOne B) (dense : Dense {s : V | (B.map (evalAt s)).det ≠ 0}) (s : V) (y : Coord n)
    {Y : E × Coord n → E × Coord n} (sY : SmoothNear Y ((s : E), y))
    (tangent : ∀ᶠ x in 𝓝 ((s : E), y),
      (Y x).1 = 0 ∧ fderiv ℝ (value (quadraticForm B)) x (Y x) = 0) :
    (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∈ quadraticModule B ((s : E), y) := by
  have smooth (i : Fin n) : SmoothNear (fun x ↦ (Y x).2 i) ((s : E), y) :=
    SmoothNear.comp (f := fun z : E × Coord n ↦ z.2 i)
      (.of_contDiff (contDiff_pi.mp contDiff_snd i)) sY
  have cycle : germCovector B s y (fun i ↦ germAt (smooth i)) = 0 := by
    rw [germCovector, covector_apply]
    refine (kernel_sum_germAt fun i ↦ (smooth i).mul (smoothNear_value (gradient B i) s y)).trans
      (germAt_eq_iff (hg := .const 0) |>.mpr ?_)
    filter_upwards [tangent, (isOpen_tube V n).mem_nhds s.2] with x ⟨vertical, zero⟩ hx
    have eq : Y x = (0, (Y x).2) := Prod.ext vertical rfl
    rw [eq] at zero
    have := (fderiv_value_quadraticForm sym ⟨x.1, hx⟩ x.2 (Y x).2).symm.trans zero
    simpa using this
  obtain ⟨z, hz⟩ := (germ_contract_exact_one hB dense s y _).mp
    (kernel_contract_oneEquiv_symm cycle)
  rw [← range_quadraticAnchor]
  refine ⟨z, ?_⟩
  change verticalGerm ((s : E), y) (exteriorPower.oneEquiv _ _
    (contract (germCovector B s y) 1 z)) = _
  rw [hz, LinearEquiv.apply_symm_apply, verticalGerm_germAt smooth, Germ.coe_eq]
  filter_upwards [tangent] with x hx
  exact Prod.ext hx.1.symm rfl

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
  refine ⟨fun mem ↦ ?_, kernel_mem_quadraticModule sym hB dense s y sY⟩
  obtain ⟨f, -, eq⟩ := mem_generated_iff.mp mem
  filter_upwards [eq, (isOpen_tube V n).mem_nhds s.2] with x ex hx
  rw [ex]
  refine ⟨?_, ?_⟩
  · simp [Prod.fst_sum, quadraticField]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_smul]
    have zero := fderiv_quadraticForm sym (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      ⟨x.1, hx⟩ x.2
    exact (congrArg (f a x • ·) zero).trans (smul_zero _)

end Resolution
