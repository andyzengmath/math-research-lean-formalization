module

public import Resolution.Analysis.Completion
public import Resolution.Analysis.Correction
public import Resolution.Analysis.Gluing
public import Resolution.Higher.Frame

/-!
# Smooth and polynomial solutions of linear systems

A linear system whose coefficients are smooth functions on an open set has a smooth solution on the
whole set if it has smooth solutions near every point. So exactness on the stalks gives exactness
over the smooth functions on an open set.

For a homogeneous matrix of polynomials in the normal variables, the Taylor polynomials of solutions
in the smooth germs at the points of the zero section give a solution over the polynomials. So a
graded complex that is exact over the smooth germs along the zero section is exact over the
polynomials, and if the smooth image of its first matrix is involutive along the zero section, then
the polynomial image is closed under the commutator.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix
open Submersion (Smooth)
open Submersion.Formal (Series joint)

namespace Resolution

/-! ### Systems over the smooth functions on an open set -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c e m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- If the germ of a vector function lies in the smooth image of a matrix, then the linear system
has a smooth solution near the point. -/
private theorem gluing_exists_solution {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V}
    {y : Coord c} {g : Fin m → E × Coord c → ℝ} (hg : ∀ i, SmoothNear (g i) ((s : E), y))
    (h : (fun i ↦ germAt (hg i)) ∈ imageAt A s y) :
    ∃ f : E × Coord c → Fin n → ℝ, SmoothNear f ((s : E), y) ∧
      ∀ᶠ x in 𝓝 ((s : E), y), ∀ i, ∑ j, value (A i j) x * f x j = g i x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨f, sf, rfl⟩ := exists_representative z
  have near := (toGerm_mulVec A s y (SmoothNear.pi_iff.mp sf) (g := fun x i ↦ g i x) hg).mp hz
  exact ⟨f, sf, near.mono fun x hx i ↦ congrFun hx i⟩

/-- A vector of smooth functions on an open set of the tube lies in the image of a matrix of
polynomials over the smooth functions on this set if it does so at every point of the set. -/
theorem mem_range_toSmooth [FiniteDimensional ℝ E] {U : Opens (E × Coord c)}
    (hU : ∀ x ∈ U, x.1 ∈ V) {A : Matrix (Fin m) (Fin n) (Poly V c)} {u : Fin m → smoothOn U}
    (loc : ∀ x : U, (fun a ↦ germOn x (u a)) ∈ imageAt A ⟨x.1.1, hU x x.2⟩ x.1.2) :
    u ∈ LinearMap.range (A.map (toSmooth hU)).mulVecLin := by
  refine mem_range_of_local fun x ↦ ?_
  obtain ⟨w, sw, near⟩ := gluing_exists_solution (fun a ↦ smoothNear_extend (u a) x) (loc x)
  refine ⟨w, sw, ?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually near] with z hz i
  exact (hz i).trans (extend_coe _ z)

/-- If two matrices of polynomials are exact over the smooth germs at a point, then the values of
their product vanish near this point. -/
private theorem gluing_valueMatrix_mul_eq_zero {l : ℕ} {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c}
    (ex : Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec) :
    ∀ᶠ x in 𝓝 ((s : E), y), valueMatrix (A * B) x = 0 := by
  filter_upwards [(exact_toGerm_iff.mp ex).1, (isOpen_tube V c).mem_nhds s.2] with x zero hx
  rw [valueMatrix_mul A B hx, zero]

/-- If a graded complex is exact over the smooth germs at all points of an open set `U` of the tube,
then it is exact over the smooth functions on `U`. -/
theorem GradedComplex.exact_toSmooth [FiniteDimensional ℝ E] (K : GradedComplex V c)
    {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V)
    (ex : ∀ x : U, K.SmoothExact ⟨x.1.1, hU x x.2⟩ x.1.2) (i : ℕ) :
    Function.Exact ((K.d (i + 1)).map (toSmooth hU)).mulVec
      ((K.d i).map (toSmooth hU)).mulVec := by
  intro u
  constructor
  · intro hu
    refine mem_range_toSmooth hU fun x ↦ (ex x i _).mp ?_
    refine (toGerm_mulVec (K.d i) ⟨x.1.1, hU x x.2⟩ x.1.2 (fun a ↦ smoothNear_extend (u a) x)
      (g := fun _ _ ↦ 0) fun _ ↦ .const 0).mpr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with z hz
    refine funext fun a ↦ Eq.trans ?_ (congrArg (fun f ↦ f.1 ⟨z, hz⟩) (congrFun hu a))
    rw [mulVec_val]
    exact Fintype.sum_congr _ _ fun j ↦
      congrArg (value (K.d i a j) z * ·) (extend_of_mem (u j).1 hz)
  · rintro ⟨w, rfl⟩
    have zero : (K.d i * K.d (i + 1)).map (toSmooth hU) = 0 :=
      Matrix.ext fun a b ↦ Subtype.ext <| funext fun x ↦
        congrFun (congrFun (gluing_valueMatrix_mul_eq_zero (ex x i)).self_of_nhds a) b
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero, Matrix.zero_mulVec]

/-! ### Systems over the polynomials -/

/-- Near a parameter where a homogeneous system is solvable in the smooth germs, the Taylor
coefficients of the solution in the normal variables solve the system in each weight. -/
private theorem gluing_exists_slot_solution [FiniteDimensional ℝ E]
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (hA : Homogeneous w₀ w₁ A) {u : Fin m → Poly V c}
    (D : ℤ) (s₀ : V) (loc : (fun a ↦ toGerm s₀ 0 (u a)) ∈ imageAt A s₀ 0) :
    ∃ w : E → Slot c w₁ D → ℝ, SmoothNear w (s₀ : E) ∧ ∀ᶠ s : V in 𝓝 s₀, ∀ x,
      ∑ y, (slotMatrix w₀ w₁ A D x y).1 s * w s y = (extract w₀ D u x).1 s := by
  obtain ⟨f, sf, near⟩ := gluing_exists_solution (fun a ↦ smoothNear_value (u a) s₀ 0) loc
  -- globally smooth functions that agree near `(s₀, 0)` with the solution and the entries of `A`
  choose Z hZ using fun j ↦ exists_smooth_swap (SmoothNear.pi_iff.mp sf j)
  choose B hB using fun i j ↦ exists_smooth_swap (smoothNear_value (A i j) s₀ 0)
  have sum (i) : ∀ᶠ s in 𝓝 (s₀ : E), ∀ hs : s ∈ V,
      joint c E (∑ j, B i j * Z j) s = (fibre ⟨s, hs⟩ (u i) : Series c) := by
    refine joint_eq_fibre ?_
    filter_upwards [near, eventually_all.mpr hZ, eventually_all.mpr (hB i)] with x h₁ h₂ h₃
    simpa [h₂, h₃] using h₁ i
  refine ⟨fun s y ↦ MvPowerSeries.coeff y.1.2 (joint c E (Z y.1.1) s), ?_, ?_⟩
  · exact SmoothNear.pi_iff.mpr fun y ↦ .of_contDiffOn
      (Submersion.Formal.joint_regular (Z y.1.1) Set.univ y.1.2) isOpen_univ trivial
  -- the Taylor series of the solution solve the system of the fibres
  · filter_upwards [continuous_subtypeVal.continuousAt.eventually (eventually_all.mpr sum),
      continuous_subtypeVal.continuousAt.eventually (eventually_all.mpr fun i ↦
        eventually_all.mpr fun j ↦ joint_eq_fibre (hB i j))] with s h₁ h₂ x
    have series :
        ∑ j, (fibre s (A x.1.1 j) : Series c) * joint c E (Z j) s = fibre s (u x.1.1) := by
      rw [← h₁ x.1.1 s.2, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Pi.mul_apply, h₂ _ _ s.2]
    have slots := congrFun (seriesSlot_mulVec (hA.map (evalAt s : smoothOn V →+* ℝ)) D
      fun j ↦ joint c E (Z j) s) x
    rw [slotMatrix_map] at slots
    exact slots.symm.trans ((congrArg _ series).trans ((coeff_coe _ _).trans (coeff_fibre s _ _)))

/-- A homogeneous system over the polynomials with smooth coefficients has a solution if it has
solutions in the smooth germs at all points of the zero section. -/
theorem mem_range_of_toGerm [FiniteDimensional ℝ E] {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (hA : Homogeneous w₀ w₁ A) {u : Fin m → Poly V c}
    (loc : ∀ s : V, (fun a ↦ toGerm s 0 (u a)) ∈ imageAt A s 0) :
    u ∈ LinearMap.range A.mulVecLin := by
  choose t ht using fun D ↦ mem_range_of_local fun s ↦ gluing_exists_slot_solution hA D s (loc s)
  obtain ⟨s, hs⟩ := exists_sum_assemble w₀ u
  refine ⟨∑ D ∈ s, assemble w₁ D (t D), ?_⟩
  rw [map_sum, hs s subset_rfl]
  exact Finset.sum_congr rfl fun D _ ↦ (mulVec_assemble hA D _).trans (congrArg _ (ht D))

/-- A graded complex that is exact over the smooth germs along the zero section is exact over the
polynomials with smooth coefficients. -/
theorem GradedComplex.exact_of_smoothExact [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s : V, K.SmoothExact s 0) (i : ℕ) :
    Function.Exact (K.d (i + 1)).mulVec (K.d i).mulVec := by
  intro u
  constructor
  · intro hu
    refine mem_range_of_toGerm (K.homogeneous (i + 1)) fun s ↦ (ex s i _).mp ?_
    exact funext fun a ↦ (RingHom.map_mulVec (toGerm s 0) (K.d i) u a).symm.trans
      ((congrArg _ (congrFun hu a)).trans (map_zero _))
  · rintro ⟨w, rfl⟩
    have zero : K.d i * K.d (i + 1) = 0 := Matrix.ext fun a b ↦ fibre_ext fun s ↦ by
      have near := joint_eq_fibre (F := 0) (P := (K.d i * K.d (i + 1)) a b)
        ((gluing_valueMatrix_mul_eq_zero (ex s i)).mono fun _ h ↦ (congrFun (congrFun h a) b).symm)
      refine (coe_eq_zero_iff.mp ?_).trans (map_zero (fibre s)).symm
      exact (near.self_of_nhds s.2).symm.trans (congrFun (map_zero _) _)
    rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]

/-! ### Involutive images -/

/-- The module generated by the fields of the columns of a matrix consists of the fields whose
coefficients in the constant frame lie in the smooth image of the matrix. -/
theorem generated_columnField (β : Module.Basis (Fin e) ℝ E)
    (A : Matrix (Fin (e + c)) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    generated (columnField β A) ((s : E), y) =
      (imageAt A s y).map (fieldOf β ((s : E), y)) := by
  rw [generated, imageAt, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  congr 2
  exact funext fun i ↦ (fieldOf_germAt β fun a ↦ smoothNear_value (A a i) s y).symm

/-- Let the fields of the columns of a homogeneous matrix generate a module that is closed under the
Lie bracket at the points of the zero section. Then the fields with coefficients in the image of the
matrix over the polynomials are closed under the commutator. -/
theorem frameBracket_mem_range (β : Module.Basis (Fin e) ℝ E)
    {A : Matrix (Fin (e + c)) (Fin n) (Poly V c)} (hA : Homogeneous (frameWeight e c) w₁ A)
    (inv : ∀ s : V, InvolutiveAt (generated (columnField β A)) ((s : E), 0))
    {u v : Fin (e + c) → Poly V c} (hu : u ∈ LinearMap.range A.mulVecLin)
    (hv : v ∈ LinearMap.range A.mulVecLin) :
    frameBracket (polyFrame V c β) u v ∈ LinearMap.range A.mulVecLin := by
  have := β.finiteDimensional_of_finite
  refine mem_range_of_toGerm hA fun s ↦ ?_
  have field (u : Fin (e + c) → Poly V c) :=
    fieldOf_germAt β fun a ↦ smoothNear_value (u a) s 0
  have smooth (u : Fin (e + c) → Poly V c) :
      SmoothNear (fun x ↦ ∑ a, value (u a) x • (frame β a : E × Coord c)) ((s : E), 0) :=
    .sum fun a _ ↦ (smoothNear_value (u a) s 0).smul (.const _)
  have mem {u : Fin (e + c) → Poly V c} (hu : u ∈ LinearMap.range A.mulVecLin) :
      (fun x ↦ ∑ a, value (u a) x • (frame β a : E × Coord c) :
        Germ (𝓝 ((s : E), (0 : Coord c))) (E × Coord c)) ∈
          generated (columnField β A) ((s : E), 0) := by
    obtain ⟨t, rfl⟩ := hu
    rw [generated_columnField, ← field]
    exact Submodule.mem_map_of_mem
      ⟨fun b ↦ toGerm s 0 (t b), (funext fun a ↦ RingHom.map_mulVec (toGerm s 0) A t a).symm⟩
  have bracket := inv s _ _ (smooth u) (smooth v) (mem hu) (mem hv)
  have same := Germ.coe_eq.mpr <| ((isOpen_tube V c).eventually_mem (x := ((s : E), 0)) s.2).mono
    fun x hx ↦ lieBracket_sum_value_smul_frame β u v hx
  rw [same, generated_columnField, ← field] at bracket
  obtain ⟨z, hz, eq⟩ := bracket
  exact fieldOf_injective β _ eq ▸ hz

end Resolution
