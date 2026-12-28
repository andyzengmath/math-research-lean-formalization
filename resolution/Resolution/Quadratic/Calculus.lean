module

public import Resolution.Quadratic.Foliation
public import Resolution.Quadratic.Identities

/-!
# The dg model of a quadratic-orbit family

At every point of the tube, a smooth family `B` of symmetric forms defines a strict dg Lie algebroid
over the ring of smooth germs. Its terms are the exterior powers of degree at least two, its
differential is the contraction with `B(ξ, ·)`, and its anchor is the anchor of the quadratic-orbit
foliation (Proposition 9.3 of the paper).
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace CliffordAlgebra
open scoped ContDiff Matrix

namespace Resolution

/-! ### Derivatives of smooth germs along vector fields -/

section Derivative

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {Y Z : X → X}

/-- The real numbers act on smooth germs as constant functions. -/
instance : Algebra ℝ (SmoothGerm p) :=
  RingHom.toAlgebra
    { toFun r := germAt (.const r)
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem SmoothNear.fderiv_apply {f : X → ℝ} (hf : SmoothNear f p) (hY : SmoothNear Y p) :
    SmoothNear (fun x ↦ fderiv ℝ f x (Y x)) p := by
  filter_upwards [hf, hY] with x a b
  exact (a.fderiv_right (m := ∞) (by simp)).clm_apply b

/-- The derivative of a smooth germ along a vector field that is smooth near `p`. -/
def derivAlong (hY : SmoothNear Y p) (g : SmoothGerm p) : SmoothGerm p :=
  ⟨g.1.liftOn (fun f ↦ ((fun x ↦ fderiv ℝ f x (Y x) : X → ℝ) : Germ (𝓝 p) ℝ))
      fun _ _ h ↦ Germ.coe_eq.mpr (h.fderiv (𝕜 := ℝ) |>.mono fun _ hx ↦ by simp only [hx]), by
    obtain ⟨_, f, hf, rfl⟩ := g
    exact ⟨_, hf.fderiv_apply hY, rfl⟩⟩

/-- The derivative of a sum of smooth germs along a vector field. -/
private theorem derivAlong_add (hY : SmoothNear Y p) (g h : SmoothGerm p) :
    derivAlong hY (g + h) = derivAlong hY g + derivAlong hY h := by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  obtain ⟨k, hk, rfl⟩ := exists_germAt h
  refine (germAt_eq_iff (hf := (hf.add hk).fderiv_apply hY)
    (hg := (hf.fderiv_apply hY).add (hk.fderiv_apply hY))).mpr ?_
  filter_upwards [hf, hk] with x a b
  rw [fderiv_fun_add (a.differentiableAt (by simp)) (b.differentiableAt (by simp))]
  rfl

/-- The Leibniz rule for the derivative of smooth germs along a vector field. -/
private theorem derivAlong_mul (hY : SmoothNear Y p) (g h : SmoothGerm p) :
    derivAlong hY (g * h) = g • derivAlong hY h + h • derivAlong hY g := by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  obtain ⟨k, hk, rfl⟩ := exists_germAt h
  refine (germAt_eq_iff (hf := (hf.mul hk).fderiv_apply hY)
    (hg := (hf.mul (hk.fderiv_apply hY)).add (hk.mul (hf.fderiv_apply hY)))).mpr ?_
  filter_upwards [hf, hk] with x a b
  rw [fderiv_fun_mul (a.differentiableAt (by simp)) (b.differentiableAt (by simp))]
  rfl

/-- The derivative along a vector field commutes with the multiplication by real numbers. -/
private theorem derivAlong_smul (hY : SmoothNear Y p) (r : ℝ) (g : SmoothGerm p) :
    derivAlong hY (r • g) = r • derivAlong hY g := by
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  refine (germAt_eq_iff (hf := ((SmoothNear.const r).mul hf).fderiv_apply hY)
    (hg := (SmoothNear.const r).mul (hf.fderiv_apply hY))).mpr ?_
  filter_upwards [hf] with x a
  rw [fderiv_const_mul (a.differentiableAt (by simp))]
  rfl

/-- The derivation of the ring of smooth germs at `p` along a vector field that is smooth
near `p`. -/
def alongField (hY : SmoothNear Y p) : Derivation ℝ (SmoothGerm p) (SmoothGerm p) :=
  Derivation.mk'
    { toFun := derivAlong hY
      map_add' := by exact derivAlong_add hY
      map_smul' := by exact derivAlong_smul hY }
    (by exact derivAlong_mul hY)

/-- On the germ of a function `f`, the derivation is the germ of the derivative of `f` along the
vector field. -/
theorem alongField_germAt (hY : SmoothNear Y p) {f : X → ℝ} (hf : SmoothNear f p) :
    alongField hY (germAt hf) = germAt (hf.fderiv_apply hY) := rfl

/-- The derivation only depends on the germ of the vector field. -/
theorem alongField_congr (hY : SmoothNear Y p) (hZ : SmoothNear Z p) (e : Y =ᶠ[𝓝 p] Z) :
    alongField hY = alongField hZ := by
  refine Derivation.ext fun g ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  rw [alongField_germAt, alongField_germAt, germAt_eq_iff]
  filter_upwards [e] with x hx
  rw [hx]

/-- The derivations along constant vector fields commute. -/
theorem alongField_const_comm (v w : X) :
    ⁅alongField (.const v : SmoothNear _ p), alongField (.const w : SmoothNear _ p)⁆ = 0 := by
  refine Derivation.ext fun g ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  have second (a b : X) {x : X} (hx : ContDiffAt ℝ ∞ f x) :
      fderiv ℝ (fun z ↦ fderiv ℝ f z a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
    have diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [fderiv_clm_apply diff (differentiableAt_const a)]
    simp
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero, alongField_germAt, alongField_germAt,
    alongField_germAt, alongField_germAt, germAt_eq_iff]
  filter_upwards [hf] with x hx
  rw [second w v hx, second v w hx]
  exact (hx.isSymmSndFDerivAt (by simp)) v w

end Derivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)}

/-- The vertical derivatives of a fibre coordinate. -/
private theorem fderiv_value_X (j : Fin n) (s : V) (y η : Coord n) :
    fderiv ℝ (value (X j : Poly V n)) ((s : E), y) (0, η) = η j := by
  have line : HasDerivAt (fun t : ℝ ↦ y j + t * η j) (η j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η j)).const_add (y j)
  refine (hasDerivAt_value (X j) s y η).unique
    (line.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
  simp [value_of_mem (x := ((s : E), y + t • η)) _ s.2, fibre]

/-- The vertical derivatives of a function on the base. -/
private theorem fderiv_value_C (b : smoothOn V) (s : V) (y η : Coord n) :
    fderiv ℝ (value (C b : Poly V n)) ((s : E), y) (0, η) = 0 := by
  refine (hasDerivAt_value (C b) s y η).unique
    ((hasDerivAt_const (0 : ℝ) (b.1 s)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
  simp [value_of_mem (x := ((s : E), y + t • η)) _ s.2, fibre]

/-- The derivative of the germ of a fibre coordinate along a constant vertical field. -/
private theorem alongField_toGerm_X (j : Fin n) (s : V) (y η : Coord n) :
    alongField (.const (0, η)) (toGerm s y (X j)) = germAt (.const (η j)) := by
  rw [toGerm_apply, alongField_germAt, germAt_eq_iff]
  filter_upwards [(isOpen_tube V n).mem_nhds s.2] with x hx
  exact fderiv_value_X j ⟨x.1, hx⟩ x.2 η

/-- The derivative of the germ of a function on the base along a constant vertical field. -/
private theorem alongField_toGerm_C (b : smoothOn V) (s : V) (y η : Coord n) :
    alongField (.const (0, η)) (toGerm s y (C b)) = 0 := by
  rw [toGerm_apply, alongField_germAt]
  refine (germAt_eq_iff (hg := .const 0)).mpr ?_
  filter_upwards [(isOpen_tube V n).mem_nhds s.2] with x hx
  exact fderiv_value_C b ⟨x.1, hx⟩ x.2 η

/-- The derivatives of the germs of the fibre coordinates in the directions of the standard
basis. -/
private theorem alongField_single_toGerm_X (s : V) (y : Coord n) (i j : Fin n) :
    alongField (.const (0, Pi.single i 1)) (toGerm s y (X j)) = if i = j then 1 else 0 := by
  rw [alongField_toGerm_X]
  split_ifs with h
  · subst h
    exact germAt_eq_iff (hg := .const 1) |>.mpr (.of_forall fun _ ↦ by simp)
  · exact germAt_eq_iff (hg := .const 0) |>.mpr (.of_forall fun _ ↦ by simp [Ne.symm h])

/-- The smooth germs at a point of the tube with the fibre coordinates, the derivatives in the fibre
directions, and the coefficients of the family of forms. -/
def quadraticData (sym : B.IsSymm) (s : V) (y : Coord n) :
    QuadraticData ℝ (SmoothGerm ((s : E), y)) n where
  coordinate i := toGerm s y (X i)
  vertical i := alongField (.const (0, Pi.single i 1))
  form i j := toGerm s y (C (B i j))
  vertical_comm _ _ := alongField_const_comm _ _
  vertical_coordinate := by exact alongField_single_toGerm_X s y
  vertical_form _ _ _ := by exact alongField_toGerm_C _ s y _
  symm := by exact Matrix.IsSymm.ext fun i j ↦ by rw [sym.apply i j]

/-- The germ at a point of the tube of a section that is constant along the fibres. -/
def basicSection (u : Fin n → smoothOn V) (s : V) (y : Coord n) : Fin n → SmoothGerm ((s : E), y) :=
  fun i ↦ toGerm s y (C (u i))

/-- The conditions of Proposition 9.3 on a strict dg Lie algebroid over the smooth germs at the
point `(s, y)` of the tube. -/
structure IsQuadraticModel (B : Matrix (Fin n) (Fin n) (smoothOn V)) (s : V) (y : Coord n)
    (A : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), y))
      (exteriorTail (SmoothGerm ((s : E), y)) n)) : Prop where
  /-- The term of degree `-i` is the exterior power `⋀ⁱ⁺²`. -/
  part_eq : ∀ i, A.part i =
    (⋀[SmoothGerm ((s : E), y)]^(i + 2) (Fin n → SmoothGerm ((s : E), y))).comap
      (exteriorTail (SmoothGerm ((s : E), y)) n).subtype
  /-- On the exterior powers of degree at least three, the differential is the contraction with
  `B(ξ, ·)`. -/
  d_eq : ∀ i, ∀ a ∈ A.part (i + 1),
    (A.d a : ExteriorAlgebra _ _) = contractLeft (germCovector B s y) a
  /-- The anchor of a bivector `a` is the derivation along the vector field `ρ(a)`. -/
  anchor_eq : ∀ a : ⋀[SmoothGerm ((s : E), y)]^2 (Fin n → SmoothGerm ((s : E), y)),
    ∃ (Y : E × Coord n → E × Coord n) (hY : SmoothNear Y ((s : E), y)),
      (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) = quadraticAnchor B s y a ∧
        A.anchor (Submodule.inclusion (exteriorPower_le_exteriorTail _ n le_rfl) a) = alongField hY
  /-- The bracket of products of basic sections is the sum over `i` and `j` of
  `(-1)ᵖ⁺ⁱ⁺ʲ⁻¹ B(uᵢ, vⱼ)` times the product of the remaining `u` and the remaining `v`, where `p` is
  the number of the `u`. In the statement this number is `p + 2`, and the indices start at zero. -/
  bracket_eq : ∀ {p q : ℕ} (u : Fin (p + 2) → Fin n → smoothOn V)
    (v : Fin (q + 2) → Fin n → smoothOn V),
    (A.bracket (wedge fun k ↦ basicSection (u k) s y) (wedge fun k ↦ basicSection (v k) s y) :
      ExteriorAlgebra (SmoothGerm ((s : E), y)) (Fin n → SmoothGerm ((s : E), y))) =
        ∑ i : Fin (p + 2), ∑ j : Fin (q + 2),
          ((-1) ^ (p + 1 + i + j : ℕ) * toGerm s y (C (u i ⬝ᵥ B *ᵥ v j))) •
            (ExteriorAlgebra.ιMulti _ (p + 1) (fun k ↦ basicSection (i.removeNth u k) s y) *
              ExteriorAlgebra.ιMulti _ (q + 1) fun k ↦ basicSection (j.removeNth v k) s y)

/-- The covector of the quadratic data has the germs of the components of `B(ξ, ·)` as
components. -/
private theorem quadraticData_gradient (sym : B.IsSymm) (s : V) (y : Coord n) :
    (quadraticData sym s y).gradient = fun i ↦ toGerm s y (gradient B i) := by
  funext i
  simp only [QuadraticData.gradient, gradient, quadraticData, map_sum, map_mul]

/-- The contraction of the quadratic data is the contraction with the covector `B(ξ, ·)` over the
smooth germs. -/
private theorem quadraticData_contraction (sym : B.IsSymm) (s : V) (y : Coord n) :
    (quadraticData sym s y).contraction = contractLeft (germCovector B s y) := by
  rw [QuadraticData.contraction, quadraticData_gradient]
  rfl

/-- The identification of the first exterior power with the module is the projection of the exterior
algebra to its component of degree one. -/
private theorem oneEquiv_eq_ιInv {R : Type} [CommRing R] (x : ⋀[R]^1 (Fin n → R)) :
    exteriorPower.oneEquiv R (Fin n → R) x = ExteriorAlgebra.ιInv (x : ExteriorAlgebra R _) := by
  have mem : (x : ExteriorAlgebra R (Fin n → R)) ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 1 := x.2
  rw [pow_one] at mem
  obtain ⟨v, hv⟩ := mem
  have product : x = exteriorPower.ιMulti R 1 fun _ ↦ v := Subtype.ext (by simp [← hv])
  rw [← hv, ExteriorAlgebra.ι_leftInverse, product, exteriorPower.oneEquiv_ιMulti]

/-- The anchor of the foliation is the vertical field whose components are those of the contraction
with `B(ξ, ·)`. -/
private theorem quadraticAnchor_eq_verticalGerm (s : V) (y : Coord n)
    (a : ⋀[SmoothGerm ((s : E), y)]^2 (Fin n → SmoothGerm ((s : E), y))) :
    quadraticAnchor B s y a = verticalGerm ((s : E), y)
      (ExteriorAlgebra.ιInv (contractLeft (germCovector B s y) (a : ExteriorAlgebra _ _))) :=
  congrArg (verticalGerm ((s : E), y)) (oneEquiv_eq_ιInv _)

/-- The germ of a finite sum of smooth functions is the sum of their germs. -/
private theorem germAt_sum {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    {f : ι → X → ℝ} (hf : ∀ i, SmoothNear (f i) p) (t : Finset ι) :
    ∑ i ∈ t, germAt (hf i) = germAt (SmoothNear.sum (s := t) fun i _ ↦ hf i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (germAt_eq_iff (hf := .const 0)).mpr (.of_forall fun _ ↦ Finset.sum_empty.symm)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, ih]
    exact (germAt_eq_iff (hf := (hf i).add (.sum fun i _ ↦ hf i))).mpr
      (.of_forall fun _ ↦ by simp only [Finset.sum_insert hi])

/-- The vertical derivation whose components are the germs of smooth functions is the derivation
along the vertical vector field with these functions as components. -/
private theorem field_germAt (sym : B.IsSymm) (s : V) (y : Coord n)
    {w : Fin n → E × Coord n → ℝ} (hw : ∀ i, SmoothNear (w i) ((s : E), y)) :
    (quadraticData sym s y).field (fun i ↦ germAt (hw i)) =
      alongField ((SmoothNear.const 0).prodMk (SmoothNear.pi_iff.mpr hw) :
        SmoothNear (fun x ↦ ((0, fun i ↦ w i x) : E × Coord n)) ((s : E), y)) := by
  refine Derivation.ext fun g ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  rw [QuadraticData.field, Fintype.linearCombination_apply, _root_.sum_apply, alongField_germAt]
  refine (germAt_sum (fun i ↦ (hw i).mul (hf.fderiv_apply (.const (0, Pi.single i 1))))
    Finset.univ).trans (germAt_eq_iff.mpr (.of_forall fun x ↦ ?_))
  have split : ((0, fun i ↦ w i x) : E × Coord n) = ∑ i, w i x • (0, Pi.single i 1) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using pi_eq_sum_univ' fun i ↦ w i x
  simp only [split, map_sum, map_smul, smul_eq_mul]

/-- The anchor of a bivector is the derivation along a smooth vector field that represents the
anchor of the foliation. -/
private theorem exists_field_anchor (sym : B.IsSymm) (s : V) (y : Coord n)
    (a : ⋀[SmoothGerm ((s : E), y)]^2 (Fin n → SmoothGerm ((s : E), y))) :
    ∃ (Y : E × Coord n → E × Coord n) (hY : SmoothNear Y ((s : E), y)),
      (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) = quadraticAnchor B s y a ∧
        (quadraticData sym s y).anchor a = alongField hY := by
  choose w hw e using fun i ↦ exists_germAt
    (ExteriorAlgebra.ιInv (contractLeft (germCovector B s y) (a : ExteriorAlgebra _ _)) i)
  refine ⟨_, (SmoothNear.const 0).prodMk (SmoothNear.pi_iff.mpr hw), ?_, ?_⟩
  · rw [quadraticAnchor_eq_verticalGerm, ← funext e, verticalGerm_germAt hw]
  · rw [← field_germAt sym s y hw, funext e, ← quadraticData_contraction sym]
    rfl

/-- The form of the quadratic data on basic sections is the germ of the form of the family. -/
private theorem dotProduct_basicSection (sym : B.IsSymm) (s : V) (y : Coord n)
    (u v : Fin n → smoothOn V) :
    basicSection u s y ⬝ᵥ (quadraticData sym s y).form *ᵥ basicSection v s y =
      toGerm s y (C (u ⬝ᵥ B *ᵥ v)) := by
  let φ : smoothOn V →+* SmoothGerm ((s : E), y) := (toGerm s y).comp C
  change φ ∘ u ⬝ᵥ B.map φ *ᵥ (φ ∘ v) = φ (u ⬝ᵥ B *ᵥ v)
  rw [RingHom.map_dotProduct]
  exact congrArg _ (funext fun i ↦ (RingHom.map_mulVec φ B v i).symm)

/-- The bracket of products of basic sections for the quadratic data. -/
private theorem bracket_basicSection (sym : B.IsSymm) (s : V) (y : Coord n) {p q : ℕ}
    (u : Fin (p + 1) → Fin n → smoothOn V) (v : Fin (q + 1) → Fin n → smoothOn V) :
    (quadraticData sym s y).bracket
        (ExteriorAlgebra.ιMulti _ (p + 1) fun k ↦ basicSection (u k) s y)
        (ExteriorAlgebra.ιMulti _ (q + 1) fun k ↦ basicSection (v k) s y) =
      ∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1) ^ (p + i + j : ℕ) * toGerm s y (C (u i ⬝ᵥ B *ᵥ v j))) •
          (ExteriorAlgebra.ιMulti _ p (fun k ↦ basicSection (i.removeNth u k) s y) *
            ExteriorAlgebra.ιMulti _ q fun k ↦ basicSection (j.removeNth v k) s y) := by
  rw [QuadraticData.bracket_ιMulti _ (fun _ _ _ ↦ alongField_toGerm_C _ s y _)
    fun _ _ _ ↦ alongField_toGerm_C _ s y _]
  simp only [dotProduct_basicSection]
  rfl

/-- The dg Lie algebroid of the quadratic data satisfies the conditions of Proposition 9.3. -/
private theorem isQuadraticModel_algebroid (sym : B.IsSymm) (s : V) (y : Coord n) :
    IsQuadraticModel B s y (quadraticData sym s y).algebroid where
  part_eq _ := rfl
  d_eq _ a ha := ((quadraticData sym s y).differential_eq_contraction ha).trans
    (LinearMap.congr_fun (quadraticData_contraction sym s y) (a : ExteriorAlgebra _ _))
  anchor_eq := exists_field_anchor sym s y
  bracket_eq := bracket_basicSection sym s y

/-- Two linear maps on a strict dg Lie algebroid that agree on every part are equal. -/
private theorem linearMap_ext_of_part {R L N : Type} [CommRing R] [Algebra ℝ R] [AddCommGroup L]
    [Module R L] [AddCommGroup N] [Module R N] (A : StrictDGLieAlgebroid ℝ R L) {f g : L →ₗ[R] N}
    (h : ∀ i, ∀ a ∈ A.part i, f a = g a) : f = g := by
  have le : ⨆ i, A.part i ≤ LinearMap.eqLocus f g := iSup_le fun i a ha ↦ h i a ha
  rw [A.isInternal.submodule_iSup_eq_top] at le
  exact LinearMap.ext fun a ↦ le Submodule.mem_top

section Uniqueness

variable {s : V} {y : Coord n} {A A' : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), y))
  (exteriorTail (SmoothGerm ((s : E), y)) n)}

/-- The conditions of Proposition 9.3 determine the differential. -/
private theorem IsQuadraticModel.d_unique (h : IsQuadraticModel B s y A)
    (h' : IsQuadraticModel B s y A') : A.d = A'.d := by
  refine linearMap_ext_of_part A fun i a ha ↦ ?_
  have ha' : a ∈ A'.part i := by rwa [h'.part_eq, ← h.part_eq]
  cases i with
  | zero => rw [A.d_zero ha, A'.d_zero ha']
  | succ i => exact Subtype.ext ((h.d_eq i a ha).trans (h'.d_eq i a ha').symm)

/-- The conditions of Proposition 9.3 determine the anchor. -/
private theorem IsQuadraticModel.anchor_unique (h : IsQuadraticModel B s y A)
    (h' : IsQuadraticModel B s y A') : A.anchor = A'.anchor := by
  refine linearMap_ext_of_part A fun i a ha ↦ ?_
  have ha' : a ∈ A'.part i := by rwa [h'.part_eq, ← h.part_eq]
  cases i with
  | zero =>
    rw [h.part_eq] at ha
    obtain ⟨Y, hY, eY, eq⟩ := h.anchor_eq ⟨a, ha⟩
    obtain ⟨Z, hZ, eZ, eq'⟩ := h'.anchor_eq ⟨a, ha⟩
    exact eq.trans ((alongField_congr hY hZ (Germ.coe_eq.mp (eY.trans eZ.symm))).trans eq'.symm)
  | succ i => rw [A.anchor_zero ha, A'.anchor_zero ha']

end Uniqueness

/-- The standard basis vectors are basic sections. -/
private theorem basicSection_single (i : Fin n) (s : V) (y : Coord n) :
    basicSection (Pi.single i 1) s y = Pi.single i 1 := by
  funext j
  rw [basicSection, Pi.single_apply, Pi.single_apply]
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]

/-- **An exterior dg model** (Proposition 9.3, at the germs at a point of the tube). For every
smooth family `B` of symmetric bilinear forms there is exactly one strict dg Lie algebroid with the
terms `⋀ⁱ⁺²` in degree `-i`, the contraction with `B(ξ, ·)` as differential, the anchor of the
quadratic-orbit fields, and the given brackets of products of basic sections. -/
theorem existsUnique_isQuadraticModel (sym : B.IsSymm) (s : V) (y : Coord n) :
    ∃! A, IsQuadraticModel B s y A := by
  have h := isQuadraticModel_algebroid sym s y
  refine ⟨_, h, fun A h' ↦ ?_⟩
  refine StrictDGLieAlgebroid.ext_of_wedge h'.part_eq h.part_eq (h'.d_unique h)
    (h'.anchor_unique h) fun I J ↦ ?_
  simp only [← basicSection_single _ s y]
  exact Subtype.ext ((h'.bracket_eq _ _).trans (h.bracket_eq _ _).symm)

/-- If the derivation along a field that represents the anchor of a bivector vanishes, then the
anchor of the bivector vanishes. -/
private theorem quadraticAnchor_eq_zero {s : V} {y : Coord n} {Y : E × Coord n → E × Coord n}
    {a : ⋀[SmoothGerm ((s : E), y)]^2 (Fin n → SmoothGerm ((s : E), y))}
    (hY : SmoothNear Y ((s : E), y))
    (eY : (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) = quadraticAnchor B s y a)
    (zero : alongField hY = 0) : quadraticAnchor B s y a = 0 := by
  rw [quadraticAnchor_eq_verticalGerm] at eY ⊢
  choose w hw e using fun i ↦ exists_germAt
    (ExteriorAlgebra.ιInv (contractLeft (germCovector B s y) (a : ExteriorAlgebra _ _)) i)
  rw [← funext e, verticalGerm_germAt hw] at eY ⊢
  -- the components are the derivatives of the fibre coordinates
  have component (j : Fin n) : ∀ᶠ x in 𝓝 ((s : E), y), w j x = 0 := by
    have h := DFunLike.congr_fun zero (toGerm s y (X j))
    rw [toGerm_apply, alongField_germAt] at h
    filter_upwards [(germAt_eq_iff (hg := .const 0)).mp h, Germ.coe_eq.mp eY,
      (isOpen_tube V n).mem_nhds s.2] with x hx ex mem
    rw [ex] at hx
    exact (fderiv_value_X j ⟨x.1, mem⟩ x.2 _).symm.trans hx
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_all.mpr component] with x hx
  exact Prod.ext rfl (funext hx)

/-- If the forms have rank at least `n - 1`, the dg Lie algebroid is a resolution of the
quadratic-orbit foliation: its cycles are boundaries, and the elements of degree zero with zero
anchor are boundaries. -/
theorem IsQuadraticModel.exact [FiniteDimensional ℝ E] (hB : CorankLEOne B) {s : V} {y : Coord n}
    {A : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), y))
      (exteriorTail (SmoothGerm ((s : E), y)) n)} (h : IsQuadraticModel B s y A) :
    (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ i, ∀ a ∈ A.part (i + 1), A.d a = 0 → ∃ b ∈ A.part (i + 2), A.d b = a := by
  -- contractions of elements of degree at least three are values of the differential
  have boundary (i : ℕ) (a : exteriorTail (SmoothGerm ((s : E), y)) n)
      (b : ⋀[SmoothGerm ((s : E), y)]^(i + 3) (Fin n → SmoothGerm ((s : E), y)))
      (e : (contract (germCovector B s y) (i + 2) b).1 = a.1) :
      ∃ b ∈ A.part (i + 1), A.d b = a := by
    have le := exteriorPower_le_exteriorTail (SmoothGerm ((s : E), y)) n (Nat.le_add_left 2 (i + 1))
    have mem : Submodule.inclusion le b ∈ A.part (i + 1) := by
      rw [h.part_eq]
      exact b.2
    exact ⟨_, mem, Subtype.ext ((h.d_eq i _ mem).trans e)⟩
  refine ⟨fun a ha zero ↦ ?_, fun i a ha zero ↦ ?_⟩
  · rw [h.part_eq] at ha
    obtain ⟨Y, hY, eY, eq⟩ := h.anchor_eq ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (quadraticAnchor_exact hB s y _).mp
      (quadraticAnchor_eq_zero hY eY (eq.symm.trans zero))
    exact boundary 0 a b (congrArg Subtype.val hb)
  · have hd := h.d_eq i a ha
    rw [zero] at hd
    rw [h.part_eq] at ha
    obtain ⟨b, hb⟩ := (germ_contract_exact hB s y (i + 1) ⟨a, ha⟩).mp (Subtype.ext hd.symm)
    exact boundary (i + 1) a b (congrArg Subtype.val hb)

end Resolution
