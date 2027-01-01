module

public import Resolution.Quadratic.Sections
public import Resolution.Quadratic.Maps

/-!
# The germs of the exterior dg model

Proposition 9.3 defines a strict dg Lie algebroid over the smooth functions on an open subset `U` of
the tube, and one over the smooth germs at every point of `U`. Here it is proved that taking germs
is a map from the first one to the second one.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)} {U : Opens (E × Coord n)}

/-- The germs of the components of a vector of smooth functions at a point. -/
def germOnVector (p : U) :
    (Fin n → smoothOn U) →ₛₗ[germOn p] (Fin n → SmoothGerm (p : E × Coord n)) where
  toFun v i := germOn p (v i)
  map_add' _ _ := funext fun _ ↦ map_add (germOn p) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (germOn p) _ _

theorem germOnVector_single (p : U) (k : Fin n) :
    germOnVector p (Pi.single k 1) = Pi.single k 1 := by
  funext i
  change germOn p ((Pi.single k 1 : Fin n → smoothOn U) i) = _
  rw [Pi.single_apply, Pi.single_apply, apply_ite (germOn p), map_one, map_zero]

/-- The germ of the function that is defined by a polynomial. -/
theorem germOn_toSmooth (hU : ∀ x ∈ U, x.1 ∈ V) {s : V} {y : Coord n} (h : ((s : E), y) ∈ U)
    (P : Poly V n) : germOn ⟨_, h⟩ (toSmooth hU P) = toGerm s y P := by
  refine (germAt_eq_iff (hf := smoothNear_extend _ ⟨_, h⟩) (hg := smoothNear_value P s y)).mpr ?_
  filter_upwards [U.isOpen.mem_nhds h] with x hx using extend_of_mem _ hx

/-- The germ of a derivative in a constant direction is the derivative of the germ. -/
theorem germOn_directional (p : U) (v : E × Coord n) (f : smoothOn U) :
    germOn p (directional U v f) = alongField (.const v) (germOn p f) := by
  refine (germAt_eq_iff (hf := smoothNear_extend _ p)
    (hg := (smoothNear_extend f p).fderiv_apply (.const v))).mpr ?_
  filter_upwards [U.isOpen.mem_nhds p.2] with x hx using extend_of_mem _ hx

/-- Taking germs at a point of `U` is a map of the quadratic data. -/
theorem isMap_germOnVector (sym : B.IsSymm) (hU : ∀ x ∈ U, x.1 ∈ V) {s : V} {y : Coord n}
    (h : ((s : E), y) ∈ U) :
    (quadraticDataOn sym hU).IsMap (quadraticData sym s y) (germOnVector ⟨_, h⟩) where
  map_coordinate := funext fun i ↦ germOn_toSmooth hU h _
  map_form k l := by
    rw [germOnVector_single, germOnVector_single, Matrix.mulVec_single_one, single_one_dotProduct]
    exact germOn_toSmooth hU h _
  map_vertical k r := by
    rw [germOnVector_single, QuadraticData.field_apply]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact germOn_directional _ _ _
  vertical_eq_zero i k j := by
    rw [germOnVector_single, Pi.single_apply]
    split_ifs
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _

/-- **The germs of the exterior dg model.** Let `A` be the exterior dg model of Proposition 9.3 over
the smooth functions on `U`, and let `A'` be the one over the smooth germs at a point of `U`. Then
taking germs is a map of strict dg Lie algebroids from `A` to `A'`. -/
theorem IsQuadraticModelOn.isMap_germ (sym : B.IsSymm) {hU : ∀ x ∈ U, x.1 ∈ V} {s : V} {y : Coord n}
    (h : ((s : E), y) ∈ U) {A} (hA : IsQuadraticModelOn B hU A) {A'}
    (hA' : IsQuadraticModel B s y A') :
    A.IsMap A' (tailMap (germOnVector ⟨_, h⟩)) := by
  rw [(existsUnique_isQuadraticModelOn hU sym).unique hA (isQuadraticModelOn_algebroid hU sym),
    (existsUnique_isQuadraticModel sym s y).unique hA' (isQuadraticModel_algebroid sym s y)]
  exact (isMap_germOnVector sym hU h).algebroid

end Resolution
