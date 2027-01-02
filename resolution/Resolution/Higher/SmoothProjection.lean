module

public import Resolution.Higher.SmoothSlots

/-!
# The projections of operations with smooth coefficients to their weights

Let `K` and `K'` be graded complexes on a tube, and let `U` be an open set of the tube that contains
the zero section. The operations over the smooth functions on `U` with inputs in the terms of `K`
and values in the terms of `K'` form the module `(K.freeOn hU).operations ℝ (K'.freeOn hU)`. This
file treats the projections `π_v` of Section 8 of the paper as linear maps of this module
(`GradedComplex.weightProjOn`).

* `GradedComplex.nary_weightProjOn`: the coefficient of a frame element of weight `w'` in the value
  of `π_v φ` on frame elements of the weights `w₁, …, wₙ` is the homogeneous normal Taylor
  polynomial of degree `v + w₁ + ⋯ + wₙ - w'` of the coefficient of `φ`.
* `GradedComplex.weightProjOn_eq_self_iff`: the operations of weight `v` are those that are fixed by
  `π_v`. The projections are idempotent (`GradedComplex.weightProjOn_weightProjOn_self`) and
  orthogonal to each other (`GradedComplex.weightProjOn_weightProjOn_of_ne`).
* `GradedComplex.finsum_weightProjOn`: an operation with polynomial coefficients is the finite sum
  of its projections.
* `GradedComplex.weightProjOn_differential`: the projections commute with the differential
  `W ↦ [Q⁽⁰⁾, W]`. So if an operation of weight `v` is the differential of `W`, then it is the
  differential of `π_v W` (`GradedComplex.operationDifferential_weightProjOn_eq`). This is the step
  from `W_n` to `Q⁽ⁿ⁾ = π_0 W_n` in the proof of Proposition 8.1.
* `GradedComplex.root_nary_weightProjOn`: the projections commute with the root map. They also
  preserve the operations with zero root (`GradedComplex.root_weightProjOn_eq_zero`) and the
  operations that have no values in a given term (`GradedComplex.weightProjOn_apply_eq_zero`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TopologicalSpace
open scoped Matrix

namespace Resolution

namespace GradedComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c : ℕ} {U : Opens (E × Coord c)} {hU : ∀ x ∈ U, x.1 ∈ V}
  (zero : ∀ s ∈ V, (s, (0 : Coord c)) ∈ U) {K K' : GradedComplex V c} {v w : ℤ}

/-- **The projection to the weight `v`** on the operations over the smooth functions on `U`, as in
Section 8 of the paper. The coefficients of an operation on frame elements are replaced by
homogeneous normal Taylor polynomials, whose degrees are given by `v` and by the weights of the
frame elements (`nary_weightProjOn`). -/
def weightProjOn (v : ℤ) : (K.freeOn hU).operations ℝ (K'.freeOn hU) →ₗ[ℝ]
    (K.freeOn hU).operations ℝ (K'.freeOn hU) :=
  FreeComplex.extendOperation (F := K.free) (F' := K'.free) (toSmooth hU) ∘ₗ
    (taylorProj zero v).restrict fun _ hf ↦ taylorProj_mem_operations zero v hf

variable {φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)}

theorem weightProjOn_map (v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU))
    (b : GSym (K.free.gradedModule ℝ).gr) :
    (weightProjOn zero v φ).1 (GSym.map (K.free.totalMap (toSmooth hU))
      (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem b) =
        K'.free.totalMap (toSmooth hU) (taylorProj zero v φ.1 b) :=
  FreeComplex.extendOperation_map (F := K.free) (F' := K'.free) _ _ b

/-- **The formula for the projection to the weight `v`** in Section 8 of the paper. The coefficient
of a frame element of weight `w'` in the value of `π_v φ` on frame elements is the function on `U`
that is defined by the homogeneous normal Taylor polynomial of degree `v + ∑ w - w'` of the
coefficient of `φ`, where the sum is over the weights of the inputs. -/
theorem nary_weightProjOn (v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) {n : ℕ}
    (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ) (b : Fin (K'.rank (i + 1))) :
    nary ((K.freeOn hU).gradedModule ℝ).gr (weightProjOn zero v φ).1
        (fun j ↦ (K.freeOn hU).frameElement (x j)) i b =
      toSmooth hU (taylorComponent zero
        (v + ∑ j, K.weight ((x j).1 + 1) (x j).2 - K'.weight (i + 1) b)
        (nary ((K.freeOn hU).gradedModule ℝ).gr φ.1
          (fun j ↦ (K.freeOn hU).frameElement (x j)) i b)) :=
  (congrFun (congrFun (FreeComplex.nary_extendOperation (F := K.free) (F' := K'.free) _ _ x) i)
    b).trans (congrArg (toSmooth hU) (nary_taylorProj zero v φ.1 x i b))

/-- The projection `π_v φ` has the weight `v`. In particular its coefficients are polynomials in the
normal variables. -/
theorem hasWeight_weightProjOn (v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) :
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) v
      (weightProjOn zero v φ).1 :=
  HasWeight.of_extends (K.free.compatible_weightPart K.weight)
    (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem (weightProjOn_map zero v φ)
    (hasWeight_taylorProj zero v φ.1)

/-- On an operation with polynomial coefficients the projection to the weight `v` is the projection
`weightProj`, which replaces the coefficients by their homogeneous components. -/
theorem weightProjOn_extendOperation (v : ℤ) (g : K.free.operations ℝ K'.free) :
    (weightProjOn zero v (FreeComplex.extendOperation (F := K.free) (F' := K'.free) (toSmooth hU)
      g) : (K.freeOn hU).operations ℝ (K'.freeOn hU)) =
      FreeComplex.extendOperation (F := K.free) (F' := K'.free) (toSmooth hU)
        ⟨weightProj (K.free.compatible_weightPart K.weight) (K'.free.weightPart K'.weight ℝ) v g.1,
          (FreeComplex.mem_operations_iff 0).2 (FreeComplex.isLin_weightProj (F := K.free)
            (F' := K'.free) ((FreeComplex.mem_operations_iff 0).1 g.2) v)⟩ :=
  congrArg (FreeComplex.extendOperation (F := K.free) (F' := K'.free) (toSmooth hU))
    (Subtype.ext (taylorProj_of_extends zero (FreeComplex.extendOperation_map _ g) v))

/-- The projections commute with the differentials of the operations of degree `m`. For `K' = K`
this is the differential `W ↦ [Q⁽⁰⁾, W]` of Section 8 of the paper. -/
theorem weightProjOn_differential (m v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) :
    weightProjOn zero v (FreeComplex.operationDifferential m φ) =
      FreeComplex.operationDifferential m (weightProjOn zero v φ) :=
  (congrArg (FreeComplex.extendOperation (F := K.free) (F' := K'.free) (toSmooth hU))
    (Subtype.ext (taylorProj_differential zero m v φ.1))).trans
      (FreeComplex.extendOperation_differential (F := K.free) (F' := K'.free) (toSmooth hU) m _)

/-- An operation has the weight `v` if and only if the projection to the weight `v` fixes it. -/
theorem weightProjOn_eq_self_iff : weightProjOn zero v φ = φ ↔
    HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) v φ.1 := by
  refine ⟨fun h ↦ h ▸ hasWeight_weightProjOn zero v φ, fun h ↦ ?_⟩
  refine FreeComplex.operations_ext fun n x ↦ funext fun i ↦ funext fun b ↦ ?_
  obtain ⟨P, hP, e⟩ := (hasWeight_on_iff ((FreeComplex.mem_operations_iff 0).1 φ.2)).1 h n x i b
  refine (nary_weightProjOn zero v φ x i b).trans ?_
  rw [e, taylorComponent_toSmooth, decompose_of_mem_same _ hP]

/-- The projection to the weight `v` is idempotent. -/
theorem weightProjOn_weightProjOn_self (v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) :
    weightProjOn zero v (weightProjOn zero v φ) = weightProjOn zero v φ :=
  (weightProjOn_eq_self_iff zero).2 (hasWeight_weightProjOn zero v φ)

/-- The projections to different weights are orthogonal. -/
theorem weightProjOn_weightProjOn_of_ne (hv : v ≠ w)
    (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) :
    weightProjOn zero v (weightProjOn zero w φ) = 0 := by
  refine FreeComplex.operations_ext fun n x ↦ funext fun i ↦ funext fun b ↦ ?_
  refine (nary_weightProjOn zero v _ x i b).trans ?_
  refine (congrArg (fun g ↦ toSmooth hU (taylorComponent zero _ g))
    (nary_weightProjOn zero w φ x i b)).trans ?_
  rw [taylorComponent_toSmooth, decompose_of_mem_ne _ (taylorComponent_mem zero _ _) (by omega),
    map_zero]
  rfl

/-- The projections preserve the degree of an operation. -/
theorem isHomog_weightProjOn {m : ℤ} (v : ℤ)
    (hφ : IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) ((K'.freeOn hU).gradedModule ℝ).gr m φ.1) :
    IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) ((K'.freeOn hU).gradedModule ℝ).gr m
      (weightProjOn zero v φ).1 :=
  FreeComplex.isHomog_extendOperation (F := K.free) (F' := K'.free) (toSmooth hU)
    (isHomog_taylorProj zero v hφ)

/-- **The projections commute with the root map**, which is the composition with the anchor. The
coefficients of the root of `π_v φ` on frame elements are given by the homogeneous normal Taylor
polynomials of the coefficients of the root of `φ`. The coefficient of the element of the frame of
`F₀` with the weight `w₀` has the degree `v + ∑ w - w₀`, where the sum is over the weights of the
inputs. -/
theorem root_nary_weightProjOn (v : ℤ) (φ : (K.freeOn hU).operations ℝ (K'.freeOn hU)) {n : ℕ}
    (x : Fin n → Σ i, Fin (K.rank (i + 1))) (a : Fin (K'.rank 0)) :
    (K'.freeOn hU).root (nary ((K.freeOn hU).gradedModule ℝ).gr (weightProjOn zero v φ).1
        (fun j ↦ (K.freeOn hU).frameElement (x j))) a =
      toSmooth hU (taylorComponent zero (v + ∑ j, K.weight ((x j).1 + 1) (x j).2 - K'.weight 0 a)
        ((K'.freeOn hU).root (nary ((K.freeOn hU).gradedModule ℝ).gr φ.1
          (fun j ↦ (K.freeOn hU).frameElement (x j))) a)) := by
  have h := FreeComplex.map_prod_frameElement (F := K.free) (k := ℝ) (toSmooth hU) x
  rw [nary, nary, ← h, weightProjOn_map]
  refine (RingHom.map_mulVec (toSmooth hU : Poly V c →+* smoothOn U) (K'.d 0) _ a).symm.trans ?_
  refine congrArg (toSmooth hU) ((congrFun (root_taylorProj_apply zero (v := v) (f := φ.1)
    (FreeComplex.prod_frameElement_mem_wordWeight (F := K.free) x)) a).trans ?_)
  exact congrArg (fun D ↦ taylorComponent zero (D - K'.weight 0 a) _) (add_comm _ v)

/-- **Primitives of given weight**, the projection in the step of the induction in the proof of
Proposition 8.1. Let an operation `O` of weight `v` be the differential of an operation `W` of
degree `m`. Then it is the differential of the projection of `W` to the weight `v`. The existence of
`W` is not part of this statement. -/
theorem operationDifferential_weightProjOn_eq {m : ℤ}
    {W O : (K.freeOn hU).operations ℝ (K'.freeOn hU)}
    (h : FreeComplex.operationDifferential m W = O)
    (hO : HasWeight ((K.freeOn hU).gradedModule ℝ).gr (K.weightPartOn hU) (K'.weightPartOn hU) v
      O.1) : FreeComplex.operationDifferential m (weightProjOn zero v W) = O := by
  rw [← weightProjOn_differential, h]
  exact (weightProjOn_eq_self_iff zero).2 hO

/-- All projections of an operation vanish if and only if the Taylor series of its coefficients on
frame elements vanish along the zero section. So an operation is determined by its projections only
up to coefficients that are flat along the zero section. -/
theorem forall_weightProjOn_eq_zero_iff : (∀ v, weightProjOn zero v φ = 0) ↔
    ∀ (n : ℕ) (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ) (b : Fin (K'.rank (i + 1))),
      taylor zero (nary ((K.freeOn hU).gradedModule ℝ).gr φ.1
        (fun j ↦ (K.freeOn hU).frameElement (x j)) i b) = 0 := by
  constructor
  · intro h n x i b
    refine MvPowerSeries.ext fun l ↦ ?_
    have deg (S w' : ℤ) : (l.degree : ℤ) - (S - w') + S - w' = l.degree := by ring
    have e := (nary_weightProjOn zero (l.degree - (∑ j, K.weight ((x j).1 + 1) (x j).2 -
      K'.weight (i + 1) b)) φ x i b).symm
    rw [h, deg] at e
    have e' := coeff_taylorComponent zero l.degree (nary ((K.freeOn hU).gradedModule ℝ).gr φ.1
      (fun j ↦ (K.freeOn hU).frameElement (x j)) i b) l
    rw [toSmooth_injective hU zero (e.trans (map_zero _).symm), ite_eq_left rfl] at e'
    exact e'.symm
  · intro h v
    refine FreeComplex.operations_ext fun n x ↦ funext fun i ↦ funext fun b ↦ ?_
    refine (nary_weightProjOn zero v φ x i b).trans ?_
    rw [taylorComponent_apply]
    refine (congrArg (fun T ↦ toSmooth hU (seriesPart _ T)) (h n x i b)).trans ?_
    rw [map_zero, map_zero]
    rfl

/-- If an operation has no values in one term of the complex, for example in `F₁`, then the same
holds for its projections. -/
theorem weightProjOn_apply_eq_zero (v : ℤ) {i : ℕ} (h : ∀ b, φ.1 b i = 0)
    (b : GSym ((K.freeOn hU).gradedModule ℝ).gr) : (weightProjOn zero v φ).1 b i = 0 := by
  have hc := K.free.compatible_weightPart K.weight (k := ℝ)
  have poly (b) : taylorProj zero v φ.1 b i = 0 := LinearMap.congr_fun
    (f := LinearMap.proj (R := ℝ) i ∘ₗ taylorProj zero v φ.1) (g := 0)
    (hom_ext_wordWeight hc fun D b hb ↦ by
      rw [LinearMap.comp_apply, taylorProj_apply zero hb]
      exact (congrArg (taylorVec zero (K'.weight (i + 1)) (D + v)) (h _)).trans (map_zero _)) b
  let L : (K'.freeOn hU).Total →ₗ[smoothOn U] Fin (K'.rank (i + 1)) → smoothOn U :=
    LinearMap.proj i
  refine FreeComplex.map_apply_eq_zero (F := K.free) (F' := K'.free) (φ := toSmooth hU) L
    (weightProjOn zero v φ) (fun b ↦ ?_) b
  rw [weightProjOn_map]
  exact funext fun a ↦ (congrArg (toSmooth hU) (congrFun (poly b) a)).trans (map_zero _)

/-- If the anchors of all values of an operation vanish, then the same holds for its
projections. -/
theorem root_weightProjOn_eq_zero (v : ℤ) (h : ∀ b, (K'.freeOn hU).root (φ.1 b) = 0)
    (b : GSym ((K.freeOn hU).gradedModule ℝ).gr) :
    (K'.freeOn hU).root ((weightProjOn zero v φ).1 b) = 0 := by
  have hc := K.free.compatible_weightPart K.weight (k := ℝ)
  have poly (b) : K'.free.root (taylorProj zero v φ.1 b) = 0 := LinearMap.congr_fun
    (f := K'.free.root.restrictScalars ℝ ∘ₗ taylorProj zero v φ.1) (g := 0)
    (hom_ext_wordWeight hc fun D b hb ↦ (root_taylorProj_apply zero hb).trans
      ((congrArg (taylorVec zero (K'.weight 0) (D + v)) (h _)).trans (map_zero _))) b
  refine FreeComplex.map_apply_eq_zero (F := K.free) (F' := K'.free) (φ := toSmooth hU)
    (K'.freeOn hU).root (weightProjOn zero v φ) (fun b ↦ ?_) b
  rw [weightProjOn_map]
  exact funext fun a ↦ (RingHom.map_mulVec (toSmooth hU : Poly V c →+* smoothOn U) (K'.d 0) _
    a).symm.trans ((congrArg (toSmooth hU) (congrFun (poly b) a)).trans (map_zero _))

/-- **Every operation with polynomial coefficients is the finite sum of its projections.** Let `φ`
be an operation of cohomological degree `n` over the smooth functions on `U` whose coefficients on
frame elements are polynomials in the normal variables. Then only finitely many of the projections
`π_v φ` are nonzero, and `φ` is their sum. For smooth coefficients this is not true in general,
because the projections do not change if flat functions are added to the coefficients
(`forall_weightProjOn_eq_zero_iff`). -/
theorem finsum_weightProjOn {n : ℤ}
    (hφ : IsHomog (gr ((K.freeOn hU).gradedModule ℝ).gr) ((K'.freeOn hU).gradedModule ℝ).gr n φ.1)
    (poly : ∀ (n : ℕ) (x : Fin n → Σ i, Fin (K.rank (i + 1))) (i : ℕ) (b : Fin (K'.rank (i + 1))),
      ∃ P : Poly V c, nary ((K.freeOn hU).gradedModule ℝ).gr φ.1
        (fun j ↦ (K.freeOn hU).frameElement (x j)) i b = toSmooth hU P) :
    (Function.support fun v ↦ weightProjOn zero v φ).Finite ∧ ∑ᶠ v, weightProjOn zero v φ = φ := by
  have inj := toSmooth_injective hU zero
  obtain ⟨g, rfl⟩ := FreeComplex.exists_extendOperation_eq (F := K.free) (F' := K'.free) inj φ poly
  -- the operation over the polynomials has the same degree
  have hg : IsHomog (gr (K.free.gradedModule ℝ).gr) (K'.free.gradedModule ℝ).gr n g.1 :=
    fun i b hb l hl ↦ funext fun a ↦ inj <| by
      have h := hφ i _ (GSym.map_mem_wt _
        (FreeComplex.isBaseChange_totalMap K.free (toSmooth hU)).map_mem _ hb) l hl
      rw [FreeComplex.extendOperation_map] at h
      exact (congrFun h a).trans (map_zero _).symm
  let P (v : ℤ) : K.free.operations ℝ K'.free :=
    ⟨weightProj (K.free.compatible_weightPart K.weight) (K'.free.weightPart K'.weight ℝ) v g.1,
      (FreeComplex.mem_operations_iff 0).2 (FreeComplex.isLin_weightProj (F := K.free)
        (F' := K'.free) ((FreeComplex.mem_operations_iff 0).1 g.2) v)⟩
  obtain ⟨fin, sum⟩ := FreeComplex.finsum_weightProj (F := K.free) (F' := K'.free) (w := K.weight)
    (w' := K'.weight) ((FreeComplex.mem_operations_iff 0).1 g.2) hg
  have fin' : (Function.support P).Finite := fin.subset fun v hv h ↦ hv (Subtype.ext h)
  have sum' : ∑ᶠ v, P v = g := Subtype.ext <|
    ((Submodule.subtype _).toAddMonoidHom.map_finsum fin').trans sum
  have e : (fun v ↦ weightProjOn zero v (FreeComplex.extendOperation (F := K.free) (F' := K'.free)
      (toSmooth hU) g)) = fun v ↦ FreeComplex.extendOperation (F := K.free) (F' := K'.free)
        (toSmooth hU) (P v) := funext fun v ↦ weightProjOn_extendOperation zero v g
  rw [e]
  refine ⟨fin'.subset fun v hv h ↦ hv ?_, ?_⟩
  · exact (congrArg _ h).trans (map_zero _)
  · exact ((FreeComplex.extendOperation (F := K.free) (F' := K'.free)
      (toSmooth hU)).toAddMonoidHom.map_finsum fin').symm.trans (congrArg _ sum')

end GradedComplex

end Resolution
