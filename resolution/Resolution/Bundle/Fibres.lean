module

public import Resolution.Bundle.Sections

/-!
# Restriction to the fibres

Functions and sections over the total space of a vector bundle are determined by their restrictions
to the single fibres, which are described here in the frames of the preferred trivializations. The
restriction of a function or a section that is given over a parametrized part of the bundle is the
pull-back along a map of trivial bundles, whose matrix is the change of the frame.
-/

@[expose] public section

noncomputable section

open Bundle MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

/-- The trivial bundle of rank `n` over a point. -/
abbrev fibreTube (n : ℕ) : Opens (Coord 0 × Coord n) := tube (⊤ : Opens (Coord 0)) n

theorem fst_mem_of_mem_tube {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {V : Opens E'}
    {n : ℕ} : ∀ p ∈ tube V n, p.1 ∈ V := fun _ hp ↦ hp

theorem tube_fst_mem {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {V : Opens E'} {n : ℕ}
    (p : tube V n) : p.1.1 ∈ V := fst_mem_of_mem_tube p.1 p.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [FiniteDimensional ℝ F]

/-! ### The single fibres -/

variable (E F W) in
/-- The fibre over a point, with the frame of the preferred trivialization at this point. -/
abbrev Parametrization.atPoint (s : S) : Parametrization E F W (Coord 0) where
  triv := trivializationAt F W s
  domain := ⊤
  base := fun _ ↦ s
  smooth := contMDiffOn_const
  maps _ _ := mem_baseSet_trivializationAt F W s

/-- The components of a vector in the frame of the preferred trivialization at its base point. -/
def fibrePoint (x : TotalSpace F W) : fibreTube (Module.finrank ℝ F) :=
  ⟨(0, frameMap (trivializationAt F W x.proj) x.proj x.2), trivial⟩

/-- The vector of the fibre over `s` with given components. -/
def vectorOf (s : S) (y : Coord (Module.finrank ℝ F)) : W s :=
  coframeMap (trivializationAt F W s) s y

theorem vectorOf_fibrePoint (x : TotalSpace F W) : vectorOf x.proj (fibrePoint x).1.2 = x.2 :=
  coframeMap_frameMap (mem_baseSet_trivializationAt F W x.proj) x.2

theorem fibrePoint_vectorOf (s : S) (p : fibreTube (Module.finrank ℝ F)) :
    fibrePoint (⟨s, vectorOf s p.1.2⟩ : TotalSpace F W) = p :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (frameMap_coframeMap (mem_baseSet_trivializationAt F W s) p.1.2))

section Smooth

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

variable (E F W) in
/-- The restriction of the functions on the total space to the fibre over `s`. -/
def toFibre (s : S) : TotalFunction E F W →ₐ[ℝ] smoothOn (fibreTube (Module.finrank ℝ F)) :=
  (Parametrization.atPoint E F W s).pullFun

@[simp] theorem toFibre_apply (s : S) (h : TotalFunction E F W)
    (p : fibreTube (Module.finrank ℝ F)) : (toFibre E F W s h).1 p = h ⟨s, vectorOf s p.1.2⟩ := rfl

variable (E F W) in
/-- The restriction of the sections over the total space to the fibre over `s`. -/
def toFibreSection (s : S) : exteriorSections E F W →ₛₗ[
      (toFibre E F W s : TotalFunction E F W →+* smoothOn (fibreTube (Module.finrank ℝ F)))]
    exteriorTail (smoothOn (fibreTube (Module.finrank ℝ F))) (Module.finrank ℝ F) :=
  (Parametrization.atPoint E F W s).pullSection

theorem exteriorAt_toFibreSection (s : S) (a : exteriorSections E F W)
    (p : fibreTube (Module.finrank ℝ F)) :
    exteriorAt p (toFibreSection E F W s a).1 =
      ExteriorAlgebra.map (frameMap (trivializationAt F W s) s) (a.1 ⟨s, vectorOf s p.1.2⟩) :=
  (Parametrization.atPoint E F W s).coe_tailAt_pullSection a p

/-- The values of a function, computed from its restriction to a fibre. -/
theorem apply_eq_toFibre (h : TotalFunction E F W) (x : TotalSpace F W) :
    h x = (toFibre E F W x.proj h).1 (fibrePoint x) := by
  rw [toFibre_apply, vectorOf_fibrePoint]

/-- The values of a section, computed from its restriction to a fibre. -/
theorem apply_eq_toFibreSection (a : exteriorSections E F W) (x : TotalSpace F W) :
    a.1 x = ExteriorAlgebra.map (coframeMap (trivializationAt F W x.proj) x.proj)
      (exteriorAt (fibrePoint x) (toFibreSection E F W x.proj a).1) := by
  rw [exteriorAt_toFibreSection, vectorOf_fibrePoint]
  exact (map_coframeMap_frameMap (mem_baseSet_trivializationAt F W x.proj) (a.1 x)).symm

/-- A smooth function on the total space is determined by its restrictions to the fibres. -/
theorem toFibre_ext {h k : TotalFunction E F W} (H : ∀ s, toFibre E F W s h = toFibre E F W s k) :
    h = k :=
  ContMDiffMap.ext fun x ↦ by rw [apply_eq_toFibre h, apply_eq_toFibre k, H]

/-- A smooth section over the total space is determined by its restrictions to the fibres. -/
theorem toFibreSection_ext {a b : exteriorSections E F W}
    (H : ∀ s, toFibreSection E F W s a = toFibreSection E F W s b) : a = b :=
  exteriorSections_ext fun x ↦ by
    rw [apply_eq_toFibreSection a, apply_eq_toFibreSection b, H]

end Smooth

/-! ### Restriction from a parametrization to a fibre -/

/-- A matrix of real numbers as a matrix of functions on the space with one point. -/
def constantMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (smoothOn (⊤ : Opens (Coord 0))) :=
  M.map (algebraMap ℝ (smoothOn (⊤ : Opens (Coord 0))))

theorem bundleMap_constantMatrix {E' : Type} {n : ℕ} (z : E') (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Coord 0 × Coord n) :
    bundleMap (fun _ ↦ z) (constantMatrix M) x = (z, M *ᵥ x.2) :=
  congrArg (Prod.mk z) (funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg (· * _) (extend_of_mem _ (U := (⊤ : Opens (Coord 0))) trivial))

namespace Parametrization

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Parametrization E F W E')

/-- The change from the preferred frame of a fibre to the frame of a parametrization. -/
def transition (z : E') : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
  LinearMap.toMatrix' (frameMap κ.triv (κ.base z) ∘ₗ
    coframeMap (trivializationAt F W (κ.base z)) (κ.base z))

/-- The change from the frame of a parametrization to the preferred frame of a fibre. -/
def transitionInv (z : E') : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
  LinearMap.toMatrix' (frameMap (trivializationAt F W (κ.base z)) (κ.base z) ∘ₗ
    coframeMap κ.triv (κ.base z))

theorem transition_mulVec (z : E') (y : Coord (Module.finrank ℝ F)) :
    κ.transition z *ᵥ y = frameMap κ.triv (κ.base z) (vectorOf (κ.base z) y) := by
  rw [transition, LinearMap.toMatrix'_mulVec]
  rfl

theorem transitionInv_mulVec (z : E') (y : Coord (Module.finrank ℝ F)) :
    κ.transitionInv z *ᵥ y = frameMap (trivializationAt F W (κ.base z)) (κ.base z)
      (coframeMap κ.triv (κ.base z) y) := by
  rw [transitionInv, LinearMap.toMatrix'_mulVec]
  rfl

variable {z : E'} (hz : z ∈ κ.domain)

include hz in
theorem transition_mul_transitionInv : κ.transition z * κ.transitionInv z = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun y ↦ ?_
  rw [← Matrix.mulVec_mulVec, transitionInv_mulVec, transition_mulVec, vectorOf,
    coframeMap_frameMap (mem_baseSet_trivializationAt F W _), frameMap_coframeMap (κ.maps z hz),
    Matrix.one_mulVec]

include hz in
theorem constantMatrix_transition :
    constantMatrix (κ.transition z) * constantMatrix (κ.transitionInv z) = 1 := by
  rw [constantMatrix, constantMatrix, ← Matrix.map_mul, κ.transition_mul_transitionInv hz]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The restriction of the functions on the trivial bundle of a parametrization to the fibre over a
point, in the preferred frame of this fibre. -/
def restrictFun : smoothOn (tube κ.domain (Module.finrank ℝ F)) →ₐ[ℝ]
    smoothOn (fibreTube (Module.finrank ℝ F)) :=
  pullFunction (θ := fun _ ↦ z) (g := constantMatrix (κ.transition z)) contDiffOn_const
    (fun _ _ ↦ trivial) fun _ _ ↦ hz

/-- The restriction of the vectors of functions on the trivial bundle of a parametrization to the
fibre over a point, in the preferred frame of this fibre. -/
def restrictVector : (Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F))) →ₛₗ[
      (κ.restrictFun hz : smoothOn (tube κ.domain (Module.finrank ℝ F)) →+*
        smoothOn (fibreTube (Module.finrank ℝ F)))]
    (Fin (Module.finrank ℝ F) → smoothOn (fibreTube (Module.finrank ℝ F))) :=
  pullVector (θ := fun _ ↦ z) (g := constantMatrix (κ.transition z)) contDiffOn_const
    (fun _ _ ↦ trivial) (fun _ _ ↦ hz) (constantMatrix (κ.transitionInv z))

/-- The point of the trivial bundle of a parametrization that corresponds to a point of a fibre. -/
def fibreMap (p : fibreTube (Module.finrank ℝ F)) : tube κ.domain (Module.finrank ℝ F) :=
  ⟨(z, κ.transition z *ᵥ p.1.2), hz⟩

theorem point_fibreMap (p : fibreTube (Module.finrank ℝ F)) :
    κ.point (κ.fibreMap hz p) = ⟨κ.base z, vectorOf (κ.base z) p.1.2⟩ := by
  refine congrArg (TotalSpace.mk _) ?_
  change coframeMap κ.triv (κ.base z) (κ.transition z *ᵥ p.1.2) = _
  rw [transition_mulVec, coframeMap_frameMap (κ.maps z hz)]

/-- Every point of the trivial bundle of a parametrization comes from a point of a fibre. -/
theorem fibreMap_fibrePoint (p : tube κ.domain (Module.finrank ℝ F)) :
    κ.fibreMap (tube_fst_mem p) (fibrePoint (κ.point p)) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  refine (κ.transition_mulVec p.1.1 _).trans ?_
  refine (congrArg _ (vectorOf_fibrePoint (κ.point p))).trans ?_
  exact frameMap_coframeMap (κ.maps _ p.2) p.1.2

theorem restrictFun_apply (f : smoothOn (tube κ.domain (Module.finrank ℝ F)))
    (p : fibreTube (Module.finrank ℝ F)) :
    (κ.restrictFun hz f).1 p = f.1 (κ.fibreMap hz p) :=
  congrArg f.1 (Subtype.ext (bundleMap_constantMatrix z (κ.transition z) p))

theorem vectorAt_restrictVector
    (v : Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F)))
    (p : fibreTube (Module.finrank ℝ F)) :
    vectorAt p (κ.restrictVector hz v) = frameMap (trivializationAt F W (κ.base z)) (κ.base z)
      (coframeMap κ.triv (κ.base z) (vectorAt (κ.fibreMap hz p) v)) := by
  rw [← transitionInv_mulVec]
  funext i
  let φ : smoothOn (fibreTube (Module.finrank ℝ F)) →+* ℝ := evalAt p
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine (map_mul φ _ _).trans ?_
  have left : (toSmooth (V := (⊤ : Opens (Coord 0)))
      (U := fibreTube (Module.finrank ℝ F)) (fun _ _ ↦ trivial)
        (C (constantMatrix (κ.transitionInv z) i j))).1 p = κ.transitionInv z i j :=
    value_C _ (V := (⊤ : Opens (Coord 0))) trivial
  exact congrArg₂ (fun a b : ℝ ↦ a * b) left (κ.restrictFun_apply hz (v j) p)

/-- The values of the restriction of an exterior element to a fibre. -/
theorem exteriorAt_restrictVector
    (a : ExteriorAlgebra (smoothOn (tube κ.domain (Module.finrank ℝ F)))
      (Fin (Module.finrank ℝ F) → smoothOn (tube κ.domain (Module.finrank ℝ F))))
    (p : fibreTube (Module.finrank ℝ F)) :
    exteriorAt p (exteriorHom (κ.restrictVector hz) a) =
      ExteriorAlgebra.map (frameMap (trivializationAt F W (κ.base z)) (κ.base z))
        (ExteriorAlgebra.map (coframeMap κ.triv (κ.base z)) (exteriorAt (κ.fibreMap hz p) a)) := by
  change exteriorHom (vectorAt p) (exteriorHom (κ.restrictVector hz) a) = ExteriorAlgebra.map _
    (ExteriorAlgebra.map _ (exteriorHom (vectorAt (κ.fibreMap hz p)) a))
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [exteriorHom_algebraMap, exteriorHom_algebraMap, exteriorHom_algebraMap, AlgHom.commutes,
      AlgHom.commutes]
    exact congrArg _ (κ.restrictFun_apply hz r p)
  | ι v =>
    rw [exteriorHom_ι, exteriorHom_ι, exteriorHom_ι, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, vectorAt_restrictVector]
  | mul a b ha hb =>
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb =>
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, map_add, map_add, ha, hb]

/-- An exterior element over the trivial bundle of a parametrization is determined by its
restrictions to the fibres. -/
theorem tailMap_restrictVector_ext
    {a b : exteriorTail (smoothOn (tube κ.domain (Module.finrank ℝ F))) (Module.finrank ℝ F)}
    (h : ∀ z (hz : z ∈ κ.domain),
      tailMap (κ.restrictVector hz) a = tailMap (κ.restrictVector hz) b) : a = b := by
  refine Subtype.ext (exteriorAt_ext fun p ↦ ?_)
  have value (c : exteriorTail (smoothOn (tube κ.domain (Module.finrank ℝ F)))
      (Module.finrank ℝ F)) :
      exteriorAt p c.1 = ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1))
        (ExteriorAlgebra.map (coframeMap (trivializationAt F W (κ.base p.1.1)) (κ.base p.1.1))
          (exteriorAt (fibrePoint (κ.point p))
            (tailMap (κ.restrictVector (tube_fst_mem p)) c).1)) := by
    rw [coe_tailMap, exteriorAt_restrictVector, fibreMap_fibrePoint,
      map_coframeMap_frameMap (mem_baseSet_trivializationAt F W (κ.base p.1.1)),
      map_frameMap_coframeMap (κ.maps _ (tube_fst_mem p))]
  rw [value a, value b, h]

theorem restrictFun_ext {f g : smoothOn (tube κ.domain (Module.finrank ℝ F))}
    (h : ∀ z (hz : z ∈ κ.domain), κ.restrictFun hz f = κ.restrictFun hz g) : f = g := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have := congrFun (congrArg Subtype.val (h p.1.1 (tube_fst_mem p))) (fibrePoint (κ.point p))
  rwa [restrictFun_apply, restrictFun_apply, fibreMap_fibrePoint] at this

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

/-- The restriction to a fibre of the pull-back of a function is the restriction of the function to
the fibre. -/
theorem restrictFun_pullFun (h : TotalFunction E F W) :
    κ.restrictFun hz (κ.pullFun h) = toFibre E F W (κ.base z) h :=
  Subtype.ext (funext fun p ↦ (κ.restrictFun_apply hz _ p).trans
    (congrArg h (κ.point_fibreMap hz p)))

/-- The restriction to a fibre of the pull-back of a section is the restriction of the section to
the fibre. -/
theorem tailMap_restrictVector_pullSection (a : exteriorSections E F W) :
    tailMap (κ.restrictVector hz) (κ.pullSection a) = toFibreSection E F W (κ.base z) a := by
  refine Subtype.ext (exteriorAt_ext fun p ↦ ?_)
  rw [coe_tailMap, exteriorAt_restrictVector, exteriorAt_toFibreSection, ← coe_tailAt,
    coe_tailAt_pullSection]
  refine congrArg _ ((map_coframeMap_frameMap (κ.maps z hz) _).trans ?_)
  have value (w w' : W (κ.base z)) (h : w = w') : a.1 ⟨κ.base z, w⟩ = a.1 ⟨κ.base z, w'⟩ := h ▸ rfl
  refine value _ _ ?_
  change coframeMap κ.triv (κ.base z) (κ.transition z *ᵥ p.1.2) = _
  rw [transition_mulVec, coframeMap_frameMap (κ.maps z hz)]

end Parametrization

end Resolution
