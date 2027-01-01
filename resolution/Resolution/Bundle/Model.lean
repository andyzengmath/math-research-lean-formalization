module

public import Resolution.Bundle.Evaluation
public import Resolution.Bundle.Parts

/-!
# The exterior dg model over a vector bundle: existence

Let `W → S` be a smooth real vector bundle of finite rank over a manifold, and let `B` be a smooth
section of `Sym² W^*`. The formulas of Proposition 9.3 define a strict dg Lie algebroid over the
smooth functions on the total space of `W`, whose terms are the smooth sections of the pulled-back
exterior powers of `W` of degree at least two. It is characterized without the choice of a frame.
-/

@[expose] public section

noncomputable section

open Bundle CliffordAlgebra MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

/-- The value at a point `ξ` of a fibre of the vertical vector field `B(ξ, u) v - B(ξ, v) u`, for
two smooth sections `u` and `v` of `W`. -/
def quadraticVector (B : FibreForm E F W) (u v : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) (x : TotalSpace F W) :
    W x.proj :=
  B.form x.proj x.2 (u x.proj) • v x.proj - B.form x.proj x.2 (v x.proj) • u x.proj

/-- The conditions of Proposition 9.3 on a strict dg Lie algebroid over the smooth functions on the
total space of the vector bundle `W`, for a smooth family `B` of symmetric bilinear forms on the
fibres. A point of the total space is a pair of a point `s` of the base and a vector `ξ` of the
fibre `W_s`. The other conditions of the proposition are part of the structure
`StrictDGLieAlgebroid`: the differential vanishes in degree zero, the bracket is skew-symmetric in
the graded sense and satisfies the Leibniz rule, and the anchor vanishes in negative degrees. -/
structure IsBundleModel (B : FibreForm E F W)
    (A : StrictDGLieAlgebroid ℝ (TotalFunction E F W) (exteriorSections E F W)) : Prop where
  /-- The term of degree `-i` consists of the smooth sections of `π^*⋀ⁱ⁺² W`. -/
  part_eq : ∀ i, A.part i = exteriorPart E F W i
  /-- On the exterior powers of degree at least three, the differential is the contraction with the
  covector `B(ξ, ·)` at the point `ξ`. -/
  d_eq : ∀ i, ∀ a ∈ A.part (i + 1), ∀ x : TotalSpace F W,
    (A.d a).1 x = contractLeft (B.form x.proj x.2 : W x.proj →ₗ[ℝ] ℝ) (a.1 x)
  /-- The anchor of the product `u ∧ v` of two smooth sections of `W` is the derivation along the
  vertical vector field with the value `B(ξ, u) v - B(ξ, v) u` at the point `ξ`. -/
  anchor_eq : ∀ (u v : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) (h : TotalFunction E F W) (x : TotalSpace F W),
    A.anchor (basicWedge ![u, v]) h x = verticalDerivative h x (quadraticVector B u v x)
  /-- The bracket of products of smooth sections of `W` is the sum over `i` and `j` of
  `(-1)ᵖ⁺ⁱ⁺ʲ⁻¹ B(uᵢ, vⱼ)` times the product of the remaining `u` and the remaining `v`, where `p` is
  the number of the `u`. In the statement this number is `p + 2`, and the indices start at zero. -/
  bracket_eq : ∀ {p q : ℕ} (u : Fin (p + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯)
    (v : Fin (q + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) (x : TotalSpace F W),
    (A.bracket (basicWedge u) (basicWedge v)).1 x =
      ∑ i : Fin (p + 2), ∑ j : Fin (q + 2),
        ((-1) ^ (p + 1 + i + j : ℕ) * B.form x.proj (u i x.proj) (v j x.proj)) •
          (ExteriorAlgebra.ιMulti ℝ (p + 1) (fun k ↦ i.removeNth u k x.proj) *
            ExteriorAlgebra.ιMulti ℝ (q + 1) fun k ↦ j.removeNth v k x.proj)

variable {B : FibreForm E F W}
  {A : StrictDGLieAlgebroid ℝ (TotalFunction E F W) (exteriorSections E F W)}

theorem IsBundleModel.basicWedge_mem (h : IsBundleModel B A) {k : ℕ}
    (u : Fin (k + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) : basicWedge u ∈ A.part k := by
  rw [h.part_eq]
  exact fun _ ↦ ExteriorAlgebra.ιMulti_range ℝ (k + 2) ⟨_, rfl⟩

/-- If the restrictions of a dg Lie algebroid to the fibres are the exterior dg models of the forms,
then so are its restrictions to all parametrized parts of the bundle. -/
theorem isMap_pullSection
    (h : ∀ s, A.IsMap (fibreAlgebroid B s) (toFibreSection E F W s))
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Parametrization E F W E')
    (part : ∀ i, A.part i ≤ exteriorPart E F W i) : A.IsMap (κ.algebroid B) κ.pullSection where
  mem_part {i a} ha := by
    change (κ.pullSection a).1 ∈ ⋀[_]^(i + 2) _
    refine mem_exteriorPower_iff.mpr fun p ↦ ?_
    rw [← coe_tailAt, κ.coe_tailAt_pullSection]
    exact map_mem_exteriorPower _ (mem_exteriorPart.mp (part i ha) (κ.point p))
  map_d a := κ.tailMap_restrictVector_ext fun z hz ↦ by
    rw [(κ.isMap_restrictVector B hz).map_d]
    simp only [κ.tailMap_restrictVector_pullSection hz]
    exact (h _).map_d a
  map_bracket a b := κ.tailMap_restrictVector_ext fun z hz ↦ by
    rw [(κ.isMap_restrictVector B hz).map_bracket]
    simp only [κ.tailMap_restrictVector_pullSection hz]
    exact (h _).map_bracket a b
  map_anchor a r := κ.restrictFun_ext fun z hz ↦ by
    refine (κ.restrictFun_pullFun hz _).trans (((h _).map_anchor a r).trans ?_)
    refine Eq.trans ?_ ((κ.isMap_restrictVector B hz).map_anchor _ _).symm
    rw [κ.tailMap_restrictVector_pullSection hz]
    exact congrArg _ (κ.restrictFun_pullFun hz r).symm

/-! ### Values of the operations -/

namespace Parametrization

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Parametrization E F W E')
  (h : A.IsMap (κ.algebroid B) κ.pullSection) (p : tube κ.domain (Module.finrank ℝ F))
include h

/-- The differential is the contraction with `B(ξ, ·)`. -/
theorem d_point {i : ℕ} {a : exteriorSections E F W} (ha : a ∈ A.part (i + 1)) :
    (A.d a).1 (κ.point p) =
      contractLeft (B.form (κ.base p.1.1) (κ.point p).2 : W (κ.base p.1.1) →ₗ[ℝ] ℝ)
        (a.1 (κ.point p)) := by
  have model := isQuadraticModelOn_algebroid fst_mem_of_mem_tube (κ.isSymm_matrix B)
  rw [κ.apply_point p, κ.apply_point p, h.map_d, κ.contractLeft_valueAt p B]
  exact congrArg _ (model.d_eq i _ (h.mem_part ha))

/-- The anchor is the derivative in the direction of the contraction with `B(ξ, ·)`. -/
theorem anchor_point (a : exteriorSections E F W) (r : TotalFunction E F W) :
    A.anchor a r (κ.point p) = verticalDerivative r (κ.point p) (ExteriorAlgebra.ιInv
      (contractLeft (B.form (κ.base p.1.1) (κ.point p).2 : W (κ.base p.1.1) →ₗ[ℝ] ℝ)
        (a.1 (κ.point p)))) := by
  have model := isQuadraticModelOn_algebroid fst_mem_of_mem_tube (κ.isSymm_matrix B)
  rw [κ.apply_point p, κ.contractLeft_valueAt p B, ιInv_exteriorHom, valueAt_apply,
    κ.verticalDerivative_point]
  refine (congrFun (congrArg Subtype.val (h.map_anchor a r)) p).trans ?_
  have := DFunLike.congr_fun (model.anchor_eq_sum (κ.pullSection a)) (κ.pullFun r)
  refine (congrFun (congrArg Subtype.val this) p).trans ?_
  rw [_root_.sum_apply]
  exact map_sum (evalAt p : smoothOn (tube κ.domain (Module.finrank ℝ F)) →+* ℝ) _ _

/-- The bracket of products of smooth sections of `W`. -/
theorem bracket_point {m n : ℕ} (u : Fin (m + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯)
    (v : Fin (n + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) :
    (A.bracket (basicWedge u) (basicWedge v)).1 (κ.point p) =
      ∑ i : Fin (m + 2), ∑ j : Fin (n + 2), ((-1) ^ (m + 1 + i + j : ℕ) *
        B.form (κ.base p.1.1) (u i (κ.base p.1.1)) (v j (κ.base p.1.1))) •
          (ExteriorAlgebra.ιMulti ℝ (m + 1) (fun k ↦ i.removeNth u k (κ.base p.1.1)) *
            ExteriorAlgebra.ιMulti ℝ (n + 1) fun k ↦ j.removeNth v k (κ.base p.1.1)) := by
  have model := isQuadraticModelOn_algebroid fst_mem_of_mem_tube (κ.isSymm_matrix B)
  rw [κ.apply_point p, h.map_bracket, κ.pullSection_basicWedge, κ.pullSection_basicWedge]
  refine (congrArg _ (model.bracket_eq (fun k ↦ κ.components (u k))
    fun k ↦ κ.components (v k))).trans ?_
  refine (map_sum (exteriorHom (κ.valueAt p)).toAddMonoidHom _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (map_sum (exteriorHom (κ.valueAt p)).toAddMonoidHom _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine (exteriorHom_smul (κ.valueAt p) _ _).trans ?_
  have scalar : (evalAt p : smoothOn (tube κ.domain (Module.finrank ℝ F)) →+* ℝ)
      ((-1) ^ (m + 1 + i + j : ℕ) * toSmooth fst_mem_of_mem_tube
        (C (κ.components (u i) ⬝ᵥ κ.matrix B *ᵥ κ.components (v j)))) =
      (-1) ^ (m + 1 + i + j : ℕ) *
        B.form (κ.base p.1.1) (u i (κ.base p.1.1)) (v j (κ.base p.1.1)) := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact congrArg _ (κ.dotProduct_components p B (u i) (v j))
  rw [scalar, RingHom.map_mul, exteriorHom_ιMulti, exteriorHom_ιMulti]
  have left (k : Fin (m + 1)) : κ.valueAt p (basicSectionOn fst_mem_of_mem_tube
      (i.removeNth (fun k ↦ κ.components (u k)) k)) = i.removeNth u k (κ.base p.1.1) :=
    κ.valueAt_basicSectionOn p (i.removeNth u k)
  have right (k : Fin (n + 1)) : κ.valueAt p (basicSectionOn fst_mem_of_mem_tube
      (j.removeNth (fun k ↦ κ.components (v k)) k)) = j.removeNth v k (κ.base p.1.1) :=
    κ.valueAt_basicSectionOn p (j.removeNth v k)
  simp only [left, right]

end Parametrization

omit [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- A property holds for all points of the total space if it holds for the points of every single
fibre, given by their components in the preferred frame of this fibre. -/
theorem forall_of_forall_point {P : TotalSpace F W → Prop}
    (h : ∀ s (p : fibreTube (Module.finrank ℝ F)), P ((Parametrization.atPoint E F W s).point p))
    (x : TotalSpace F W) : P x := by
  have : (Parametrization.atPoint E F W x.proj).point (fibrePoint x) = x :=
    congrArg (TotalSpace.mk _) (vectorOf_fibrePoint x)
  exact this ▸ h x.proj (fibrePoint x)

/-- The contraction of the product of two vectors with a covector. -/
theorem ιInv_contractLeft_pair {M : Type} [AddCommGroup M] [Module ℝ M] (ℓ : M →ₗ[ℝ] ℝ)
    (u v : M) : ExteriorAlgebra.ιInv (contractLeft ℓ (ExteriorAlgebra.ιMulti ℝ 2 ![u, v])) =
      ℓ u • v - ℓ v • u := by
  have product : ExteriorAlgebra.ιMulti ℝ 2 ![u, v] = ι 0 u * ι 0 v := by
    simp [ExteriorAlgebra.ιMulti_apply]
  have unit (w : M) : ExteriorAlgebra.ιInv (ι (0 : QuadraticForm ℝ M) w) = w :=
    ExteriorAlgebra.ι_leftInverse w
  rw [product, contractLeft_ι_mul, contractLeft_ι, map_sub, map_smul, unit, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, unit]

/-- A dg Lie algebroid whose restrictions to the fibres are the exterior dg models of the forms
satisfies the conditions of Proposition 9.3. -/
theorem isBundleModel_of_isMap (part : A.part = exteriorPart E F W)
    (h : ∀ s, A.IsMap (fibreAlgebroid B s) (toFibreSection E F W s)) : IsBundleModel B A where
  part_eq := congrFun part
  d_eq _ _ ha := forall_of_forall_point fun s p ↦
    (Parametrization.atPoint E F W s).d_point (h s) p ha
  anchor_eq u v r := forall_of_forall_point fun s p ↦ by
    refine ((Parametrization.atPoint E F W s).anchor_point (h s) p _ r).trans (congrArg _ ?_)
    refine (congrArg _ (congrArg _ (congrArg _ (funext fun i ↦ ?_)))).trans
      (ιInv_contractLeft_pair _ (u s) (v s))
    fin_cases i <;> rfl
  bracket_eq u v := forall_of_forall_point fun s p ↦
    (Parametrization.atPoint E F W s).bracket_point (h s) p u v

section Existence

variable [IsManifold 𝓘(ℝ, E) ∞ S]

variable (B) in
/-- There is a strict dg Lie algebroid over the total space whose restrictions to the fibres are the
exterior dg models of the forms on the fibres. -/
theorem exists_isMap_toFibreSection :
    ∃ A : StrictDGLieAlgebroid ℝ (TotalFunction E F W) (exteriorSections E F W),
      A.part = exteriorPart E F W ∧
        ∀ s, A.IsMap (fibreAlgebroid B s) (toFibreSection E F W s) := by
  refine StrictDGLieAlgebroid.exists_isMap
    (Rᵢ := fun _ : S ↦ smoothOn (fibreTube (Module.finrank ℝ F)))
    (Lᵢ := fun _ ↦ exteriorTail (smoothOn (fibreTube (Module.finrank ℝ F))) (Module.finrank ℝ F))
    (fibreAlgebroid B) (toFibre E F W) (toFibreSection E F W) (fun _ _ ↦ toFibre_ext)
    (fun _ _ ↦ toFibreSection_ext) iSup_exteriorPart (fun i a ↦ ⟨fun ha s ↦ ?_, fun ha x ↦ ?_⟩)
    (fun a ↦ ?_) (fun a b ↦ ?_) fun a r ↦ ?_
  · change (toFibreSection E F W s a).1 ∈ ⋀[_]^(i + 2) _
    refine mem_exteriorPower_iff.mpr fun p ↦ ?_
    rw [exteriorAt_toFibreSection]
    exact map_mem_exteriorPower _ (mem_exteriorPart.mp ha ⟨s, vectorOf s p.1.2⟩)
  · rw [apply_eq_toFibreSection]
    exact map_mem_exteriorPower _ (mem_exteriorPower_iff.mp (ha x.proj) _)
  · refine exists_toFibreSection_eq fun s ↦ ⟨((Parametrization.chart E F W s).algebroid B).d
      ((Parametrization.chart E F W s).pullSection a), fun z hz ↦ ?_⟩
    rw [(Parametrization.isMap_restrictVector _ B hz).map_d,
      Parametrization.tailMap_restrictVector_pullSection]
  · refine exists_toFibreSection_eq fun s ↦ ⟨((Parametrization.chart E F W s).algebroid B).bracket
      ((Parametrization.chart E F W s).pullSection a)
      ((Parametrization.chart E F W s).pullSection b), fun z hz ↦ ?_⟩
    rw [(Parametrization.isMap_restrictVector _ B hz).map_bracket,
      Parametrization.tailMap_restrictVector_pullSection,
      Parametrization.tailMap_restrictVector_pullSection]
  · refine exists_toFibre_eq fun s ↦ ⟨((Parametrization.chart E F W s).algebroid B).anchor
      ((Parametrization.chart E F W s).pullSection a)
      ((Parametrization.chart E F W s).pullFun r), fun z hz ↦ ?_⟩
    refine ((Parametrization.isMap_restrictVector _ B hz).map_anchor _ _).trans ?_
    rw [Parametrization.tailMap_restrictVector_pullSection]
    exact congrArg _ (Parametrization.restrictFun_pullFun _ hz r)

variable (B) in
/-- **The exterior dg model over a vector bundle** (Proposition 9.3, existence). For every smooth
family `B` of symmetric bilinear forms on the fibres of a smooth real vector bundle `W` of finite
rank, the formulas of the proposition define a strict dg Lie algebroid over the total space of `W`.
The base can be any smooth manifold; it need not be a Hausdorff space or have finite dimension. -/
theorem exists_isBundleModel : ∃ A, IsBundleModel B A := by
  obtain ⟨A, part, h⟩ := exists_isMap_toFibreSection B
  exact ⟨A, isBundleModel_of_isMap part h⟩

end Existence

end Resolution
