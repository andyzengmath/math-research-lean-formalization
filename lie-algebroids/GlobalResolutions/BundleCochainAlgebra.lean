module

public import GlobalResolutions.BundleFrames

/-!
# The algebra of cochains with values in graded vector bundles

Let `S` be a smooth simplicial set over `M`. We prove the algebraic laws for the cochains on `S`
with values in the linear maps between graded vector bundles on `M`: the product `⋆` is bilinear and
associative, the identity cochains are units, the differential `δ` has square zero, and it is a
derivation with the sign given by the total degree. The total degrees add up. The smooth cochains
and the normalized cochains are closed under the product and contain the identity cochains, and
the smooth cochains are closed under `δ`. The pull-back along a morphism of smooth simplicial sets
over `M` is compatible with these structures.

All these statements follow from the corresponding statements for cochains with values in a graded
ring of matrices. For the associativity one takes the matrices for a family of four graded bundles.

The differential `δ` contains only the inner faces, and it does not preserve the normalized
cochains: if `α` is normalized and `σ` has positive dimension, then `(δα)(s_0 σ) = -α(σ)`. The
twisted differential of a strictly unital twisting cochain preserves them, see
`Raw.normalized_stable`.

## Main definitions

* `BundleCochain.convBilin`: the product as a bilinear map.
* `BundleCochain.morphisms`: the smooth normalized cochains of a given total degree.

## Main results

* `BundleCochain.conv_assoc`, `BundleCochain.one_conv`, `BundleCochain.conv_one`.
* `BundleCochain.differential_differential`, `BundleCochain.differential_conv`.
* `BundleCochain.conv_mem_grade`, `BundleCochain.differential_mem_grade`.
* `BundleCochain.IsSmooth.conv`, `BundleCochain.IsSmooth.differential`,
  `BundleCochain.IsNormalized.conv`, `BundleCochain.conv_mem_morphisms`.
* `BundleCochain.mem_morphisms_iff_toMatrix`: the smooth normalized cochains correspond to the
  matrix cochains in the subring `Raw.Plots.morphisms` for the framed families.
* `BundleCochain.pullback_conv`, `BundleCochain.pullback_differential`,
  `BundleCochain.IsSmooth.pullback`, `BundleCochain.pullback_mem_morphisms`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

variable {V W Z : GradedBundle.{v} I M} {x y z : M}

theorem smul_comp (c : ℝ) (g : W.Hom Z y z) (f : V.Hom W x y) :
    comp (c • g) f = c • comp g f := by
  funext k i
  simp only [comp, Pi.smul_apply, ContinuousLinearMap.smul_comp, Finset.smul_sum]

theorem comp_smul (c : ℝ) (g : W.Hom Z y z) (f : V.Hom W x y) :
    comp g (c • f) = c • comp g f := by
  funext k i
  simp only [comp, Pi.smul_apply, ContinuousLinearMap.comp_smul, Finset.smul_sum]

theorem twist_smul (r : ℕ) (c : ℝ) (f : V.Hom W y z) : twist r (c • f) = c • twist r f := by
  funext j i
  simp only [twist, Pi.smul_apply, smul_comm c]

end GradedBundle

namespace BundleCochain

open GradedBundle SmoothSimplicialSet

variable {S T R : SmoothSimplicialSet.{u} I M}

section Families

/-! The laws for graded bundles which belong to one finite family. -/

variable {ι : Type w} [Fintype ι] [DecidableEq ι] {V : ι → GradedBundle.{v} I M} {a b c d : ι}
  {m l : ℤ}

private theorem family_add_conv (α α' : BundleCochain S (V b) (V c))
    (β : BundleCochain S (V a) (V b)) : (α + α') ⋆ β = α ⋆ β + α' ⋆ β :=
  toMatrix_injective (by simp only [toMatrix_conv, map_add, add_mul])

private theorem family_conv_add (α : BundleCochain S (V b) (V c))
    (β β' : BundleCochain S (V a) (V b)) : α ⋆ (β + β') = α ⋆ β + α ⋆ β' :=
  toMatrix_injective (by simp only [toMatrix_conv, map_add, mul_add])

private theorem family_conv_assoc (α : BundleCochain S (V c) (V d))
    (β : BundleCochain S (V b) (V c)) (γ : BundleCochain S (V a) (V b)) :
    α ⋆ β ⋆ γ = α ⋆ (β ⋆ γ) :=
  toMatrix_injective (by simp only [toMatrix_conv, mul_assoc])

private theorem family_one_conv (α : BundleCochain S (V a) (V b)) :
    (1 : BundleCochain S (V b) (V b)) ⋆ α = α := by
  apply toMatrix_injective
  rw [toMatrix_conv]
  ext n σ s t
  rw [toMatrix_one_mul_val_apply]
  split
  case isTrue => rfl
  case isFalse h => exact (blockMatrix_apply_of_ne _ (Or.inl h)).symm

private theorem family_conv_one (α : BundleCochain S (V a) (V b)) :
    α ⋆ (1 : BundleCochain S (V a) (V a)) = α := by
  apply toMatrix_injective
  rw [toMatrix_conv]
  ext n σ s t
  rw [mul_toMatrix_one_val_apply]
  split
  case isTrue => rfl
  case isFalse h => exact (blockMatrix_apply_of_ne _ (Or.inr h)).symm

private theorem family_differential_differential (α : BundleCochain S (V a) (V b)) :
    differential (differential α) = 0 :=
  toMatrix_injective (by simp only [toMatrix_differential, Raw.differential_sq, map_zero])

private theorem family_differential_conv {α : BundleCochain S (V b) (V c)}
    (hα : α ∈ grade S (V b) (V c) m) (β : BundleCochain S (V a) (V b)) :
    differential (α ⋆ β) = differential α ⋆ β + koszul m • (α ⋆ differential β) :=
  toMatrix_injective (by
    simp only [toMatrix_differential, toMatrix_conv, map_add, map_zsmul]
    exact Raw.differential_mul (toMatrix_mem_grade_iff.mpr hα) _)

private theorem family_conv_mem_grade {α : BundleCochain S (V b) (V c)}
    {β : BundleCochain S (V a) (V b)} (hα : α ∈ grade S (V b) (V c) m)
    (hβ : β ∈ grade S (V a) (V b) l) : α ⋆ β ∈ grade S (V a) (V c) (m + l) := by
  rw [← toMatrix_mem_grade_iff, toMatrix_conv]
  exact Raw.mul_mem (toMatrix_mem_grade_iff.mpr hα) (toMatrix_mem_grade_iff.mpr hβ)

private theorem family_differential_mem_grade {α : BundleCochain S (V a) (V b)}
    (hα : α ∈ grade S (V a) (V b) m) : differential α ∈ grade S (V a) (V b) (m + 1) := by
  rw [← toMatrix_mem_grade_iff, toMatrix_differential]
  exact Raw.differential_mem (toMatrix_mem_grade_iff.mpr hα)

private theorem family_conv_normalized {α : BundleCochain S (V b) (V c)}
    {β : BundleCochain S (V a) (V b)} (hα : α.IsNormalized) (hβ : β.IsNormalized) :
    (α ⋆ β).IsNormalized := by
  rw [← mem_normalized, ← toMatrix_mem_normalized_iff, toMatrix_conv]
  exact (Raw.normalized _ _).mul_mem (toMatrix_mem_normalized_iff.mpr hα)
    (toMatrix_mem_normalized_iff.mpr hβ)

private theorem family_conv_smooth {α : BundleCochain S (V b) (V c)}
    {β : BundleCochain S (V a) (V b)} (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    (α ⋆ β).IsSmooth := by
  rw [isSmooth_iff_regular, toMatrix_conv]
  exact (isSmooth_iff_regular.mp hα).mul (isSmooth_iff_regular.mp hβ)

private theorem family_differential_smooth {α : BundleCochain S (V a) (V b)}
    (hα : α.IsSmooth) : (differential α).IsSmooth := by
  rw [isSmooth_iff_regular, toMatrix_differential]
  exact (isSmooth_iff_regular.mp hα).differential

private theorem family_pullback_conv (f : S.space ⟶ T.space)
    (hf : ∀ x, T.base (f.app _ x) = S.base x) (α : BundleCochain T (V b) (V c))
    (β : BundleCochain T (V a) (V b)) :
    pullback f hf (α ⋆ β) = pullback f hf α ⋆ pullback f hf β :=
  toMatrix_injective (by simp only [toMatrix_conv, toMatrix_pullback, map_mul])

private theorem family_pullback_differential (f : S.space ⟶ T.space)
    (hf : ∀ x, T.base (f.app _ x) = S.base x) (α : BundleCochain T (V a) (V b)) :
    pullback f hf (differential α) = differential (pullback f hf α) :=
  toMatrix_injective (by
    simp only [toMatrix_differential, toMatrix_pullback, Raw.pullback_differential])

private theorem family_pullback_comp (f : S.space ⟶ T.space)
    (hf : ∀ x, T.base (f.app _ x) = S.base x) (g : T.space ⟶ R.space)
    (hg : ∀ x, R.base (g.app _ x) = T.base x) (α : BundleCochain R (V a) (V b)) :
    pullback (f ≫ g) (fun x => (hg _).trans (hf x)) α = pullback f hf (pullback g hg α) :=
  toMatrix_injective (by
    simp only [toMatrix_pullback]
    rfl)

private theorem family_pullback_smooth (f : S ⟶ T) {α : BundleCochain T (V a) (V b)}
    (hα : α.IsSmooth) : (pullback f.map f.base_map α).IsSmooth := by
  rw [isSmooth_iff_regular, toMatrix_pullback]
  exact (framedPlots_maps f).pull (isSmooth_iff_regular.mp hα)

end Families

/-- Four graded bundles as a finite family. -/
private def four (V₀ V₁ V₂ V₃ : GradedBundle.{v} I M) : Fin 4 → GradedBundle.{v} I M
  | 0 => V₀
  | 1 => V₁
  | 2 => V₂
  | 3 => V₃

variable {V W Z Z' : GradedBundle.{v} I M} {m l : ℤ}

section Bilinear

theorem add_conv (α α' : BundleCochain S W Z) (β : BundleCochain S V W) :
    (α + α') ⋆ β = α ⋆ β + α' ⋆ β :=
  family_add_conv (V := four V W Z Z) (a := 0) (b := 1) (c := 2) α α' β

theorem conv_add (α : BundleCochain S W Z) (β β' : BundleCochain S V W) :
    α ⋆ (β + β') = α ⋆ β + α ⋆ β' :=
  family_conv_add (V := four V W Z Z) (a := 0) (b := 1) (c := 2) α β β'

theorem smul_conv (c : ℝ) (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    (c • α) ⋆ β = c • (α ⋆ β) := by
  ext n σ : 3
  refine (Raw.splits_congr fun p r h => ?_).trans
    (Raw.map_splits (DistribSMul.toAddMonoidHom (V.Hom Z _ _) c) _).symm
  rw [smul_app, twist_smul, smul_comp]
  rfl

theorem conv_smul (c : ℝ) (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    α ⋆ (c • β) = c • (α ⋆ β) := by
  ext n σ : 3
  refine (Raw.splits_congr fun p r h => ?_).trans
    (Raw.map_splits (DistribSMul.toAddMonoidHom (V.Hom Z _ _) c) _).symm
  rw [smul_app, comp_smul]
  rfl

/-- The product of cochains as a bilinear map. -/
def convBilin : BundleCochain S W Z →ₗ[ℝ] BundleCochain S V W →ₗ[ℝ] BundleCochain S V Z :=
  LinearMap.mk₂ ℝ conv add_conv smul_conv conv_add conv_smul

@[simp] theorem convBilin_apply (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    convBilin α β = α ⋆ β := rfl

@[simp] theorem zero_conv (β : BundleCochain S V W) : (0 : BundleCochain S W Z) ⋆ β = 0 :=
  convBilin.map_zero₂ β

@[simp] theorem conv_zero (α : BundleCochain S W Z) : α ⋆ (0 : BundleCochain S V W) = 0 :=
  map_zero (convBilin α)

@[simp] theorem neg_conv (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    (-α) ⋆ β = -(α ⋆ β) :=
  convBilin.map_neg₂ α β

@[simp] theorem conv_neg (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    α ⋆ (-β) = -(α ⋆ β) :=
  map_neg (convBilin α) β

theorem sub_conv (α α' : BundleCochain S W Z) (β : BundleCochain S V W) :
    (α - α') ⋆ β = α ⋆ β - α' ⋆ β :=
  convBilin.map_sub₂ α α' β

theorem conv_sub (α : BundleCochain S W Z) (β β' : BundleCochain S V W) :
    α ⋆ (β - β') = α ⋆ β - α ⋆ β' :=
  map_sub (convBilin α) β β'

theorem zsmul_conv (c : ℤ) (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    (c • α) ⋆ β = c • (α ⋆ β) :=
  map_zsmul (convBilin.flip β) c α

theorem conv_zsmul (c : ℤ) (α : BundleCochain S W Z) (β : BundleCochain S V W) :
    α ⋆ (c • β) = c • (α ⋆ β) :=
  map_zsmul (convBilin α) c β

end Bilinear

section Laws

/-- The product of cochains is associative. -/
theorem conv_assoc (α : BundleCochain S Z Z') (β : BundleCochain S W Z)
    (γ : BundleCochain S V W) : α ⋆ β ⋆ γ = α ⋆ (β ⋆ γ) :=
  family_conv_assoc (V := four V W Z Z') (a := 0) (b := 1) (c := 2) (d := 3) α β γ

/-- The identity cochain is a unit from the left. -/
@[simp] theorem one_conv (α : BundleCochain S V W) : (1 : BundleCochain S W W) ⋆ α = α :=
  family_one_conv (V := four V W W W) (a := 0) (b := 1) α

/-- The identity cochain is a unit from the right. -/
@[simp] theorem conv_one (α : BundleCochain S V W) : α ⋆ (1 : BundleCochain S V V) = α :=
  family_conv_one (V := four V W W W) (a := 0) (b := 1) α

/-- The differential has square zero. -/
@[simp] theorem differential_differential (α : BundleCochain S V W) :
    differential (differential α) = 0 :=
  family_differential_differential (V := four V W W W) (a := 0) (b := 1) α

/-- The Leibniz rule `δ(α ⋆ β) = δα ⋆ β + (-1)^m α ⋆ δβ` for a cochain `α` of total degree `m`. -/
theorem differential_conv {α : BundleCochain S W Z} (hα : α ∈ grade S W Z m)
    (β : BundleCochain S V W) :
    differential (α ⋆ β) = differential α ⋆ β + koszul m • (α ⋆ differential β) :=
  family_differential_conv (V := four V W Z Z) (a := 0) (b := 1) (c := 2) hα β

/-- The differential of the identity cochain is zero. -/
@[simp] theorem differential_one : differential (1 : BundleCochain S V V) = 0 := by
  ext n σ : 3
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    rw [differential_val_succ]
    exact Finset.sum_eq_zero fun i _ => by rw [app_eq_zero _ _ (one_val_succ _), smul_zero]

end Laws

section Degrees

/-- The total degrees of the factors of a product add up. -/
theorem conv_mem_grade {α : BundleCochain S W Z} {β : BundleCochain S V W}
    (hα : α ∈ grade S W Z m) (hβ : β ∈ grade S V W l) : α ⋆ β ∈ grade S V Z (m + l) :=
  family_conv_mem_grade (V := four V W Z Z) (a := 0) (b := 1) (c := 2) hα hβ

/-- The identity cochain has the total degree zero. -/
theorem one_mem_grade : (1 : BundleCochain S V V) ∈ grade S V V 0 := by
  intro n σ j i h
  cases n with
  | zero => exact Pi.single_eq_of_ne (fun e => h (by simp [e])) _
  | succ n => rfl

/-- The differential raises the total degree by one. -/
theorem differential_mem_grade {α : BundleCochain S V W} (hα : α ∈ grade S V W m) :
    differential α ∈ grade S V W (m + 1) :=
  family_differential_mem_grade (V := four V W W W) (a := 0) (b := 1) hα

end Degrees

section Closure

/-- The product of normalized cochains is normalized. -/
theorem IsNormalized.conv {α : BundleCochain S W Z} {β : BundleCochain S V W}
    (hα : α.IsNormalized) (hβ : β.IsNormalized) : (α ⋆ β).IsNormalized :=
  family_conv_normalized (V := four V W Z Z) (a := 0) (b := 1) (c := 2) hα hβ

/-- The identity cochain is normalized. -/
theorem isNormalized_one : (1 : BundleCochain S V V).IsNormalized := fun _ _ _ => rfl

/-- The product of smooth cochains is smooth. -/
theorem IsSmooth.conv {α : BundleCochain S W Z} {β : BundleCochain S V W}
    (hα : α.IsSmooth) (hβ : β.IsSmooth) : (α ⋆ β).IsSmooth :=
  family_conv_smooth (V := four V W Z Z) (a := 0) (b := 1) (c := 2) hα hβ

/-- The identity cochain is smooth. -/
theorem isSmooth_one : (1 : BundleCochain S V V).IsSmooth := by
  have h := sum_toMatrix_one S fun _ : Unit => V
  rw [Fintype.sum_unique] at h
  refine (isSmooth_iff_regular (V := fun _ : Unit => V) (a := ()) (b := ())).mpr ?_
  exact h ▸ (Raw.Plots.regular (S.framedPlots fun _ : Unit => V)).one_mem

/-- The differential of a smooth cochain is smooth. -/
theorem IsSmooth.differential {α : BundleCochain S V W} (hα : α.IsSmooth) :
    (BundleCochain.differential α).IsSmooth :=
  family_differential_smooth (V := four V W W W) (a := 0) (b := 1) hα

variable (S V W) in
/-- The smooth normalized cochains of total degree `m`. -/
def morphisms (m : ℤ) : Submodule ℝ (BundleCochain S V W) :=
  smooth S V W ⊓ normalized S V W ⊓ grade S V W m

theorem mem_morphisms {α : BundleCochain S V W} :
    α ∈ morphisms S V W m ↔ α.IsSmooth ∧ α.IsNormalized ∧ α ∈ grade S V W m := and_assoc

/-- The product of smooth normalized cochains of total degrees `m` and `l` is a smooth normalized
cochain of total degree `m + l`. -/
theorem conv_mem_morphisms {α : BundleCochain S W Z} {β : BundleCochain S V W}
    (hα : α ∈ morphisms S W Z m) (hβ : β ∈ morphisms S V W l) :
    α ⋆ β ∈ morphisms S V Z (m + l) :=
  mem_morphisms.mpr ⟨hα.1.1.conv hβ.1.1, hα.1.2.conv hβ.1.2, conv_mem_grade hα.2 hβ.2⟩

/-- The identity cochain is a smooth normalized cochain of total degree zero. -/
theorem one_mem_morphisms : (1 : BundleCochain S V V) ∈ morphisms S V V 0 :=
  mem_morphisms.mpr ⟨isSmooth_one, isNormalized_one, one_mem_grade⟩

/-- For a finite family of graded bundles, a cochain is smooth, normalized and of total degree `m`
if and only if its matrices are regular for the framed families, normalized and of total degree
`m`. -/
theorem mem_morphisms_iff_toMatrix {ι : Type w} [Fintype ι] [DecidableEq ι]
    {V : ι → GradedBundle.{v} I M} {a b : ι} {α : BundleCochain S (V a) (V b)} :
    α ∈ morphisms S (V a) (V b) m ↔ toMatrix V a b α ∈ (S.framedPlots V).morphisms ∧
      toMatrix V a b α ∈ Raw.grade S.space (Matrix (BlockIndex V) (BlockIndex V) ℝ) m := by
  rw [toMatrix_mem_grade_iff]
  exact and_congr_left' (and_congr isSmooth_iff_regular toMatrix_mem_normalized_iff.symm)

end Closure

section Pullback

variable (f : S.space ⟶ T.space) (hf : ∀ x, T.base (f.app _ x) = S.base x)

/-- The pull-back is compatible with the product. -/
theorem pullback_conv (α : BundleCochain T W Z) (β : BundleCochain T V W) :
    pullback f hf (α ⋆ β) = pullback f hf α ⋆ pullback f hf β :=
  family_pullback_conv (V := four V W Z Z) (a := 0) (b := 1) (c := 2) f hf α β

/-- The pull-back of the identity cochain is the identity cochain. -/
@[simp] theorem pullback_one : pullback f hf (1 : BundleCochain T V V) = 1 := by
  apply toMatrix_injective (V := fun _ : Unit => V) (a := ()) (b := ())
  rw [toMatrix_pullback, toMatrix_one, toMatrix_one]
  rfl

/-- The pull-back is compatible with the differential. -/
theorem pullback_differential (α : BundleCochain T V W) :
    pullback f hf (differential α) = differential (pullback f hf α) :=
  family_pullback_differential (V := four V W W W) (a := 0) (b := 1) f hf α

/-- The pull-back preserves the total degree. -/
theorem pullback_mem_grade {α : BundleCochain T V W} (hα : α ∈ grade T V W m) :
    pullback f hf α ∈ grade S V W m :=
  fun _ _ j i h => app_of_mem_grade hα _ _ _ j i h

/-- The pull-back of a normalized cochain is normalized. -/
theorem IsNormalized.pullback {α : BundleCochain T V W} (hα : α.IsNormalized) :
    (BundleCochain.pullback f hf α).IsNormalized := by
  intro n i σ
  refine app_eq_zero _ _ ?_
  rw [SSet.σ_naturality_apply]
  exact hα n i _

/-- The pull-back along the identity map is the identity. -/
@[simp] theorem pullback_id (α : BundleCochain S V W) :
    pullback (𝟙 S.space) (fun _ => rfl) α = α := rfl

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem pullback_comp (g : T.space ⟶ R.space) (hg : ∀ x, R.base (g.app _ x) = T.base x)
    (α : BundleCochain R V W) :
    pullback (f ≫ g) (fun x => (hg _).trans (hf x)) α = pullback f hf (pullback g hg α) :=
  family_pullback_comp (V := four V W W W) (a := 0) (b := 1) f hf g hg α

end Pullback

section Morphisms

variable (f : S ⟶ T)

/-- The pull-back of a smooth cochain along a morphism of smooth simplicial sets over `M` is
smooth. -/
theorem IsSmooth.pullback {α : BundleCochain T V W} (hα : α.IsSmooth) :
    (BundleCochain.pullback f.map f.base_map α).IsSmooth :=
  family_pullback_smooth (V := four V W W W) (a := 0) (b := 1) f hα

/-- The pull-back maps smooth normalized cochains of total degree `m` to such cochains. -/
theorem pullback_mem_morphisms {α : BundleCochain T V W} (hα : α ∈ morphisms T V W m) :
    pullback f.map f.base_map α ∈ morphisms S V W m :=
  mem_morphisms.mpr ⟨hα.1.1.pullback f, hα.1.2.pullback _ _, pullback_mem_grade _ _ hα.2⟩

end Morphisms

end BundleCochain

end GlobalResolutions
