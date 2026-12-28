module

public import HolFol.GSym
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The coproduct of the graded-symmetric algebra

The maps are determined by their recursion on words. For a homogeneous letter `x` of degree `i`:

* `GSym.comul (x c) = (x ⊗ 1 + sg i ⊗ x) (comul c)`, the coproduct for which letters are primitive;
* `GSym.pol (x c) = x ⊗ c + (sg i ⊗ x) (pol c)`, the map which splits off one letter in all possible
  ways.

Here `sg i` multiplies an element of degree `j` by `(-1) ^ (i * j)`.
-/

@[expose] public section

namespace HolFol

open DirectSum TensorProduct

variable {k : Type*} [CommRing k]

section Homog

variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]
variable (𝒳 : ℤ → Submodule k X) (𝒴 : ℤ → Submodule k Y) (𝒵 : ℤ → Submodule k Z)

/-- The linear map `f` is homogeneous of degree `m`. -/
def IsHomog (m : ℤ) (f : X →ₗ[k] Y) : Prop := ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 (i + m)

variable {𝒳 𝒴 𝒵}

theorem units_smul_mem (S : Submodule k X) (u : ℤˣ) {x : X} (hx : x ∈ S) : u • x ∈ S := by
  rw [Units.smul_def]
  exact S.toAddSubgroup.zsmul_mem hx _

theorem map_units_smul (f : X →ₗ[k] Y) (u : ℤˣ) (x : X) : f (u • x) = u • f x := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

theorem IsHomog.add {m : ℤ} {f g : X →ₗ[k] Y} (hf : IsHomog 𝒳 𝒴 m f) (hg : IsHomog 𝒳 𝒴 m g) :
    IsHomog 𝒳 𝒴 m (f + g) := fun i x hx ↦ add_mem (hf i x hx) (hg i x hx)

theorem IsHomog.sub {m : ℤ} {f g : X →ₗ[k] Y} (hf : IsHomog 𝒳 𝒴 m f) (hg : IsHomog 𝒳 𝒴 m g) :
    IsHomog 𝒳 𝒴 m (f - g) := fun i x hx ↦ sub_mem (hf i x hx) (hg i x hx)

theorem IsHomog.neg {m : ℤ} {f : X →ₗ[k] Y} (hf : IsHomog 𝒳 𝒴 m f) : IsHomog 𝒳 𝒴 m (-f) :=
  fun i x hx ↦ neg_mem (hf i x hx)

theorem IsHomog.smul {m : ℤ} {f : X →ₗ[k] Y} (hf : IsHomog 𝒳 𝒴 m f) (r : k) :
    IsHomog 𝒳 𝒴 m (r • f) := fun i x hx ↦ (𝒴 _).smul_mem r (hf i x hx)

theorem IsHomog.units_smul {m : ℤ} {f : X →ₗ[k] Y} (hf : IsHomog 𝒳 𝒴 m f) (u : ℤˣ) :
    IsHomog 𝒳 𝒴 m (u • f) := fun i x hx ↦ by
  rw [LinearMap.smul_apply]; exact units_smul_mem _ _ (hf i x hx)

theorem isHomog_zero (m : ℤ) : IsHomog 𝒳 𝒴 m (0 : X →ₗ[k] Y) := fun _ _ _ ↦ zero_mem _

theorem IsHomog.comp {m n : ℤ} {g : Y →ₗ[k] Z} {f : X →ₗ[k] Y} (hg : IsHomog 𝒴 𝒵 n g)
    (hf : IsHomog 𝒳 𝒴 m f) : IsHomog 𝒳 𝒵 (m + n) (g ∘ₗ f) := fun i x hx ↦ by
  rw [← add_assoc]; exact hg _ _ (hf i x hx)

theorem IsHomog.sg_apply [Decomposition 𝒳] [Decomposition 𝒴] {m : ℤ} {f : X →ₗ[k] Y}
    (hf : IsHomog 𝒳 𝒴 m f) (n : ℤ) (x : X) :
    sg 𝒴 n (f x) = (n * m).negOnePow • f (sg 𝒳 n x) := by
  have h : sg 𝒴 n ∘ₗ f = (n * m).negOnePow • (f ∘ₗ sg 𝒳 n) :=
    hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦ by
      rw [LinearMap.comp_apply, HolFol.sg_apply (hf i x hx), LinearMap.smul_apply,
        LinearMap.comp_apply, HolFol.sg_apply hx, map_units_smul, negOnePow_smul_smul]
      congr 1; sign
  exact LinearMap.congr_fun h x

end Homog

variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {X : Type*} [AddCommGroup X] [Module k X]

namespace GSym

/-- Left multiplication by a letter, linear in the letter. -/
noncomputable def mulι : W →ₗ[k] GSym 𝒲 →ₗ[k] GSym 𝒲 := LinearMap.mul k (GSym 𝒲) ∘ₗ ι 𝒲

omit [Decomposition 𝒲] in
@[simp]
theorem mulι_apply (x : W) (c : GSym 𝒲) : mulι x c = ι 𝒲 x * c := rfl

theorem sg_ι_mul {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) (m : ℤ) (c : GSym 𝒲) :
    sg (gr 𝒲) m (ι 𝒲 x * c) = (m * i).negOnePow • (ι 𝒲 x * sg (gr 𝒲) m c) := by
  have h : sg (gr 𝒲) m ∘ₗ mulι x = (m * i).negOnePow • (mulι x ∘ₗ sg (gr 𝒲) m) :=
    hom_ext_of_mem (𝒲 := gr 𝒲) fun j c hc ↦ by
      rw [LinearMap.comp_apply, mulι_apply, sg_apply (ι_mul_mem_gr hx hc), LinearMap.smul_apply,
        LinearMap.comp_apply, sg_apply hc, map_units_smul, negOnePow_smul_smul, mulι_apply]
      congr 1; sign
  exact LinearMap.congr_fun h c

@[simp]
theorem sg_one (m : ℤ) : sg (gr 𝒲) m (1 : GSym 𝒲) = 1 := by
  rw [sg_apply (𝒲 := gr 𝒲) (one_mem_wt _), mul_zero, Int.negOnePow_zero, one_smul]

section Rec

/-- Recursion on words: a linear map out of `GSym 𝒲` is determined by its value at `1` and by
operators `T x` such that the value at `x c` is `T x` applied to the value at `c`. -/
noncomputable def recOn (T : W →ₗ[k] Module.End k X)
    (hT : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, T x * T y = (i * j).negOnePow • (T y * T x)) (z : X) :
    GSym 𝒲 →ₗ[k] X :=
  LinearMap.applyₗ z ∘ₗ (lift T hT).toLinearMap

variable (T : W →ₗ[k] Module.End k X)
  (hT : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, T x * T y = (i * j).negOnePow • (T y * T x)) (z : X)

omit [Decomposition 𝒲] in
theorem recOn_one : recOn T hT z 1 = z := by simp [recOn]

omit [Decomposition 𝒲] in
theorem recOn_ι_mul (x : W) (c : GSym 𝒲) : recOn T hT z (ι 𝒲 x * c) = T x (recOn T hT z c) := by
  simp [recOn]

end Rec

/-- The operator `sg i ⊗ x` for a letter `x` of degree `i`: the letter acts on the second factor,
and an element of degree `j` of the first factor is multiplied by `(-1) ^ (i * j)`. -/
noncomputable def signMul {Y : Type*} [AddCommGroup Y] [Module k Y] (𝒴 : ℤ → Submodule k Y)
    [Decomposition 𝒴] : W →ₗ[k] (Y ⊗[k] GSym 𝒲 →ₗ[k] Y ⊗[k] GSym 𝒲) :=
  (DirectSum.toModule k ℤ (Y ⊗[k] GSym 𝒲 →ₗ[k] Y ⊗[k] GSym 𝒲) fun i ↦
    (TensorProduct.mapBilinear (.id k) Y (GSym 𝒲) Y (GSym 𝒲) (sg 𝒴 i)) ∘ₗ
      (mulι (𝒲 := 𝒲)) ∘ₗ (𝒲 i).subtype) ∘ₗ (decomposeLinearEquiv 𝒲).toLinearMap

section

variable {Y : Type*} [AddCommGroup Y] [Module k Y] {𝒴 : ℤ → Submodule k Y} [Decomposition 𝒴]

theorem signMul_apply {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) :
    signMul 𝒴 x = TensorProduct.map (sg 𝒴 i) (mulι (𝒲 := 𝒲) x) := by
  simp only [signMul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒲 hx, ← lof_eq_of k, toModule_lof]
  rfl

theorem signMul_tmul {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) (y : Y) (c : GSym 𝒲) :
    signMul 𝒴 x (y ⊗ₜ c) = sg 𝒴 i y ⊗ₜ (ι 𝒲 x * c) := by
  rw [signMul_apply hx]; rfl

end

/-- Extensionality for linear maps on a tensor product with homogeneous first factor. -/
theorem tensor_ext {Y Z : Type*} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (𝒴 : ℤ → Submodule k Y) [Decomposition 𝒴] {f g : Y ⊗[k] Z →ₗ[k] X}
    (h : ∀ i, ∀ y ∈ 𝒴 i, ∀ z, f (y ⊗ₜ z) = g (y ⊗ₜ z)) : f = g := by
  refine TensorProduct.ext (hom_ext_of_mem (𝒲 := 𝒴) fun i y hy ↦ LinearMap.ext fun z ↦ ?_)
  exact h i y hy z

/-- The action of a letter on `GSym 𝒲 ⊗ GSym 𝒲` which is used to define the coproduct. -/
noncomputable def comulStep : W →ₗ[k] Module.End k (GSym 𝒲 ⊗[k] GSym 𝒲) :=
  LinearMap.rTensorHom (GSym 𝒲) ∘ₗ mulι + signMul (gr 𝒲)

theorem comulStep_tmul {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) (a b : GSym 𝒲) :
    comulStep x (a ⊗ₜ[k] b) = (ι 𝒲 x * a) ⊗ₜ b + sg (gr 𝒲) i a ⊗ₜ (ι 𝒲 x * b) := by
  rw [comulStep, LinearMap.add_apply, LinearMap.add_apply, signMul_tmul hx]
  rfl

theorem comulStep_comm {i j : ℤ} {x y : W} (hx : x ∈ 𝒲 i) (hy : y ∈ 𝒲 j) :
    comulStep (𝒲 := 𝒲) x * comulStep y = (i * j).negOnePow • (comulStep y * comulStep x) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smul_apply,
    comulStep_tmul hx, comulStep_tmul hy,
    map_add, sg_ι_mul hx, sg_ι_mul hy, sg_sg, ← mul_assoc, ι_mul_ι hx hy]
  rcases Int.units_eq_one_or (i * j).negOnePow with h | h <;>
    simp only [h, mul_comm j i, add_comm j i, one_smul, Units.neg_smul, neg_mul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg] <;> abel

/-- The coproduct of `GSym 𝒲`. On a word it is the sum over all ways to distribute the letters to
the two factors, with the Koszul sign. -/
noncomputable def comul : GSym 𝒲 →ₗ[k] GSym 𝒲 ⊗[k] GSym 𝒲 :=
  recOn comulStep (fun _ _ _ hx _ hy ↦ comulStep_comm hx hy) (1 ⊗ₜ 1)

@[simp]
theorem comul_one : comul (1 : GSym 𝒲) = 1 ⊗ₜ 1 := recOn_one _ _ _

theorem comul_ι_mul (x : W) (c : GSym 𝒲) : comul (ι 𝒲 x * c) = comulStep x (comul c) :=
  recOn_ι_mul _ _ _ x c

/-- The coproduct commutes with the sign operators. -/
theorem comul_sg_eq_map (m : ℤ) (c : GSym 𝒲) :
    comul (sg (gr 𝒲) m c) = TensorProduct.map (sg (gr 𝒲) m) (sg (gr 𝒲) m) (comul c) := by
  refine LinearMap.congr_fun (f := comul ∘ₗ sg (gr 𝒲) m)
    (g := TensorProduct.map (sg (gr 𝒲) m) (sg (gr 𝒲) m) ∘ₗ comul) (hom_ext (by simp) ?_) c
  intro i x hx c hc
  have h : TensorProduct.map (sg (gr 𝒲) m) (sg (gr 𝒲) m) ∘ₗ comulStep x =
      (m * i).negOnePow • (comulStep x ∘ₗ TensorProduct.map (sg (gr 𝒲) m) (sg (gr 𝒲) m)) :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, comulStep_tmul hx, map_add,
        TensorProduct.map_tmul, sg_ι_mul hx, sg_sg, add_comm m i]
      rcases Int.units_eq_one_or (m * i).negOnePow with h | h <;>
        simp only [h, one_smul, Units.neg_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          neg_add]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h' hc ⊢
  rw [sg_ι_mul hx, map_units_smul, comul_ι_mul, hc, comul_ι_mul, h']

variable (k W) in
/-- The action of a letter on `k × W` which is used to define the parts of arity zero and one. -/
noncomputable def lowStep : W →ₗ[k] Module.End k (k × W) :=
  LinearMap.mk₂ k (fun (x : W) (z : k × W) ↦ ((0 : k), z.1 • x))
    (fun _ _ _ ↦ by simp) (fun r x z ↦ by simp [smul_smul, mul_comm])
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])

theorem lowStep_mul (x y : W) : lowStep k W x * lowStep k W y = 0 :=
  LinearMap.ext fun z ↦ by
    change ((0 : k), (0 : k) • x) = 0
    simp

/-- The map to `k × W` which records the constant term and the part of arity one. -/
noncomputable def low : GSym 𝒲 →ₗ[k] k × W :=
  recOn (lowStep k W) (fun _ _ _ _ _ _ ↦ by rw [lowStep_mul, lowStep_mul, smul_zero]) (1, 0)

omit [Decomposition 𝒲] in
theorem low_one : low (1 : GSym 𝒲) = (1, 0) := recOn_one _ _ _

omit [Decomposition 𝒲] in
theorem low_ι_mul (x : W) (c : GSym 𝒲) : low (ι 𝒲 x * c) = (0, (low c).1 • x) :=
  recOn_ι_mul _ _ _ x c

variable (𝒲) in
/-- The counit: the constant term. -/
noncomputable def counit : GSym 𝒲 →ₗ[k] k := LinearMap.fst k k W ∘ₗ low

variable (𝒲) in
/-- The projection to the part of arity one, with values in the letters. -/
noncomputable def letter : GSym 𝒲 →ₗ[k] W := LinearMap.snd k k W ∘ₗ low

omit [Decomposition 𝒲] in
@[simp]
theorem counit_one : counit 𝒲 1 = 1 := by simp [counit, low_one]

omit [Decomposition 𝒲] in
@[simp]
theorem letter_one : letter 𝒲 1 = 0 := by simp [letter, low_one]

omit [Decomposition 𝒲] in
@[simp]
theorem counit_ι_mul (x : W) (c : GSym 𝒲) : counit 𝒲 (ι 𝒲 x * c) = 0 := by
  simp [counit, low_ι_mul]

omit [Decomposition 𝒲] in
theorem letter_ι_mul (x : W) (c : GSym 𝒲) : letter 𝒲 (ι 𝒲 x * c) = counit 𝒲 c • x := by
  simp [letter, counit, low_ι_mul]

omit [Decomposition 𝒲] in
@[simp]
theorem letter_ι (x : W) : letter 𝒲 (ι 𝒲 x) = x := by
  simpa using letter_ι_mul (𝒲 := 𝒲) x 1

theorem counit_sg (m : ℤ) (c : GSym 𝒲) : counit 𝒲 (sg (gr 𝒲) m c) = counit 𝒲 c := by
  refine LinearMap.congr_fun (f := counit 𝒲 ∘ₗ sg (gr 𝒲) m) (hom_ext (by simp) ?_) c
  intro i x hx c _
  rw [LinearMap.comp_apply, sg_ι_mul hx, map_units_smul, counit_ι_mul, counit_ι_mul, smul_zero]

omit [Decomposition 𝒲] in
theorem isHomog_letter : IsHomog (gr 𝒲) 𝒲 0 (letter 𝒲) := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    cases hl with
    | one => simp
    | cons hx hc =>
      rw [letter_ι_mul]
      cases hc with
      | one => simpa using hx
      | cons => simp

omit [Decomposition 𝒲] in
/-- The degree of `ε c • y`, where `ε` is the counit, is the sum of the degrees of `c` and `y`,
because the counit vanishes on elements of nonzero degree. -/
theorem counit_smul_mem {𝒳 : ℤ → Submodule k X} {i j : ℤ} {c : GSym 𝒲} (hc : c ∈ gr 𝒲 i) {y : X}
    (hy : y ∈ 𝒳 j) : counit 𝒲 c • y ∈ 𝒳 (i + j) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    cases hl with
    | one => simpa using hy
    | cons _ _ => rw [counit_ι_mul, zero_smul]; exact zero_mem _

/-- Counit law, second factor. -/
theorem lid_comul (c : GSym 𝒲) :
    TensorProduct.lid k _ (LinearMap.rTensor (GSym 𝒲) (counit 𝒲) (comul c)) = c := by
  refine LinearMap.congr_fun (f := (TensorProduct.lid k _).toLinearMap ∘ₗ
    LinearMap.rTensor (GSym 𝒲) (counit 𝒲) ∘ₗ comul) (g := .id) (hom_ext (by simp) ?_) c
  intro i x hx c hc
  have h : ((TensorProduct.lid k _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) (counit 𝒲)) ∘ₗ
      comulStep x = mulι x ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
        LinearMap.rTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [comulStep_tmul hx, counit_sg]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h' hc ⊢
  rw [comul_ι_mul, h', hc, mulι_apply]

/-- Counit law, first factor. -/
theorem rid_comul (c : GSym 𝒲) :
    TensorProduct.rid k _ (LinearMap.lTensor (GSym 𝒲) (counit 𝒲) (comul c)) = c := by
  refine LinearMap.congr_fun (f := (TensorProduct.rid k _).toLinearMap ∘ₗ
    LinearMap.lTensor (GSym 𝒲) (counit 𝒲) ∘ₗ comul) (g := .id) (hom_ext (by simp) ?_) c
  intro i x hx c hc
  have h : ((TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor (GSym 𝒲) (counit 𝒲)) ∘ₗ
      comulStep x = mulι x ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
        LinearMap.lTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [comulStep_tmul hx]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h' hc ⊢
  rw [comul_ι_mul, h', hc, mulι_apply]

/-- The map which splits off one letter in all possible ways. -/
noncomputable def pol : GSym 𝒲 →ₗ[k] W ⊗[k] GSym 𝒲 :=
  LinearMap.rTensor (GSym 𝒲) (letter 𝒲) ∘ₗ comul

@[simp]
theorem pol_one : pol (1 : GSym 𝒲) = 0 := by simp [pol]

theorem pol_ι_mul (x : W) (c : GSym 𝒲) :
    pol (ι 𝒲 x * c) = x ⊗ₜ c + signMul 𝒲 x (pol c) := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_mul, map_add, hx, hy, map_add, LinearMap.add_apply, TensorProduct.add_tmul]
    abel
  | @homogeneous i x =>
    have h : LinearMap.rTensor (GSym 𝒲) (letter 𝒲) ∘ₗ comulStep (𝒲 := 𝒲) (x : W) =
        TensorProduct.mk k W (GSym 𝒲) x ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
          LinearMap.rTensor (GSym 𝒲) (counit 𝒲) +
        signMul 𝒲 (x : W) ∘ₗ LinearMap.rTensor (GSym 𝒲) (letter 𝒲) :=
      TensorProduct.ext' fun a b ↦ by
        have e := isHomog_letter.sg_apply (𝒳 := gr 𝒲) (𝒴 := 𝒲) i a
        rw [mul_zero, Int.negOnePow_zero, one_smul] at e
        simp [comulStep_tmul x.2, signMul_tmul x.2, letter_ι_mul, e, TensorProduct.smul_tmul]
    have h' := LinearMap.congr_fun h (comul c)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_toLinearMap] at h'
    rw [pol, LinearMap.comp_apply, comul_ι_mul, h', lid_comul]
    rfl

end GSym

end HolFol
