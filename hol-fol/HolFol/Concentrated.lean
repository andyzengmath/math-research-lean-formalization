module

public import HolFol.Adapted

/-!
# Modules in a single degree

* `HolFol.concGr`: the grading of a module which is concentrated in one degree;
* `HolFol.prodGr`: the grading of the direct sum of two graded modules;
* `HolFol.Cdga.ofComm k A`: a commutative algebra as a dg algebra in degree zero;
* `HolFol.GrModule.baseGr`: the grading of a graded module over such an algebra by submodules;
* `HolFol.DGModule.ofModule`: a module as a dg module in degree zero.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section Concentrated

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

variable (R X) in
/-- The grading of a module which is concentrated in degree `n`. -/
def concGr (n i : ℤ) : Submodule R X := if i = n then ⊤ else ⊥

theorem mem_concGr {n i : ℤ} {x : X} : x ∈ concGr R X n i ↔ i = n ∨ x = 0 := by
  unfold concGr
  split <;> simp [*]

noncomputable instance (n : ℤ) : Decomposition (concGr R X n) :=
  .ofLinearMap _ (lof R ℤ (fun i ↦ concGr R X n i) n ∘ₗ
    LinearMap.id.codRestrict (concGr R X n n) fun _ ↦ mem_concGr.2 (.inl rfl))
    (by ext x; simp [coeLinearMap_lof]) (by
      ext i ⟨x, hx⟩ : 2
      simp only [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.id_apply]
      rcases mem_concGr.1 hx with rfl | rfl
      · rfl
      · exact (map_zero (lof R ℤ (fun i ↦ concGr R X n i) n)).trans
          (map_zero (lof R ℤ (fun i ↦ concGr R X n i) i)).symm)

/-- The grading of the direct sum of two graded modules. -/
def prodGr (𝒳 : ℤ → Submodule R X) (𝒴 : ℤ → Submodule R Y) (i : ℤ) : Submodule R (X × Y) :=
  (𝒳 i).prod (𝒴 i)

noncomputable instance (𝒳 : ℤ → Submodule R X) (𝒴 : ℤ → Submodule R Y) [Decomposition 𝒳]
    [Decomposition 𝒴] : Decomposition (prodGr 𝒳 𝒴) := prodDecomposition 𝒳 𝒴

variable (R X Y) in
/-- The grading of `X × Y` for which `X` has degree `-1` and `Y` has degree `0`. -/
abbrev twoTermGr : ℤ → Submodule R (X × Y) := prodGr (concGr R X (-1)) (concGr R Y 0)

theorem mem_twoTermGr {i : ℤ} {u : X × Y} :
    u ∈ twoTermGr R X Y i ↔ (i = -1 ∨ u.1 = 0) ∧ (i = 0 ∨ u.2 = 0) :=
  and_congr mem_concGr mem_concGr

/-- The homogeneous parts of a graded projective module are projective. -/
theorem projective_gr_of_projective (𝒳 : ℤ → Submodule R X) [Decomposition 𝒳]
    [Module.Projective R X] (i : ℤ) : Module.Projective R (𝒳 i) :=
  .of_split (𝒳 i).subtype
    (DirectSum.component R ℤ (fun i ↦ 𝒳 i) i ∘ₗ (decomposeLinearEquiv 𝒳).toLinearMap)
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
          Submodule.subtype_apply, decompose_coe, ← lof_eq_of R, component.lof_self,
          LinearMap.id_apply])

end Concentrated

section Constructions

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

noncomputable instance : GradedAlgebra (concGr k A 0) where
  one_mem := mem_concGr.2 (.inl rfl)
  mul_mem i j a b ha hb := by
    rcases mem_concGr.1 ha with rfl | rfl
    · rcases mem_concGr.1 hb with rfl | rfl
      · exact mem_concGr.2 (.inl rfl)
      · exact mem_concGr.2 (.inr (mul_zero a))
    · exact mem_concGr.2 (.inr (zero_mul b))

/-- A commutative algebra as a dg algebra which is concentrated in degree zero. -/
noncomputable def Cdga.ofComm : Cdga k A where
  gr := concGr k A 0
  d := 0
  comm {i j a b} ha hb := by
    rcases mem_concGr.1 ha with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul, mul_comm]
    · simp
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_d _ := rfl

variable {k A} in
theorem Cdga.mem_ofComm_gr {i : ℤ} {a : A} : a ∈ (Cdga.ofComm k A).gr i ↔ i = 0 ∨ a = 0 :=
  mem_concGr

variable {k A} in
theorem Cdga.mem_ofComm_gr_zero (a : A) : a ∈ (Cdga.ofComm k A).gr 0 :=
  Cdga.mem_ofComm_gr.2 (.inl rfl)

/-- A commutative algebra in degree zero satisfies the hypotheses on the algebra of forms. -/
theorem Cdga.isFormAlgebra_ofComm : (Cdga.ofComm k A).IsFormAlgebra A where
  isNonneg _ hi := ite_eq_right hi.ne
  bounded := ⟨1, fun i hi ↦ ite_eq_right (by lia)⟩
  flat := inferInstance
  algebraMap_mem _ := mem_concGr.2 (.inl rfl)

variable (X : Type*) [AddCommGroup X] [Module k X] [Module A X]

variable {k A X} in
/-- The homogeneous parts of a graded module over a commutative algebra in degree zero, as modules
over this algebra. -/
def GrModule.baseGr (𝓧 : GrModule (Cdga.ofComm k A) X) (i : ℤ) : Submodule A X where
  carrier := 𝓧.gr i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a x hx := by
    rw [← zero_add i]
    exact 𝓧.smul_mem (Cdga.mem_ofComm_gr_zero a) hx

variable {k A X} in
noncomputable instance (𝓧 : GrModule (Cdga.ofComm k A) X) : Decomposition 𝓧.baseGr :=
  ⟨Decomposition.decompose' (ℳ := 𝓧.gr), Decomposition.left_inv, Decomposition.right_inv⟩

section Linear

variable {k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  (𝓦 : DGModule (Cdga.ofComm k A) W)

/-- The differential of a dg module over an algebra in degree zero is linear over this algebra. -/
theorem DGModule.d_smul_ofComm (a : A) (x : W) : 𝓦.d (a • x) = a • 𝓦.d x := by
  have h := 𝓦.d_smul (Cdga.mem_ofComm_gr_zero a) x
  rwa [Int.negOnePow_zero, one_smul, show (Cdga.ofComm k A).d a = 0 from rfl, zero_smul,
    zero_add] at h

theorem DGModule.decompose_smul_ofComm (a : A) (x : W) (i : ℤ) :
    (decompose 𝓦.gr (a • x) i : W) = a • (decompose 𝓦.gr x i : W) :=
  congrArg (fun z : ⨁ i, 𝓦.baseGr i ↦ (z i : W)) (decompose_smul 𝓦.baseGr a x)

end Linear

/-- A module as a dg module which is concentrated in degree zero. -/
noncomputable def DGModule.ofModule : DGModule (Cdga.ofComm k A) X where
  gr := concGr k X 0
  smul_mem {i j a x} ha hx := by
    rcases mem_concGr.1 ha with rfl | rfl
    · rcases mem_concGr.1 hx with rfl | rfl
      · exact mem_concGr.2 (.inl rfl)
      · exact mem_concGr.2 (.inr (smul_zero a))
    · exact mem_concGr.2 (.inr (zero_smul A x))
  d := 0
  d_mem _ := zero_mem _
  d_smul _ _ := by simp [Cdga.ofComm]
  d_d _ := rfl

end Constructions

end HolFol
