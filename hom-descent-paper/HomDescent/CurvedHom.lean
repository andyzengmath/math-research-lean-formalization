module

public import HomDescent.Double

/-!
# The Hom differential for curved left modules

The degree pieces are subspaces of the continuous complex-linear operators.
Section 2's sign rule is imposed on each homogeneous coefficient. Section 6's
inclusion and retraction act by composition on the resulting complexes.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Curved

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] {D : Coefficients A}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

private theorem sign_add (n i : ℤ) :
    (-1 : ℂ) ^ (n + i) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ i :=
  zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp) n i

private theorem sign_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_zpow]
  simp

private theorem sign_mul_succ (n i : ℤ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n * (i + 1)) = (-1 : ℂ) ^ (n * i) := by
  rw [mul_add, mul_one, sign_add, mul_left_comm, sign_sq, mul_one]

namespace Connection

variable (X : Connection D M) (Y : Connection D N)

/-- Continuous graded `A`-linear maps of degree `n` between two left modules. -/
def hom (n : ℤ) : Submodule ℂ (M →L[ℂ] N) where
  carrier := {f | (∀ i x, x ∈ X.grade i → f x ∈ Y.grade (i + n)) ∧
    ∀ i a, a ∈ D.grade i → ∀ x, f (X.act a x) = (-1 : ℂ) ^ (n * i) • Y.act a (f x)}
  zero_mem' := by
    refine ⟨fun i _ _ ↦ (Y.grade (i + n)).zero_mem, ?_⟩
    intro i a _ x
    rw [zero_apply, zero_apply, map_zero, smul_zero]
  add_mem' := by
    intro f g hf hg
    refine ⟨fun i x hx ↦ (Y.grade _).add_mem (hf.1 i x hx) (hg.1 i x hx), ?_⟩
    intro i a ha x
    rw [add_apply, add_apply, hf.2 i a ha x, hg.2 i a ha x, map_add, smul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨fun i x hx ↦ (Y.grade _).smul_mem c (hf.1 i x hx), ?_⟩
    intro i a ha x
    rw [smul_apply, smul_apply, hf.2 i a ha x, map_smul, smul_comm c]

/-- The signed commutator on ambient operators, continuous for bounded convergence. -/
def homD (n : ℤ) : (M →L[ℂ] N) →L[ℂ] (M →L[ℂ] N) :=
  Y.d.postcomp (σ := RingHom.id ℂ) M - (-1 : ℂ) ^ n • X.d.precomp (τ := RingHom.id ℂ) N

theorem homD_apply (n : ℤ) (f : M →L[ℂ] N) (x : M) :
    X.homD Y n f x = Y.d (f x) - (-1 : ℂ) ^ n • f (X.d x) := rfl

/-- The two terms involving the coefficient differential cancel. -/
theorem homD_mem {n : ℤ} {f : M →L[ℂ] N} (hf : f ∈ X.hom Y n) :
    X.homD Y n f ∈ X.hom Y (n + 1) := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    rw [homD_apply]
    apply Submodule.sub_mem
    · rw [← add_assoc]
      exact Y.d_grade _ _ (hf.1 i x hx)
    · apply Submodule.smul_mem
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact hf.1 _ _ (X.d_grade i x hx)
  · intro i a ha x
    have hs (y : N) : (-1 : ℂ) ^ ((n + 1) * i) • Y.act a y =
        (-1 : ℂ) ^ (n * i) • Y.act (D.parity a) y := by
      rw [add_mul, one_mul, sign_add, D.sign i a ha, map_smul, smul_apply, smul_smul]
    rw [hs, homD_apply, homD_apply, hf.2 i a ha x, map_smul, Y.leibniz, X.leibniz, map_add,
      hf.2 _ _ (D.d_grade i a ha), hf.2 _ _ (D.parity_mem ha), map_sub, map_smul]
    simp only [smul_add, smul_sub, smul_smul, sign_mul_succ]
    rw [mul_comm ((-1 : ℂ) ^ n) ((-1 : ℂ) ^ (n * i))]
    abel

/-- Both modules have the same curvature. Its even degree lets it pass through `f`. -/
theorem homD_square (hx : X.IsCurved) (hy : Y.IsCurved)
    {n : ℤ} {f : M →L[ℂ] N} (hf : f ∈ X.hom Y n) :
    X.homD Y (n + 1) (X.homD Y n f) = 0 := by
  have hs : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
    rw [sign_add, zpow_one, mul_neg_one]
  have hc : (-1 : ℂ) ^ (n * 2) = 1 := by rw [mul_two, sign_add, sign_sq]
  apply ContinuousLinearMap.ext
  intro x
  simp only [homD_apply, zero_apply, map_sub, map_smul, hx x, hy (f x), hf.2 2 D.c D.c_grade x]
  rw [hc, one_smul, hs, neg_smul, smul_sub, smul_smul, sign_sq, one_smul]
  abel

/-- The differential as a continuous linear map between the actual Hom pieces. -/
def differential (n : ℤ) : X.hom Y n →L[ℂ] X.hom Y (n + 1) :=
  ((X.homD Y n).domRestrict (X.hom Y n)).codRestrict (X.hom Y (n + 1))
    fun f ↦ X.homD_mem Y f.property

theorem differential_square (hx : X.IsCurved) (hy : Y.IsCurved)
    (n : ℤ) (f : X.hom Y n) :
    X.differential Y (n + 1) (X.differential Y n f) = 0 :=
  Subtype.ext (X.homD_square Y hx hy f.property)

theorem id_mem : ContinuousLinearMap.id ℂ M ∈ X.hom X 0 := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    rw [add_zero]
    exact hx
  · intro i a _ x
    change X.act a x = (-1 : ℂ) ^ (0 * i) • X.act a x
    rw [zero_mul, zpow_zero, one_smul]

theorem homD_id : X.homD X 0 (ContinuousLinearMap.id ℂ M) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change X.d x - (-1 : ℂ) ^ (0 : ℤ) • X.d x = 0
  rw [zpow_zero, one_smul, sub_self]

variable {P : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [ContinuousConstSMul ℂ P] (Z : Connection D P)

theorem hom_comp {m n : ℤ} {g : N →L[ℂ] P} {f : M →L[ℂ] N}
    (hg : g ∈ Y.hom Z m) (hf : f ∈ X.hom Y n) : g.comp f ∈ X.hom Z (m + n) := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    rw [show i + (m + n) = i + n + m by omega]
    exact hg.1 _ _ (hf.1 i x hx)
  · intro i a ha x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf.2 i a ha x,
      map_smul, hg.2 i a ha, smul_smul, add_mul, sign_add,
      mul_comm ((-1 : ℂ) ^ (n * i)) ((-1 : ℂ) ^ (m * i))]

/-- The Leibniz sign is the degree of the outer map. -/
theorem homD_comp (m n : ℤ) (g : N →L[ℂ] P) (f : M →L[ℂ] N) :
    X.homD Z (m + n) (g.comp f) =
      (Y.homD Z m g).comp f + (-1 : ℂ) ^ m • g.comp (X.homD Y n f) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [homD_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    map_sub, map_smul, smul_sub, smul_smul, sign_add]
  abel

end Connection

namespace ClosedRetract

variable {M' N' : Type*}
  [AddCommGroup M'] [Module ℂ M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [TopologicalSpace N']
  [IsTopologicalAddGroup N'] [ContinuousConstSMul ℂ N']
  {X : Connection D M} {X' : Connection D M'} {Y : Connection D N} {Y' : Connection D N'}
  (s : ClosedRetract X X') (t : ClosedRetract Y Y')

theorem incl_mem : s.incl ∈ X.hom X' 0 := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    rw [add_zero]
    exact s.incl_grade i x hx
  · intro i a _ x
    rw [zero_mul, zpow_zero, one_smul, s.incl_act]

theorem retr_mem : s.retr ∈ X'.hom X 0 := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    rw [add_zero]
    exact s.retr_grade i x hx
  · intro i a _ x
    rw [zero_mul, zpow_zero, one_smul, s.retr_act]

theorem homD_incl : X.homD X' 0 s.incl = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [zero_apply, Connection.homD_apply, s.incl_chain, zpow_zero, one_smul, sub_self]

theorem homD_retr : X'.homD X 0 s.retr = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [zero_apply, Connection.homD_apply, s.retr_chain, zpow_zero, one_smul, sub_self]

/-- The inclusion on Hom is `f ↦ i_Y ∘ f ∘ p_X`. -/
def insert : (M →L[ℂ] N) →L[ℂ] (M' →L[ℂ] N') :=
  (t.incl.postcomp (σ := RingHom.id ℂ) M').comp (s.retr.precomp (τ := RingHom.id ℂ) N)

/-- The retraction on Hom is `f ↦ p_Y ∘ f ∘ i_X`. -/
def extract : (M' →L[ℂ] N') →L[ℂ] (M →L[ℂ] N) :=
  (t.retr.postcomp (σ := RingHom.id ℂ) M).comp (s.incl.precomp (τ := RingHom.id ℂ) N')

theorem insert_apply (f : M →L[ℂ] N) (x : M') :
    s.insert t f x = t.incl (f (s.retr x)) := rfl

theorem extract_apply (f : M' →L[ℂ] N') (x : M) :
    s.extract t f x = t.retr (f (s.incl x)) := rfl

theorem extract_insert (f : M →L[ℂ] N) : s.extract t (s.insert t f) = f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [extract_apply, insert_apply, s.split, t.split]

theorem insert_mem {n : ℤ} {f : M →L[ℂ] N} (hf : f ∈ X.hom Y n) :
    s.insert t f ∈ X'.hom Y' n := by
  change t.incl.comp (f.comp s.retr) ∈ X'.hom Y' n
  simpa only [zero_add, add_zero] using
    X'.hom_comp Y Y' t.incl_mem (X'.hom_comp X Y hf s.retr_mem)

theorem extract_mem {n : ℤ} {f : M' →L[ℂ] N'} (hf : f ∈ X'.hom Y' n) :
    s.extract t f ∈ X.hom Y n := by
  change t.retr.comp (f.comp s.incl) ∈ X.hom Y n
  simpa only [zero_add, add_zero] using
    X.hom_comp Y' Y t.retr_mem (X.hom_comp X' Y' hf s.incl_mem)

theorem homD_insert (n : ℤ) (f : M →L[ℂ] N) :
    X'.homD Y' n (s.insert t f) = s.insert t (X.homD Y n f) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Connection.homD_apply, insert_apply, t.incl_chain, s.retr_chain, map_sub, map_smul]

theorem homD_extract (n : ℤ) (f : M' →L[ℂ] N') :
    X.homD Y n (s.extract t f) = s.extract t (X'.homD Y' n f) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Connection.homD_apply, extract_apply, t.retr_chain, s.incl_chain, map_sub, map_smul]

def homIncl (n : ℤ) : X.hom Y n →L[ℂ] X'.hom Y' n :=
  ((s.insert t).domRestrict (X.hom Y n)).codRestrict (X'.hom Y' n)
    fun f ↦ s.insert_mem t f.property

def homRetr (n : ℤ) : X'.hom Y' n →L[ℂ] X.hom Y n :=
  ((s.extract t).domRestrict (X'.hom Y' n)).codRestrict (X.hom Y n)
    fun f ↦ s.extract_mem t f.property

theorem hom_split (n : ℤ) (f : X.hom Y n) : s.homRetr t n (s.homIncl t n f) = f :=
  Subtype.ext (s.extract_insert t f.val)

theorem homIncl_chain (n : ℤ) (f : X.hom Y n) :
    X'.differential Y' n (s.homIncl t n f) = s.homIncl t (n + 1) (X.differential Y n f) :=
  Subtype.ext (s.homD_insert t n f.val)

theorem homRetr_chain (n : ℤ) (f : X'.hom Y' n) :
    X.differential Y n (s.homRetr t n f) = s.homRetr t (n + 1) (X'.differential Y' n f) :=
  Subtype.ext (s.homD_extract t n f.val)

end ClosedRetract
end HomDescent.Curved
