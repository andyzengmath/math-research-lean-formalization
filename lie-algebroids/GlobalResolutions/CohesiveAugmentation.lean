module

public import GlobalResolutions.CohesiveBase

/-!
# The augmentation of a connected dg algebra

Let `𝓑` be a commutative dg algebra without elements of negative degree, and let `f` be an
isomorphism from the algebra `A` to the part of degree zero of `𝓑`
(`HolFol.Cdga.Functions.IsConnected`). For example, `𝓑` is the Chevalley–Eilenberg algebra of a Lie
algebroid over a manifold, or of an `L∞`-algebroid `𝔤` such that `𝔤[1]` lies in negative degrees,
and `A` is the algebra of the smooth functions.

* `HolFol.Cdga.positive` is the span `B^{>0}` of the homogeneous elements of positive degree. It is
  an ideal which contains the values of the differential.
* `HolFol.Cdga.Functions.IsConnected.augmentation` is the homomorphism of algebras `ε : B → A` which
  sends an element to its component of degree zero. Its kernel is `B^{>0}`, and `ε ∘ d = 0`.
-/

@[expose] public section

noncomputable section

open HolFol GlobalResolutions.Kernel.Balanced

namespace HolFol

variable {A B B' : Type*} [CommRing A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [Ring B'] [Algebra ℝ B']
  {𝓑 : Cdga ℝ B} {𝓑' : Cdga ℝ B'}

/-! ### Elements of positive degree -/

namespace Cdga

/-- The span `B^{>0}` of the homogeneous elements of positive degree. -/
def positive (𝓑 : Cdga ℝ B) : Submodule ℝ B := ⨆ (n : ℤ) (_ : 0 < n), 𝓑.gr n

theorem mem_positive {n : ℤ} (hn : 0 < n) {b : B} (hb : b ∈ 𝓑.gr n) : b ∈ 𝓑.positive :=
  Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn hb)

/-- A subspace contains `B^{>0}` if it contains the homogeneous elements of positive degree. -/
theorem positive_le {S : Submodule ℝ B} :
    𝓑.positive ≤ S ↔ ∀ n : ℤ, 0 < n → ∀ b ∈ 𝓑.gr n, b ∈ S :=
  iSup₂_le_iff

/-- If `𝓑` has no elements of negative degree, then `B^{>0}` is an ideal. -/
theorem IsNonneg.mul_mem_positive (h : 𝓑.IsNonneg) {b : B} (hb : b ∈ 𝓑.positive) (c : B) :
    b * c ∈ 𝓑.positive := by
  refine (positive_le (S := 𝓑.positive.comap (LinearMap.mulRight ℝ c))).2 (fun n hn b hb => ?_) hb
  change b * c ∈ 𝓑.positive
  induction c using 𝓑.ringGrade.grade.induction with
  | add u v hu hv => rw [mul_add]; exact add_mem hu hv
  | hom m c hc =>
    change c ∈ 𝓑.gr m at hc
    by_cases hm : m < 0
    · rw [h m hm, Submodule.mem_bot] at hc
      rw [hc, mul_zero]
      exact zero_mem _
    · exact mem_positive (by omega) (SetLike.GradedMul.mul_mem hb hc)

theorem IsNonneg.mul_mem_positive_left (h : 𝓑.IsNonneg) (b : B) {c : B} (hc : c ∈ 𝓑.positive) :
    b * c ∈ 𝓑.positive := by
  refine (positive_le (S := 𝓑.positive.comap (LinearMap.mulLeft ℝ b))).2 (fun n hn c hc => ?_) hc
  change b * c ∈ 𝓑.positive
  induction b using 𝓑.ringGrade.grade.induction with
  | add u v hu hv => rw [add_mul]; exact add_mem hu hv
  | hom m b hb =>
    change b ∈ 𝓑.gr m at hb
    rw [𝓑.gradedComm hb hc]
    exact zsmul_mem (h.mul_mem_positive (mem_positive hn hc) b) _

/-- If `𝓑` has no elements of negative degree, then the values of the differential have positive
degree. -/
theorem IsNonneg.d_mem_positive (h : 𝓑.IsNonneg) (b : B) : 𝓑.d b ∈ 𝓑.positive := by
  induction b using 𝓑.ringGrade.grade.induction with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | hom m b hb =>
    change b ∈ 𝓑.gr m at hb
    by_cases hm : m < 0
    · rw [h m hm, Submodule.mem_bot] at hb
      rw [hb, map_zero]
      exact zero_mem _
    · exact mem_positive (by omega) (𝓑.d_mem hb)

end Cdga

/-- A homomorphism of commutative dg algebras preserves the elements of positive degree. -/
theorem CdgaHom.map_mem_positive (φ : CdgaHom 𝓑 𝓑') {b : B} (hb : b ∈ 𝓑.positive) :
    φ.toAlgHom b ∈ 𝓑'.positive :=
  (Cdga.positive_le (S := 𝓑'.positive.comap φ.toAlgHom.toLinearMap)).2
    (fun _ hn _ hb => Cdga.mem_positive hn (φ.map_mem hb)) hb

/-! ### The augmentation -/

namespace Cdga.Functions.IsConnected

variable {f : 𝓑.Functions A} (hf : f.IsConnected) {f' : 𝓑'.Functions A} (hf' : f'.IsConnected)

/-- The functions are isomorphic to the elements of degree zero. -/
def equiv : A ≃ₗ[ℝ] 𝓑.gr 0 :=
  LinearEquiv.ofBijective (f.toAlgHom.toLinearMap.codRestrict (𝓑.gr 0) f.map_mem)
    ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), fun b =>
      (hf.exists_eq b b.2).imp fun _ h => Subtype.ext h⟩

/-- The function `ε b` which is the component of degree zero of `b`. -/
def augmentationLinear : B →ₗ[ℝ] A :=
  hf.equiv.symm.toLinearMap ∘ₗ DirectSum.component ℝ ℤ (fun i => 𝓑.gr i) 0 ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝓑.gr).toLinearMap

theorem map_augmentationLinear (b : B) :
    f.toAlgHom (hf.augmentationLinear b) = DirectSum.decompose 𝓑.gr b 0 :=
  congrArg Subtype.val (hf.equiv.apply_symm_apply (DirectSum.decompose 𝓑.gr b 0))

theorem augmentationLinear_of_mem {n : ℤ} (hn : n ≠ 0) {b : B} (hb : b ∈ 𝓑.gr n) :
    hf.augmentationLinear b = 0 := by
  apply hf.injective
  rw [hf.map_augmentationLinear, DirectSum.decompose_of_mem_ne 𝓑.gr hb hn, map_zero]

theorem map_augmentationLinear_of_mem_zero {b : B} (hb : b ∈ 𝓑.gr 0) :
    f.toAlgHom (hf.augmentationLinear b) = b := by
  rw [hf.map_augmentationLinear, DirectSum.decompose_of_mem_same 𝓑.gr hb]

/-- The homomorphism of algebras `ε : B → A` which sends `b` to the function which is the component
of degree zero of `b`. -/
def augmentation : B →ₐ[ℝ] A :=
  AlgHom.ofLinearMap hf.augmentationLinear
    (hf.injective (by
      rw [hf.map_augmentationLinear_of_mem_zero (SetLike.GradedOne.one_mem (A := 𝓑.gr)),
        map_one f.toAlgHom]))
    (fun a b => by
      induction a using 𝓑.ringGrade.grade.induction with
      | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
      | hom i a ha =>
        induction b using 𝓑.ringGrade.grade.induction with
        | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
        | hom j b hb =>
          change a ∈ 𝓑.gr i at ha
          change b ∈ 𝓑.gr j at hb
          have hab : a * b ∈ 𝓑.gr (i + j) := SetLike.GradedMul.mul_mem ha hb
          rcases lt_trichotomy i 0 with hi | rfl | hi
          · rw [hf.isNonneg i hi, Submodule.mem_bot] at ha
            rw [ha, zero_mul, map_zero, zero_mul]
          · rcases eq_or_ne j 0 with rfl | hj
            · apply hf.injective
              rw [hf.map_augmentationLinear_of_mem_zero hab, map_mul f.toAlgHom,
                hf.map_augmentationLinear_of_mem_zero ha,
                hf.map_augmentationLinear_of_mem_zero hb]
            · rw [hf.augmentationLinear_of_mem (by omega) hab,
                hf.augmentationLinear_of_mem hj hb, mul_zero]
          · rcases lt_or_ge j 0 with hj | hj
            · rw [hf.isNonneg j hj, Submodule.mem_bot] at hb
              rw [hb, mul_zero, map_zero, mul_zero]
            · rw [hf.augmentationLinear_of_mem (by omega) hab,
                hf.augmentationLinear_of_mem hi.ne' ha, zero_mul])

theorem augmentation_of_mem {n : ℤ} (hn : n ≠ 0) {b : B} (hb : b ∈ 𝓑.gr n) :
    hf.augmentation b = 0 := hf.augmentationLinear_of_mem hn hb

theorem map_augmentation_of_mem_zero {b : B} (hb : b ∈ 𝓑.gr 0) :
    f.toAlgHom (hf.augmentation b) = b := hf.map_augmentationLinear_of_mem_zero hb

theorem augmentation_functions (a : A) : hf.augmentation (f.toAlgHom a) = a :=
  hf.injective (hf.map_augmentation_of_mem_zero (f.map_mem a))

/-- The augmentation vanishes on elements of positive degree. -/
theorem augmentation_of_mem_positive {b : B} (hb : b ∈ 𝓑.positive) : hf.augmentation b = 0 :=
  (Cdga.positive_le (S := LinearMap.ker hf.augmentation.toLinearMap)).2
    (fun _ hn _ hb => hf.augmentation_of_mem hn.ne' hb) hb

/-- An element of `𝓑` differs from its component of degree zero by elements of positive degree. -/
theorem sub_augmentation_mem (b : B) : b - f.toAlgHom (hf.augmentation b) ∈ 𝓑.positive := by
  induction b using 𝓑.ringGrade.grade.induction with
  | add u v hu hv =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hu hv
  | hom n b hb =>
    change b ∈ 𝓑.gr n at hb
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hf.isNonneg n hn, Submodule.mem_bot] at hb
      rw [hb, map_zero, map_zero, sub_zero]
      exact zero_mem _
    · rw [hf.map_augmentation_of_mem_zero hb, sub_self]
      exact zero_mem _
    · rw [hf.augmentation_of_mem hn.ne' hb, map_zero, sub_zero]
      exact Cdga.mem_positive hn hb

/-- The kernel of the augmentation is the span of the elements of positive degree. -/
theorem augmentation_eq_zero_iff {b : B} : hf.augmentation b = 0 ↔ b ∈ 𝓑.positive := by
  refine ⟨fun h => ?_, hf.augmentation_of_mem_positive⟩
  have hb := hf.sub_augmentation_mem b
  rwa [h, map_zero, sub_zero] at hb

/-- The augmentation is a homomorphism of dg algebras to `A` with the differential zero. -/
theorem augmentation_d (b : B) : hf.augmentation (𝓑.d b) = 0 :=
  hf.augmentation_of_mem_positive (hf.isNonneg.d_mem_positive b)

/-- The augmentation is compatible with homomorphisms which are the identity on functions. -/
theorem augmentation_map {φ : CdgaHom 𝓑 𝓑'} (hφ : φ.IsOver f f') (b : B) :
    hf'.augmentation (φ.toAlgHom b) = hf.augmentation b := by
  have h := congrArg hf'.augmentation (congrArg φ.toAlgHom
    (sub_add_cancel b (f.toAlgHom (hf.augmentation b))))
  rw [map_add φ.toAlgHom, map_add hf'.augmentation,
    hf'.augmentation_of_mem_positive (φ.map_mem_positive (hf.sub_augmentation_mem b)), zero_add,
    hφ, hf'.augmentation_functions] at h
  exact h.symm

end Cdga.Functions.IsConnected

end HolFol
