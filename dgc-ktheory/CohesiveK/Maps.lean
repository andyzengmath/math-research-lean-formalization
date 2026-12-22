module

public import CohesiveK.Heart

/-!
# Unit and forgetful homomorphisms for the cubic heart

The source generator is sent to the trivial connection. The other map is defined on
objects by the dimension of the underlying coefficient vector space. We first compute
both maps on the exact Grothendieck group itself. The last theorem transports the
calculation along any independently supplied comparison isomorphism.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Flat

open Function Module

universe u

variable (k : Type u) [Field k]

/-- The unit selects the line with zero connection. -/
def fromUnit : ℤ →+ K₀ k := zmultiplesHom _ (cls (line k false))

/-- Class of the underlying vector space, with the target identified by dimension. -/
def forget : K₀ k →+ ℤ :=
  (relations k).descend (fun A ↦ (finrank k A.V : ℤ))
    (fun _ _ _ h ↦ by
      change ShortExact _ _ _ at h
      simp [h.dim])
    (fun _ h ↦ False.elim h)

@[simp] theorem forget_cls (A : Flat k) : forget k (cls A) = (finrank k A.V : ℤ) :=
  (relations k).descend_cls _ _ _ A

@[simp] theorem forget_line (b : Bool) : forget k (cls (line k b)) = 1 := by
  rw [forget_cls]
  change (finrank k k : ℤ) = 1
  simp

theorem unit_coords (n : ℤ) : kZeroEquiv k (fromUnit k n) = (n, 0) := by
  change multiplicities k (n • cls (line k false)) = _
  rw [map_zsmul, line_zero]
  simp

theorem forget_coords (z : K₀ k) :
    forget k z = (kZeroEquiv k z).1 + (kZeroEquiv k z).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (kZeroEquiv k).symm.surjective z
  rw [AddEquiv.apply_symm_apply]
  change forget k (a • cls (line k false) + b • cls (line k true)) = a + b
  rw [map_add, map_zsmul, map_zsmul, forget_line, forget_line]
  simp

theorem split : LeftInverse (forget k) (fromUnit k) := by
  intro n
  rw [forget_coords, unit_coords, add_zero]

theorem misses_line : cls (line k true) ∉ Set.range (fromUnit k) := by
  rintro ⟨n, hn⟩
  have h := unit_coords k n
  rw [hn] at h
  change multiplicities k (cls (line k true)) = _ at h
  rw [line_one] at h
  exact one_ne_zero (congrArg Prod.snd h)

/-- The virtual connection of rank zero which detects failure of injectivity. -/
def difference : K₀ k := cls (line k true) - cls (line k false)

theorem difference_coords : kZeroEquiv k (difference k) = (-1, 1) := by
  change multiplicities k (difference k) = _
  unfold difference
  rw [map_sub, line_one, line_zero]
  simp

theorem difference_ne_zero : difference k ≠ 0 := by
  intro h
  have e := difference_coords k
  rw [h, map_zero] at e
  exact zero_ne_one (congrArg Prod.snd e)

/-- Every class has unique coordinates in the trivial line and the rank-zero difference. -/
theorem decompose (z : K₀ k) :
    z = fromUnit k (forget k z) + (kZeroEquiv k z).2 • difference k := by
  apply (kZeroEquiv k).injective
  rw [map_add, map_zsmul, unit_coords, difference_coords, forget_coords]
  ext <;> simp

theorem kernel (z : K₀ k) : forget k z = 0 ↔ ∃ n : ℤ, z = n • difference k := by
  constructor
  · intro h
    exact ⟨_, by simpa [h] using decompose k z⟩
  · rintro ⟨n, rfl⟩
    rw [map_zsmul, difference, map_sub, forget_line, forget_line, sub_self, smul_zero]

theorem failures : ¬ Surjective (fromUnit k) ∧ ¬ Injective (forget k) := by
  refine ⟨fun h ↦ misses_line k (h _), fun h ↦ difference_ne_zero k (h ?_)⟩
  rw [difference, map_sub, forget_line, forget_line, sub_self, map_zero]

/-- Even an abstract group isomorphism with ℤ is impossible. -/
theorem not_integer : ¬ Nonempty (ℤ ≃+ K₀ k) := by
  rintro ⟨e⟩
  have h := (e.trans (kZeroEquiv k)).toIntLinearEquiv.finrank_eq
  simp [finrank_prod] at h

/-- Use this with the comparison from Theorem II. Its hypotheses express the external
identification of the target and the compatibility of the two functors on object classes. -/
theorem transport {T : Type*} [AddCommGroup T] (e : K₀ k ≃+ T) (u : ℤ →+ T) (q : T →+ ℤ)
    (hu : u 1 = e (cls (line k false))) (hq : ∀ A, q (e (cls A)) = (finrank k A.V : ℤ)) :
    ∃ c : T ≃+ ℤ × ℤ, (∀ n, c (u n) = (n, 0)) ∧ (∀ z, q z = (c z).1 + (c z).2) ∧
      LeftInverse q u ∧ ¬ Surjective u ∧ ¬ Injective q := by
  have unit (n : ℤ) : u n = e (fromUnit k n) := by
    calc
      _ = n • u 1 := by simp [← map_zsmul]
      _ = _ := by rw [hu, ← map_zsmul]; rfl
  have coeff : q.comp e.toAddMonoidHom = forget k := by
    apply (relations k).hom_ext
    intro A
    exact (hq A).trans (forget_cls k A).symm
  have coeff' (z : K₀ k) : q (e z) = forget k z := DFunLike.congr_fun coeff z
  refine ⟨e.symm.trans (kZeroEquiv k), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [unit, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, unit_coords]
  · intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [coeff', AddEquiv.trans_apply, AddEquiv.symm_apply_apply, forget_coords]
  · intro n
    rw [unit, coeff', split k n]
  · intro h
    apply (failures k).1
    intro z
    obtain ⟨n, hn⟩ := h (e z)
    exact ⟨n, e.injective ((unit n).symm.trans hn)⟩
  · intro h
    apply (failures k).2
    intro v w eq
    exact e.injective (h ((coeff' v).trans (eq.trans (coeff' w).symm)))

end CohesiveK.Cubic.Flat
