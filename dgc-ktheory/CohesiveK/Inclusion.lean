module

public import CohesiveK.Generation
public import CohesiveK.Grading
public import CohesiveK.Maps
public import CohesiveK.Trace

/-!
# The stalk isomorphism for the cubic algebra

Signed traces recover the dimension and the multiplicity of the one-line on degree-zero
objects. In characteristic zero this detects every integral virtual class of the heart.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k]

theorem detect_stalk (A : Flat k) :
    detect k (cls (stalk 0 A)) = ((finrank k A.V : k), (finrank k A.X.range : k)) := by
  rw [detect_cls]
  simp only [character, stalk, zpow_zero, one_smul, LinearMap.id_comp,
    trace_id, A.flat.isProj_range.trace]

theorem detect_inclusion (z : Flat.K₀ k) :
    detect k (inclusion k z) =
      ((Flat.forget k z : k), ((Flat.kZeroEquiv k z).2 : k)) := by
  let snd : Flat.K₀ k →+ ℤ := (AddMonoidHom.snd ℤ ℤ).comp (Flat.multiplicities k)
  let pair := (Flat.forget k).prod snd
  let cast := (Int.castAddHom k).prodMap (Int.castAddHom k)
  have h : (detect k).comp (inclusion k) = cast.comp pair := by
    apply (Flat.relations k).hom_ext
    intro A
    change detect k (inclusion k (Flat.cls A)) =
      ((Flat.forget k (Flat.cls A) : k), ((Flat.multiplicities k (Flat.cls A)).2 : k))
    rw [inclusion_cls, detect_stalk, Flat.forget_cls, Flat.multiplicities_cls]
    simp
  exact DFunLike.congr_fun h z

theorem sign_decomposition (A : Twist k) :
    A.sign = ∑ i ∈ A.support, (-1 : k) ^ i • A.proj i := by
  apply A.on_pieces
  intro j v hv
  rw [A.sign_on _ _ hv, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, A.proj_on _ j _ hv, smul_ite, smul_zero, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hj
    rw [A.bounded j hj, Submodule.mem_bot] at hv
    rw [hv, smul_zero]

/-- The Euler characteristic of the underlying graded coefficient complex. -/
def euler (A : Twist k) : ℤ :=
  ∑ i ∈ A.support, if Even i then (finrank k (A.piece i) : ℤ) else -(finrank k (A.piece i) : ℤ)

theorem cast_euler (A : Twist k) : (A.euler : k) = A.character.1 := by
  change (A.euler : k) = trace k A.V A.sign
  rw [euler, Int.cast_sum, A.sign_decomposition, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, (A.projection i).trace, neg_one_zpow_eq_ite]
  split <;> simp

variable (k) [CharZero k]

theorem inclusion_injective : Injective (inclusion k) := by
  intro z w h
  have e := congrArg (detect k) h
  rw [detect_inclusion, detect_inclusion, Flat.forget_coords, Flat.forget_coords] at e
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  have last := Int.cast_injective (α := k) h₂
  have total := Int.cast_injective (α := k) h₁
  rw [last] at total
  exact (Flat.kZeroEquiv k).injective (Prod.ext (add_right_cancel total) last)

/-- The inclusion of the heart induces an isomorphism on the two relation quotients. -/
def heartEquiv : Flat.K₀ k ≃+ K₀ k :=
  AddEquiv.ofBijective (inclusion k) ⟨inclusion_injective k, inclusion_surjective k⟩

/-- Integral coordinates in the ordered basis of the two lines. -/
def coordinates : K₀ k ≃+ ℤ × ℤ := (heartEquiv k).symm.trans (Flat.kZeroEquiv k)

@[simp] theorem coordinates_inclusion (v : Flat.K₀ k) :
    coordinates k (inclusion k v) = Flat.kZeroEquiv k v := by
  change Flat.kZeroEquiv k ((heartEquiv k).symm (heartEquiv k v)) = _
  rw [AddEquiv.symm_apply_apply]

/-- The two scalar traces have an integral lift for every bounded twist. -/
theorem integral_character (A : Twist k) :
    A.character = ((((coordinates k (cls A)).1 + (coordinates k (cls A)).2 : ℤ) : k),
      ((coordinates k (cls A)).2 : k)) := by
  rw [← detect_cls]
  obtain ⟨v, hv⟩ := inclusion_surjective k (cls A)
  rw [← hv, coordinates_inclusion, detect_inclusion, Flat.forget_coords]

/-- The unit sends 1 to the ordinary differential on A. -/
def fromUnit (k : Type u) [Field k] : ℤ →+ K₀ k := (inclusion k).comp (Flat.fromUnit k)

/-- The coefficient map is defined before choosing coordinates, by Euler characteristic. -/
def coefficient : K₀ k →+ ℤ :=
  (relations k).descend euler
    (fun A B C h ↦ by
      apply Int.cast_injective (α := k)
      rw [Int.cast_add, cast_euler, cast_euler, cast_euler]
      exact congrArg Prod.fst (ShortExact.character_add h))
    (fun A h ↦ by
      apply Int.cast_injective (α := k)
      rw [cast_euler, Int.cast_zero]
      exact congrArg Prod.fst (Acyclic.character_zero h))

@[simp] theorem coefficient_cls (A : Twist k) : coefficient k (cls A) = A.euler :=
  (relations k).descend_cls _ _ _ A

theorem unit_coords (n : ℤ) : coordinates k (fromUnit k n) = (n, 0) := by
  rw [fromUnit, AddMonoidHom.comp_apply, coordinates_inclusion, Flat.unit_coords]

theorem coefficient_on_inclusion (v : Flat.K₀ k) :
    coefficient k (inclusion k v) = Flat.forget k v := by
  have h : (coefficient k).comp (inclusion k) = Flat.forget k := by
    apply (Flat.relations k).hom_ext
    intro A
    change coefficient k (inclusion k (Flat.cls A)) = Flat.forget k (Flat.cls A)
    rw [inclusion_cls, coefficient_cls, Flat.forget_cls]
    apply Int.cast_injective (α := k)
    rw [cast_euler, ← detect_cls, detect_stalk]
    simp
  exact DFunLike.congr_fun h v

theorem coefficient_coords (z : K₀ k) :
    coefficient k z = (coordinates k z).1 + (coordinates k z).2 := by
  obtain ⟨v, rfl⟩ := inclusion_surjective k z
  rw [coefficient_on_inclusion, coordinates_inclusion, Flat.forget_coords]

/-- The two canonical maps still fail on the presentation for bounded twists. -/
theorem failures : LeftInverse (coefficient k) (fromUnit k) ∧
    ¬ Surjective (fromUnit k) ∧ ¬ Injective (coefficient k) := by
  obtain ⟨_, _, _, h⟩ :=
    Flat.transport k (heartEquiv k) (fromUnit k) (coefficient k)
      (by
        change inclusion k (Flat.fromUnit k 1) = inclusion k (Flat.cls (Flat.line k false))
        simp [Flat.fromUnit])
      (fun A ↦ (coefficient_on_inclusion k _).trans (Flat.forget_cls k A))
  exact h

end CohesiveK.Cubic.Twist
