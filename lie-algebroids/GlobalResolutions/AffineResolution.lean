module

public import GlobalResolutions.AffineFunctions
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The affine singular foliation

The target is the submodule of real derivations on the plane generated
by x ∂/∂x and y ∂/∂x. The syzygy and its uniqueness hold for sections on
the entire plane, including the coordinate axes.
-/

noncomputable section

namespace GlobalResolutions.Affine

theorem syzygy (a b : A) : x * b = y * a ↔ ∃! c : A, a = x * c ∧ b = y * c := by
  constructor
  · intro h
    have hz : axis a = 0 := by
      apply coordY_injective
      simpa only [map_mul, axis_x, axis_y, zero_mul, mul_zero] using (congrArg axis h).symm
    have ha : a = x * averageX (dx a) := by
      simpa only [hz, map_zero, sub_zero] using division a
    refine ⟨averageX (dx a), ⟨ha, x_injective ?_⟩, fun c hc =>
      x_injective (hc.1.symm.trans ha)⟩
    change x * b = x * (y * averageX (dx a))
    rw [h, ← mul_assoc, mul_comm x, mul_assoc, ← ha]
  · rintro ⟨c, ⟨ha, hb⟩, _⟩
    rw [ha, hb, mul_left_comm]

def d₂ : A →ₗ[A] A × A where
  toFun c := (-y * c, x * c)
  map_add' a b := by simp only [mul_add, Prod.mk_add_mk]
  map_smul' r c := by
    simp only [RingHom.id_apply, smul_eq_mul, Prod.smul_mk, mul_left_comm r]

def anchor : A × A →ₗ[A] Derivation ℝ A A where
  toFun u := (x * u.1 + y * u.2) • dx
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul, add_add_add_comm]
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
      mul_left_comm x r, mul_left_comm y r, ← mul_add, mul_smul]

theorem anchor_eq_zero (u : A × A) : anchor u = 0 ↔ x * u.1 + y * u.2 = 0 := by
  constructor
  · intro h
    have e := Derivation.congr_fun h x
    change (x * u.1 + y * u.2) * dx x = 0 at e
    rwa [dx_x, mul_one] at e
  · intro h
    change (x * u.1 + y * u.2) • dx = 0
    rw [h, zero_smul]

/-- The augmented two-term free resolution in the affine source data. -/
theorem affine_resolution :
    Function.Injective d₂ ∧ Function.Exact d₂ anchor ∧
    anchor.range = Submodule.span A {x • dx, y • dx} := by
  refine ⟨fun _ _ h => x_injective (congrArg Prod.snd h), ?_, ?_⟩
  · intro u
    rw [anchor_eq_zero]
    constructor
    · intro hu
      have h : x * (-u.1) = y * u.2 := by
        calc
          x * (-u.1) = -(x * u.1) := mul_neg x u.1
          _ = y * u.2 := neg_eq_of_add_eq_zero_right hu
      obtain ⟨c, ⟨hb, ha⟩, _⟩ := (syzygy u.2 (-u.1)).mp h
      refine ⟨c, Prod.ext ?_ hb.symm⟩
      change -y * c = u.1
      exact (neg_mul y c).trans (by rw [← ha, neg_neg])
    · rintro ⟨c, rfl⟩
      change x * (-y * c) + y * (x * c) = 0
      ring
  · ext v
    rw [LinearMap.mem_range, Submodule.mem_span_pair]
    have he (a b : A) : anchor (a, b) = a • (x • dx) + b • (y • dx) := by
      change (x * a + y * b) • dx = _
      rw [add_smul, mul_comm x, mul_comm y, mul_smul, mul_smul]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, (he a b).symm⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), he a b⟩

end GlobalResolutions.Affine
