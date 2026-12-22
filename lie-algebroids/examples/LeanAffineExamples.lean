import GlobalResolutions
import Mathlib.Tactic.Ring

/-!
# Tests of the chart and affine scalar calculations

Run from the Lean companion after building it.
`lake env lean examples/LeanAffineExamples.lean`

The cycle in degree 2(n + 1) has scalar coefficient v η^(n + 1) and
exterior coefficient (∂v/∂x) η^n. The tests use its actual product and
check exactness by evaluation at the singular origin.
-/

open Polynomial
open GlobalResolutions.Smooth
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

theorem derivation_on_point {J : Type} (Q : Derivation ℝ (chart (Set.univ : Set (Fin 0 → ℝ)))
    (J → chart (Set.univ : Set (Fin 0 → ℝ)))) (p : (Set.univ : Set (Fin 0 → ℝ)))
    (f : (Fin 0 → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f Set.univ) (j : J) :
    (Q (onChart f hf) j).1 p = 0 := by
  rw [body_anchor isOpen_univ]
  simp

theorem syzygy_at_origin (v : A × A) (hv : anchor v = 0) : v.1.1 (0, 0) = 0 ∧ v.2.1 (0, 0) = 0 := by
  obtain ⟨c, rfl⟩ := (affine_resolution.2.1 v).mp hv
  change -(0 : ℝ) * _ = 0 ∧ (0 : ℝ) * _ = 0
  simp

theorem exact_cochain_iff (b : CE) (hb : Q b = 0) :
    (∃ a, Q a = b) ↔ project b = 0 := boundary_iff (⟨b, hb⟩ : cycles)

theorem eta_class_pow_ne_zero (n : ℕ) : (Ideal.Quotient.mk boundaries (⟨η, Q_eta⟩ : cycles)) ^ n ≠ 0 := by
  intro h
  have hz := congrArg scalarCohomology h
  rw [map_pow, scalarCohomology_eta, ← map_pow, map_zero, Ideal.Quotient.eq_zero_iff_mem,
    relation, Ideal.mem_span_singleton] at hz
  obtain ⟨p, hp⟩ := hz
  have ht := congrArg (fun g : Line[X] => (Polynomial.eval 1 g).1 0) hp
  rw [eval_pow, eval_X, one_pow, eval_mul, eval_mul, eval_C, eval_X, mul_one] at ht
  change (1 : ℝ) = 0 * _ at ht
  exact one_ne_zero (ht.trans (zero_mul _))

theorem partialX_X_pow (n : ℕ) : partialX (X ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, partialX_mul, ih, partialX_X, mul_zero, mul_zero, add_zero]

theorem coordY_dvd_iff (p : Line) : coordY ∣ p ↔ p.1 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact zero_mul (g.1 0)
  · intro h
    let g : Line := ⟨fun t => mean (fun u => fderiv ℝ p.1 u 1) 0 (t • (1 : ℝ)),
      smooth_mean (smooth_direction (smooth p) _) contDiff_const
        (contDiff_id.smul contDiff_const)⟩
    refine ⟨g, Subtype.ext ?_⟩
    funext t
    have e := sub_eq_mul_mean (smooth p) 0 1 t
    rw [smul_eq_mul, mul_one, zero_add, h, sub_zero] at e
    change p.1 t = t * mean (fun u => fderiv ℝ p.1 u 1) 0 (t • (1 : ℝ))
    simpa only [smul_eq_mul, mul_one] using e

theorem positive_term_zero_iff (p : Line) (n : ℕ) :
    Ideal.Quotient.mk relation (C p * X ^ (n + 1)) = 0 ↔ p.1 0 = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, relation, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    have h := congrArg (fun q : Line[X] => (Polynomial.eval 1 q).1 0) hw
    rw [eval_mul, eval_pow, eval_X, one_pow, mul_one, eval_C, eval_mul, eval_mul,
      eval_C, eval_X, mul_one] at h
    exact h.trans (zero_mul _)
  · intro h
    obtain ⟨g, rfl⟩ := (coordY_dvd_iff p).mpr h
    exact ⟨C g * X ^ n, by
      rw [map_mul, pow_succ]
      ring⟩

theorem constant_classes_eq_iff (p q : Line) :
    Ideal.Quotient.mk relation (C p) = Ideal.Quotient.mk relation (C q) ↔ p = q := by
  refine ⟨fun h => ?_, fun h => congrArg _ (congrArg _ h)⟩
  rw [Ideal.Quotient.eq, relation, Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have h0 := congrArg (fun g : Line[X] => Polynomial.eval 0 g) hr
  rwa [eval_sub, eval_C, eval_C, eval_mul, eval_mul, eval_X, mul_zero,
    zero_mul, sub_eq_zero] at h0

/-- The cycle associated to v in positive even degree 2(n + 1). -/
def evenCycle (v : A) (n : ℕ) : cycles := by
  refine ⟨⟨C v * X ^ (n + 1), 0, 0, C (dx v) * X ^ n⟩, (closed_iff _).mpr ?_⟩
  change C x * 0 = C y * 0 ∧
    partialX (C v * X ^ (n + 1)) = X * (C (dx v) * X ^ n)
  constructor
  · rw [mul_zero, mul_zero]
  · rw [partialX_mul, partialX_X_pow, partialX_C, pow_succ]
    ring

theorem evenCycle_boundary_iff (v : A) (n : ℕ) :
    evenCycle v n ∈ boundaries ↔ v.1 (0, 0) = 0 := by
  rw [boundary_iff, project_apply]
  change Ideal.Quotient.mk relation (restrictY (C v * X ^ (n+1))) = 0 ↔ _
  rw [map_mul, restrictY_C, map_pow, restrictY_X]
  exact positive_term_zero_iff (axis v) n

theorem evenCycle_mul (v w : A) (m n : ℕ) :
    evenCycle v m * evenCycle w n =
      evenCycle (v * w) (m + n + 1) := by
  apply Subtype.ext
  change (evenCycle v m).1 * (evenCycle w n).1 = _
  rw [Exterior.mul_def]
  simp only [evenCycle, Exterior.mk.injEq, map_mul, Derivation.leibniz,
    smul_eq_mul, map_add, pow_add, pow_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

end GlobalResolutions.Affine

#print axioms GlobalResolutions.Affine.derivation_on_point
#print axioms GlobalResolutions.Affine.syzygy_at_origin
#print axioms GlobalResolutions.Affine.exact_cochain_iff
#print axioms GlobalResolutions.Affine.eta_class_pow_ne_zero
#print axioms GlobalResolutions.Affine.partialX_X_pow
#print axioms GlobalResolutions.Affine.coordY_dvd_iff
#print axioms GlobalResolutions.Affine.positive_term_zero_iff
#print axioms GlobalResolutions.Affine.constant_classes_eq_iff
#print axioms GlobalResolutions.Affine.evenCycle
#print axioms GlobalResolutions.Affine.evenCycle_boundary_iff
#print axioms GlobalResolutions.Affine.evenCycle_mul
