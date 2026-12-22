module

public import Submersion.PowerIdeal.Graded.Lower

/-!
# The original four generators in all dimensions of Theorem I

Extend the base generators using the first three coordinates and the
joint relation using the first fiber coordinate. Restriction gives back
the very same polynomial-region obstruction.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

variable {m r : ℕ}

def firstThree (hm : 3 ≤ m) (x : Coord m) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦ x (i.castLE hm))

theorem smooth_three (hm : 3 ≤ m) : ContDiff ℝ ∞ (firstThree hm) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ _ (i.castLE hm))

def includeThree (m : ℕ) (x : Space) (i : Fin m) : ℝ :=
  if h : i.val < 3 then x ⟨i.val,h⟩ else 0

theorem smooth_include (m : ℕ) : ContDiff ℝ ∞ (includeThree m) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i.val < 3
  · simp only [includeThree, h, ↓reduceDIte]
    exact (EuclideanSpace.proj ⟨i.val,h⟩ : Space →L[ℝ] ℝ).contDiff
  · simp only [includeThree, h, ↓reduceDIte]
    exact contDiff_const

theorem section_three (hm : 3 ≤ m) (x : Space) :
    firstThree hm (includeThree m x) = x := by
  refine PiLp.ext fun i ↦ ?_
  change includeThree m x (i.castLE hm) = x i
  exact dite_eq_left i.isLt

def extendedRow (hm : 3 ≤ m) : Fin 4 → Smooth (Coord m) :=
  (pull (firstThree hm) (smooth_three hm)) ∘ row

theorem extended_relation (hm : 3 ≤ m) (hr : 1 ≤ r) :
    ∃ b : Fin 4 → Smooth (Coord m × Coord r),
      (∑ i, projection (Coord m) (Coord r) (extendedRow hm i) * b i) = 0 ∧
      ¬ Factors (projection (Coord m) (Coord r)) (extendedRow hm) b := by
  obtain ⟨u,h,_⟩ := unbounded_syzygies
  let j : Fin r := ⟨0, hr⟩
  let R (x : Coord m × Coord r) := (firstThree hm x.1, x.2 j)
  let I (z : Space × ℝ) : Coord m × Coord r := (includeThree m z.1, fun _ ↦ z.2)
  have sr : ContDiff ℝ ∞ R :=
    ((smooth_three hm).comp contDiff_fst).prodMk ((contDiff_apply ℝ _ j).comp contDiff_snd)
  have si : ContDiff ℝ ∞ I := ((smooth_include m).comp contDiff_fst).prodMk
    (contDiff_pi.mpr (fun _ ↦ contDiff_snd))
  let F := pull (firstThree hm) (smooth_three hm)
  let G := pull R sr
  let P := pull (includeThree m) (smooth_include m)
  let Q := pull I si
  have left (a : Ring) : P (F a) = a :=
    Subtype.ext (funext fun x ↦ congrArg a.val (section_three hm x))
  have right (b : Smooth (Space × ℝ)) : Q (G b) = b := by
    apply Subtype.ext
    funext z
    exact congrArg b.val (show R (I z) = z from Prod.ext (section_three hm z.1) rfl)
  have up (a : Ring) : G (projection Space ℝ a) = projection (Coord m) (Coord r) (F a) := rfl
  refine ⟨G ∘ family u, ?_, fun bad ↦ family_obstructed u h ?_⟩
  · change ∑ i, projection _ _ (F (row i)) * G (family u i) = 0
    simpa only [map_sum, map_mul, up, map_zero] using congrArg G (family_relation u h)
  · change Factors _ (F ∘ row) (G ∘ family u) at bad
    simpa only [Function.comp_def, left, right] using
      bad.map (ψ := projection Space ℝ) P Q (fun _ ↦ rfl)

/-- Nonzero first Tor for the four actual extended generators. -/
theorem extended_tor (hm : 3 ≤ m) (hr : 1 ≤ r) :
    Nontrivial (quotientTor (projection (Coord m) (Coord r)) (rowIdeal (extendedRow hm))) := by
  let φ := projection (Coord m) (Coord r)
  let _ := φ.toAlgebra
  obtain ⟨b, rel, bad⟩ := extended_relation hm hr
  have nonzero := mt (rowTensor_eq_zero_iff φ (extendedRow hm) b).mp bad
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  intro h
  apply nonzero
  apply tensor_injective_of_tor_zero (rowIdeal (extendedRow hm)) (Smooth (Coord m × Coord r)) h
  apply (TensorProduct.lid (Smooth (Coord m)) (Smooth (Coord m × Coord r))).injective
  rw [map_zero, map_zero]
  exact (multiply_rowTensor _ _ _).trans rel

end Submersion.PowerIdeal.Graded
