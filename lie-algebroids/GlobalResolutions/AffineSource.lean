module

public import GlobalResolutions.AffineCE
public import GlobalResolutions.AffineSmoothCells
public import GlobalResolutions.AffineKan

@[expose] public section

/-!
# Affine source data

The differential of the boundary recovers d₂. The infinitesimal action
and the function part of the CE differential give the same anchor.
The last theorem collects the source construction of the two affine
integration chapters in the ordered simplex coordinates.
-/

open scoped Matrix Matrix.Norms.Operator ContDiff Simplicial

noncomputable section

namespace GlobalResolutions.Affine

/-- The boundary differentiates to the map of smooth sections in the resolution. -/
theorem boundary_d₂ (c : A) (m : Plane) :
    HasDerivAt (fun t : ℝ =>
      ((boundary m (t * c.1 m)).a, (boundary m (t * c.1 m)).b))
      (((d₂ c).1).1 m, ((d₂ c).2).1 m) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const (c.1 m)
  have hb : HasDerivAt (fun h => ((boundary m h).a, (boundary m h).b))
      (-m.2, m.1) (0 * c.1 m) := by simpa using boundary_tangent m
  change HasDerivAt _ (-m.2 * c.1 m, m.1 * c.1 m) _
  simpa only [Function.comp_def, one_mul, Prod.smul_mk, smul_eq_mul, mul_comm (c.1 m)]
    using hb.scomp 0 ht

/-- The first derivative of the affine action agrees with the section
anchor on every smooth test function. -/
theorem action_anchor (v : A × A) (f : A) (m : Plane) :
    HasDerivAt (fun t : ℝ =>
      f.1 (PosAff.coordinates.symm (t * v.1.1 m, t * v.2.1 m) • m))
      ((anchor v f).1 m) 0 := by
  let X := fun t : ℝ => Real.exp (t * v.1.1 m) * m.1 + t * v.2.1 m * m.2
  have dX : HasDerivAt X (m.1 * v.1.1 m + m.2 * v.2.1 m) 0 := by
    have ha := ((hasDerivAt_id' (0 : ℝ)).mul_const (v.1.1 m)).exp.mul_const m.1
    have hb := ((hasDerivAt_id' (0 : ℝ)).mul_const (v.2.1 m)).mul_const m.2
    simpa! only [X, Pi.add_def, zero_mul, Real.exp_zero, one_mul, mul_comm (v.1.1 m),
      mul_comm (v.2.1 m)] using ha.add hb
  have df : HasDerivAt (fun z => f.1 (z, m.2)) ((dx f).1 m) (X 0) := by
    simpa [X] using dx_apply f m
  change HasDerivAt (fun t => f.1 (X t, m.2))
    ((m.1 * v.1.1 m + m.2 * v.2.1 m) * (dx f).1 m) _
  rw [mul_comm]
  exact df.comp 0 dX

theorem Q_anchor (v : A × A) (f : A) :
    (Q (function f)).first.coeff 0 * v.1 + (Q (function f)).second.coeff 0 * v.2 =
      anchor v f := by
  change _ = (x * v.1 + y * v.2) * dx f
  simp [Q_def, function, partialX_C]
  ring

open RootData

/-- The affine source proposition in the common coordinates of both drafts. -/
theorem affine_source_data :
    (Function.Injective d₂ ∧ Function.Exact d₂ anchor ∧
      anchor.range = Submodule.span A {x • dx, y • dx}) ∧
    (∀ u : CE, Q (Q u) = 0) ∧
    (∀ m h, NormedSpace.exp (h • Z m) = (boundary m h).matrix) ∧
    IsScalarCrossedModule boundary ∧
    (∀ n, Function.Bijective (Duskin.simplexEquiv n)) ∧
    (∀ n (r : Fin (n+2)), Function.Surjective (Duskin.horn r) ∧
      ∃ (P : Coordinates r →L[ℝ] Horn.Space r) (J : Horn.Space r →L[ℝ] Coordinates r),
        Function.RightInverse J P ∧
        ∀ x, HasFDerivAt (DuskinHorn.chart (Horn.firstFace r) ∘ Duskin.horn r ∘
          (Duskin.chart r).symm) P x) ∧
    (∀ n (r : Fin (n+4)) (H : DuskinHorn r),
      ∃! S : Duskin (Fin (n+4)), S.horn r = H) ∧
    secondIsotropy 0 = ⊤ ∧
    (∀ m : Plane, m ≠ 0 → secondIsotropy m = ⊥) :=
  ⟨affine_resolution, Q_squared, exp_boundary, affine_crossed_module,
    fun n => (Duskin.simplexEquiv n).bijective, fun _ => Duskin.horn_submersion,
    fun _ _ => Duskin.higher_horn_unique, secondIsotropy_origin, fun _ => secondIsotropy_off_origin⟩

end GlobalResolutions.Affine
