module

public import GlobalResolutions.MCScalarValues
public import GlobalResolutions.ScalarFamilyFunctions

@[expose] public section

/-!
# Values of scalar functions and relative one-forms

Restrict first to the chosen parameter. The resulting point and
covector evaluations detect equality in their respective degrees.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {p : ℕ}

theorem ext_zero {a b : Space P p} (ha : a ∈ part P p 0) (hb : b ∈ part P p 0)
    (h : ∀ (x : P) (t : ordered p), (point x t).hom a = (point x t).hom b) : a = b :=
  ext fun x => ScalarSlice.ext_zero (ha x) (hb x) (h x)

/-- Evaluate the degree-one component at a point and a simplex direction. -/
def oneValue (x : P) (t : ordered p) (v : Times p) : Space P p →ₗ[ℝ] ℝ :=
  (ScalarSlice.oneValue x.val t v).comp (atParam x p).toLinearMap

theorem oneValue_ofForm {U : Forms E ℝ p} (hu : SmoothForms P U)
    (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (ofForm hu) = formComponent U 1 (x.val, t.val) (fun _ => v) :=
  ScalarSlice.oneValue_ofForm (hu.slice x.property) t v

theorem ext_one {a b : Space P p} (ha : a ∈ part P p 1) (hb : b ∈ part P p 1)
    (h : ∀ (x : P) (t : ordered p) (v : Times p), oneValue x t v a = oneValue x t v b) :
    a = b :=
  ext fun x => ScalarSlice.ext_one (ha x) (hb x) (h x)

theorem oneValue_d_ofFunction {f : E × Times p → ℝ}
    (hf : SmoothParameter f (P ×ˢ ordered p) univ)
    (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (d P p (ofFunction hf)) =
      fderivWithin ℝ (fun s => f (x.val, s)) (ordered p) t.val v :=
  ScalarSlice.oneValue_d_ofForm ((smooth_asForm_iff.mpr hf).slice x.property) t v

theorem oneValue_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set F} {g : F → E} (hg : SmoothParameter g Q P)
    (y : Q) (t : ordered p) (v : Times p) (a : Space P p) :
    oneValue y t v ((change hg p).hom a) =
      oneValue ⟨g y, hg.maps y.property⟩ t v a :=
  ScalarSlice.oneValue_relabel y.val t v (atParam ⟨g y, hg.maps y.property⟩ p a)

theorem oneValue_pullback {q : ℕ} (σ : SimplexMap p q)
    (x : P) (t : ordered q) (v : Times q) (a : Space P p) :
    oneValue x t v ((pullback σ P).hom a) =
      oneValue x ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (σ.linear v) a :=
  ScalarSlice.oneValue_pullback σ t v (atParam x p a)

theorem oneValue_mul {a : Space P p} (ha : a ∈ part P p 0) (b : Space P p)
    (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (a * b) = (point x t).hom a * oneValue x t v b :=
  ScalarSlice.oneValue_mul (ha x) (atParam x p b) t v

end GlobalResolutions.Kernel.Bar.ScalarFamily
