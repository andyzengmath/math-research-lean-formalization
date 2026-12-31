module

public import GlobalResolutions.ScalarSliceValue
public import GlobalResolutions.MCFormValues

@[expose] public section

/-!
# Evaluation of jointly smooth relative forms on parameter sets
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {p q k : ℕ} {U : Forms E ℝ p}

def alternating (x : P) (k : ℕ) (t : ordered p) :
    Space P p →ₗ[ℝ] (Times p [⋀^Fin k]→L[ℝ] ℝ) :=
  (ScalarSlice.alternating x.val k t).comp (atParam x p).toLinearMap

def value (x : P) (k : ℕ) (t : ordered p) (v : Fin k → Times p) : Space P p →ₗ[ℝ] ℝ :=
  (ScalarSlice.value x.val k t v).comp (atParam x p).toLinearMap

theorem value_apply (x : P) (k : ℕ) (t : ordered p) (v : Fin k → Times p) (a : Space P p) :
    value x k t v a = alternating x k t a v := rfl

theorem alternating_ofForm (hu : SmoothForms P U) (x : P) (k : ℕ) (t : ordered p) :
    alternating x k t (ofForm hu) = formComponent U k (x.val, t.val) :=
  ScalarSlice.alternating_ofForm (hu.slice x.property) k t

theorem value_ofForm (hu : SmoothForms P U) (x : P) (k : ℕ)
    (t : ordered p) (v : Fin k → Times p) :
    value x k t v (ofForm hu) = formComponent U k (x.val, t.val) v :=
  ScalarSlice.value_ofForm (hu.slice x.property) k t v

theorem ext_value {a b : Space P p} (ha : a ∈ part P p k) (hb : b ∈ part P p k)
    (h : ∀ (x : P) (t : ordered p) (v : Fin k → Times p), value x k t v a = value x k t v b) :
    a = b :=
  ext fun x => ScalarSlice.ext_value (ha x) (hb x) (h x)

theorem value_zero (x : P) (t : ordered p) (v : Fin 0 → Times p) (a : Space P p) :
    value x 0 t v a = (point x t).hom a :=
  ScalarSlice.value_zero t v (atParam x p a)

theorem value_one (x : P) (t : ordered p) (v : Fin 1 → Times p) (a : Space P p) :
    value x 1 t v a = oneValue x t (v 0) a :=
  ScalarSlice.value_one t v (atParam x p a)

theorem value_above (hk : p < k) (x : P) (t : ordered p) (v : Fin k → Times p) (a : Space P p) :
    value x k t v a = 0 :=
  ScalarSlice.value_above hk t v (atParam x p a)

theorem value_mul {a : Space P p} (ha : a ∈ part P p 0) (b : Space P p)
    (x : P) (k : ℕ) (t : ordered p) (v : Fin k → Times p) :
    value x k t v (a * b) = (point x t).hom a * value x k t v b :=
  ScalarSlice.value_mul (ha x) (atParam x p b) k t v

theorem value_pullback (σ : SimplexMap p q) (x : P) (k : ℕ)
    (t : ordered q) (v : Fin k → Times q) (a : Space P p) :
    value x k t v ((pullback σ P).hom a) =
      value x k ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (fun i => σ.linear (v i)) a :=
  ScalarSlice.value_pullback σ k t v (atParam x p a)

theorem value_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set F} {g : F → E} (hg : SmoothParameter g Q P)
    (y : Q) (k : ℕ) (t : ordered p) (v : Fin k → Times p) (a : Space P p) :
    value y k t v ((change hg p).hom a) =
      value ⟨g y, hg.maps y.property⟩ k t v a :=
  ScalarSlice.value_relabel y.val k t v (atParam ⟨g y, hg.maps y.property⟩ p a)

end GlobalResolutions.Kernel.Bar.ScalarFamily
