module

public import GlobalResolutions.ScalarFamilyValue
public import GlobalResolutions.MCGlobalValues

@[expose] public section

/-!
# Evaluation of relative scalar forms in parameter charts
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {p q k : ℕ} {U : Forms M ℝ p}

def alternating (J : ModelWithCorners ℝ E H) (x : M) (k : ℕ) (t : ordered p) :
    Space J M p →ₗ[ℝ] (Times p [⋀^Fin k]→L[ℝ] ℝ) :=
  (ScalarSlice.alternating x k t).comp (atParam J x p).toLinearMap

def value (J : ModelWithCorners ℝ E H) (x : M) (k : ℕ) (t : ordered p)
    (v : Fin k → Times p) : Space J M p →ₗ[ℝ] ℝ :=
  (ScalarSlice.value x k t v).comp (atParam J x p).toLinearMap

theorem value_apply (x : M) (k : ℕ) (t : ordered p) (v : Fin k → Times p) (a : Space J M p) :
    value J x k t v a = alternating J x k t a v := rfl

theorem alternating_ofForm (hu : ∀ x, ChartSmoothAt J U x) (x : M) (k : ℕ) (t : ordered p) :
    alternating J x k t (ofForm hu) = formComponent U k (x, t.val) :=
  ScalarSlice.alternating_ofForm (hu x).slice k t

theorem value_ofForm (hu : ∀ x, ChartSmoothAt J U x) (x : M) (k : ℕ)
    (t : ordered p) (v : Fin k → Times p) :
    value J x k t v (ofForm hu) = formComponent U k (x, t.val) v :=
  ScalarSlice.value_ofForm (hu x).slice k t v

theorem ext_value {a b : Space J M p} (ha : a ∈ part J M p k) (hb : b ∈ part J M p k)
    (h : ∀ (x : M) (t : ordered p) (v : Fin k → Times p),
      value J x k t v a = value J x k t v b) : a = b :=
  ext fun x => ScalarSlice.ext_value (ha x) (hb x) (h x)

theorem value_zero (x : M) (t : ordered p) (v : Fin 0 → Times p) (a : Space J M p) :
    value J x 0 t v a = (point J x t).hom a :=
  ScalarSlice.value_zero t v (atParam J x p a)

theorem value_one (x : M) (t : ordered p) (v : Fin 1 → Times p) (a : Space J M p) :
    value J x 1 t v a = oneValue J x t (v 0) a :=
  ScalarSlice.value_one t v (atParam J x p a)

theorem value_above (hk : p < k) (x : M) (t : ordered p)
    (v : Fin k → Times p) (a : Space J M p) :
    value J x k t v a = 0 :=
  ScalarSlice.value_above hk t v (atParam J x p a)

theorem value_mul {a : Space J M p} (ha : a ∈ part J M p 0) (b : Space J M p)
    (x : M) (k : ℕ) (t : ordered p) (v : Fin k → Times p) :
    value J x k t v (a * b) = (point J x t).hom a * value J x k t v b :=
  ScalarSlice.value_mul (ha x) (atParam J x p b) k t v

theorem value_pullback (σ : SimplexMap p q) (x : M) (k : ℕ)
    (t : ordered q) (v : Fin k → Times q) (a : Space J M p) :
    value J x k t v ((pullback σ J M).hom a) =
      value J x k ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (fun i => σ.linear (v i)) a :=
  ScalarSlice.value_pullback σ k t v (atParam J x p a)

theorem value_change {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ F K} {φ : N → M} (hφ : ManifoldParameter I J φ)
    (y : N) (k : ℕ) (t : ordered p) (v : Fin k → Times p) (a : Space J M p) :
    value I y k t v ((change hφ p).hom a) = value J (φ y) k t v a :=
  ScalarSlice.value_relabel y k t v (atParam J (φ y) p a)

end GlobalResolutions.Kernel.Bar.ManifoldScalar
