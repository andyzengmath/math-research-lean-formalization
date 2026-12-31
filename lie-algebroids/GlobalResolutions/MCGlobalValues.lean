module

public import GlobalResolutions.MCScalarValues
public import GlobalResolutions.ManifoldScalarGluing
public import GlobalResolutions.FrameZeroForm

@[expose] public section

/-!
# Point and covector evaluation over a parameter manifold

The relative derivative differentiates at a fixed parameter. Both
evaluations are intrinsic to a slice and commute with parameter
changes. A simplex map acts on the direction by its linear part.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {p q : ℕ} {U : Forms M ℝ p}

def point (J : ModelWithCorners ℝ E H) (x : M) (t : ordered p) :
    Balanced.ScalarMap (ringGrade J M p) (Balanced.RingGrade.base ℝ) :=
  (ScalarSlice.point x t).comp (slice J x p)

theorem point_ofForm (hu : ∀ x, ChartSmoothAt J U x) (x : M) (t : ordered p) :
    (point J x t).hom (ofForm hu) = U 0 (x, t.val) ![] := rfl

theorem ext_zero {a b : Space J M p} (ha : a ∈ part J M p 0) (hb : b ∈ part J M p 0)
    (h : ∀ (x : M) (t : ordered p), (point J x t).hom a = (point J x t).hom b) : a = b :=
  ext fun x => ScalarSlice.ext_zero (ha x) (hb x) (h x)

def oneValue (J : ModelWithCorners ℝ E H) (x : M) (t : ordered p) (v : Times p) :
    Space J M p →ₗ[ℝ] ℝ :=
  (ScalarSlice.oneValue x t v).comp (atParam J x p).toLinearMap

theorem oneValue_ofForm (hu : ∀ x, ChartSmoothAt J U x) (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (ofForm hu) = formComponent U 1 (x, t.val) (fun _ => v) :=
  ScalarSlice.oneValue_ofForm (hu x).slice t v

theorem ext_one {a b : Space J M p} (ha : a ∈ part J M p 1) (hb : b ∈ part J M p 1)
    (h : ∀ (x : M) (t : ordered p) (v : Times p), oneValue J x t v a = oneValue J x t v b) :
    a = b :=
  ext fun x => ScalarSlice.ext_one (ha x) (hb x) (h x)

theorem oneValue_d_ofForm {u : M × Times p → ℝ}
    (hu : ∀ x, ChartSmoothAt J (ProjectiveFrame.asForm u) x)
    (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (d J M p (ofForm hu)) =
      fderivWithin ℝ (fun s => u (x, s)) (ordered p) t.val v :=
  ScalarSlice.oneValue_d_ofForm (hu x).slice t v

theorem point_pullback (σ : SimplexMap p q) (x : M) (t : ordered q) (a : Space J M p) :
    (point J x t).hom ((pullback σ J M).hom a) =
      (point J x ⟨σ.map t, σ.mapsTo_ordered t.property⟩).hom a :=
  ScalarSlice.point_pullback σ t (atParam J x p a)

theorem oneValue_pullback (σ : SimplexMap p q) (x : M) (t : ordered q) (v : Times q)
    (a : Space J M p) :
    oneValue J x t v ((pullback σ J M).hom a) =
      oneValue J x ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (σ.linear v) a :=
  ScalarSlice.oneValue_pullback σ t v (atParam J x p a)

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ F K} {φ : N → M}

theorem point_change (hφ : ManifoldParameter I J φ) (y : N) (t : ordered p)
    (a : Space J M p) :
    (point I y t).hom ((change hφ p).hom a) = (point J (φ y) t).hom a := rfl

theorem oneValue_change (hφ : ManifoldParameter I J φ) (y : N) (t : ordered p) (v : Times p)
    (a : Space J M p) :
    oneValue I y t v ((change hφ p).hom a) = oneValue J (φ y) t v a :=
  ScalarSlice.oneValue_relabel y t v (atParam J (φ y) p a)

end GlobalResolutions.Kernel.Bar.ManifoldScalar
