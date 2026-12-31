module

public import GlobalResolutions.ManifoldScalarDifferential

@[expose] public section

/-!
# Functoriality of global scalar forms

Simplex maps act on the relative variable. A map of parameter manifolds
acts by relabelling each slice. These operations commute with each other
and with the relative differential.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ManifoldScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {p : ℕ}
    {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {φ : N → M}
    {G L T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace L] [TopologicalSpace T] [ChartedSpace L T]
    {D : ModelWithCorners ℝ G L} {ψ : T → N} {q r : ℕ} {U : Forms M ℝ p}

def pullback (σ : SimplexMap p q) (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    Balanced.ScalarMap (ringGrade I M p) (ringGrade I M q) where
  hom := (AlgHom.pi fun x : M =>
    (ScalarSlice.pullback σ x).hom.comp (atParam I x p)).codRestrict
      (algebra I M q) (fun a =>
        ScalarFamily.locallySmooth_pullback (a : ↥(algebra I M p)).property σ)
  preserves ha x := (ScalarSlice.pullback σ x).preserves (ha x)

theorem slice_pullback (σ : SimplexMap p q) (x : M) (a : Space I M p) :
    (slice I x q).hom ((pullback σ I M).hom a) =
      (ScalarSlice.pullback σ x).hom ((slice I x p).hom a) := rfl

theorem pullback_ofForm (σ : SimplexMap p q) (hu : ∀ x, ChartSmoothAt I U x) :
    (pullback σ I M).hom (ofForm hu) = ofForm (ScalarFamily.chart_pullSimplex σ hu) :=
  ext fun x => ScalarSlice.pullback_ofForm σ (hu x).slice

theorem pullback_commutes (σ : SimplexMap p q) (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    (pullback σ I M).Commutes (dg I M p) (dg I M q) :=
  fun a => ext fun x => ScalarSlice.pullback_commutes σ x (atParam I x p a)

theorem pullback_top (a : Space I M p) : (pullback (Face.top p) I M).hom a = a :=
  ext fun x => ScalarSlice.pullback_top (atParam I x p a)

theorem pullback_comp (σ : SimplexMap p q) (τ : SimplexMap q r) (a : Space I M p) :
    (pullback (σ.comp τ) I M).hom a = (pullback τ I M).hom ((pullback σ I M).hom a) :=
  ext fun x => ScalarSlice.pullback_comp σ τ (atParam I x p a)

def change (hφ : ManifoldParameter J I φ) (p : ℕ) :
    Balanced.ScalarMap (ringGrade I M p) (ringGrade J N p) where
  hom := (AlgHom.pi fun y : N => (ScalarSlice.relabel (φ y) y p).hom.comp
    (atParam I (φ y) p)).codRestrict (algebra J N p) (fun a =>
      ScalarFamily.locallySmooth_change (a : ↥(algebra I M p)).property hφ.continuous hφ.smooth)
  preserves ha y := (ScalarSlice.relabel (φ y) y p).preserves (ha (φ y))

theorem slice_change (hφ : ManifoldParameter J I φ) (y : N) (a : Space I M p) :
    (slice J y p).hom ((change hφ p).hom a) =
      (ScalarSlice.relabel (φ y) y p).hom ((slice I (φ y) p).hom a) := rfl

theorem change_ofForm (hφ : ManifoldParameter J I φ) (hu : ∀ x, ChartSmoothAt I U x) :
    (change hφ p).hom (ofForm hu) =
      ofForm (fun y => (hu (φ y)).changeParameter hφ.continuous.continuousAt (hφ.smooth y)) := rfl

theorem change_commutes (hφ : ManifoldParameter J I φ) (p : ℕ) :
    (change hφ p).Commutes (dg I M p) (dg J N p) :=
  fun a => ext fun y => ScalarSlice.relabel_commutes (φ y) y p (atParam I (φ y) p a)

theorem change_id (a : Space I M p) : (change (ManifoldParameter.id I M) p).hom a = a := rfl

theorem change_comp (hφ : ManifoldParameter J I φ) (hψ : ManifoldParameter D J ψ)
    (a : Space I M p) :
    (change (hφ.comp hψ) p).hom a = (change hψ p).hom ((change hφ p).hom a) := rfl

theorem change_pullback (hφ : ManifoldParameter J I φ) (σ : SimplexMap p q)
    (a : Space I M p) :
    (change hφ q).hom ((pullback σ I M).hom a) =
      (pullback σ J N).hom ((change hφ p).hom a) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, change_ofForm, change_ofForm, pullback_ofForm, ofForm_eq_iff]
  intro y k t ht
  rw [σ.changeParameter_pull]

end GlobalResolutions.Kernel.Bar.ManifoldScalar
