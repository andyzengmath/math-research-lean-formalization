import Hopf.NormalCommutator

/-!
# Pairing the transverse differential with a field jet
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

private abbrev uu : Columns →L[ℝ] Cov := .fst ℝ Cov (Cov × Cov)
private abbrev uv : Columns →L[ℝ] Cov :=
  (ContinuousLinearMap.fst ℝ Cov Cov).comp (.snd ℝ Cov (Cov × Cov))
private abbrev vv : Columns →L[ℝ] Cov :=
  (ContinuousLinearMap.snd ℝ Cov Cov).comp (.snd ℝ Cov (Cov × Cov))

private theorem d_pair (p : Columns →L[ℝ] Cov) {x : Param}
    {D : Param → Columns} {f : Param → Param}
    (hd : DifferentiableAt ℝ D x) (hf : DifferentiableAt ℝ f x) (a : Param) :
    d a (fun y ↦ p (D y) (f y)) x = p (d a D x) (f x) + p (D x) (d a f x) := by
  have h := (p.hasFDerivAt.comp x hd.hasFDerivAt).clm_apply hf.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv a).trans (by simp [d, add_comm])

private theorem dd_pair (p : Columns →L[ℝ] Cov) {x : Param}
    {D : Param → Columns} {f : Param → Param}
    (hd : ContDiffAt ℝ ∞ D x) (hf : ContDiffAt ℝ ∞ f x) (a b : Param) :
    d a (d b (fun y ↦ p (D y) (f y))) x =
      p (d a (d b D) x) (f x) + p (d b D x) (d a f x) +
      (p (d a D x) (d b f x) + p (D x) (d a (d b f) x)) := by
  have eq := ((eventually_diff hd).and (eventually_diff hf)).mono
    (fun _ hy ↦ d_pair p hy.1 hy.2 b)
  have hd' := hd.differentiableAt (by simp)
  have hf' := hf.differentiableAt (by simp)
  have hdb := (smooth_d hd b).differentiableAt (by simp)
  have hfb := (smooth_d hf b).differentiableAt (by simp)
  rw [d_congr eq a, d_add (f := fun y ↦ p (d b D y) (f y)) (g := fun y ↦ p (D y) (d b f y))
    ((p.differentiableAt.comp x hdb).clm_apply hf') ((p.differentiableAt.comp x hd').clm_apply hfb),
    d_pair p hdb hf', d_pair p hd' hfb]

private theorem contraction_expand {x : Param} {D : Param → Columns} {f : Param → Param}
    (hd : ContDiffAt ℝ ∞ D x) (hf : ContDiffAt ℝ ∞ f x) :
    contraction f D x = firstPart D x (jet f x) +
      ((D x).1 (d eV (d eV f) x) + (D x).2.2 (d eU (d eU f) x) -
        2 * (D x).2.1 (d eU (d eV f) x)) := by
  unfold contraction angularCurl
  erw [dd_pair uu hd hf eV eV, dd_pair vv hd hf eU eU, dd_pair uv hd hf eU eV]
  simp [uu, uv, vv, firstPart, Ecol, jet]
  ring

private theorem crossG_shift (g : Data) (hi : g.B.IsInvertible)
    (hs : ∀ a b, g.B a b = g.B b a) (C D : Columns) (a b c : Param) :
    crossG g (g.B a + C.1, g.B b + C.2.1, g.B c + C.2.2) D =
      crossG g C D - κ * (D.1 c + D.2.2 a - 2 * D.2.1 b) := by
  have left (u : Param) : g.B.inverse (g.B u) = u := hi.inverse_apply_eq.mpr rfl
  have right (z : Cov) : g.B (g.B.inverse z) = z := (hi.inverse_apply_eq.mp rfl).symm
  have pair (u : Param) (z : Cov) : g.B u (g.B.inverse z) = z u := by
    rw [hs, right]
  simp [crossG_expand, left, pair]
  ring

/-- The second derivatives of the field cancel between the curl and the Gauss term. -/
theorem L_jet (g : Param → Data) {x : Param} {D : Param → Columns}
    {f : Param → Param} (hi : (g x).B.IsInvertible)
    (hs : ∀ a b, (g x).B a b = (g x).B b a) (hf : ContDiffAt ℝ ∞ f x)
    (hd : ContDiffAt ℝ ∞ D x) :
    L (g x) D x (jet f x) =
      κ * contraction f D x + crossG (g x) (J g f x) (D x) := by
  let C := J₀ (g x) (jet f x)
  have eq : J g f x = ((g x).B (d eU (d eU f) x) + C.1,
      (g x).B (d eU (d eV f) x) + C.2.1, (g x).B (d eV (d eV f) x) + C.2.2) := by
    simp [J, columns, jacobi, C, J₀, jet, add_assoc]
  rw [eq, crossG_shift (g x) hi hs C, contraction_expand hd hf]
  change κ * firstPart D x (jet f x) + crossG (g x) C (D x) = _
  ring

/-- The tilt identity for a field whose three Jacobi columns vanish at the point. -/
theorem L_jet_of_J_eq_zero (g : Param → Data) {x : Param} {D : Param → Columns}
    {f : Param → Param} (hi : (g x).B.IsInvertible)
    (hs : ∀ a b, (g x).B a b = (g x).B b a) (hf : ContDiffAt ℝ ∞ f x)
    (hd : ContDiffAt ℝ ∞ D x) (hJ : J g f x = 0) :
    L (g x) D x (jet f x) = κ * contraction f D x := by
  rw [L_jet g hi hs hf hd, hJ]
  simp [crossG, G]

/-- Pairing the angular commutator with a first jet gives twice the scaled flux. -/
theorem comm_jet {x : Param} {D : Param → Columns} {f : Param → Param}
    (hf : ContDiffAt ℝ ∞ f x) (hd : ContDiffAt ℝ ∞ D x) :
    comm D x (jet f x) = 2 * κ * Xi f D x := by
  have hd' := hd.differentiableAt (by simp)
  have hf' := hf.differentiableAt (by simp)
  unfold Xi flux2
  erw [d_pair vv hd' hf' eU, d_pair uv hd' hf' eV]
  simp only [comm, jet, vv, uv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst']
  ring

end Hopf.Ambient.Normal
