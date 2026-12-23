import Hopf.NormalOperators

/-!
# A moving longitude weight on the normal variation operators
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

section Derivatives
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f h : Param → W} {x : Param}

private theorem d_sum (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (a : Param) : d a (fun y ↦ f y + h y) x = d a f x + d a h x :=
  DFunLike.congr_fun (hf.hasFDerivAt.add hh.hasFDerivAt).fderiv a

private theorem d_smul_const_left (hf : DifferentiableAt ℝ f x) (t : ℝ) (a : Param) :
    d a (fun y ↦ t • f y) x = t • d a f x :=
  DFunLike.congr_fun (hf.hasFDerivAt.const_smul t).fderiv a

private theorem d_weight (hf : DifferentiableAt ℝ f x) (a : Param) :
    d a (fun y ↦ y.1 • f y) x = x.1 • d a f x + a.1 • f x := by
  have pr : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  exact DFunLike.congr_fun (pr.smul hf.hasFDerivAt).fderiv a

private theorem dd_sum (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (a b : Param) :
    d a (d b (fun y ↦ f y + h y)) x = d a (d b f) x + d a (d b h) x := by
  have eq := ((eventually_diff hf).and (eventually_diff hh)).mono
    (fun _ hy ↦ d_sum hy.1 hy.2 b)
  exact (d_congr eq a).trans (d_sum ((smooth_d hf b).differentiableAt (by simp))
    ((smooth_d hh b).differentiableAt (by simp)) a)

private theorem dd_smul_const_left (hf : ContDiffAt ℝ ∞ f x) (t : ℝ) (a b : Param) :
    d a (d b (fun y ↦ t • f y)) x = t • d a (d b f) x := by
  have eq := (eventually_diff hf).mono (fun _ hy ↦ d_smul_const_left hy t b)
  exact (d_congr eq a).trans (d_smul_const_left ((smooth_d hf b).differentiableAt (by simp)) t a)

private theorem dd_weight (hf : ContDiffAt ℝ ∞ f x) (a b : Param) :
    d a (d b (fun y ↦ y.1 • f y)) x =
      x.1 • d a (d b f) x + a.1 • d b f x + b.1 • d a f x := by
  have eq := (eventually_diff hf).mono (fun _ hy ↦ d_weight hy b)
  have hf' := hf.differentiableAt (by simp)
  have hdf := (smooth_d hf b).differentiableAt (by simp)
  rw [d_congr eq, d_sum (f := fun y ↦ y.1 • d b f y) (h := fun y ↦ b.1 • f y)
    (differentiableAt_fst.smul hdf) (hf'.const_smul b.1),
    d_weight hdf, d_smul_const_left hf']

end Derivatives

theorem jet_weight {x : Param} {f : Param → Param} (hf : ContDiffAt ℝ ∞ f x) :
    jet (fun y ↦ y.1 • f y) x = x.1 • jet f x + slope (f x) := by
  simp [jet, slope, d_weight (hf.differentiableAt (by simp)), eU, eV, Prod.smul_mk]

theorem J_weight (g : Param → Data) {x : Param} {f : Param → Param}
    (hf : ContDiffAt ℝ ∞ f x) :
    J g (fun y ↦ y.1 • f y) x = x.1 • J g f x + T g f x := by
  ext <;>
    simp [J, columns, jacobi, T, normalD, dd_weight hf,
      d_weight (hf.differentiableAt (by simp)), map_add, map_smul, eU, eV] <;> ring

theorem crossG_expand (g : Data) (C D : Columns) :
    crossG g C D = κ * (C.2.1 (g.B.inverse D.2.1) + D.2.1 (g.B.inverse C.2.1) -
      C.1 (g.B.inverse D.2.2) - D.1 (g.B.inverse C.2.2)) := by
  simp [crossG, G, map_add]
  ring

theorem crossG_comm (g : Data) (A B : Columns) : crossG g A B = crossG g B A := by
  rw [crossG, crossG, add_comm A B]
  ring

theorem crossG_right_add (g : Data) (C D F : Columns) :
    crossG g C (D + F) = crossG g C D + crossG g C F := by
  simp [crossG_expand, map_add]
  ring

theorem crossG_right_smul (g : Data) (C D : Columns) (t : ℝ) :
    crossG g C (t • D) = t * crossG g C D := by
  simp [crossG_expand, map_smul]
  ring

theorem L_congr (g : Data) {x : Param} {D F : Param → Columns}
    (he : D =ᶠ[𝓝 x] F) (v : Motion) : L g D x v = L g F x v := by
  simp only [L, firstPart, Ecol, d_congr he, dd_congr he, he.eq_of_nhds]

theorem L_weight (g : Data) {x : Param} {D : Param → Columns}
    (hd : ContDiffAt ℝ ∞ D x) (v : Motion) :
    L g (fun y ↦ y.1 • D y) x v = x.1 * L g D x v + comm D x v := by
  simp [L, firstPart, Ecol, comm, dd_weight hd, d_weight (hd.differentiableAt (by simp)),
    crossG_right_smul, eU, eV]
  ring

theorem L_add (g : Data) {x : Param} {D F : Param → Columns}
    (hd : ContDiffAt ℝ ∞ D x) (hf : ContDiffAt ℝ ∞ F x) (v : Motion) :
    L g (fun y ↦ D y + F y) x v = L g D x v + L g F x v := by
  simp [L, firstPart, Ecol, dd_sum hd hf,
    d_sum (hd.differentiableAt (by simp)) (hf.differentiableAt (by simp)), crossG_right_add]
  ring

theorem L_smul (g : Data) {x : Param} {D : Param → Columns}
    (hd : ContDiffAt ℝ ∞ D x) (t : ℝ) (v : Motion) :
    L g (fun y ↦ t • D y) x v = t * L g D x v := by
  simp [L, firstPart, Ecol, dd_smul_const_left hd,
    d_smul_const_left (hd.differentiableAt (by simp)), crossG_right_smul]
  ring

/-- Apply naturality to a field and its longitude multiple at the same motion. -/
theorem L_T_of_naturality (g : Param → Data) {x : Param} {f : Param → Param}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hJ : ContDiffAt ℝ ∞ (J g f) x) (hT : ContDiffAt ℝ ∞ (T g f) x)
    (H : Hessian) (v : Motion)
    (hn : L (g x) (J g f) x v = H v (jet f x))
    (hw : L (g x) (J g (fun y ↦ y.1 • f y)) x v = H v (jet (fun y ↦ y.1 • f y) x)) :
    L (g x) (T g f) x v = H v (slope (f x)) - comm (J g f) x v := by
  have he : J g (fun y ↦ y.1 • f y) =ᶠ[𝓝 x] fun y ↦ y.1 • J g f y + T g f y :=
    hf.mono fun _ hy ↦ J_weight g hy
  have hs : ContDiffAt ℝ ∞ (fun y ↦ y.1 • J g f y) x := contDiffAt_fst.smul hJ
  rw [L_congr (g x) he v, L_add (g x) hs hT, L_weight (g x) hJ, hn,
    jet_weight hf.self_of_nhds, map_add, map_smul, smul_eq_mul] at hw
  linarith only [hw]

end Hopf.Ambient.Normal
