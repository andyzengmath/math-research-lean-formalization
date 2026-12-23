import Hopf.PlaneTangent

/-!
# Descent of a semidefinite form on Cheeger frame velocities

At a torus frame the four changes of basis are torus velocities. A symmetric
form on frame velocities whose null cone is the torus tangent therefore
induces a form of rank four on the plane tangent space.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation Filter
open scoped Topology

theorem basisRate_mem_torusSpace {z : Frame ℝ} (hz : OnTorus z) (a : Four) :
    basisRate z a ∈ torusSpace z := by
  obtain ⟨x, hx, h₀, hv, _, hc⟩ := basisRate_curve z a
  have he : (fun s ↦ sec 0 0 (x s)) =ᶠ[𝓝 0] (fun _ ↦ sec 0 0 z) := hc 0 0
  have hd : deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 = 0 := by
    simpa using he.deriv.deriv_eq
  have ht := (second_zero_iff_mem_torusSpace hx (h₀.symm ▸ hz)).mp hd
  rwa [hv, h₀] at ht

/-- A symmetric nonnegative frame form with torus null cone descends to a rank-four plane form. -/
theorem exists_plane_form {z : Frame ℝ} (hz : OnTorus z)
    (H : Columns →L[ℝ] Columns →L[ℝ] ℝ) (hs : ∀ u v, H u v = H v u)
    (hn : ∀ u : frameSpace z, 0 ≤ H u.val u.val)
    (hk : ∀ u : frameSpace z, H u.val u.val = 0 ↔ u.val ∈ torusSpace z) :
    ∃ B : LinearMap.BilinForm ℝ (PlaneTangent z),
      (∀ u v : frameSpace z,
        B ((basisDirections z).mkQ u) ((basisDirections z).mkQ v) = H u.val v.val) ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u : frameSpace z, (basisDirections z).mkQ u ∈ LinearMap.ker B ↔
        torusVelocity z u.val) ∧
      (∀ u, 0 < B u u ↔ u ∉ LinearMap.ker B) ∧
      Module.finrank ℝ (LinearMap.ker B) = 4 ∧ Module.finrank ℝ (LinearMap.range B) = 4 := by
  let A : LinearMap.BilinForm ℝ (frameSpace z) :=
    H.toBilinForm.domRestrict₁₂ (frameSpace z) (frameSpace z)
  have hA : LinearMap.IsSymm A := ⟨fun u v ↦ hs u.val v.val⟩
  have hnull (u : frameSpace z) : A u u = 0 ↔ u ∈ LinearMap.ker A :=
    A.apply_apply_same_eq_zero_iff hn hA
  have hbasis : basisDirections z ≤ LinearMap.ker A := by
    rintro u ⟨a, rfl⟩
    exact (hnull _).mp ((hk _).mpr (basisRate_mem_torusSpace hz a))
  let L := (basisDirections z).liftQ A hbasis
  have hflip : basisDirections z ≤ LinearMap.ker L.flip := by
    intro u hu
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (basisDirections z).mkQ_surjective v
    change H w.val u.val = 0
    rw [hs]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp (hbasis hu)) w
  let B : LinearMap.BilinForm ℝ (PlaneTangent z) :=
    ((basisDirections z).liftQ L.flip hflip).flip
  have hmk (u v : frameSpace z) :
      B ((basisDirections z).mkQ u) ((basisDirections z).mkQ v) = H u.val v.val := rfl
  have hsym (u v : PlaneTangent z) : B u v = B v u := by
    obtain ⟨u, rfl⟩ := (basisDirections z).mkQ_surjective u
    obtain ⟨v, rfl⟩ := (basisDirections z).mkQ_surjective v
    exact hs u.val v.val
  have hnonneg (u : PlaneTangent z) : 0 ≤ B u u := by
    obtain ⟨v, rfl⟩ := (basisDirections z).mkQ_surjective u
    exact hn v
  have hker (u : PlaneTangent z) : B u u = 0 ↔ u ∈ LinearMap.ker B :=
    B.apply_apply_same_eq_zero_iff hnonneg ⟨hsym⟩
  have hpre (u : frameSpace z) :
      (basisDirections z).mkQ u ∈ LinearMap.ker B ↔ u.val ∈ torusSpace z :=
    (hker _).symm.trans (hk u)
  have hc : LinearMap.ker (LinearMap.comp B (basisDirections z).mkQ) =
      (torusSpace z).comap (frameSpace z).subtype := by
    apply Submodule.ext
    exact hpre
  have hr := (LinearMap.comp B (basisDirections z).mkQ).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp_of_range_eq_top B (basisDirections z).range_mkQ, hc,
    (Submodule.comapSubtypeEquivOfLe (torus_codimension_four hz).1).finrank_eq,
    finrank_torusSpace hz, finrank_frameSpace] at hr
  have hd := B.finrank_range_add_finrank_ker
  rw [finrank_planeTangent] at hd
  refine ⟨B, hmk, hsym, fun u ↦ (hpre u).trans (mem_torusSpace hz u.val), ?_, by omega,
    by omega⟩
  intro u
  rw [← hker, lt_iff_le_and_ne, and_iff_right (hnonneg u), ne_comm]

end Hopf.Ambient.Cheeger.Parametric
