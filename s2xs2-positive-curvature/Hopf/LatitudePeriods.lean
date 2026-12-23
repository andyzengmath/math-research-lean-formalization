import Hopf.LatitudeRegion

/-!
# Smooth descent for tensors with longitude periods
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude

open Surface

private theorem longitude_period {u v : ℝ} (hc : Real.cos u = Real.cos v)
    (hs : Real.sin u = Real.sin v) : ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = u - v := by
  apply (Real.cos_eq_one_iff _).1
  simpa only [Real.cos_sub, hc, hs, ← sq] using Real.cos_sq_add_sin_sq v

theorem periodic.eq_of_belt {B : Normal.Tensor} (hp : periodic B) {a b : Param}
    (hab : belt a = belt b) (z : Param) : B (a, z) = B (b, z) := by
  obtain ⟨m, hm⟩ := longitude_period (congrArg (fun p : E ↦ p.1.1) hab)
    (congrArg (fun p : E ↦ p.1.2.1) hab)
  obtain ⟨n, hn⟩ := longitude_period (congrArg (fun p : E ↦ p.2.1) hab)
    (congrArg (fun p : E ↦ p.2.2.1) hab)
  have he : (b, z) + (m • Normal.hor (2 * Real.pi, 0) + n • Normal.hor (0, 2 * Real.pi)) =
      (a, z) := by
    ext <;> simp [Normal.hor, zsmul_eq_mul, hm, hn]
  simpa only [he] using (hp.1.zsmul m).add_period (hp.2.zsmul n) (b, z)

/-- A local smooth choice of longitudes suffices for smoothness of a periodic tensor. -/
theorem periodic.contDiffAt_of_belt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Normal.Tensor} (hp : periodic B) (hB : ContDiff ℝ ∞ B) {p : X} {Y Z : X → Param}
    (hZ : ContDiffAt ℝ ∞ Z p)
    (hY : ∃ a : X → Param, ContDiffAt ℝ ∞ a p ∧ ∀ᶠ q in 𝓝 p, belt (a q) = belt (Y q)) :
    ContDiffAt ℝ ∞ (fun q ↦ B (Y q, Z q)) p := by
  obtain ⟨a, ha, he⟩ := hY
  exact (hB.contDiffAt.comp p (ha.prodMk hZ)).congr_of_eventuallyEq
    (he.mono fun q h ↦ hp.eq_of_belt h.symm (Z q))

theorem prescribe_periodic_sym {W : Param → Normal.Columns} (χ : Param → ℝ)
    (hu : Function.Periodic W (2 * Real.pi, 0)) (hv : Function.Periodic W (0, 2 * Real.pi)) :
    periodic (Normal.prescribe W χ) ∧ ∀ p, Normal.sym (Normal.prescribe W χ p) :=
  ⟨⟨Normal.periodic_prescribe hu, Normal.periodic_prescribe hv⟩, Normal.prescribe_sym W χ⟩

end Hopf.Ambient.Latitude
