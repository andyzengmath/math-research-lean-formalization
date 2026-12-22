module

public import Submersion.Interval.Windows.Extension

/-!
# Uniform finite-order families through all zeros

Use M = j+3 for each requested order j. Two powers are retained
for the closed-set extension after the exceptional collars consume
one. All constants precede the input and the Hilbert space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly

/-- The finite-order construction at any fixed width of the local factors. -/
theorem unit_orders {d r n : ℕ} (ft : FiniteType d r n) : UnitOrders d r (3*n) := by
  intro j
  obtain ⟨s, A, a, charts⟩ := atlas_exists ft j (j+3) (by omega) (by omega)
  obtain ⟨W, p⟩ := profiles j
  let K := ordinaryCost j (j+3) W A
  have k : 0 ≤ K := (by positivity : 0 ≤ A*2^(j+3)).trans (ordinary_ge p a _)
  have b : 0 ≤ fillCost j W K := k.trans ((le_max_left _ _).trans (fill_ge p K))
  refine ⟨s, _, b, ?_⟩
  intro H _ _ _ X sm rank unit
  obtain ⟨σ, g, cover, zero⟩ := charts H X sm rank unit
  obtain ⟨F, old⟩ := ordinary p (by omega : j ≤ j+3) g a cover
  obtain ⟨G, h⟩ := fill ft sm rank ⟨g, zero⟩ p k old
  rw [show 3*n = n+n+n by omega]
  exact extend sm b h

theorem finite_order_step : FiniteOrderStep :=
  fun _ _ _ ft ↦ unit_orders ft

end Submersion.Interval.Windows
