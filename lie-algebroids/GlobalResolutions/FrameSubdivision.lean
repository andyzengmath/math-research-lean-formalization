module

public import GlobalResolutions.BarDifferential
public import GlobalResolutions.FormSamples

@[expose] public section

/-!
# A common subdivision for radial segments

Compactness makes a condition near the diagonal uniform in the endpoint
and the radial time. The external parameter needs only a topology.
-/

open Filter Set
open scoped Topology

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

theorem origin_mem (p : ℕ) : (0 : Times p) ∈ ordered p :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ => le_rfl⟩

theorem radial_mem {p : ℕ} {t : Times p} (ht : t ∈ ordered p)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s • t ∈ ordered p :=
  (convex_ordered p).smul_mem_of_zero_mem (origin_mem p) ht hs

/-- The same subdivision works for every nearby parameter and every radial segment. -/
theorem uniform_subdivision {p : ℕ} {E : Type*} [TopologicalSpace E] {x : E}
    {P : E → Times p → ℝ → ℝ → Prop}
    (h : ∀ t ∈ ordered p, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z in 𝓝 ((x, (0 : ℝ)), (t, s)), P z.1.1 z.2.1 z.2.2 (z.2.2 + z.1.2)) :
    ∃ (U : Set E) (n : ℕ) (r : ℕ → ℝ), IsOpen U ∧ x ∈ U ∧ r 0 = 0 ∧ r n = 1 ∧
      (∀ i ≤ n, r i ∈ Icc (0 : ℝ) 1) ∧ ∀ y ∈ U, ∀ t ∈ ordered p, ∀ i < n,
        P y t (r i) (r (i + 1)) := by
  have hK : IsCompact (ordered p ×ˢ Icc (0 : ℝ) 1) := (isCompact_ordered p).prod isCompact_Icc
  have hall := hK.eventually_forall_of_forall_eventually (x₀ := (x, (0 : ℝ)))
    (P := fun y z => P y.1 z.1 z.2 (z.2 + y.2)) (fun z hz => h _ hz.1 _ hz.2)
  obtain ⟨U, V, hU, hx, hV, h0, hUV⟩ := mem_nhds_prod_iff'.mp hall
  obtain ⟨n, hn, hball⟩ := Metric.nhds_basis_closedBall_inv_nat_pos.mem_iff.mp (hV.mem_nhds h0)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep : 1 / (n : ℝ) ∈ V := by
    apply hball
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn')]
  let r (i : ℕ) : ℝ := i / (n : ℝ)
  have hr (i : ℕ) (hi : i ≤ n) : r i ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn'.le, div_le_one_of_le₀ (Nat.cast_le.mpr hi) hn'.le⟩
  refine ⟨U, n, r, hU, hx, by simp [r], div_self hn'.ne', hr, ?_⟩
  intro y hy t ht i hi
  have he : r (i + 1) = r i + 1 / (n : ℝ) := by simp [r, add_div]
  rw [he]
  exact hUV (show (y, 1 / (n : ℝ)) ∈ U ×ˢ V from ⟨hy, hstep⟩) (t, r i) ⟨ht, hr i hi.le⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
