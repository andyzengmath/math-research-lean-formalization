module

public import Submersion.Formal.Dilation
public import Submersion.Formal.Kernel

/-!
# Parameterized Borel realization for a germ of a whole series

One joint cutoff gives compact representatives of all monomials.
The coefficient functions agree on one common parameter
neighborhood because subsequent dilations change only the base.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries Metric

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem sum_jets (F : Index d → Smooth (Coord d × P))
    (cp : ∀ m, HasCompactSupport (F m).val) :
    ∃ r : Index d → ℝ, (∀ m, 1 ≤ r m) ∧ ∃ G : Smooth (Coord d × P),
      ∀ y m, coeff m (joint d P G y) =
        ∑' t, coeff m (joint d P (rescale t (r t) (F t)) y) := by
  obtain ⟨r, h, v, sum, b⟩ := dilation_majorant F cp
  let u (t) := rescale t (r t) (F t)
  have s (t) := smooth (u t)
  have sv (k : ℕ) (_ : (k:ℕ∞) ≤ ⊤) := sum k
  have bd (j : ℕ) (t x) (_ : (j:ℕ∞) ≤ ⊤) := b j t x
  let G : Smooth (Coord d × P) := ⟨fun z ↦ ∑' t, (u t).val z, contDiff_tsum s sv bd⟩
  refine ⟨r, h, G, ?_⟩
  intro y m
  let w := word (horizontal P) m
  obtain ⟨a, eq⟩ := directions w
  have summ : Summable (fun t ↦ iteratedFDeriv ℝ w.length (u t).val (0,y)) :=
    .of_norm_bounded (sum _) fun t ↦ b _ t _
  simp only [joint_coeff, tsum_div_const]
  change (jet w G).val (0,y) / _ = (∑' t, (jet w (u t)).val (0,y)) / _
  simp_rw [eq]
  unfold G
  dsimp only
  rw [iteratedFDeriv_tsum_apply s sv bd le_top, tsum_apply summ]

theorem rescale_taylor (m : Index d) (F : Smooth (Coord d × P)) {y : P} {b r : ℝ}
    (pr : 1 ≤ r) (eq : ∀ᶠ x in 𝓝 (0 : Coord d), F.val (x,y) = b * (power m).val x) :
    joint d P (rescale m r F) y = monomial m b := by
  rw [joint_slice]
  apply power_coefficient
  have p : 0 < r := by linarith
  have tend : Tendsto (fun x : Coord d ↦ r • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : Coord d))).tendsto.const_smul r
  filter_upwards [tend.eventually eq] with x hx
  change (r^m.degree)⁻¹ * F.val (r • x,y) = _
  rw [hx, power_dilate, mul_left_comm b, inv_mul_cancel_left₀ (pow_ne_zero _ p.ne')]

variable [FiniteDimensional ℝ P]

theorem compact_terms {V : Set P} (v : V ∈ 𝓝 (0:P)) {B : P → Series d} (reg : Regular V B) :
    ∃ F : Index d → Smooth (Coord d × P), (∀ m, HasCompactSupport (F m).val) ∧
      ∀ᶠ y in 𝓝 (0:P), ∀ m, ∀ᶠ x in 𝓝 (0 : Coord d),
        (F m).val (x,y) = coeff m (B y) * (power m).val x := by
  obtain ⟨δ, p, sub⟩ := Metric.mem_nhds_iff.mp v
  let χ : ContDiffBump (0 : Coord d × P) :=
    ⟨δ/2/2, δ/2, half_pos (half_pos p), half_lt_self (half_pos p)⟩
  let U : Set (Coord d × P) := univ ×ˢ ball (0:P) δ
  have op : IsOpen U := isOpen_univ.prod isOpen_ball
  have support : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro z hz
    rw [mem_closedBall, Prod.dist_eq] at hz
    exact ⟨mem_univ _, mem_ball.mpr ((le_max_right _ _).trans_lt
      (hz.trans_lt (half_lt_self p)))⟩
  let f (m : Index d) (z : Coord d × P) := coeff m (B z.2) * (power m).val z.1
  have sf (m) : ContDiffOn ℝ ∞ (f m) U :=
    ((reg m).comp contDiffOn_snd (show MapsTo Prod.snd U V from fun _ h ↦ sub h.2)).mul
      ((smooth (power m)).comp contDiff_fst).contDiffOn
  have sm (m) := (Division.flat_cutoff (S := ∅) op support χ.contDiff (sf m)
    (by simp [Division.FlatAlong])).1
  let F (m) : Smooth (Coord d × P) := ⟨fun z ↦ χ z • f m z, sm m⟩
  refine ⟨F, fun m ↦ χ.hasCompactSupport.mul_right (f' := f m), ?_⟩
  obtain ⟨W, hw, T, ht, high⟩ := mem_nhds_prod_iff.mp χ.eventuallyEq_one
  filter_upwards [ht] with y hy
  intro m
  filter_upwards [hw] with x hx
  have one : χ (x,y) = 1 := high (show (x,y) ∈ W ×ˢ T from ⟨hx,hy⟩)
  change χ (x,y) • f m (x,y) = _
  rw [one, one_smul]

theorem realize {V : Set P} (v : V ∈ 𝓝 (0:P)) {B : P → Series d} (reg : Regular V B) :
    ∃ G : Smooth (Coord d × P), joint d P G =ᶠ[𝓝 0] B := by
  obtain ⟨F, cp, agree⟩ := compact_terms v reg
  obtain ⟨r, p, G, sum⟩ := sum_jets F cp
  refine ⟨G, ?_⟩
  filter_upwards [agree] with y hy
  apply MvPowerSeries.ext
  intro m
  rw [sum, tsum_eq_single m]
  · rw [rescale_taylor _ _ (p m) (hy m), coeff_monomial_same]
  intro t ne
  rw [rescale_taylor _ _ (p t) (hy t), coeff_monomial, ite_eq_right (Ne.symm ne)]

theorem joint_surjective (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : Function.Surjective (jointMap d P) := by
  intro u
  obtain ⟨V, v, B, reg, h⟩ := u.property
  obtain ⟨G, e⟩ := realize v reg
  refine ⟨germ _ G, ?_⟩
  rw [jointMap_germ]
  exact Subtype.ext ((Germ.coe_eq.mpr e).trans h)

theorem base_surjective (d : ℕ) : Function.Surjective (baseMap d) := by
  intro a
  obtain ⟨G, e⟩ := realize (P := ℝ) univ_mem (regular_const _ a)
  refine ⟨germ _ (slice 0 G), ?_⟩
  rw [baseMap_germ, ← joint_slice]
  exact e.eq_of_nhds

end Submersion.Formal
