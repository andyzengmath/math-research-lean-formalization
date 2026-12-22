module

public import Submersion.PowerIdeal.Row

/-!
# From the local polynomial ideals to one global membership test

Lift each list of germ coefficients to global representatives first.
The original cutoffs patch the lists near all centers. Division by the
energy then represents the residual away from the common zero set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eval_sum {ι : Type} [Fintype ι] (f : ι → Smooth E) (x : E) :
    (∑ i, f i).val x = ∑ i, (f i).val x := by
  let ev := (Pi.evalRingHom (fun _ : E ↦ ℝ) x).comp (smoothRing E).subtype
  exact map_sum ev f Finset.univ

def combine (c : Fin 4 → Ring) : Ring := ∑ i, c i * row i

theorem combine_val (c : Fin 4 → Ring) (x : Space) :
    (combine c).val x = ∑ i, (c i).val x * (row i).val x :=
  eval_sum (fun i ↦ c i * row i) x

theorem mem_iff {f : Ring} : f ∈ ideal ↔ ∃ c, combine c = f :=
  Ideal.mem_span_range_iff_exists_fun

theorem combine_mem (c : Fin 4 → Ring) : combine c ∈ ideal := mem_iff.mpr ⟨c, rfl⟩

def model (n : ℕ) (i : Fin 4) : Ring :=
  ⟨fun x ↦ form n x i ^ order n, (form_smooth n i).pow _⟩

def localIdeal (n : ℕ) : Ideal (SmoothGerm (𝓝 (center n))) :=
  rowIdeal (fun i ↦ germ _ (model n i))

theorem row_germ (n : ℕ) (i : Fin 4) :
    germ (𝓝 (center n)) (model n i) = germ _ (row i) := by
  apply germ_eq.mpr
  filter_upwards [ball_mem_nhds (center n) (by norm_num : (0:ℝ) < 2)] with x hx
  exact (normal (mem_ball.mp hx) i).symm

theorem local_mem {f : Ring} (n : ℕ) :
    germ (𝓝 (center n)) f ∈ localIdeal n ↔
      ∃ g ∈ ideal, g.val =ᶠ[𝓝 (center n)] f.val := by
  change _ ∈ Ideal.span (range (fun i ↦ germ (𝓝 (center n)) (model n i))) ↔ _
  rw [Ideal.mem_span_range_iff_exists_fun]
  simp only [row_germ]
  constructor
  · rintro ⟨q, h⟩
    choose c hc using fun i ↦ germ_surjective (𝓝 (center n)) (q i)
    refine ⟨combine c, combine_mem _, germ_eq.mp ?_⟩
    simp only [combine, map_sum, map_mul, hc]
    exact h
  · rintro ⟨g, hg, h⟩
    obtain ⟨c, rfl⟩ := mem_iff.mp hg
    refine ⟨fun i ↦ germ _ (c i), ?_⟩
    simpa only [combine, map_sum, map_mul] using germ_eq.mpr h

theorem residual_mem {f : Ring} (off : ∀ n, f.val =ᶠ[𝓝 (center n)] (fun _ ↦ 0)) :
    f ∈ ideal := by
  let v (i : Fin 4) (x : Space) := f.val x * (row i).val x / energy x
  have smooth (i) : ContDiff ℝ ∞ (v i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ centers
    · obtain ⟨n, rfl⟩ := hx
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [off n] with t ht
      simp [v, ht]
    · have sf : ContDiff ℝ ∞ f.val := f.property
      exact (sf.contDiffAt.mul (smooth_row i).contDiffAt).div
        energy_smooth.contDiffAt (energy_pos hx).ne'
  refine mem_iff.mpr ⟨fun i ↦ ⟨v i, smooth i⟩, Subtype.ext (funext fun x ↦ ?_)⟩
  rw [combine_val]
  by_cases hx : x ∈ centers
  · obtain ⟨n, rfl⟩ := hx
    simp [row_center, (off n).eq_of_nhds]
  · change ∑ i, v i x * (row i).val x = f.val x
    simp only [v, div_mul_eq_mul_div, mul_assoc, ← sq, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (energy_pos hx).ne'

theorem local_characterization {f : Ring} :
    f ∈ ideal ↔ ∀ n, germ (𝓝 (center n)) f ∈ localIdeal n := by
  constructor
  · exact fun h n ↦ (local_mem n).mpr ⟨f, h, EventuallyEq.rfl⟩
  intro h
  have rep (n : ℕ) : ∃ c, (combine c).val =ᶠ[𝓝 (center n)] f.val := by
    obtain ⟨g, hg, e⟩ := (local_mem n).mp (h n)
    obtain ⟨c, rfl⟩ := mem_iff.mp hg
    exact ⟨c, e⟩
  choose c hc using rep
  let u (i : Fin 4) (n : ℕ) (x : Space) := eta n x * (c n i).val x
  have sup (i) : Supported (u i) := by
    intro n x hx
    exact mul_eq_zero_of_left ((eta n).zero_of_le_dist
      ((by norm_num [eta] : (eta n).rOut ≤ 3).trans hx)) _
  let U (i) : Ring := ⟨fun x ↦ ∑' n, u i n x,
    (sup i).smooth fun n ↦ (eta n).contDiff.mul (c n i).property⟩
  have agree (n) : (combine U).val =ᶠ[𝓝 (center n)] f.val := by
    apply EventuallyEq.trans _ (hc n)
    filter_upwards [ball_mem_nhds (center n) (by norm_num : (0:ℝ) < 2)] with x hx
    rw [combine_val, combine_val]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun t ↦ t * (row i).val x) ?_
    have d := mem_ball.mp hx
    change ∑' j, u i j x = (c n i).val x
    rw [(sup i).single (n := n) (by linarith)]
    simp only [u, (eta n).one_of_mem_closedBall d.le, one_mul]
  have rest : f - combine U ∈ ideal := by
    apply residual_mem
    intro n
    filter_upwards [agree n] with x hx
    exact sub_eq_zero.mpr hx.symm
  simpa using ideal.add_mem rest (combine_mem U)

end Submersion.PowerIdeal
