module

public import GlobalResolutions.AffineHorn

@[expose] public section

/-!
# Smooth horn projections and unique higher fillers

The matching space has one coordinate for every visible root entry.
In these global charts restriction is a split linear projection. We
check the actual derivative, smoothness on parameter families and
uniqueness above simplicial dimension two.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

open RootData

variable {V : Type*} {r : V}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Horn.Smooth (H : E → Horn r) : Prop :=
  ∀ d, Nerve.Smooth (fun t => (H t).face d)

theorem Nerve.Smooth.horn {S : E → Nerve V} (h : Nerve.Smooth S) (r : V) :
    Horn.Smooth (fun t => (S t).horn r) :=
  fun d => h.pull (fun i : Other d.1 => i.1)

namespace Horn

variable [LinearOrder V] [Fintype V]

theorem Smooth.chart {H : E → Horn r} (h : Smooth H) (d₀ : Other r) :
    ContDiff ℝ ∞ (fun t => chart d₀ (H t)) := by
  change ContDiff ℝ ∞ (fun t => read d₀ (H t))
  refine ((h d₀).vertex (rootIn d₀)).prodMk ((contDiff_pi.mpr ?_).prodMk (contDiff_pi.mpr ?_))
  · intro i
    exact (PosAff.smooth_iff _).mp ((h i.2.choose).edge (rootIn i.2.choose)
      ⟨i.1.1, i.2.choose_spec⟩)
  · intro p
    exact (h p.2.choose).label (rootIn p.2.choose)
      ⟨p.1.1.1.1, p.2.choose_spec.1⟩ ⟨p.1.1.2.1, p.2.choose_spec.2⟩

theorem smooth_fill_of_chart (d₀ : Other r) (H : E → Horn r)
    (h : ContDiff ℝ ∞ (fun t => chart d₀ (H t))) :
    Nerve.Smooth (fun t => fill d₀ (H t)) := by
  rw [Nerve.smooth_iff_chart _ r]
  simp only [fill, Equiv.apply_symm_apply]
  exact (LinearMap.toContinuousLinearMap (includeData r)).contDiff.comp h

/-- The chart smooth structure is precisely the one tested on each facet. -/
theorem smooth_iff_chart (H : E → Horn r) (d₀ : Other r) :
    Smooth H ↔ ContDiff ℝ ∞ (fun t => chart d₀ (H t)) := by
  refine ⟨fun h => h.chart d₀, fun h => ?_⟩
  simpa only [horn_fill] using (smooth_fill_of_chart d₀ H h).horn r

theorem smooth_fill (d₀ : Other r) {H : E → Horn r} (h : Smooth H) :
    Nerve.Smooth (fun t => fill d₀ (H t)) :=
  smooth_fill_of_chart d₀ H (h.chart d₀)

/-- A single split linear projection describes the entire horn map. -/
theorem projection_formula (d₀ : Other r) :
    chart d₀ ∘ Nerve.horn r ∘ (Nerve.chart r).symm =
      ⇑(LinearMap.toContinuousLinearMap (project r)) := by
  funext x
  change read d₀ (((Nerve.chart r).symm x).horn r) = project r x
  rw [read_horn, Equiv.apply_symm_apply]

theorem split_derivative (d₀ : Other r) :
    ∃ (P : Coordinates r →L[ℝ] Space r) (J : Space r →L[ℝ] Coordinates r),
      Function.RightInverse J P ∧
      ∀ x, HasFDerivAt (chart d₀ ∘ Nerve.horn r ∘ (Nerve.chart r).symm) P x := by
  refine ⟨LinearMap.toContinuousLinearMap (project r),
    LinearMap.toContinuousLinearMap (includeData r), project_include r, ?_⟩
  rw [projection_formula]
  exact fun _ => ContinuousLinearMap.hasFDerivAt _

/-- In dimension at least three some included facet contains each
pair of nonroot vertices and the root. -/
theorem spare (high : 4 ≤ Fintype.card V) (i j : Other r) :
    ∃ d : Other r, i.1 ≠ d.1 ∧ j.1 ≠ d.1 := by
  by_contra none
  have sub : (Finset.univ : Finset (Other r)) ⊆ {i, j} := by
    intro d _
    by_contra miss
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at miss
    exact none ⟨d, fun h => miss.1 (Subtype.ext h.symm), fun h => miss.2 (Subtype.ext h.symm)⟩
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le i {j})
  rw [Finset.card_univ, card_other, Finset.card_singleton] at le
  omega

theorem project_injective (high : 4 ≤ Fintype.card V) :
    Function.Injective (project r) := by
  intro x y he
  refine Prod.ext (congrArg (fun z : Space r => z.1) he) (Prod.ext ?_ ?_)
  · funext i
    obtain ⟨d, hi, _⟩ := spare high i i
    exact congrArg (fun z : Space r => z.2.1 ⟨i, d, hi⟩) he
  · funext p
    exact congrArg (fun z : Space r => z.2.2 ⟨p, spare high p.1.1 p.1.2⟩) he

theorem injective (d₀ : Other r) (high : 4 ≤ Fintype.card V) :
    Function.Injective (Nerve.horn r) := by
  intro S T h
  apply (Nerve.chart r).injective
  apply project_injective high
  rw [← read_horn d₀, ← read_horn d₀, h]

def firstFace {n : ℕ} (r : Fin (n + 2)) : Other r :=
  ⟨r.succAbove 0, Fin.succAbove_ne _ _⟩

end Horn

/-- A filler for every positive-dimensional horn, natural under change of
smooth parameters. The chart derivative has a continuous linear right inverse. -/
theorem horn_submersion {n : ℕ} (r : Fin (n + 2)) :
    Function.Surjective (Nerve.horn r) ∧
      ∃ (P : Coordinates r →L[ℝ] Horn.Space r) (J : Horn.Space r →L[ℝ] Coordinates r),
        Function.RightInverse J P ∧
        ∀ x, HasFDerivAt (Horn.chart (Horn.firstFace r) ∘ Nerve.horn r ∘
          (Nerve.chart r).symm) P x :=
  ⟨Horn.surjective (Horn.firstFace r), Horn.split_derivative (Horn.firstFace r)⟩

theorem smooth_horn_filler {n : ℕ} {r : Fin (n + 2)}
    (H : E → Horn r) (hH : Horn.Smooth H) :
    ∃ S : E → Nerve (Fin (n + 2)), Nerve.Smooth S ∧ ∀ t, (S t).horn r = H t :=
  ⟨fun t => Horn.fill (Horn.firstFace r) (H t), Horn.smooth_fill _ hH,
    fun _ => Horn.horn_fill _ _⟩

theorem higher_horn_unique {n : ℕ} {r : Fin (n + 4)} (H : Horn r) :
    ∃! S : Nerve (Fin (n + 4)), S.horn r = H := by
  let d := Horn.firstFace r
  exact ⟨Horn.fill d H, Horn.horn_fill d H, fun S h =>
    Horn.injective d (by simp) (h.trans (Horn.horn_fill d H).symm)⟩

end GlobalResolutions.Affine
