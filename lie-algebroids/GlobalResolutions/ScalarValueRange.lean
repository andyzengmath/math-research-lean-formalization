module

public import GlobalResolutions.ManifoldScalarValue
public import GlobalResolutions.MCChartJoint

@[expose] public section

/-!
# Recovering relative scalar forms from their values

Joint smoothness concerns the alternating field on the product of the
parameter space and the closed simplex. An ambient representative may
be chosen freely away from this product.
-/

open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open MCFunctions

variable {X Y : Type*} {p k : ℕ}

/-- Insert a single alternating field in its ordinary degree. -/
private def singleDegree (w : Form X ℝ p k) : Forms X ℝ p :=
  fun d => if h : k = d.val then h ▸ w else 0

private theorem formComponent_singleDegree (w : Form X ℝ p k) :
    formComponent (singleDegree w) k = w := by
  apply formComponent_eq
  intro hk
  simp [singleDegree]

private theorem pure_singleDegree (w : Form X ℝ p k) (x : X) :
    ScalarSlice.PureAt x k (singleDegree w) := by
  intro d hd t _
  rw [singleDegree, dite_eq_right (by omega)]
  rfl

private theorem changeParameter_singleDegree (g : Y → X) (w : Form X ℝ p k) :
    changeParameter g (singleDegree w) =
      singleDegree (fun z => w (g z.1, z.2) : Form Y ℝ p k) := by
  funext d z
  unfold changeParameter singleDegree
  split
  · subst k
    rfl
  · rfl

private theorem formComponent_changeParameter (g : Y → X) (U : Forms X ℝ p) (k : ℕ) :
    formComponent (changeParameter g U) k = fun z => formComponent U k (g z.1, z.2) := by
  funext z
  unfold formComponent
  split <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

private theorem smooth_singleDegree {w : Form E ℝ p k} (hw : SmoothForm P w) :
    SmoothForms P (singleDegree w) := by
  intro d
  rw [singleDegree]
  split
  · subst k
    exact hw
  · exact smoothForm_zero

private theorem smoothForm_iff_joint (w : Form E ℝ p k) :
    SmoothForm P w ↔
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) (fun (x : P) (t : ordered p) => w (x.val, t.val)) := by
  rw [joint_iff]
  simp only [SmoothForm, contMDiffOn_iff_contDiffOn]

namespace ScalarFamily

theorem exists_value_iff (b : P → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∃ a : Space P p, a ∈ part P p (k : ℤ) ∧ ∀ x t v, value x k t v a = b x t v) ↔
      ∃ F : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
        Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v := by
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    refine ⟨_, (smoothForm_iff_joint _).mp (hu.formComponent k), ?_⟩
    intro x t v
    exact (value_ofForm hu x k t v).symm.trans (ha x t v)
  · rintro ⟨F, hF, he⟩
    have hw : SmoothForm P (onProduct F) := by
      rw [smoothForm_iff_joint]
      simpa only [onProduct_apply] using hF
    have hs := smooth_singleDegree hw
    refine ⟨ofForm hs, (ofForm_mem hs).mpr (fun x _ => pure_singleDegree _ x), ?_⟩
    intro x t v
    rw [value_ofForm, formComponent_singleDegree, onProduct_apply]
    exact he x t v

end ScalarFamily

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H}

private theorem chartJoint_formComponent {U : Forms M ℝ p} (hu : ∀ x, ChartSmoothAt J U x)
    (k : ℕ) :
    ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ)
      (fun (x : M) (t : ordered p) => formComponent U k (x, t.val)) := by
  intro x
  obtain ⟨V, ho, hx, hs⟩ := hu x
  refine ⟨V, ho, hx, ?_⟩
  have h := (smoothForm_iff_joint _).mp (hs.formComponent k)
  rw [formComponent_changeParameter] at h
  exact h

private theorem chartSmooth_singleDegree {w : Form M ℝ p k}
    (hw : ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ)
      (fun (x : M) (t : ordered p) => w (x, t.val))) :
    ∀ x, ChartSmoothAt J (singleDegree w) x := by
  intro x
  obtain ⟨V, ho, hx, hs⟩ := hw x
  refine ⟨V, ho, hx, ?_⟩
  rw [changeParameter_singleDegree]
  exact smooth_singleDegree ((smoothForm_iff_joint _).mpr hs)

namespace ManifoldScalar

theorem exists_value_iff (J : ModelWithCorners ℝ E H)
    (b : M → ↥(ordered p) → (Fin k → Times p) → ℝ) :
    (∃ a : Space J M p, a ∈ part J M p (k : ℤ) ∧ ∀ x t v, value J x k t v a = b x t v) ↔
      ∃ F : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] ℝ,
        ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] ℝ) F ∧ ∀ x t v, F x t v = b x t v := by
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    refine ⟨_, chartJoint_formComponent hu k, ?_⟩
    intro x t v
    exact (value_ofForm hu x k t v).symm.trans (ha x t v)
  · rintro ⟨F, hF, he⟩
    let w : Form M ℝ p k := fun z => onTimes (F z.1) z.2
    have hs : ∀ x, ChartSmoothAt J (singleDegree w) x := by
      apply chartSmooth_singleDegree
      simpa only [w, onTimes_apply] using hF
    refine ⟨ofForm hs, (ofForm_mem hs).mpr (pure_singleDegree w), ?_⟩
    intro x t v
    rw [value_ofForm, formComponent_singleDegree]
    simpa only [w, onTimes_apply] using he x t v

end ManifoldScalar

end GlobalResolutions.Kernel.Bar
