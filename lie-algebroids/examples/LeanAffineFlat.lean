import GlobalResolutions

/-!
# Flat correction at the rank change

Vary a constant base point along the horizontal axis, with a possibly
nonzero two-form. Check the order of multiplication for nonidentity
initial conditions on an edge.
-/

open Set

noncomputable section

namespace GlobalResolutions.Affine.Examples

/-- A pure scale with initial translation c has translation exp(t) c. -/
theorem initial_translation (c t : ℝ) :
    (potential 0 (fun _ => ContinuousLinearMap.id ℝ ℝ) 0 ⟨1, c, one_pos⟩ t).b =
      Real.exp t * c := by
  simp [potential, weighted, radial]

/-- A primitive whose derivative takes the value one in the coordinate directions. -/
def areaPrimitive : OneForm Plane :=
  fun z => ContinuousLinearMap.fst ℝ ℝ ℝ z • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem area_nonzero (p : Plane) :
    curl univ areaPrimitive p (1, 0) (0, 1) = 1 := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  unfold curl areaPrimitive
  rw [fderivWithin_univ, h.fderiv]
  norm_num

/-- For σ = (x,0), take α₁ = 0, α₂ = x u and β = du. The correction
cancels the translation for every x, even when x = 0 and β is nonzero. -/
theorem axis_correction {S : Set Plane} (un : UniqueDiffOn ℝ S)
    {u : OneForm Plane} (hu : DifferentiableOn ℝ u S) (x : ℝ) :
    let a : OneForm Plane := 0
    let b : OneForm Plane := x • u
    BaseEquation S (fun _ => x) (fun _ => 0) a b ∧
      (∀ z ∈ S, ∀ v w, curl S b z v w = x * curl S u z v w) ∧
      Flat S (a + (fun _ : Plane => (0 : ℝ)) • u) (b - (fun _ : Plane => x) • u) := by
  let b : OneForm Plane := x • u
  have base : BaseEquation S (fun _ => x) (fun _ => 0) 0 b := by
    constructor
    · intro z hz
      simpa using hasFDerivWithinAt_const x z S (𝕜 := ℝ)
    · intro z hz
      exact hasFDerivWithinAt_const (0 : ℝ) z S
  have hb (z : Plane) (hz : z ∈ S) (v w : Plane) :
      curl S b z v w = x * curl S u z v w := by
    change curl S (fun t => x • u t) z v w = _
    simpa using curl_scale (un z hz) (hasFDerivWithinAt_const x z S)
      (hu z hz) v w
  refine ⟨base, hb, (flat_correction un (differentiableOn_const _) (hu.const_smul x)
    hu base (curl S u) ?_ ?_ (fun _ _ _ _ => rfl)).2⟩
  · intro z hz v w
    simp [curl]
  · intro z hz v w
    simpa [wedge, b] using hb z hz v w

theorem axis_area (x : ℝ) (p : Plane) :
    curl univ areaPrimitive p (1, 0) (0, 1) = 1 ∧
      curl univ (x • areaPrimitive) p (1, 0) (0, 1) = x ∧
      Flat univ (0 + (fun _ : Plane => (0 : ℝ)) • areaPrimitive)
        (x • areaPrimitive - (fun _ : Plane => x) • areaPrimitive) := by
  have hu : DifferentiableOn ℝ areaPrimitive univ := by
    intro z _
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).differentiableAt.differentiableWithinAt
  obtain ⟨_, eq, hf⟩ := axis_correction uniqueDiffOn_univ hu x
  refine ⟨area_nonzero p, ?_, hf⟩
  rw [eq p (mem_univ p), area_nonzero, mul_one]

#print axioms initial_translation
#print axioms area_nonzero
#print axioms axis_correction
#print axioms axis_area

end GlobalResolutions.Affine.Examples
