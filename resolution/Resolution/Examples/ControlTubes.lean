module

public import Resolution.Examples.ControlData

/-!
# The tubular neighborhoods in the control data

The neighborhoods `controlTube i` of the five strata of `ℝ × ℝ³` in the control data of
`degenerateStratum_isControlData` are tubular neighborhoods in the strict sense: with the retraction
`controlProj i` and the squared distance `controlDist i`, every one of them is an open disc bundle
in the product of the stratum and of a Euclidean space, whose dimension is the codimension of the
stratum.
-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- The space that contains the disc bundle of rank `k`. -/
private abbrev TubeSpace (k : ℕ) : Type := (ℝ × Coord 3) × Coord k

/-- The root is smooth on an open set. -/
private theorem controlTubes_root {k : ℕ} {t w : TubeSpace k → ℝ} (ht : ContDiff ℝ ∞ t)
    (hw : ContDiff ℝ ∞ w) :
    IsOpen {q | t q ≠ 0 ∧ 0 < t q ^ 2 + w q} ∧
      ContDiffOn ℝ ∞ (fun q ↦ signedRoot (t q) (w q)) {q | t q ≠ 0 ∧ 0 < t q ^ 2 + w q} :=
  ⟨(isOpen_ne_fun ht.continuous continuous_const).inter
      (isOpen_lt continuous_const ((ht.continuous.pow 2).add hw.continuous)),
    fun _ hq ↦ (contDiffAt_signedRoot ht.contDiffAt hw.contDiffAt hq.1 hq.2).contDiffWithinAt⟩

/-- Two roots in succession with opposite changes of the square cancel. -/
private theorem controlTubes_cancel {t w : ℝ} (ht : t ≠ 0) (h : 0 < t ^ 2 + w) :
    signedRoot (signedRoot t w) (-w) = t ∧ signedRoot (signedRoot t w) (-w) ^ 2 = t ^ 2 := by
  have pos : 0 < t ^ 2 + w + -w := by
    rw [add_neg_cancel_right]
    positivity
  have eq : signedRoot (signedRoot t w) (-w) = t := by
    rw [signedRoot_signedRoot ht h pos, add_neg_cancel, signedRoot_zero]
  exact ⟨eq, by rw [eq]⟩

/-- A point is given by its coordinates. -/
private theorem controlTubes_ext {p : ℝ × Coord 3} {f₀ f₁ f₂ f₃ : ℝ} (h₀ : f₀ = p.1)
    (h₁ : f₁ = p.2 0) (h₂ : f₂ = p.2 1) (h₃ : f₃ = p.2 2) :
    (f₀, (![f₁, f₂, f₃] : Coord 3)) = p :=
  Prod.ext h₀ (funext fun i ↦ by fin_cases i; exacts [h₁, h₂, h₃])

/-- If `v ≥ 0` is less than the squared radius `t ^ 2 / 2` of a fibre of the disc bundle, then
`t ≠ 0`, `t ^ 2 - v > 0` and `v < t ^ 2 - v`. -/
private theorem controlTubes_half {t v : ℝ} (h : v < t ^ 2 / 2) (hv : 0 ≤ v) :
    t ≠ 0 ∧ 0 < t ^ 2 + -v ∧ v < t ^ 2 + -v := by
  refine ⟨fun zero ↦ ?_, by linarith, by linarith⟩
  rw [zero] at h
  norm_num at h
  exact h.not_ge hv

/-- The conditions on the neighborhoods, the retractions and the distances that are contained in
`degenerateStratum_isControlData`. -/
private theorem controlTubes_retraction (i : Fin 5) :
    IsOpen (controlTube i) ∧ ContDiffOn ℝ ∞ (controlProj i) (controlTube i) ∧
      Set.MapsTo (controlProj i) (controlTube i) (degenerateStratum i) ∧
        ∀ q ∈ degenerateStratum i, q ∈ controlTube i ∧ controlProj i q = q ∧ controlDist i q = 0 :=
  have h := degenerateStratum_isControlData
  ⟨h.isOpen i, h.contDiffOn_proj i, h.mapsTo i, fun q hq ↦
    ⟨h.subset i hq, h.proj_eq i q hq, (h.dist_eq_zero_iff i q (h.subset i hq)).mpr hq⟩⟩

/-- The disc bundle over the stratum `{x = 0, s < 0}`, with the normal coordinate `x`. -/
private theorem controlTubes_one :
    IsTube (degenerateStratum 1) (controlTube 1) (controlProj 1) (controlDist 1) 1 := by
  obtain ⟨op, smooth⟩ := controlTubes_root (k := 1) (t := fun q ↦ q.1.1)
    (w := fun q ↦ -q.2 0 ^ 2) (by fun_prop) (by fun_prop)
  obtain ⟨b₁, b₂, b₃, b₄⟩ := controlTubes_retraction 1
  refine ⟨b₁, b₂, b₃, b₄, fun p ↦ ![p.2 0], fun q ↦ q.1 ^ 2, _,
    fun q ↦ (signedRoot q.1.1 (-q.2 0 ^ 2), ![q.2 0, q.1.2 1, q.1.2 2]), ?_, ?_, ?_, op, ?_,
    fun p hp ↦ ?_, fun q hq v hv ↦ ?_⟩
  · exact (contDiff_pi.mpr fun i ↦ by fin_cases i; simp; fun_prop).contDiffOn
  · exact ContDiff.contDiffOn (by fun_prop)
  · intro q hq
    have : q.1 ≠ 0 := ne_of_lt hq.2
    positivity
  · exact smooth.prodMk (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> simp <;> fun_prop).contDiffOn
  · obtain ⟨ne, pos⟩ := controlTube_ne_zero.1 hp
    have sq := signedRoot_sq ne pos.le
    refine ⟨by simp [controlDist], ?_, ?_⟩
    · simp [controlProj, sq, sq_pos_of_ne_zero ne]
    · exact controlTubes_ext (controlTubes_cancel ne pos).1 rfl rfl rfl
  · have neg : q.1 < 0 := hq.2
    have pos : 0 < q.1 ^ 2 + -v 0 ^ 2 := by simpa [← sub_eq_add_neg] using hv
    refine ⟨⟨neg.ne, pos⟩, (signedRoot_neg_iff neg.ne pos).mpr neg, ?_,
      funext fun i ↦ by fin_cases i; rfl⟩
    have cancel := (controlTubes_cancel neg.ne pos).1
    rw [neg_neg] at cancel
    exact controlTubes_ext cancel hq.1.symm rfl rfl

/-- The disc bundle over the stratum `{x = s = 0, y ≠ 0}`, with the normal coordinates `s`
and `x`. -/
private theorem controlTubes_two :
    IsTube (degenerateStratum 2) (controlTube 2) (controlProj 2) (controlDist 2) 2 := by
  obtain ⟨op, smooth⟩ := controlTubes_root (k := 2) (t := fun q ↦ q.1.2 1)
    (w := fun q ↦ -(q.2 0 ^ 2 + q.2 1 ^ 2)) (by fun_prop) (by fun_prop)
  obtain ⟨b₁, b₂, b₃, b₄⟩ := controlTubes_retraction 2
  refine ⟨b₁, b₂, b₃, b₄, fun p ↦ ![p.1, p.2 0], fun q ↦ q.2 1 ^ 2 / 2, _,
    fun q ↦ (q.2 0, ![q.2 1, signedRoot (q.1.2 1) (-(q.2 0 ^ 2 + q.2 1 ^ 2)), q.1.2 2]),
    ?_, ?_, ?_, op, ?_, fun p hp ↦ ?_, fun q hq v hv ↦ ?_⟩
  · exact (contDiff_pi.mpr fun i ↦ by fin_cases i <;> simp <;> fun_prop).contDiffOn
  · exact ContDiff.contDiffOn (by fun_prop)
  · intro q hq
    have : q.2 1 ≠ 0 := hq.2.2
    positivity
  · refine ContDiffOn.prodMk (ContDiff.contDiffOn (by fun_prop)) (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact ContDiff.contDiffOn (f := fun q : TubeSpace 2 ↦ q.2 1) (by fun_prop)
    · exact smooth
    · exact ContDiff.contDiffOn (f := fun q : TubeSpace 2 ↦ q.1.2 2) (by fun_prop)
  · obtain ⟨ne, pos⟩ := controlTube_ne_zero.2.1 hp
    have sq := signedRoot_sq ne pos.le
    have lt : p.1 ^ 2 + p.2 0 ^ 2 < p.2 1 ^ 2 := hp
    refine ⟨by simp [controlDist, Fin.sum_univ_two], ?_, ?_⟩
    · simp only [controlProj, Fin.sum_univ_two]
      simp [sq]
      linarith
    · exact controlTubes_ext rfl rfl (controlTubes_cancel ne pos).1 rfl
  · rw [Fin.sum_univ_two] at hv
    obtain ⟨ne, pos, lt⟩ := controlTubes_half hv (by positivity)
    refine ⟨⟨ne, pos⟩, ?_, ?_, funext fun i ↦ by fin_cases i <;> rfl⟩
    · have sq := signedRoot_sq ne pos.le
      exact (show v 0 ^ 2 + v 1 ^ 2 < signedRoot (q.2 1) (-(v 0 ^ 2 + v 1 ^ 2)) ^ 2 from
        sq ▸ lt)
    · have cancel := (controlTubes_cancel ne pos).1
      rw [neg_neg] at cancel
      exact controlTubes_ext hq.2.1.symm hq.1.symm cancel rfl

/-- The disc bundle over the stratum `{x = y = 0, 0 < s}`, with the normal coordinates `x`
and `y`. -/
private theorem controlTubes_three :
    IsTube (degenerateStratum 3) (controlTube 3) (controlProj 3) (controlDist 3) 2 := by
  obtain ⟨op, smooth⟩ := controlTubes_root (k := 2) (t := fun q ↦ q.1.1)
    (w := fun q ↦ -(q.2 0 ^ 2 + q.2 1 ^ 2)) (by fun_prop) (by fun_prop)
  obtain ⟨b₁, b₂, b₃, b₄⟩ := controlTubes_retraction 3
  refine ⟨b₁, b₂, b₃, b₄, fun p ↦ ![p.2 0, p.2 1], fun q ↦ q.1 ^ 2 / 2, _,
    fun q ↦ (signedRoot q.1.1 (-(q.2 0 ^ 2 + q.2 1 ^ 2)), ![q.2 0, q.2 1, q.1.2 2]),
    ?_, ?_, ?_, op, ?_, fun p hp ↦ ?_, fun q hq v hv ↦ ?_⟩
  · exact (contDiff_pi.mpr fun i ↦ by fin_cases i <;> simp <;> fun_prop).contDiffOn
  · exact ContDiff.contDiffOn (by fun_prop)
  · intro q hq
    have : 0 < q.1 := hq.2.2
    positivity
  · exact smooth.prodMk (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> simp <;> fun_prop).contDiffOn
  · obtain ⟨ne, pos⟩ := controlTube_ne_zero.2.2 hp
    have sq := signedRoot_sq ne pos.le
    have lt : p.2 0 ^ 2 + p.2 1 ^ 2 < p.1 ^ 2 := hp.2
    refine ⟨by simp [controlDist, Fin.sum_univ_two], ?_, ?_⟩
    · simp only [controlProj, Fin.sum_univ_two]
      simp [sq]
      linarith
    · exact controlTubes_ext (controlTubes_cancel ne pos).1 rfl rfl rfl
  · rw [Fin.sum_univ_two] at hv
    obtain ⟨ne, pos, lt⟩ := controlTubes_half hv (by positivity)
    refine ⟨⟨ne, pos⟩, ⟨(signedRoot_pos_iff ne pos).mpr hq.2.2, ?_⟩, ?_,
      funext fun i ↦ by fin_cases i <;> rfl⟩
    · have sq := signedRoot_sq ne pos.le
      exact (show v 0 ^ 2 + v 1 ^ 2 < signedRoot q.1 (-(v 0 ^ 2 + v 1 ^ 2)) ^ 2 from sq ▸ lt)
    · have cancel := (controlTubes_cancel ne pos).1
      rw [neg_neg] at cancel
      exact controlTubes_ext cancel hq.1.symm hq.2.1.symm rfl

/-- The disc bundle over the line `{x = y = s = 0}`, with the normal coordinates `s`, `x`
and `y`. -/
private theorem controlTubes_four :
    IsTube (degenerateStratum 4) (controlTube 4) (controlProj 4) (controlDist 4) 3 := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := controlTubes_retraction 4
  refine ⟨b₁, b₂, b₃, b₄, fun p ↦ ![p.1, p.2 0, p.2 1], fun _ ↦ 1, Set.univ,
    fun q ↦ (q.2 0, ![q.2 1, q.2 2, q.1.2 2]), ?_, contDiffOn_const, fun _ _ ↦ one_pos,
    isOpen_univ, ?_, fun p hp ↦ ?_, fun q hq v hv ↦ ?_⟩
  · exact (contDiff_pi.mpr fun i ↦ by fin_cases i <;> simp <;> fun_prop).contDiffOn
  · exact (ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> simp <;> fun_prop)).contDiffOn
  · have lt : p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < 1 := hp
    exact ⟨by simp [controlDist, Fin.sum_univ_three], by simpa [Fin.sum_univ_three] using lt,
      controlTubes_ext rfl rfl rfl rfl⟩
  · rw [Fin.sum_univ_three] at hv
    exact ⟨trivial, hv, controlTubes_ext hq.2.2.symm hq.1.symm hq.2.1.symm rfl,
      funext fun i ↦ by fin_cases i <;> rfl⟩

/-- The open stratum is its own neighborhood. -/
private theorem controlTubes_zero :
    IsTube (degenerateStratum 0) (controlTube 0) (controlProj 0) (controlDist 0) 0 :=
  have ⟨b₁, b₂, b₃, b₄⟩ := controlTubes_retraction 0
  ⟨b₁, b₂, b₃, b₄, fun _ ↦ 0, fun _ ↦ 1, Set.univ, Prod.fst, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ one_pos, isOpen_univ, contDiff_fst.contDiffOn,
    fun _ _ ↦ ⟨by simp [controlDist], by simp, rfl⟩,
    fun _ hq _ _ ↦ ⟨trivial, hq, rfl, funext fun i ↦ i.elim0⟩⟩

/-- The neighborhoods in the control data for the family of corank two are tubular neighborhoods:
the neighborhood `controlTube i` of the stratum `degenerateStratum i` is an open disc bundle of rank
`![0, 1, 2, 2, 3] i`, the codimension of the stratum. The retraction of the disc bundle is
`controlProj i` and the square of the norm in its fibres is `controlDist i`. -/
theorem degenerateStratum_isTube (i : Fin 5) :
    IsTube (degenerateStratum i) (controlTube i) (controlProj i) (controlDist i)
      ((![0, 1, 2, 2, 3] : Fin 5 → ℕ) i) := by
  fin_cases i
  exacts [controlTubes_zero, controlTubes_one, controlTubes_two, controlTubes_three,
    controlTubes_four]

end Resolution
