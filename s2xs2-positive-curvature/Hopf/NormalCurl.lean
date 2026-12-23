import Hopf.NormalStationary

/-!
# Angular curl of the first and mixed normal variations

For each variation, a one-form absorbs derivatives of the test field. Commuting the
angular derivatives kills its symmetrized gradient, leaving the contracted normal operator.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

theorem curl_of_gradient {x : Param} {m k : Param → Param → Param → ℝ}
    {c : Param → Param → ℝ} (hc : ∀ i, ContDiffAt ℝ ∞ (c i) x)
    (hk : ∀ i j, ContDiffAt ℝ ∞ (k i j) x)
    (hm : ∀ i j, m i j =ᶠ[𝓝 x] fun y ↦ d i (c j) y + d j (c i) y - 2 * k i j y) :
    traceCurl m x = -2 * traceCurl k x := by
  have part (a b i j : Param) :
      d a (d b (m i j)) x = d a (d b (d i (c j))) x + d a (d b (d j (c i))) x -
        2 * d a (d b (k i j)) x := by
    rw [dd_congr (hm i j), dd_sub ((smooth_d (hc j) i).add (smooth_d (hc i) j))
      (contDiffAt_const.mul (hk i j)), dd_add (smooth_d (hc j) i) (smooth_d (hc i) j),
      dd_scale (hk i j)]
  simp only [traceCurl, angularCurl, part]
  rw [d_triple (hc eU) eV eV eU, d_comm (smooth_d (hc eU) eV) eV eU,
    d_triple (hc eV) eU eU eV]
  ring

section Calculus

variable {X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {z : X}

private theorem d_eval {A : X → P →L[ℝ] Q} {u : X → P}
    (hA : ContDiffAt ℝ ∞ A z) (hu : ContDiffAt ℝ ∞ u z) (i : X) :
    d i (fun y ↦ A y (u y)) z = d i A z (u z) + A z (d i u z) := by
  have h := (hA.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hu.differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv i).trans (by simp [d, add_comm])

private theorem d_eval_const {A : X → P →L[ℝ] Q}
    (hA : ContDiffAt ℝ ∞ A z) (p : P) (i : X) :
    d i (fun y ↦ A y p) z = d i A z p := by
  simpa [d] using d_eval hA (contDiffAt_const (c := p)) i

private theorem d_after {u : X → P} (L : P →L[ℝ] Q)
    (hu : ContDiffAt ℝ ∞ u z) (i : X) :
    d i (fun y ↦ L (u y)) z = L (d i u z) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp z (hu.differentiableAt (by simp)).hasFDerivAt).fderiv i

end Calculus

private theorem sym_derivative {M : Tensor} {z : Space} (hM : ContDiffAt ℝ ∞ M z)
    (hs : ∀ᶠ q in 𝓝 z, sym (M q)) (i : Space) : sym (d i M z) := by
  intro a b
  have eq : (fun q ↦ M q a b) =ᶠ[𝓝 z] fun q ↦ M q b a := hs.mono fun _ h ↦ h a b
  simpa only [d_eval_const (hM.clm_apply contDiffAt_const), d_eval_const hM] using d_congr eq i

private def metricAt (M : Tensor) (y : Param) : Metric := M (hor y)

private def firstAt (M : Tensor) (y : Param) : First := fderiv ℝ M (hor y)

private def normalField (w : Param → Param) (y : Param) := ver (w y)

private def evalTwo (A : Param → Metric) (u v : Param → Space) (y : Param) :=
  A y (u y) (v y)

private def alongNormal (M : Tensor) (f : Param → Param) (y : Param) : Metric :=
  firstAt M y (normalField f y)

/-- The one-form whose symmetrized derivative occurs in the first variation. -/
private def oneForm (M : Tensor) (w : Param → Param) (j : Param) :=
  evalTwo (metricAt M) (normalField w) (fun _ ↦ hor j)

/-- Variation of the one-form in the direction of the second graph field. -/
private def mixedForm (M : Tensor) (w f : Param → Param) (j y : Param) :=
  evalTwo (alongNormal M f) (normalField w) (fun _ ↦ hor j) y +
    evalTwo (metricAt M) (normalField w) (normalField (d j f)) y

variable {M : Tensor} {w f : Param → Param} {x : Param}

private theorem smooth_metricAt (hM : ContDiffAt ℝ ∞ M (hor x)) :
    ContDiffAt ℝ ∞ (metricAt M) x :=
  hM.comp x hor.contDiff.contDiffAt

private theorem smooth_firstAt (hM : ContDiffAt ℝ ∞ M (hor x)) :
    ContDiffAt ℝ ∞ (firstAt M) x :=
  (hM.fderiv_right (m := ∞) (by simp)).comp x hor.contDiff.contDiffAt

private theorem smooth_normalField (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (normalField w) x :=
  ver.contDiff.contDiffAt.comp x hw

private theorem smooth_evalTwo {A : Param → Metric} {u v : Param → Space}
    (hA : ContDiffAt ℝ ∞ A x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (evalTwo A u v) x :=
  (hA.clm_apply hu).clm_apply hv

private theorem smooth_alongNormal (hM : ContDiffAt ℝ ∞ M (hor x)) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (alongNormal M f) x :=
  (smooth_firstAt hM).clm_apply (smooth_normalField hf)

private theorem d_evalTwo {A : Param → Metric} {u v : Param → Space}
    (hA : ContDiffAt ℝ ∞ A x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (i : Param) :
    d i (evalTwo A u v) x =
      d i A x (u x) (v x) + A x (d i u x) (v x) + A x (u x) (d i v x) := by
  unfold evalTwo
  rw [d_eval (hA.clm_apply hu) hv, d_eval hA hu, add_apply]

private theorem d_restrict {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Space → Y} (hP : ContDiffAt ℝ ∞ P (hor x)) (i : Param) :
    d i (fun y ↦ P (hor y)) x = fderiv ℝ P (hor x) (hor i) :=
  DFunLike.congr_fun ((hP.differentiableAt (by simp)).hasFDerivAt.comp x hor.hasFDerivAt).fderiv i

private theorem d_metricAt (hM : ContDiffAt ℝ ∞ M (hor x)) (i : Param) :
    d i (metricAt M) x = fderiv ℝ M (hor x) (hor i) := d_restrict hM i

private theorem d_normalField (hw : ContDiffAt ℝ ∞ w x) (i : Param) :
    d i (normalField w) x = ver (d i w x) := d_after ver hw i

private theorem d_firstAt (hM : ContDiffAt ℝ ∞ M (hor x)) (i : Param) :
    d i (firstAt M) x = fderiv ℝ (fderiv ℝ M) (hor x) (hor i) :=
  d_restrict (hM.fderiv_right (m := ∞) (by simp)) i

private theorem d_alongNormal (hM : ContDiffAt ℝ ∞ M (hor x)) (hf : ContDiffAt ℝ ∞ f x)
    (i : Param) :
    d i (alongNormal M f) x = fderiv ℝ (fderiv ℝ M) (hor x) (hor i) (ver (f x)) +
      fderiv ℝ M (hor x) (ver (d i f x)) := by
  unfold alongNormal
  rw [d_eval (smooth_firstAt hM) (smooth_normalField hf), d_normalField hf]
  rw [d_firstAt hM]
  rfl

private theorem d_oneForm (hM : ContDiffAt ℝ ∞ M (hor x)) (hw : ContDiffAt ℝ ∞ w x)
    (i j : Param) :
    d i (oneForm M w j) x = fderiv ℝ M (hor x) (hor i) (ver (w x)) (hor j) +
      M (hor x) (ver (d i w x)) (hor j) := by
  unfold oneForm
  rw [d_evalTwo (smooth_metricAt hM) (smooth_normalField hw) contDiffAt_const,
    d_metricAt hM, d_normalField hw]
  simp [d, metricAt, normalField]

private theorem d_mixedForm (hM : ContDiffAt ℝ ∞ M (hor x))
    (hw : ContDiffAt ℝ ∞ w x) (hf : ContDiffAt ℝ ∞ f x) (i j : Param) :
    d i (mixedForm M w f j) x =
      fderiv ℝ (fderiv ℝ M) (hor x) (hor i) (ver (f x)) (ver (w x)) (hor j) +
      fderiv ℝ M (hor x) (ver (d i f x)) (ver (w x)) (hor j) +
      fderiv ℝ M (hor x) (ver (f x)) (ver (d i w x)) (hor j) +
      fderiv ℝ M (hor x) (hor i) (ver (w x)) (ver (d j f x)) +
      M (hor x) (ver (d i w x)) (ver (d j f x)) +
      M (hor x) (ver (w x)) (ver (d i (d j f) x)) := by
  have h₁ := smooth_alongNormal hM hf
  have h₂ := smooth_metricAt hM
  have h₃ := smooth_normalField hw
  have h₄ := smooth_normalField (smooth_d hf j)
  unfold mixedForm
  rw [d_add ((smooth_evalTwo h₁ h₃ contDiffAt_const).differentiableAt (by simp))
    ((smooth_evalTwo h₂ h₃ h₄).differentiableAt (by simp)), d_evalTwo h₁ h₃ contDiffAt_const,
    d_evalTwo h₂ h₃ h₄, d_alongNormal hM hf, d_metricAt hM, d_normalField hw,
    d_normalField (smooth_d hf j)]
  simp only [normalField, metricAt, alongNormal, firstAt, d, fderiv_const_apply,
    zero_apply, map_zero, add_zero, add_apply]
  ring

private theorem sym_second {z : Space} (hs : ∀ᶠ q in 𝓝 z, sym (M q))
    (hm : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ M q) (a b : Space) :
    sym (fderiv ℝ (fderiv ℝ M) z a b) := by
  rw [← d_d hm.self_of_nhds]
  apply sym_derivative (smooth_d hm.self_of_nhds b)
  filter_upwards [hm, hs.eventually_nhds] with q hq hsq
  exact sym_derivative hq hsq b

private theorem first_gradient (h : Regular M x) (hw : ContDiffAt ℝ ∞ w x) (i j : Param) :
    firstEntry M w i j x = d i (oneForm M w j) x + d j (oneForm M w i) x -
      2 * shape M x i j (w x) := by
  have hm := h.smooth.self_of_nhds
  have hs := h.symmetric.self_of_nhds
  rw [d_oneForm hm hw, d_oneForm hm hw]
  change _ = _ + _ - 2 * lowered (hor i) (hor j) (fderiv ℝ M (hor x)) (ver (w x))
  rw [lowered_apply]
  simp only [firstEntry]
  have symC (a b c : Space) :
      fderiv ℝ M (hor x) a b c = fderiv ℝ M (hor x) a c b :=
    sym_derivative hm h.symmetric a b c
  rw [symC (hor i) (ver (w x)) (hor j), symC (hor j) (ver (w x)) (hor i),
    hs (hor i) (ver (d j w x))]
  ring

private theorem mixed_gradient (h : Regular M x)
    (hw : ContDiffAt ℝ ∞ w x) (hf : ContDiffAt ℝ ∞ f x) (i j : Param) :
    bothEntry M w f i j x = d i (mixedForm M w f j) x + d j (mixedForm M w f i) x -
      2 * jacobi (coeff M) f x i j (w x) := by
  have hm := h.smooth.self_of_nhds
  rw [d_mixedForm hm hw hf, d_mixedForm hm hw hf]
  simp only [bothEntry, jacobi, add_apply, B_apply, U_apply, A_apply, lowered_apply]
  generalize hR : fderiv ℝ (fderiv ℝ M) (hor x) = R
  generalize hC : fderiv ℝ M (hor x) = C
  generalize hA : M (hor x) = A
  have sa (a b : Space) : A a b = A b a := hA ▸ h.symmetric.self_of_nhds a b
  have sc (a b c : Space) : C a b c = C a c b := hC ▸ sym_derivative hm h.symmetric a b c
  have sr (a b c e : Space) : R a b c e = R a b e c :=
    hR ▸ sym_second h.symmetric h.smooth a b c e
  have ss (a b : Space) : R a b = R b a := hR ▸ hm.isSymmSndFDerivAt (by simp) a b
  rw [d_comm hf j i]
  -- Sort the symmetric index pairs before combining the scalar terms.
  simp only [sa, sc, sr, ss]
  ring

private theorem smooth_shapeValue (hM : ContDiffAt ℝ ∞ M (hor x)) (hw : ContDiffAt ℝ ∞ w x)
    (i j : Param) : ContDiffAt ℝ ∞ (fun y ↦ shape M y i j (w y)) x :=
  ((lowered (hor i) (hor j)).contDiff.contDiffAt.comp x (smooth_firstAt hM)).clm_apply
    (smooth_normalField hw)

theorem curl_firstEntry {M : Tensor} {x : Param} {w : Param → Param}
    (h : Regular M x) (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y) :
    traceCurl (firstEntry M w) x = -2 * contraction w (D M) x := by
  apply curl_of_gradient (k := fun i j y ↦ shape M y i j (w y)) (c := oneForm M w)
  · intro i
    exact smooth_evalTwo (smooth_metricAt h.smooth.self_of_nhds)
      (smooth_normalField hw.self_of_nhds) contDiffAt_const
  · exact smooth_shapeValue h.smooth.self_of_nhds hw.self_of_nhds
  · intro i j
    filter_upwards [h.near, hw] with y hy hwy
    exact first_gradient hy hwy i j

private theorem smooth_loweredValue {C : Param → First} {a b v : Param → Space}
    (hc : ContDiffAt ℝ ∞ C x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ lowered (a y) (b y) (C y) (v y)) x := by
  simp only [lowered_apply]
  exact (((((hc.clm_apply ha).clm_apply hb).clm_apply hv).add
    (((hc.clm_apply hb).clm_apply ha).clm_apply hv)).sub
    (((hc.clm_apply hv).clm_apply ha).clm_apply hb)).div_const 2

private theorem smooth_jacobiValue (hM : ContDiffAt ℝ ∞ M (hor x))
    (hw : ContDiffAt ℝ ∞ w x) (hf : ContDiffAt ℝ ∞ f x) (i j : Param) :
    ContDiffAt ℝ ∞ (fun y ↦ jacobi (coeff M) f y i j (w y)) x := by
  have hd := hM.fderiv_right (m := ∞) (by simp)
  have hdd := (hd.fderiv_right (m := ∞) (by simp)).comp x hor.contDiff.contDiffAt
  have hc := smooth_firstAt hM
  have hn := smooth_normalField hw
  simp only [jacobi, add_apply, B_apply, U_apply, A_apply]
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · apply ContDiffAt.add
      · exact smooth_evalTwo (smooth_metricAt hM)
          (smooth_normalField (smooth_d (smooth_d hf j) i)) hn
      · exact smooth_loweredValue hc contDiffAt_const (smooth_normalField (smooth_d hf j)) hn
    · exact smooth_loweredValue hc contDiffAt_const (smooth_normalField (smooth_d hf i)) hn
  · exact smooth_loweredValue (hdd.clm_apply (smooth_normalField hf)) contDiffAt_const
      contDiffAt_const hn

theorem curl_bothEntry {M : Tensor} {x : Param} {w f : Param → Param}
    (h : Regular M x) (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    traceCurl (bothEntry M w f) x = -2 * contraction w (J (coeff M) f) x := by
  apply curl_of_gradient (k := fun i j y ↦ jacobi (coeff M) f y i j (w y))
    (c := mixedForm M w f)
  · intro i
    have hm := h.smooth.self_of_nhds
    have hw' := smooth_normalField hw.self_of_nhds
    have hf' := hf.self_of_nhds
    exact (smooth_evalTwo (smooth_alongNormal hm hf') hw' contDiffAt_const).add
      (smooth_evalTwo (smooth_metricAt hm) hw' (smooth_normalField (smooth_d hf' i)))
  · exact smooth_jacobiValue h.smooth.self_of_nhds hw.self_of_nhds hf.self_of_nhds
  · intro i j
    filter_upwards [h.near, hw, hf] with y hy hwy hfy
    exact mixed_gradient hy hwy hfy i j

end Hopf.Ambient.Normal
