import Hopf.ShearError
import Hopf.JetAbsorption
import Hopf.EquatorCorrection

/-!
# Sufficiency of the equatorial time jets

The two errors are controlled by the background level residual and the
distance to an equatorial frame. The signed first-deformation lower
bound pays for both, even at the diagonal and antidiagonal.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] baseValue linearValue quadraticValue sec heightSq

private theorem base_nonnegative {q : Columns} (hq : q ∈ normalFrames) : 0 ≤ baseValue 0 q := by
  let x : Frame ℝ := ⟨q.1,q.2.1,q.2.2,hq.1,hq.2.1,hq.2.2.1,normal_frame _ hq⟩
  have eq : baseValue 0 q = 18 * sec 0 0 x := by rw [baseValue]; exact curve_zero 0 x
  rw [eq]
  exact mul_nonneg (by norm_num) (background_nonneg x)

private theorem weighted_errors {t b b₀ β A B H w s : ℝ}
    (hβ : 0 < β) (ha : 0 < A) (hb : 0 < B) (h₀ : 0 ≤ b₀) (hn : 0 ≤ H)
    (h : b₀/4096 + β*t^4*H ≤ b)
    (hw : w^2 ≤ A * H) (hs : s^2 ≤ B * b₀) :
    0 ≤ b ∧ t^4*w^2 ≤ (A/β + B*4096)*b ∧ s^2 ≤ (A/β + B*4096)*b := by
  have positive : 0 ≤ β*t^4*H := by positivity
  have pos : 0 ≤ b := le_trans (by positivity) h
  have lo : β*t^4*H ≤ b := by linarith only [h,h₀]
  have hi : b₀ ≤ 4096*b := by linarith only [h,positive]
  refine ⟨pos,?_,?_⟩
  · calc
      t^4*w^2 ≤ t^4*(A*H) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = A/β*(β*t^4*H) := by field_simp
      _ ≤ A/β*b := mul_le_mul_of_nonneg_left lo (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pos
  · calc
      s^2 ≤ B*(4096*b) := hs.trans (mul_le_mul_of_nonneg_left hi hb.le)
      _ = B*4096*b := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) pos

/-- Both squared distances are controlled by the same initial curvature. -/
theorem corrected_energy {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ p : ℝ × Columns in 𝓝 (0,columns z), p.2 ∈ normalFrames →
      ∃ e : Frame ℝ, columns e = equatorCorrection z p.2 ∧ heightSq (columns e) = 0 ∧
        0 ≤ baseValue p.1 p.2 ∧
        p.1^4 * ‖p.2 - columns e‖^2 ≤ D * baseValue p.1 p.2 ∧
        flatResidual z p.2 ^ 2 ≤ D * baseValue p.1 p.2 := by
  obtain ⟨β,d,hβ,hd,low⟩ := base_height
  obtain ⟨A,ha,center⟩ := equator_correction hz
  obtain ⟨B,hb,level⟩ := residual_energy z
  have ct : ContinuousAt (fun p : ℝ × Columns ↦ |p.1|) (0,columns z) := continuousAt_fst.abs
  have cs : ContinuousAt (fun p : ℝ × Columns ↦ p.2) (0,columns z) := continuousAt_snd
  refine ⟨A/β+B*4096,by positivity,?_⟩
  filter_upwards [cs.eventually center,
    ct.eventually_lt continuousAt_const (by simpa using hd)] with p c ht
  intro hq
  obtain ⟨e,eq,he,hw⟩ := c hq
  exact ⟨e,eq,he,weighted_errors hβ ha hb (base_nonnegative hq) (heightSq_nonneg _)
    (low p.1 ht p.2 hq) hw (level _ hq)⟩

/-- All nearby normalized frames, with no restriction on the base or the initial curvature. -/
theorem scaled_of_jets (h : EquatorialJets) {z : Frame ℝ} (hn : columns z ∈ normalFrames)
    (hz : heightSq (columns z) = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ × Columns in 𝓝 (0,columns z), 0 < p.1 →
      p.2 ∈ normalFrames → scaledAt M p.1 p.2 := by
  obtain ⟨C,hc,near⟩ := shear_error_near hn hz
  obtain ⟨D,hd,energy⟩ := corrected_energy hz
  obtain ⟨M,hm,bounds⟩ := jet_absorption hc hd
  have ct : ContinuousAt (fun p : ℝ × Columns ↦ p.1) (0,columns z) := continuousAt_fst
  have cs : ContinuousAt (fun p : ℝ × Columns ↦ p.2) (0,columns z) := continuousAt_snd
  have ce := (equatorCorrection_limit hz).comp cs.tendsto
  have lim := ct.tendsto.prodMk_nhds (ce.prodMk_nhds cs.tendsto)
  refine ⟨M,hm,?_⟩
  filter_upwards [energy,lim.eventually near] with p a b
  intro ht hq
  obtain ⟨e,eq,he,pos,hw,hs⟩ := a hq
  have err : ShearError C p.1 z (equatorCorrection z p.2) p.2 :=
    b ht hq e eq he (h e he)
  rw [← eq] at err
  exact bounds p.1 _ _ _ _ _ ht pos (norm_nonneg _) (norm_nonneg _) hw hs err.1 err.2

theorem equatorial_control_of_jets (h : EquatorialJets) : EquatorialControl := by
  intro q hq hz
  let z : Frame ℝ := ⟨q.1,q.2.1,q.2.2,hq.1,hq.2.1,hq.2.2.1,normal_frame _ hq⟩
  obtain ⟨M,hm,good⟩ := scaled_of_jets h (z := z) hq hz
  exact ⟨M,1,hm,zero_lt_one,good.mono fun _ k ht hn _ _ ↦ k ht hn⟩

theorem theoremI_of_equatorial_jets (h : EquatorialJets) : CurvatureConclusion :=
  theoremI_of_equatorial_control (equatorial_control_of_jets h)

end Hopf.Ambient.Deformation
