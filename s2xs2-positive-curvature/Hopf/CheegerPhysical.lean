import Hopf.CheegerSource
import Hopf.CheegerSubmersion
import Hopf.CheegerBracket
import Hopf.CheegerNaturality

/-!
# Pushing the basic bracket to the physical source

Use paths lying in the fixed tangent subspace and the rotation group. The
bracket of two related fields is computed by differentiating the relation
along these paths, so the auxiliary ambient extension has no effect.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {p u v : E} {q : ProductChart} {t : ℝ}

/-- The ordinary derivative of a path with given left angular velocity. -/
def actual (R : End3) (X : Total) : ProductChart := (X.1, R.comp (infinitesimal X.2))

private theorem product_path (h : q ∈ sourceDomain p) (hu : tangentAt p u) (w : Vec) :
    ∃ (z : ℝ → E) (A : ℝ → End3), z 0 = q.1 ∧ HasDerivAt z u 0 ∧ angularPath A q.2 w ∧
      ∀ s, (z s, A s) ∈ sourceDomain p := by
  obtain ⟨A,ha,_⟩ := angular_realized h.2 w
  refine ⟨fun s ↦ q.1 + s • u, A, by simp, ?_, ha, ?_⟩
  · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add q.1
  intro s
  refine ⟨?_, ha.1 s⟩
  change tangentAt p (add6 q.1 (scale6 s u))
  simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, h.1.1, h.1.2, hu.1, hu.2]

theorem basic_tangent (t : ℝ) (h : q ∈ sourceDomain p) (hu : tangentAt p u) :
    throughSet (sourceDomain p) q (basic t p u q) := by
  obtain ⟨z,A,hz,hd,ha,hq⟩ := product_path h hu (-omega (lifted t p) u q.1)
  exact ⟨fun s ↦ (z s,A s), Prod.ext hz ha.2.1, hd.prodMk ha.2.2, hq⟩

theorem source_differential (h : q ∈ sourceDomain p) (hu : tangentAt p u) (w : Vec) :
    fderiv ℝ (sourceMap p) q (u,q.2.comp (infinitesimal w)) =
      actual q.2.inverse (sourceVelocity p q.1 q.2 u w) := by
  obtain ⟨z,A,hz,hd,ha,_⟩ := product_path h hu w
  have e : (z 0, A 0) = q := Prod.ext hz ha.2.1
  have df : HasDerivAt (fun s ↦ (z s,A s)) (u,q.2.comp (infinitesimal w)) 0 :=
    hd.prodMk ha.2.2
  have d := ((source_smooth h).differentiableAt (by simp)).hasFDerivAt
  have b := d.comp_hasDerivAt_of_eq 0 df e.symm
  obtain ⟨h₁,h₂⟩ := source_derivative p hd ha
  rw [hz] at h₁ h₂
  exact b.unique (h₁.prodMk h₂.2.2)

/-- Express the pushed field as an ambient extension near the constrained source. -/
def physical (t : ℝ) (p u : E) (y : ProductChart) : ProductChart :=
  let q := sourceInverse p y
  fderiv ℝ (sourceMap p) q (basic t p u q)

theorem physical_related (hp : unitSphereProduct p) (t : ℝ) (u : E) (h : q ∈ sourceDomain p) :
    physical t p u (sourceMap p q) = fderiv ℝ (sourceMap p) q (basic t p u q) := by
  simp only [physical, source_left hp h]

theorem physical_smooth (hp : unitSphereProduct p) (ht : 0 < t) (u : E)
    (h : q ∈ sourceDomain p) : ContDiffAt ℝ ∞ (physical t p u) (sourceMap p q) := by
  have hs := source_inverse_smooth (source_maps hp h)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (sourceMap p)) (sourceInverse p (sourceMap p q)) := by
    rw [source_left hp h]
    exact (source_smooth h).fderiv_right (by simp)
  exact (hf.comp _ hs).clm_apply ((basic_smooth ht.le p u).contDiffAt.comp _ hs)

theorem physical_horizontal (hp : unitSphereProduct p) (ht : 0 < t) (hu : tangentAt p u)
    (h : q ∈ sourceDomain p) :
    physical t p u (sourceMap p q) =
      actual (sourceMap p q).2
        (rightLift t (sourceMap p q).2 (sourceMap p q).1 (velocity p q.1 u)) := by
  rw [physical_related hp t u h]
  have e := source_differential h hu (-omega (lifted t p) u q.1)
  rw [source_horizontal ht h.2] at e
  exact e

theorem physical_bracket (hp : unitSphereProduct p) (ht : 0 < t) (hu : tangentAt p u)
    (hv : tangentAt p v) (h : q ∈ sourceDomain p) :
    fieldBracket (physical t p u) (physical t p v) (sourceMap p q) =
      fderiv ℝ (sourceMap p) q (basicBracket t p u v q) := by
  exact naturality (source_smooth h)
    ((basic_smooth ht.le p u).differentiable (by simp) _)
    ((basic_smooth ht.le p v).differentiable (by simp) _)
    ((physical_smooth hp ht u h).differentiableAt (by simp))
    ((physical_smooth hp ht v h).differentiableAt (by simp))
    (basic_tangent t h hu) (basic_tangent t h hv)
    (fun _ e ↦ physical_related hp t _ e) (fun _ e ↦ physical_related hp t _ e)

theorem vertical_bracket (ht : 0 < t) (x : Frame ℝ) :
    let I := ContinuousLinearMap.id ℝ Vec
    let V := vertical x.p (rotation t x)
    fieldBracket (physical t x.p x.u) (physical t x.p x.v) (x.p,I) = actual I V ∧
      actionDerivative I x.p V = 0 ∧ upstairs t V V = correction t x := by
  let I := ContinuousLinearMap.id ℝ Vec
  have h0 : tangentAt x.p 0 := by simp [tangentAt,dot]
  have h : ((0,I) : ProductChart) ∈ sourceDomain x.p := ⟨h0, rotation_id⟩
  have he : sourceMap x.p (0,I) = (x.p,I) := by
    change (turn I (position x.p 0), I.inverse) = _
    rw [position, map_zero, chart_zero]
    exact Prod.ext rfl (ContinuousLinearMap.ext (rotation_right rotation_id))
  refine ⟨?_, (kernel_action rotation_id _ _).mpr ⟨_,rfl⟩, rfl⟩
  have eq := physical_bracket x.hp ht x.hu x.hv h
  rw [he, (bracket_identity ht x).1] at eq
  have hz := source_differential h h0 (-rotation t x)
  have hi : I.inverse = I := congrArg Prod.snd he
  change fderiv ℝ (sourceMap x.p) (0,I) (0,I.comp (infinitesimal _)) =
    actual I.inverse (sourceVelocity x.p 0 I 0 (-rotation t x)) at hz
  rw [hi, source_vertical] at hz
  exact eq.trans hz

end Hopf.Ambient.Cheeger.Parametric
