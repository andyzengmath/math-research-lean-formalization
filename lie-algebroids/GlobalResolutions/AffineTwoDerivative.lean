module

public import GlobalResolutions.AffineTwoRadial
public import GlobalResolutions.AffineCurlIntegral

@[expose] public section

/-!
# The derivative of the weighted contraction

For a closed two-form β the curl of the integrand at time t equals
the time derivative of t² β on the same segment. Closedness enters
only at the point of that segment.
-/

open Set ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem twoDensity_derivative (β : TwoForm V) (o x v w : V) (t : ℝ)
    (hβ : DifferentiableAt ℝ β (o + t • (x - o))) :
    fderiv ℝ (fun y => twoDensity o β y t) x v w =
      t * (twoSlots (β (o + t • (x - o))) v w +
        t * twoSlots (fderiv ℝ β (o + t • (x - o)) v) (x - o) w) := by
  have hy : HasFDerivAt (fun y => o + t • (y - o)) (t • ContinuousLinearMap.id ℝ V) x :=
    (((hasFDerivAt_id x).sub_const o).const_smul t).const_add o
  have hb := (twoSlots_deriv _).comp x (hβ.hasFDerivAt.comp x hy)
  have hd := (hb.clm_apply ((hasFDerivAt_id x).sub_const o)).const_smul t
  have e := congrArg (fun L : V →L[ℝ] V →L[ℝ] ℝ => L v w) hd.fderiv
  change fderiv ℝ (fun y => twoDensity o β y t) x v w =
    t * (twoSlots (β (o + t • (x - o))) v w +
      twoSlots (fderiv ℝ β (o + t • (x - o)) (t • v)) (x - o) w) at e
  rw [e, map_smul, map_smul]
  rfl

theorem twoDensity_curl (β : TwoForm V) (o x v w : V) (t : ℝ)
    (hβ : DifferentiableAt ℝ β (o + t • (x - o)))
    (hc : alternatizeUncurryFin (fderiv ℝ β (o + t • (x - o))) = 0) :
    HasDerivAt (fun s : ℝ => s ^ 2 * twoSlots (β (o + s • (x - o))) v w)
      (fderiv ℝ (fun y => twoDensity o β y t) x v w -
        fderiv ℝ (fun y => twoDensity o β y t) x w v) t := by
  let p := o + t • (x - o)
  have ht : HasDerivAt (fun s : ℝ => o + s • (x - o)) (x - o) t := by
    simpa using ((hasDerivAt_id' t).smul_const (x - o)).const_add o
  have he : HasDerivAt (fun s : ℝ => twoSlots (β (o + s • (x - o))) v w)
      (twoSlots (fderiv ℝ β p (x - o)) v w) t := by
    simp only [twoSlots_apply]
    let L := ContinuousAlternatingMap.apply ℝ V ℝ ![v, w]
    exact L.hasFDerivAt.comp_hasDerivAt t (hβ.hasFDerivAt.comp_hasDerivAt t ht)
  have h := ((hasDerivAt_id' t).pow 2).mul he
  have cycle := exterior_two_eval (fderiv ℝ β p) (x - o) v w
  rw [show alternatizeUncurryFin (fderiv ℝ β p) = 0 from hc] at cycle
  change (0 : ℝ) = _ at cycle
  have eq : twoSlots (fderiv ℝ β p (x - o)) v w =
      twoSlots (fderiv ℝ β p v) (x - o) w - twoSlots (fderiv ℝ β p w) (x - o) v := by
    have hsub := sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left cycle.symm)
    simpa only [sub_eq_add_neg, add_comm] using hsub
  rw [twoDensity_derivative β o x v w t hβ, twoDensity_derivative β o x w v t hβ,
    twoSlots_swap (β p) v w]
  convert h using 1
  rw [eq, Pi.pow_apply]
  dsimp only [p]
  ring

end GlobalResolutions.Affine