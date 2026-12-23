import Hopf.TubeDifferential

/-!
# Independence of the normal correction from the choice of complement

An inverse Hessian on a complement gives an ambient solution of `H u = l`.
Symmetry then identifies the values of `l` on any two such lifts.
-/

namespace Hopf.Tube

variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Submodule ℝ X} {H : Form X} {l : Dual X}

section Independence

variable (hs : ∀ a b, H a b = H b a) (hK : ∀ k ∈ K, H k = 0) (hl : ∀ k ∈ K, l k = 0)
  (j : V →L[ℝ] X) (hcover : ∀ x, ∃ v, x - j v ∈ K) (hj : (H.bilinearComp j j).IsInvertible)

include hs hK hl hcover hj

/-- Raising the restricted covector on a complement solves the ambient equation. -/
theorem complement_normal_equation :
    H (j ((H.bilinearComp j j).inverse (l.comp j))) = l := by
  let u := (H.bilinearComp j j).inverse (l.comp j)
  ext x
  change H (j u) x = l x
  obtain ⟨v, hv⟩ := hcover x
  have he : H (j u) (j v) = l (j v) :=
    congrArg (fun f : Dual V ↦ f v) (hj.self_apply_inverse (l.comp j))
  have hdiff : H (j u) (x - j v) = 0 := by rw [hs, hK _ hv]; rfl
  have ldiff := hl _ hv
  rw [map_sub] at hdiff ldiff
  exact (sub_eq_zero.mp hdiff).trans (he.trans (sub_eq_zero.mp ldiff).symm)

variable (j' : W →L[ℝ] X) (hcover' : ∀ x, ∃ w, x - j' w ∈ K)
  (hj' : (H.bilinearComp j' j').IsInvertible)

include hcover' hj'

/-- The inverse-Hessian quadratic correction agrees for any two complements. -/
theorem complement_inverse_pairing_eq :
    (l.comp j) ((H.bilinearComp j j).inverse (l.comp j)) =
      (l.comp j') ((H.bilinearComp j' j').inverse (l.comp j')) := by
  let u := j ((H.bilinearComp j j).inverse (l.comp j))
  let v := j' ((H.bilinearComp j' j').inverse (l.comp j'))
  have hu : H u = l := complement_normal_equation hs hK hl j hcover hj
  have hv : H v = l := complement_normal_equation hs hK hl j' hcover' hj'
  change l u = l v
  calc
    l u = H v u := by rw [hv]
    _ = H u v := hs _ _
    _ = l v := by rw [hu]

/-- The minimized fourth-order coefficient is independent of the vertical coordinates. -/
theorem complement_quartic_coefficient_eq (F4 : ℝ) :
    F4 - (1 / 2) * (l.comp j) ((H.bilinearComp j j).inverse (l.comp j)) =
      F4 - (1 / 2) * (l.comp j') ((H.bilinearComp j' j').inverse (l.comp j')) := by
  rw [complement_inverse_pairing_eq hs hK hl j hcover hj j' hcover' hj']

end Independence

/-- Positivity off the tangent space makes the pullback invertible on a transverse space. -/
theorem complement_invertible_of_pos [FiniteDimensional ℝ X] (j : V →L[ℝ] X)
    (htrans : ∀ v, j v ∈ K → v = 0) (hpos : ∀ x, x ∉ K → 0 < H x x) :
    (H.bilinearComp j j).IsInvertible := by
  have hj : Function.Injective j := by
    intro u v huv
    apply sub_eq_zero.mp
    apply htrans
    rw [map_sub, huv, sub_self]
    exact K.zero_mem
  let := FiniteDimensional.of_injective j.toLinearMap hj
  apply positive_invertible
  intro v hv
  exact hpos (j v) (fun hk ↦ hv (htrans v hk))

end Hopf.Tube
