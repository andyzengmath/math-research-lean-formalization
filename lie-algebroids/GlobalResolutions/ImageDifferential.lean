module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.GaugeLeibniz

@[expose] public section

/-!
# Relative differentials in a moving image

Differentiating the column identities within the closed simplex gives the
closed comparison with the ambient object and the change of frame formula.
-/

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {x : E}

/-- Differentiate a factorization of zero-forms given only on the closed simplex. -/
theorem differential_factor {F G H : Forms E R p}
    (hF : SmoothSliceAt F x) (hzF : ZeroFormAt F x)
    (hG : SmoothSliceAt G x) (hzG : ZeroFormAt G x) (hzH : ZeroFormAt H x)
    (he : ∀ t ∈ ordered p, H 0 (x, t) ![] = F 0 (x, t) ![] * G 0 (x, t) ![]) :
    ∀ d t, t ∈ ordered p → ∀ v, differential H d (x, t) v =
      differential F d (x, t) v * G 0 (x, t) ![] +
        F 0 (x, t) ![] * differential G d (x, t) v := by
  have h (a : Fin (p + 1)) (s : Times p) (hs : s ∈ ordered p) :
      H a (x, s) = product 0 F G a (x, s) := by
    apply ContinuousAlternatingMap.ext
    intro w
    rw [hzF.product_left G a hs w]
    by_cases ha : a = 0
    · subst a
      rw [Subsingleton.elim (α := Fin 0 → Times p) w ![]]
      exact he s hs
    · rw [hzH a ha s hs, hzG a ha s hs]
      exact (mul_zero _).symm
  intro d t ht v
  have hd : differential H d (x, t) = differential (product 0 F G) d (x, t) := by
    cases d using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [differential_succ, differential_succ, exteriorDerivative, exteriorDerivative]
      exact extDerivWithin_congr' (fun s hs => h i.castSucc s hs) ht
  rw [hd, differential_product_left hF hzF hG d ht, Pi.add_apply, Pi.add_apply, add_apply,
    hzG.product_right 1 _ d ht v, hzF.product_left _ d ht v]

/-- The covariant derivative of the columns lies in the image of the projection. -/
private theorem columns_identity {S : Type*} [Ring S] {A B P C D dP dC : S}
    (hPC : P * C = C) (hCD : C * D = P)
    (hpres : P * (dP + A * P) = dP + A * P) (hd : dC = dP * C + P * dC)
    (hB : B = D * A * C + D * dC) : dC + A * C = C * B := by
  have hPP : P * P = P := by
    calc
      P * P = P * (C * D) := by rw [hCD]
      _ = P := by rw [← mul_assoc, hPC, hCD]
  have hcol : P * (dP * C + A * C) = dP * C + A * C := by
    simpa only [mul_assoc, add_mul, hPC] using congrArg (· * C) hpres
  have hsum : dC + A * C = P * dC + (dP * C + A * C) := by
    rw [← add_assoc, add_comm (P * dC), ← hd]
  have hfix : P * (dC + A * C) = dC + A * C := by
    rw [hsum, mul_add, ← mul_assoc, hPP, hcol]
  rw [hB, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hCD, mul_assoc,
    ← mul_add, add_comm (A * C), hfix]

variable {P C D A B C' D' B' g u : Forms E R p}

/-- Preservation of the image makes its frame columns a closed degree-zero morphism. -/
theorem image_columns_closed (hP : SmoothSliceAt P x) (hzP : ZeroFormAt P x)
    (hC : SmoothSliceAt C x) (hzC : ZeroFormAt C x)
    (hPC : ∀ t ∈ ordered p, P 0 (x, t) ![] * C 0 (x, t) ![] = C 0 (x, t) ![])
    (hCD : ∀ t ∈ ordered p, C 0 (x, t) ![] * D 0 (x, t) ![] = P 0 (x, t) ![])
    (hpres : ∀ d t, t ∈ ordered p → ∀ v,
      P 0 (x, t) ![] * (differential P d (x, t) v + A d (x, t) v * P 0 (x, t) ![]) =
        differential P d (x, t) v + A d (x, t) v * P 0 (x, t) ![])
    (hB : ∀ d t, t ∈ ordered p → ∀ v, B d (x, t) v =
      D 0 (x, t) ![] * A d (x, t) v * C 0 (x, t) ![] +
        D 0 (x, t) ![] * differential C d (x, t) v) :
    ∀ d t, t ∈ ordered p → homDifferential 0 A C B d (x, t) = 0 := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  change homDifferential 0 A C B d (x, t) v = 0
  have hd := differential_factor hP hzP hC hzC hzC (fun s hs => (hPC s hs).symm) d t ht v
  simp only [homDifferential, zpow_zero, one_smul, Pi.sub_apply, Pi.add_apply, sub_apply,
    add_apply, hzC.product_right _ _ d ht, hzC.product_left _ d ht, sub_eq_zero]
  exact columns_identity (hPC t ht) (hCD t ht) (hpres d t ht v) hd (hB d t ht v)

/-- The compression in a second frame includes the derivative of the transition matrix. -/
theorem image_change_object (hC : SmoothSliceAt C x) (hzC : ZeroFormAt C x)
    (hg : SmoothSliceAt g x) (hzg : ZeroFormAt g x) (hzC' : ZeroFormAt C' x)
    (hCg : ∀ t ∈ ordered p, C' 0 (x, t) ![] = C 0 (x, t) ![] * g 0 (x, t) ![])
    (hD : ∀ t ∈ ordered p, D' 0 (x, t) ![] = u 0 (x, t) ![] * D 0 (x, t) ![])
    (hu : ∀ t ∈ ordered p, D' 0 (x, t) ![] * C 0 (x, t) ![] = u 0 (x, t) ![])
    (hB : ∀ d t, t ∈ ordered p → ∀ v, B d (x, t) v =
      D 0 (x, t) ![] * A d (x, t) v * C 0 (x, t) ![] +
        D 0 (x, t) ![] * differential C d (x, t) v)
    (hB' : ∀ d t, t ∈ ordered p → ∀ v, B' d (x, t) v =
      D' 0 (x, t) ![] * A d (x, t) v * C' 0 (x, t) ![] +
        D' 0 (x, t) ![] * differential C' d (x, t) v) :
    ∀ d t, t ∈ ordered p → ∀ v, B' d (x, t) v =
      u 0 (x, t) ![] * B d (x, t) v * g 0 (x, t) ![] +
        u 0 (x, t) ![] * differential g d (x, t) v := by
  intro d t ht v
  rw [hB' d t ht v, hCg t ht, differential_factor hC hzC hg hzg hzC' hCg d t ht v,
    mul_add, ← mul_assoc (D' 0 (x, t) ![]) (C 0 (x, t) ![]), hu t ht, hD t ht, hB d t ht v]
  simp only [mul_add, add_mul, mul_assoc, add_assoc]

end GlobalResolutions.Kernel.Bar.FrameChange
