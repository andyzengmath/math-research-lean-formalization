module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.GaugeLeibniz
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Curvature and closed comparisons

Differentiating a closed degree-zero comparison intertwines the full
curvatures. Multiplication by an inverse will only be needed on the target
summand, after this identity.
-/

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {A B g : Forms E R p} {x : E} {t : Times p}

/-- Taking a relative differential twice gives zero, including on the boundary. -/
theorem differential_twice (hg : SmoothSliceAt g x) (d : Fin (p + 1))
    (ht : t ∈ ordered p) : differential (differential g) d (x, t) = 0 := by
  cases d using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [differential_succ]
    cases p with
    | zero => exact Fin.elim0 i
    | succ b =>
      cases i using Fin.cases with
      | zero =>
        change exteriorDerivative (0 : Form E R (b + 1) 0) (x, t) = 0
        rw [exteriorDerivative, extDerivWithin]
        erw [fderivWithin_const_apply]
        apply ContinuousAlternatingMap.ext
        intro v
        simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      | succ j =>
        exact (hg.freeze j.castSucc.castSucc).exteriorDerivative_exteriorDerivative
          (Set.mem_univ (0 : ℝ)) ht

/-- Differentiate equality on the closed simplex, keeping the order of the two terms. -/
theorem differential_of_sum {f : Forms E R p} (hg : SmoothSliceAt g x)
    (hf : SmoothSliceAt f x)
    (he : ∀ d t, t ∈ ordered p → g d (x, t) + f d (x, t) = A d (x, t))
    (d : Fin (p + 1)) (ht : t ∈ ordered p) :
    differential g d (x, t) + differential f d (x, t) = differential A d (x, t) := by
  cases d using Fin.cases with
  | zero => exact zero_add _
  | succ i =>
    have h : Set.EqOn ((fun s => g i.castSucc (x, s)) + (fun s => f i.castSucc (x, s)))
        (fun s => A i.castSucc (x, s)) (ordered p) :=
      fun s hs => he i.castSucc s hs
    rw [differential_succ, differential_succ, differential_succ, exteriorDerivative,
      exteriorDerivative, exteriorDerivative, ← extDerivWithin_congr' h ht,
      extDerivWithin_add (uniqueDiffOn_ordered _ t ht) (hg.differentiableWithinAt _ ht)
        (hf.differentiableWithinAt _ ht)]

/-- Expand the quadratic terms along the closed comparison. At each shuffle
the intermediate terms have the same order and the same sign. -/
private theorem product_of_closed
    (he : ∀ (d : Fin (p + 1)) (v : Fin d.val → Times p),
      differential g d (x, t) v + A d (x, t) v * g 0 (x, t) ![] =
        g 0 (x, t) ![] * B d (x, t) v)
    (d : Fin (p + 1)) (v : Fin d.val → Times p) :
    g 0 (x, t) ![] * product 1 B B d (x, t) v =
      product 1 (differential g) B d (x, t) v +
      product 1 A (differential g) d (x, t) v + product 1 A A d (x, t) v * g 0 (x, t) ![] := by
  simp only [product_eval, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_add]
  apply congrArg
  simp only [wedge_shuffle, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_add]
  apply congrArg
  rw [← mul_assoc, ← he, add_mul, mul_assoc, ← he, mul_add, ← mul_assoc, add_assoc]

/-- The curvatures intertwine under any smooth closed comparison of degree zero.
This includes singular comparisons. -/
theorem curvature_naturality (hA : SmoothSliceAt A x) (hB : SmoothSliceAt B x)
    (hg : SmoothSliceAt g x) (hz : ZeroFormAt g x)
    (hc : ∀ d t, t ∈ ordered p → homDifferential 0 A g B d (x, t) = 0)
    (d : Fin (p + 1)) (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    g 0 (x, t) ![] * curvature B d (x, t) v =
      curvature A d (x, t) v * g 0 (x, t) ![] := by
  have he (i : Fin (p + 1)) (s : Times p) (hs : s ∈ ordered p) :
      differential g i (x, s) + product 1 A g i (x, s) = product 0 g B i (x, s) := by
    simpa only [homDifferential, zpow_zero, one_smul, Pi.sub_apply, Pi.add_apply, sub_eq_zero]
      using hc i s hs
  have hmul := product_of_closed (g := g) (A := A) (B := B) (x := x) (t := t) (by
    intro i w
    simpa only [add_apply, hz.product_right _ _ i ht, hz.product_left _ i ht]
      using DFunLike.congr_fun (he i t ht) w) d v
  have hd := differential_of_sum hg.differential (hA.product hg 1) he d ht
  rw [differential_twice hg d ht, zero_add, differential_product_right hg hz hA d ht,
    differential_product_left hg hz hB d ht] at hd
  have h := DFunLike.congr_fun hd v
  simp only [Pi.sub_apply, Pi.add_apply, sub_apply, add_apply, hz.product_right _ _ d ht,
    hz.product_left _ d ht] at h
  simp only [curvature, Pi.add_apply, add_apply, mul_add, add_mul, hmul]
  rw [sub_eq_iff_eq_add.mp h]
  abel

end GlobalResolutions.Kernel.Bar.FrameChange
