module

public import GlobalResolutions.TwistDifferentiation

@[expose] public section

/-!
# Parameter derivatives for one signed shuffle integral

A single word uses only finitely many labels, even for an infinite
coefficient alphabet. Mark every slot and use the positions themselves
as labels. The additional phase cancels the built-in Chen sign and
leaves the prescribed exponent.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

open NormalSeries TimeShuffle
open WordCount.Word (extra)

variable {I E A : Type*} {N d : ℕ} {r : I → ℕ} [NormedRing A] [NormedAlgebra ℝ A]

private theorem topValue_cancel (f : ∀ i, Coefficient E A d (r i)) (l : Fin N → I)
    (c b : ℕ) :
    topValue f l (c + (c + b)) = topValue f l b := by
  funext y t
  unfold topValue
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Nat.add_assoc c c b, Nat.add_assoc (c + c), pow_add,
    (Even.add_self c).neg_one_pow, one_mul]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace A]
    {P : Set E}

/-- Each external derivative of the signed shuffle coefficient is integrable
on the ordered times and cube. Integration commutes with all within derivatives,
including at parameter corners. -/
theorem top_derivatives (f : ∀ i, Coefficient E A d (r i)) (hf : LocalCoefficients P f)
    (hP : UniqueDiffOn ℝ P) (l : Fin N → I) (b m : ℕ) {x : E} (hx : x ∈ P) :
    Integrable (fun t => iteratedFDerivWithin ℝ m (fun y => topValue f l b y t) P x)
        (measure N d) ∧
    iteratedFDerivWithin ℝ m (fun y => ∫ t, topValue f l b y t ∂measure N d) P x =
      ∫ t, iteratedFDerivWithin ℝ m (fun y => topValue f l b y t) P x ∂measure N d := by
  by_cases h : (∑ i, r (l i)) = d
  · -- With zero connection and higher slots, both index types are `Fin (0 + k)`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 0 + k := ⟨N, (Nat.zero_add N).symm⟩
    let deg (i : Fin (0 + k)) := r (l i) + 1
    let w : WordCount.Word (Fin (0 + k)) deg (d + 1) k 0 0 :=
      { higher := 0
        mark := fun i => (i, i)
        derivative := Fin.elim0
        distinct := fun _ _ he => he
        positive := fun i => Nat.succ_pos _
        high := fun i => i.elim0
        surplus := by
          simp only [deg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← Nat.cast_sum, h]
          omega }
    let S : FormSeries Unit (Fin (0 + k)) deg d k 0 :=
      { words := fun _ => Finset.univ
        connection := fun _ _ _ => ()
        phase := fun _ _ => chenExponent (r ∘ l) + b }
    let g : ∀ a : Unit ⊕ Fin (0 + k), Coefficient E A d (extra deg a)
      | .inl _ => 0
      | .inr i => f (l i)
    have hg : LocalCoefficients (r := extra deg) P g := by
      rintro (_ | i)
      · exact fun _ _ => ⟨univ, 0, isOpen_univ, mem_univ _, contDiffOn_const, fun _ _ => rfl⟩
      · exact hf (l i)
    have hl : w.letter (S.connection 0 w) = fun i => Sum.inr i := by
      funext i
      exact w.letter_mark _ i
    have he : S.integrand g 0 w = topValue f l b := by
      unfold FormSeries.integrand FormSeries.exponent
      rw [hl]
      exact topValue_cancel f l (chenExponent (r ∘ l)) b
    have hw : w ∈ S.words 0 := Finset.mem_univ w
    have hd := S.integral_derivatives_within g hg hP hw m hx
    have hi : S.integral g 0 w = fun y => ∫ t, topValue f l b y t ∂measure (0 + k) d := by
      funext y
      rw [FormSeries.integral, he]
      rfl
    simp only [he, hi] at hd
    exact hd
  · have : IsEmpty (Assignment (r ∘ l) d) := by
      refine ⟨fun e => h ?_⟩
      have hc := Fintype.card_congr e
      simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_sum, Function.comp_apply,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hc
      omega
    simp [topValue]
    exact integrableOn_const (finite_volume N d).ne

end GlobalResolutions.Kernel.Twist
