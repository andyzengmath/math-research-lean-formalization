module

public import GlobalResolutions.KernelTop

@[expose] public section

/-!
# Orientation and normalization on an edge

For one-forms on the edge, each pullback inserts the negative unit tangent
of the reversed path. The Chen sign cancels these negatives in the ordered
product. Constant coefficients therefore integrate to their product divided
by the factorial of the word length.
-/

open Filter MeasureTheory Set
open scoped Classical Topology

noncomputable section

namespace GlobalResolutions.Kernel

/-- The edge path has tangent `-1` in the open time interval. -/
theorem fderiv_theta_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (z : Times 0) :
    fderiv ℝ theta (t, z) (1, 0) = (-1 : Times 1) := by
  let g : ℝ × Times 0 → Times 1 := fun w _ => 1 - w.1
  have he : theta (d := 0) =ᶠ[𝓝 (t, z)] g := by
    filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds ht)] with w hw
    funext j
    rw [Fin.eq_zero j]
    exact theta_one (Ioo_subset_Icc_self hw) _
  have hg : HasFDerivAt g (ContinuousLinearMap.pi
      (fun _ : Fin 1 => -ContinuousLinearMap.fst ℝ ℝ (Times 0))) (t, z) :=
    hasFDerivAt_pi.mpr fun _ => (ContinuousLinearMap.fst ℝ ℝ (Times 0)).hasFDerivAt.const_sub 1
  rw [he.fderiv_eq, hg.fderiv]
  rfl

namespace TimeShuffle

variable {N : ℕ} {I E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem ae_open_times (N : ℕ) :
    ∀ᵐ t ∂measure N 0, ∀ i : Fin N, t.1 i ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ p : ℝ × Times 0 ∂volume, p.1 ≠ 0 ∧ p.1 ≠ 1 :=
    Measure.quasiMeasurePreserving_fst.ae ((volume.ae_ne (0 : ℝ)).and (volume.ae_ne 1))
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [ae_sampleTime_mem 0 i, ae_sampleTime 0 i h] with t ht hn
  exact ⟨lt_of_le_of_ne ht.1.1 hn.1.symm, lt_of_le_of_ne ht.1.2 hn.2⟩

private theorem sampleCoefficient_edge (f : I → Coefficient E A 0 0)
    (l : DirectionLabel 0 (fun _ : I => 0)) (i : Fin N) {t : Times N × Times 0}
    (ht : t.1 i ∈ Ioo (0 : ℝ) 1) (x : E) :
    sampleCoefficient (r := fun _ => 0) f l (x, (pathSamples 0).atSlot i t) =
      -f l.1 (x, fun _ => 1 - t.1 i) (fun _ => 1) := by
  have he : theta (sampleTime 0 i t) = (fun _ => 1 - t.1 i) := by
    funext j
    rw [Fin.eq_zero j]
    exact theta_one (Ioo_subset_Icc_self ht) _
  let u : Fin 1 → ℝ × Times 0 := Fin.cons (1, 0) (fun j : Fin 0 => (0, Pi.single (l.2 j) 1))
  have hd : (fun j => fderiv ℝ theta (sampleTime 0 i t) (u j)) = (fun _ => (-1 : Times 1)) := by
    funext j
    rw [Fin.eq_zero j]
    exact fderiv_theta_one ht _
  change f l.1 (x, theta (sampleTime 0 i t)) (fun j => fderiv ℝ theta (sampleTime 0 i t) (u j)) = _
  rw [he, hd]
  simpa using (f l.1 (x, fun _ => 1 - t.1 i)).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => 1)

private theorem inversions_edge (a : (Σ _ : Fin N, Fin 0) ≃ Fin 0) (σ : Equiv.Perm (Fin 0)) :
    inversions (attach (r := fun _ : Fin N => 0) a σ) = 0 := by
  dsimp only [inversions]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ _ ⟨hik, hki⟩
  rw [Fin.eq_zero j, Fin.eq_zero l, attach_zero, attach_zero,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_left] at hki
  exact lt_asymm hik hki

private theorem reversal_cancels (v : Fin N → A) :
    (-1 : ℝ) ^ N • (List.ofFn fun i => -v i).prod = (List.ofFn v).prod := by
  have hn : (List.ofFn fun i => -v i) = (List.ofFn v).map Neg.neg := by
    rw [List.map_ofFn]
    rfl
  rw [hn, List.prod_map_neg, List.length_ofFn, Algebra.smul_def, map_pow, map_neg, map_one,
    ← mul_assoc, ← pow_add, (Even.add_self N).neg_one_pow, one_mul]

/-- For any length, the signed top coefficient is the ordered product of the
one-forms evaluated on the positive unit vector at the reversed time points. -/
theorem topValue_edge_ae (f : I → Coefficient E A 0 0) (l : Fin N → I) :
    ∀ᵐ t ∂measure N 0, ∀ x,
      topValue (r := fun _ => 0) f l (chenExponent (fun _ : Fin N => 0)) x t =
        orderedProduct (fun i y => f (l i) (y, fun _ => 1 - t.1 i) (fun _ => 1)) x := by
  let a : (Σ _ : Fin N, Fin 0) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  have hi : Increasing (attach (r := fun _ : Fin N => 0) a default) := by
    intro _ j k hjk
    exact (hjk.ne ((Fin.eq_zero j).trans (Fin.eq_zero k).symm)).elim
  have hb : chenExponent (fun _ : Fin N => 0) = N := by simp [chenExponent]
  rw [hb]
  filter_upwards [topValue_ae (r := fun _ => 0) f l a N, ae_open_times N] with t h ht
  intro x
  rw [h x, Fintype.sum_unique, signMap_weight, ite_eq_left hi, inversions_edge, Nat.add_zero]
  let v (i : Fin N) := f (l i) (x, fun _ => 1 - t.1 i) (fun _ => 1)
  refine (congrArg (fun b : A => (-1 : ℝ) ^ N • b) ?_).trans (reversal_cancels v)
  unfold orderedProduct
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact sampleCoefficient_edge f _ i (ht i) x

/-- The constant one-form `X dt` on the ordered edge. -/
def edgeOneForm (X : A) : Coefficient Unit A 0 0 :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Times 1) A (0 : Fin 1)
    ((ContinuousLinearMap.proj 0 : Times 1 →L[ℝ] ℝ).smulRight X)

variable [CompleteSpace A]

/-- Constant one-forms integrate in the original order, with the ordered-simplex volume. -/
theorem integral_topValue_edge (X : Fin N → A) :
    (∫ t, topValue (r := fun _ : A => 0) edgeOneForm X
      (chenExponent (fun _ : Fin N => 0)) () t ∂measure N 0) =
      (N.factorial : ℝ)⁻¹ • (List.ofFn X).prod := by
  calc
    _ = ∫ _ in domain N 0, (List.ofFn X).prod := by
      refine integral_congr_ae ?_
      filter_upwards [topValue_edge_ae edgeOneForm X] with t ht
      rw [ht ()]
      simp [orderedProduct, edgeOneForm]
    _ = _ := by
      rw [setIntegral_const, measureReal_def, domain_volume, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]

/-- A repeated matrix coefficient gives the factorially scaled power. -/
theorem integral_topValue_edge_const (N : ℕ) (X : A) :
    (∫ t, topValue (r := fun _ : A => 0) edgeOneForm (fun _ : Fin N => X)
      (chenExponent (fun _ : Fin N => 0)) () t ∂measure N 0) =
      (N.factorial : ℝ)⁻¹ • X ^ N := by
  simpa [List.ofFn_const] using integral_topValue_edge (fun _ : Fin N => X)

end TimeShuffle

end GlobalResolutions.Kernel
