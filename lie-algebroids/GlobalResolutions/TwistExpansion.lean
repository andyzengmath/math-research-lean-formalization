module

public import GlobalResolutions.TwistEstimates

@[expose] public section

/-!
# Absolute convergence before dropping any form components

A formal homogeneous expansion includes many identically zero terms. For
each insertion tuple we can retain every choice of form degrees, including
zero, with an independent index for each occurrence. All finite partial sums
of this larger family converge with every external derivative.
-/

open Filter Set

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A I J : Type*} {P : Set E}

/-- Extend the indexing by any number of identically zero terms. -/
theorem Normal.extend_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {t : I → E → A} {s : E → A} (h : Normal P t s) (e : I ↪ J) (u : J → E → A)
    (he : ∀ i, u (e i) = t i) (hz : ∀ j ∉ Set.range e, u j = 0) :
    Normal P u s := by
  refine ⟨?_, h.smooth, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [he]
      exact h.term_smooth _
    · rw [hz _ hj]
      exact contDiffOn_const
  · intro K hKP hK m
    refine (e.injective.summable_iff ?_).mp ?_
    · intro j hj
      simp only [hz j hj, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero,
        Real.iSup_const_zero]
    · simpa only [Function.comp_def, he] using h.summable_sup_norm K hKP hK m
  · intro K hKP hK m v hv
    have hi := tendsto_finset_preimage_atTop_atTop e.injective
    filter_upwards [hi.eventually (h.uniform K hKP hK m v hv)] with b hb x hx
    specialize hb x hx
    rw [← Finset.sum_preimage e b e.injective.injOn
      (fun j => iteratedFDerivWithin ℝ m (u j) P x) ?_]
    · simpa only [he] using hb
    · intro j _ hj
      rw [hz j hj, iteratedFDerivWithin_zero, Pi.zero_apply]

variable {d k : ℕ}

/-- All form degrees at all slots, independently of the top-degree condition. -/
abbrev FullHistory (d k : ℕ) :=
  Σ j : Fin (k + 1) → ℕ, Fin (blocks j).length → Fin (d + 2)

def History.full : History d k ↪ FullHistory d k where
  toFun h := ⟨h.1, Profile.degrees h.2⟩
  inj' := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ he
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj he
    have : r = r' := Profile.degrees.injective (eq_of_heq hs)
    rw [this]

variable [NormedRing A] [NormedAlgebra ℝ A] (m : Fin k → ℤ)
    (f : Components (Input k) E A d)

/-- The raw, signed contribution of the specified components. As in
`fullWord`, the empty object word contributes zero. -/
def contribution (b : FullHistory d k) (x : E) : A :=
  if 0 < (blocks b.1).length then
    rawTerm f (input b.1) (slotDegree b.1 m) (chi b.1 m) b.2 x
  else 0

theorem contribution_full (h : History d k) :
    contribution m f (History.full h) = term m f h := by
  funext x
  change contribution m f ⟨h.1, Profile.degrees h.2⟩ x = _
  rw [contribution, ite_eq_left h.2.property.2]
  exact rawTerm_succ _ _ _ _ _ _

theorem contribution_zero (b : FullHistory d k) (h : b ∉ Set.range History.full) :
    contribution m f b = 0 := by
  rcases b with ⟨j, a⟩
  funext x
  unfold contribution
  split
  · rename_i hn
    refine rawTerm_zero_off_profiles _ _ _ _ hn a ?_ x
    rintro ⟨r, hr⟩
    exact h ⟨⟨j, r⟩, congrArg (Sigma.mk j) hr⟩
  · rfl

theorem normal_expansion [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace A]
    (hf : SmoothPositive P f) (hP : UniqueDiffOn ℝ P) :
    Normal P (contribution m f) (taylor m f) :=
  (normal_terms m f hf hP).extend_zero History.full _ (contribution_full m f)
    (contribution_zero m f)

end GlobalResolutions.Kernel.Twist
