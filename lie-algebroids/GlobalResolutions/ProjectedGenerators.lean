module

public import GlobalResolutions.ProjectedDifferential
public import GlobalResolutions.ProjectedAction

@[expose] public section

/-!
# The operator is determined by the projected generators
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The generator equations before passing to a connection on the free module.
The second application to K is the square on the projected generators. -/
structure Generators (x : E) (P K : Forms E R p) : Prop where
  smooth : SmoothSliceAt K x
  fixed : Fixed x P K
  retract : EqOnSlice x (action P K P) K
  square : EqOnSlice x (action P K K) 0

variable {l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a : Fin (l + 1)} {x : E}
    {P U V : Forms E (Matrix n n ℝ) p}
    {D : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Operator

variable (h : Operator obj grade a x P D) (hp : Projection x P)
    (hs : FramedSlot obj grade a a 0 P x)

include h hp hs

/-- Apply the right Leibniz rule to P and U, then use PU = U on the slice. -/
theorem action_eq (hu : SmoothSliceAt U x) (hf : Fixed x P U) :
    EqOnSlice x (D U) (action P (D P) U) := by
  have he := h.leibniz hp.smooth hp.fixed hs hu
  rw [zero_add, zpow_zero, one_smul ℝ (product 0 P (differential U))] at he
  exact (h.congr hu hf (hf.eq hp.zero).symm).trans he

theorem generators : Generators x P (D P) := by
  obtain ⟨hk, hf⟩ := h.maps hp.smooth hp.fixed
  exact ⟨hk, hf, (h.action_eq hp hs hp.smooth hp.fixed).symm,
    (h.action_eq hp hs hk hf).symm.trans (h.square hp.smooth hp.fixed)⟩

/-- Restriction of the constructed ambient superconnection to its moving image. -/
theorem restrict (hu : SmoothSliceAt U x) (hf : Fixed x P U) :
    EqOnSlice x (covariant (ambient P (D P)) U) (D U) :=
  (covariant_ambient hp _ hu hf).trans (h.action_eq hp hs hu hf).symm

/-- Real linearity holds on smooth fixed representatives, independently of
any choices made for the representative function outside this domain. -/
theorem map_add (hu : SmoothSliceAt U x) (hf : Fixed x P U)
    (hv : SmoothSliceAt V x) (hg : Fixed x P V) :
    EqOnSlice x (D (U + V)) (D U + D V) := by
  intro d t ht
  rw [← h.restrict hp hs (hu.add hv) (hf.add hg) d t ht, covariant_add _ hu hv d t ht,
    Pi.add_apply, Pi.add_apply, h.restrict hp hs hu hf d t ht, h.restrict hp hs hv hg d t ht]
  rfl

theorem map_smul (hu : SmoothSliceAt U x) (hf : Fixed x P U) (c : ℝ) :
    EqOnSlice x (D (c • U)) (c • D U) := by
  intro d t ht
  rw [← h.restrict hp hs (hu.smul c) (hf.smul c) d t ht, covariant_smul x _ _ c d t ht,
    Pi.smul_apply, Pi.smul_apply, h.restrict hp hs hu hf d t ht]
  rfl

/-- Agreement on the projected generators detects agreement of operators. -/
theorem eq_iff {D' : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    (g : Operator obj grade a x P D') :
    (∀ U, SmoothSliceAt U x → Fixed x P U → EqOnSlice x (D U) (D' U)) ↔
      EqOnSlice x (D P) (D' P) := by
  refine ⟨fun H => H P hp.smooth hp.fixed, ?_⟩
  intro he W hw hf
  have hprod := he.product (V := W) (V' := W) (fun _ _ _ => rfl) 1
  intro d t ht
  rw [h.action_eq hp hs hw hf d t ht, g.action_eq hp hs hw hf d t ht,
    action, action, Pi.add_apply, Pi.add_apply, hprod d t ht]
  rfl

end Operator

end GlobalResolutions.Kernel.Bar.Projected
