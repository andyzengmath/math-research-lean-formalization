module

public import GlobalResolutions.TwistConnections
public import GlobalResolutions.TwistReindex

@[expose] public section

/-!
# The sum of the original series up to the simplex faces

Before taking derivatives within a parameter set, extend the coefficients to
an open neighborhood. Absolute summability there proves that the total in
the analytic estimate is the original sum over tuples of block lengths.
This argument needs no uniqueness of differentials on the parameter set.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {I E A : Type*} {d k : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]

/-- Only the positive form components enter these integrals. They admit
joint local smooth extensions in parameter and simplex coordinates. -/
abbrev SmoothPositive (P : Set E) (f : Components I E A d) : Prop :=
  LocalCoefficients (r := fun a : Component I d => a.2.val) P (positiveForm f)

variable [FiniteDimensional ℝ E] [CompleteSpace A] {P : Set E}
    (m : Fin k → ℤ) (f : Components (Input k) E A d) (hf : SmoothPositive P f)

include hf

/-- The individual signed homogeneous terms sum to the connection grouping. -/
theorem hasSum_terms {x : E} (hx : x ∈ P) :
    HasSum (fun h => term m f h x) (∑' n, connectionGroup m f n x) := by
  let S := (histories d m).series (.inl 0)
  obtain ⟨U, W, g, hU, hPU, hW, hin, hg, he⟩ :=
    (local_coefficient (positiveForm f) hf).extend
  have hl : LocalCoefficients U g :=
    fun i y hy => ⟨W, g i, hW, hin hy, hg i, fun _ _ => rfl⟩
  have hu := normal_of_equiv S g hl hU.uniqueDiffOn (historyEquiv d m)
    (fun j => S.selected g (historyEquiv d m j)) (fun _ => rfl)
  have eg : (∑' n, connectionGroup m f n x) = ∑' n, S.group g n x := by
    apply tsum_congr
    intro n
    rw [connectionGroup_eq]
    exact S.group_congr he n hx
  rw [eg]
  apply (hu.hasSum (hPU hx)).congr_fun
  intro j
  rw [term_eq_selected]
  exact S.integral_congr he _ _ hx

/-- The finite fibers are exactly the component expansions of the
original Taylor words, with no choices omitted. -/
theorem hasSum_blocks {x : E} (hx : x ∈ P) :
    HasSum (fun j => blockTerm m f j x) (∑' n, connectionGroup m f n x) := by
  refine (hasSum_terms m f hf hx).sigma ?_
  intro j
  rw [blockTerm_eq]
  exact hasSum_fintype _

/-- The same sum results from grouping by block lengths or by ordinary
connections. This equality is on the original parameter set. -/
theorem taylor_eq_grouped :
    EqOn (taylor m f) (fun x => ∑' n, connectionGroup m f n x) P :=
  fun _ hx => (hasSum_blocks m f hf hx).tsum_eq

/-- The Taylor sum has one smooth ambient extension on a neighborhood
of the entire parameter set. -/
theorem extend_taylor :
    ∃ (U : Set E) (g : E → A), IsOpen U ∧ P ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      EqOn (taylor m f) g P := by
  obtain ⟨U, g, hU, hPU, hg, he⟩ :=
    ((histories d m).series (.inl 0)).extend_sum (coefficient (positiveForm f))
      (local_coefficient (positiveForm f) hf)
  refine ⟨U, g, hU, hPU, hg, (taylor_eq_grouped m f hf).trans ?_⟩
  simpa only [connectionGroup_eq] using he

end GlobalResolutions.Kernel.Twist
