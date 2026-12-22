module

public import Submersion.Division.Principal
public import Submersion.Division.Parameterized
public import Submersion.Smooth

/-!
# Principal ideals for the projection of smooth-function rings

If a product with the pullback of a vanishes, every jet of its second
factor vanishes over the closure of the support of a. The common divisor
therefore belongs to the annihilator on the base.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Submersion.Division

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem flat_over_support {a : Smooth E} {b : Smooth (E × P)}
    (eq : projection E P a * b = 0) :
    FlatAlong (over P (closure (support a.val))) b.val := by
  have sa : ContDiff ℝ ∞ a.val := a.property
  have sb : ContDiff ℝ ∞ b.val := b.property
  have openSet : IsOpen (over P (support a.val)) :=
    (isOpen_ne_fun sa.continuous continuous_const).preimage continuous_fst
  have sub : over P (closure (support a.val)) ⊆ closure (over P (support a.val)) := by
    rw [over, over, ← prod_univ, ← prod_univ, closure_prod_eq, closure_univ]
  have near (x) (hx : x ∈ over P (support a.val)) : b.val =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [openSet.mem_nhds hx] with y hy
    have z : a.val y.1 * b.val y = 0 :=
      congrArg (fun w : Smooth (E × P) ↦ w.val y) eq
    exact (mul_eq_zero.mp z).resolve_left hy
  intro x hx j
  have closed := isClosed_eq (sb.continuous_iteratedFDeriv (m := j) (by simp))
    (continuous_const (y := 0))
  exact closure_minimal (fun y hy ↦ flat_of_local (near y hy) j) closed (sub hx)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem projection_one_term : OneTerm (projection E P) := by
  intro a b eq
  obtain ⟨r, g, sr, _, zero, _, sg, _, product⟩ :=
    parameterized isClosed_closure (show ContDiff ℝ ∞ b.val from b.property) (flat_over_support eq)
  refine ⟨⟨r, sr⟩, ⟨g, sg⟩, ?_, ?_⟩
  · apply Subtype.ext
    funext x
    change a.val x * r x = 0
    by_cases hx : a.val x = 0
    · exact mul_eq_zero_of_left hx _
    exact mul_eq_zero_of_right _ ((zero x).mpr (subset_closure hx))
  · apply Subtype.ext
    funext x
    exact product x.1 x.2

/-- The kernel identity of the principal-ideal corollary in every dimension. -/
theorem principal_kernel (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (a : Smooth E) :
    ann (projection E P a) = (ann a).map (projection E P) :=
  projection_one_term.kernel a

/-- The principal-ideal test and the lower bound on the number of generators
for the planar obstruction. -/
theorem principal_injective (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (J : Ideal (Smooth E)) [J.IsPrincipal] :
    letI := (projection E P).toAlgebra
    Injective (multiply (projection E P) J) :=
  projection_one_term.injective J

end Submersion.Division
