module

public import CohesiveK.GradedGenerator
public import CohesiveK.RegularObject

/-!
# Finite free twists are generated in the underlying graded category

Individual coordinate inclusions and projections have the degrees of
the basis elements and their negatives. Their sum resolves the identity
even when the twist mixes the coordinates.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open scoped Classical

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A}

namespace Twisted

variable (T : Twisted B) (n : ℤ) (a : T.index)

def insert : (unit B).space.hom T.space n (n + T.weight a) := by
  let f : (Unit → A) →ₗ[k] (T.index → A) :=
    (LinearMap.single k (fun _ : T.index ↦ A) a).comp (LinearMap.proj ())
  refine ⟨f, fun m x hx ↦ ?_, fun b x ↦ ?_⟩
  · change Unit → A at x
    have h : x () ∈ B.part (m - 0) := hx ()
    intro i
    change (Pi.single a (x ()) : T.index → A) i ∈
      B.part (m + (n + T.weight a - n) - T.weight i)
    by_cases hi : i = a
    · subst i
      rw [Pi.single_eq_same, show m + (n + T.weight a - n) - T.weight a = m - 0 by omega]
      exact h
    rw [Pi.single_eq_of_ne hi]
    exact zero_mem _
  · change Unit → A at x
    change Pi.single a (x () * b) = act k b (Pi.single a (x ()))
    funext i
    by_cases hi : i = a
    · subst i
      simp [act]
    simp [act, Pi.single_eq_of_ne hi]

def extract : T.space.hom (unit B).space (n + T.weight a) n := by
  let f : (T.index → A) →ₗ[k] (Unit → A) :=
    { toFun x _ := x a
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨f, fun m x hx ↦ ?_, fun _ _ ↦ rfl⟩
  intro i
  change T.index → A at x
  change x a ∈ B.part (m + (n - (n + T.weight a)) - 0)
  rw [show m + (n - (n + T.weight a)) - 0 = m - T.weight a by omega]
  exact hx a

theorem coord_sum :
    (∑ a, Space.comp (T.extract n a) (T.insert n a)) = T.space.ident n := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change T.index → A at x
  change (∑ a : T.index, Pi.single a (x a)) = x
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

def resolution : Space.Resolution (unit B).space T.space n where
  index := T.index
  mid a := n + T.weight a
  inc := T.insert n
  pr := T.extract n
  total := T.coord_sum n

/-- The same identity in the regular coefficient frames used by the inclusion. -/
def frameResolution : Space.Resolution B.rankOne (B.twists T) n :=
  (T.resolution n).transport (unit B).asSummand T.asSummand T.summand_right

end Twisted

theorem rankOne_generates (B : Dga k A) : Presheaf.Generates B.twists (Twisted.unit B) :=
  fun T n ↦ ⟨T.frameResolution n⟩

end CohesiveK.Dga
