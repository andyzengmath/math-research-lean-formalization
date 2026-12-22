module

public import HomDescent.BalancedProjection

/-!
# Balanced descent for a chosen pair of objects

Reindex the coordinates by the two objects used in the equivalence.
Continuity of scalar extension on their four Hom spaces then suffices
for descent inside an arbitrary ambient family.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
  {Obj : Type*} {I : Type*}

/-- Pull the module and Hom coordinates back along a map of object indices. -/
def HomCoordinates.reindex (H : HomCoordinates Obj D) (i : I → Obj) : HomCoordinates I D where
  Space u := H.Space (i u)
  add u := H.add (i u)
  scalar u := H.scalar (i u)
  topology u := H.topology (i u)
  topAdd u := H.topAdd (i u)
  topScalar u := H.topScalar (i u)
  conn u := H.conn (i u)
  curved u := H.curved (i u)
  E u v := H.E (i u) (i v)
  homAdd u v := H.homAdd (i u) (i v)
  homModule u v := H.homModule (i u) (i v)
  homTopology u v := H.homTopology (i u) (i v)
  cochain u v := H.cochain (i u) (i v)
  spans u v := H.spans (i u) (i v)
  eval u v := H.eval (i u) (i v)
  faithful u v := H.faithful (i u) (i v)
  grade_range u v := H.grade_range (i u) (i v)
  eval_d := by
    intro u v n x hx
    exact H.eval_d (U := i u) (V := i v) (i := n) (x := x) hx

namespace BalancedFamily

variable {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'} (E : BalancedFamily S T)

/-- Use the same coefficient projection and balanced extensions at the selected objects. -/
def reindex (i : I → Obj) : BalancedFamily (S.reindex i) (T.reindex i) where
  toCoefficientProjection := E.toCoefficientProjection
  obj u := E.obj (i u)
  vector_chain u := E.vector_chain (i u)

theorem reindex_change (i : I → Obj) (u v : I) :
    (E.reindex i).change u v = E.change (i u) (i v) := by
  apply LinearMap.ext
  intro f
  apply E.ext (U := i u) (V := i v)
  intro x
  exact ((E.reindex i).eval_change (U := u) (V := v) f x).trans
    (E.eval_change (U := i u) (V := i v) f x).symm

/-- Corollary 2.4 with continuity required just for the two maps and two endomorphism spaces. -/
theorem descentFour {P R : Obj} {b N j : ℕ}
    (cpr : Continuous (E.change P R)) (crp : Continuous (E.change R P))
    (cpp : Continuous (E.change P P)) (crr : Continuous (E.change R R))
    (pr : Presentation b N j (S.cochain P R) (T.cochain P R) ⟨E.change P R, cpr⟩)
    (rp : Presentation b N j (S.cochain R P) (T.cochain R P) ⟨E.change R P, crp⟩)
    (pp : Presentation b N j (S.cochain P P) (T.cochain P P) ⟨E.change P P, cpp⟩)
    (rr : Presentation b N j (S.cochain R R) (T.cochain R R) ⟨E.change R R, crr⟩)
    (e : Curved.ModuleHomotopyEquiv (T.conn P) (T.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      Curved.Recovers (T.conn P) (T.conn R) e.f.val (E.extend P R l.f).val ∧
      Curved.Recovers (T.conn R) (T.conn P) e.g.val (E.extend R P l.g).val := by
  let i : Bool → Obj := fun u ↦ if u then R else P
  have hc : ∀ u v, Continuous ((E.reindex i).change u v) := by
    intro u v
    rw [E.reindex_change]
    cases u <;> cases v
    · exact cpp
    · exact cpr
    · exact crp
    · exact crr
  have proj_eq (u v : Bool) (h : Continuous (E.change (i u) (i v))) :
      ((E.reindex i).projection hc).proj u v =
        (⟨E.change (i u) (i v), h⟩ : S.E (i u) (i v) →L[ℂ] T.E (i u) (i v)) :=
    ContinuousLinearMap.ext fun f ↦ DFunLike.congr_fun (E.reindex_change i u v) f
  erw [← proj_eq false true cpr] at pr
  erw [← proj_eq true false crp] at rp
  erw [← proj_eq false false cpp] at pp
  erw [← proj_eq true true crr] at rr
  exact (E.reindex i).descent hc (P := false) (R := true) (b := b) (N := N) (j := j)
    pr rp pp rr e

end BalancedFamily
end HomDescent
