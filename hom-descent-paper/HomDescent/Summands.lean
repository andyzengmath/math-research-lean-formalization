module

public import HomDescent.Realization
public import HomDescent.Naturality

/-!
# Hom coordinates of strict summands

In Section 6 the module splittings act on Hom by insertion and extraction.
Continuity in the given coordinate topologies is supplied by the two
coordinate maps. The chain, splitting and naturality identities follow
by evaluating the maps on the modules.
-/

@[expose] public section

noncomputable section
namespace HomDescent.HomCoordinates

variable {Obj : Type*} {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients K}

/-- Continuous coordinate maps implementing the two closed module retractions. -/
structure Summand (H : HomCoordinates Obj D) (U V U' V' : Obj) where
  source : Curved.ClosedRetract (H.conn U) (H.conn U')
  target : Curved.ClosedRetract (H.conn V) (H.conn V')
  incl : H.E U V →L[ℂ] H.E U' V'
  retr : H.E U' V' →L[ℂ] H.E U V
  eval_incl : ∀ x, H.eval U' V' (incl x) = source.insert target (H.eval U V x)
  eval_retr : ∀ x, H.eval U V (retr x) = source.extract target (H.eval U' V' x)

namespace Summand

variable {H : HomCoordinates Obj D} {U V U' V' : Obj} (S : H.Summand U V U' V')

theorem incl_mem {i : ℤ} {x : H.E U V} (hx : x ∈ (H.cochain U V).grade i) :
    S.incl x ∈ (H.cochain U' V').grade i := by
  apply H.eval_mem_iff.mp
  rw [S.eval_incl]
  exact S.source.insert_mem S.target (H.eval_mem_iff.mpr hx)

theorem retr_mem {i : ℤ} {x : H.E U' V'} (hx : x ∈ (H.cochain U' V').grade i) :
    S.retr x ∈ (H.cochain U V).grade i := by
  apply H.eval_mem_iff.mp
  rw [S.eval_retr]
  exact S.source.extract_mem S.target (H.eval_mem_iff.mpr hx)

theorem incl_chain : ∀ x, (H.cochain U' V').d (S.incl x) = S.incl ((H.cochain U V).d x) := by
  refine H.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro i x hx
    apply H.faithful U' V'
    rw [H.eval_d (S.incl_mem hx), S.eval_incl, S.eval_incl, H.eval_d hx, S.source.homD_insert]
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

theorem retr_chain : ∀ x, (H.cochain U V).d (S.retr x) = S.retr ((H.cochain U' V').d x) := by
  refine H.on_grades (U := U') (V := V') ?_ ?_ ?_
  · intro i x hx
    apply H.faithful U V
    rw [H.eval_d (S.retr_mem hx), S.eval_retr, S.eval_retr, H.eval_d hx, S.source.homD_extract]
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- The closed split inclusion on the two total Hom complexes. -/
def retract : CochainRetract (H.cochain U V) (H.cochain U' V') where
  incl := S.incl
  retr := S.retr
  incl_degree := by
    intro i x hx
    rw [add_zero]
    exact S.incl_mem hx
  retr_degree := by
    intro i x hx
    rw [add_zero]
    exact S.retr_mem hx
  incl_chain := S.incl_chain
  retr_chain := S.retr_chain
  split := by
    intro x
    apply H.faithful U V
    rw [S.eval_retr, S.eval_incl, S.source.extract_insert]

variable {K' : Type*} [Ring K'] [Algebra ℂ K'] [TopologicalSpace K']
  {D' : Curved.Coefficients K'} {J : HomCoordinates Obj D'}
  (L : J.Summand U V U' V') (p : ModuleProjection H.realization J.realization)

private theorem eval_project {X Y : Obj} (f : H.E X Y) (x : H.Space X) :
    J.eval X Y (p.proj X Y f) (p.vector X x) = p.vector Y (H.eval X Y f x) :=
  p.eval_proj (U := X) (V := Y) f x

/-- Naturality of insertion uses the source retraction and the target inclusion. -/
theorem incl_natural
    (hs : p.Extends (U := U') (V := U) S.source.retr L.source.retr)
    (ht : p.Extends (U := V) (V := V') S.target.incl L.target.incl) (f : H.E U V) :
    p.proj U' V' (S.retract.incl f) = L.retract.incl (p.proj U V f) := by
  apply p.coordinate_ext (U := U') (V := V')
  intro x
  change J.eval U' V' (p.proj U' V' (S.incl f)) (p.vector U' x) =
    J.eval U' V' (L.incl (p.proj U V f)) (p.vector U' x)
  erw [eval_project p (S.incl f) x, S.eval_incl, L.eval_incl, S.source.insert_apply,
    L.source.insert_apply, hs x, eval_project p f (S.source.retr x),
    ht (H.eval U V f (S.source.retr x))]
  rfl

/-- Naturality of extraction uses the source inclusion and the target retraction. -/
theorem retr_natural
    (hs : p.Extends (U := U) (V := U') S.source.incl L.source.incl)
    (ht : p.Extends (U := V') (V := V) S.target.retr L.target.retr) (f : H.E U' V') :
    p.proj U V (S.retract.retr f) = L.retract.retr (p.proj U' V' f) := by
  apply p.coordinate_ext (U := U) (V := V)
  intro x
  change J.eval U V (p.proj U V (S.retr f)) (p.vector U x) =
    J.eval U V (L.retr (p.proj U' V' f)) (p.vector U x)
  erw [eval_project p (S.retr f) x, S.eval_retr, L.eval_retr, S.source.extract_apply,
    L.source.extract_apply, hs x, eval_project p f (S.source.incl x),
    ht (H.eval U' V' f (S.source.incl x))]
  rfl

end Summand
end HomDescent.HomCoordinates
