module

public import HomDescent.BalancedCorners

/-!
# Hom corners with the induced topology

Two closed module splittings determine linear insertion and extraction
on Hom coordinates. In the topology induced by insertion, continuity of
the ambient projection gives continuity of extraction.
-/

@[expose] public section

noncomputable section
namespace HomDescent.HomCoordinates

variable {Obj : Type*} {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients K}

/-- The two module splittings defining a corner of the ambient Hom space. -/
structure LinearCorner (H : HomCoordinates Obj D) (U V U' V' : Obj) where
  source : Curved.ClosedRetract (H.conn U) (H.conn U')
  target : Curved.ClosedRetract (H.conn V) (H.conn V')

namespace LinearCorner

variable {H : HomCoordinates Obj D} {U V U' V' : Obj} (C : H.LinearCorner U V U' V')

/-- The coordinates of a splitting map in total Hom. -/
def encode {X Y : Obj} (f : (H.conn X).hom (H.conn Y) 0) : H.E X Y :=
  (H.realization.encode H.identifies (P := X) (R := Y) (i := 0) f).val

theorem eval_encoded {X Y : Obj} (f : (H.conn X).hom (H.conn Y) 0) :
    H.eval X Y (encode f) = f.val :=
  H.realization.eval_encode H.identifies (P := X) (R := Y) (i := 0) f

/-- Insert an operator by precomposing with the source retraction and
postcomposing with the target inclusion. -/
def incl : H.E U V →ₗ[ℂ] H.E U' V' :=
  let src : H.E U' U := encode ⟨C.source.retr, C.source.retr_mem⟩
  let tgt : H.E V V' := encode ⟨C.target.incl, C.target.incl_mem⟩
  (H.comp (U := U') (V := V) (W := V') tgt).comp
    ((H.comp (U := U') (V := U) (W := V)).flip src)

/-- Extract an operator using the opposite two splitting maps. -/
def retr : H.E U' V' →ₗ[ℂ] H.E U V :=
  let src : H.E U U' := encode ⟨C.source.incl, C.source.incl_mem⟩
  let tgt : H.E V' V := encode ⟨C.target.retr, C.target.retr_mem⟩
  (H.comp (U := U) (V := V') (W := V) tgt).comp
    ((H.comp (U := U) (V := U') (W := V')).flip src)

theorem eval_incl (x : H.E U V) :
    H.eval U' V' (C.incl x) = C.source.insert C.target (H.eval U V x) := by
  change H.eval U' V' (C.incl x) = C.target.incl.comp ((H.eval U V x).comp C.source.retr)
  simp only [incl, LinearMap.comp_apply, LinearMap.flip_apply, H.eval_comp, eval_encoded]

theorem eval_retr (x : H.E U' V') :
    H.eval U V (C.retr x) = C.source.extract C.target (H.eval U' V' x) := by
  change H.eval U V (C.retr x) = C.target.retr.comp ((H.eval U' V' x).comp C.source.incl)
  simp only [retr, LinearMap.comp_apply, LinearMap.flip_apply, H.eval_comp, eval_encoded]

/-- The source projector on the ambient module. -/
def left : (H.conn U').hom (H.conn U') 0 :=
  ⟨C.source.incl.comp C.source.retr,
    (H.conn U').hom_comp (H.conn U) (H.conn U') C.source.incl_mem C.source.retr_mem⟩

/-- The target projector on the ambient module. -/
def right : (H.conn V').hom (H.conn V') 0 :=
  ⟨C.target.incl.comp C.target.retr,
    (H.conn V').hom_comp (H.conn V) (H.conn V') C.target.incl_mem C.target.retr_mem⟩

theorem eval_project (f : H.E U' V') (z : H.Space U') :
    H.eval U' V' (C.incl (C.retr f)) z = C.right.val (H.eval U' V' f (C.left.val z)) := by
  simp only [C.eval_incl, C.eval_retr, C.source.insert_apply, C.source.extract_apply,
    left, right, ContinuousLinearMap.comp_apply]

/-- The induced topology turns the algebraic corner into a continuous Hom summand. -/
def summand (top : Topology.IsInducing C.incl)
    (project : Continuous (fun x ↦ C.incl (C.retr x))) : H.Summand U V U' V' where
  source := C.source
  target := C.target
  incl := ⟨C.incl, top.continuous⟩
  retr := ⟨C.retr, top.continuous_iff.mpr project⟩
  eval_incl := C.eval_incl
  eval_retr := C.eval_retr

end LinearCorner
end HomDescent.HomCoordinates
