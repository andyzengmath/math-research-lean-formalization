module

public import GlobalResolutions.CESuspendedWords
public import GlobalResolutions.CEGrading

@[expose] public section

/-!
# Linear projections over the base ring

Each projection of the internal grading is A-linear since coefficients
have degree zero.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

def projectAdd (d : ℤ) : Split A G →+ piece A G d := by
  let _ : DirectSum.Decomposition (part A G) := (grading A G).grade.decomp
  refine AddMonoidHom.mk' (fun x => DirectSum.decompose (part A G) x d) ?_
  intro x y
  rw [DirectSum.decompose_add, DirectSum.add_apply]

private theorem projectAdd_hom {d : ℤ} {x : Split A G} (hx : Homogeneous A G d x)
    (e : ℤ) : (projectAdd A G e x).val = if d = e then x else 0 := by
  let _ : DirectSum.Decomposition (part A G) := (grading A G).grade.decomp
  change (DirectSum.decompose (part A G) x e).val = _
  split
  · subst e
    exact DirectSum.decompose_of_mem_same (part A G) hx
  · exact DirectSum.decompose_of_mem_ne (part A G) hx ‹d ≠ e›

def projectPiece (e : ℤ) : Split A G →ₗ[A] piece A G e where
  toFun := projectAdd A G e
  map_add' := map_add _
  map_smul' a x := by
    change projectAdd A G e (a • x) = a • projectAdd A G e x
    induction x using (grading A G).grade.induction with
    | hom d x hx =>
      have h := (mem_grading A G).mp hx
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, projectAdd_hom A G h, projectAdd_hom A G (h.smul a)]
      split
      · rfl
      · rw [smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem projectPiece_self {d : ℤ} (x : piece A G d) :
    projectPiece A G d x.val = x := by
  apply Subtype.ext
  exact (projectAdd_hom A G ((mem_piece A G).mp x.property) d).trans (ite_eq_left rfl)

theorem projectPiece_other {d e : ℤ} {x : Split A G}
    (hx : Homogeneous A G d x) (h : d ≠ e) : projectPiece A G e x = 0 := by
  apply Subtype.ext
  exact (projectAdd_hom A G hx e).trans (ite_eq_right h)

end GlobalResolutions.Kernel.CE
