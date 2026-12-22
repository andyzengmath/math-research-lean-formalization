module

public import HomDescent.Basic

/-!
# The comparison on a direct summand

Section 6 compresses the comparison along split chain maps at the smooth
and completed levels. The two naturality squares concern the projection.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {E F E' F' : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module ℂ F'] [TopologicalSpace F']

/-- A closed degree-zero inclusion and retraction between total Hom complexes. -/
structure CochainRetract (C : Cochain E) (C' : Cochain E') where
  incl : E →L[ℂ] E'
  retr : E' →L[ℂ] E
  incl_degree : HasDegree C C' incl 0
  retr_degree : HasDegree C' C retr 0
  incl_chain : ∀ x, C'.d (incl x) = incl (C.d x)
  retr_chain : ∀ x, C.d (retr x) = retr (C'.d x)
  split : ∀ x, retr (incl x) = x

variable {C : Cochain E} {D : Cochain F} {C' : Cochain E'} {D' : Cochain F'}

theorem CochainRetract.compress_degree (s : CochainRetract C C') (t : CochainRetract D D')
    {f : E' →L[ℂ] F'} {k : ℤ} (hf : HasDegree C' D' f k) :
    HasDegree C D (t.retr.comp (f.comp s.incl)) k := by
  intro i x hx
  have hi : s.incl x ∈ C'.grade i := by simpa only [add_zero] using s.incl_degree i x hx
  simpa only [ContinuousLinearMap.comp_apply, add_zero] using
    t.retr_degree (i + k) _ (hf i _ hi)

/-- Compress the inverse and both homotopies. The given comparison inverse
can be arbitrary, since naturality moves the projection across the split maps. -/
def Comparison.compress {q : E' →L[ℂ] F'} (free : Comparison C' D' q)
    (smooth : CochainRetract C C') (level : CochainRetract D D') (p : E →L[ℂ] F)
    (incl_natural : ∀ x, q (smooth.incl x) = level.incl (p x))
    (retr_natural : ∀ x, p (smooth.retr x) = level.retr (q x)) :
    Comparison C D p where
  inv := smooth.retr.comp (free.inv.comp level.incl)
  left := smooth.retr.comp (free.left.comp smooth.incl)
  right := level.retr.comp (free.right.comp level.incl)
  proj_degree := by
    intro i x hx
    rw [← level.split (p x), ← incl_natural]
    exact smooth.compress_degree level free.proj_degree i x hx
  inv_degree := level.compress_degree smooth free.inv_degree
  left_degree := smooth.compress_degree smooth free.left_degree
  right_degree := level.compress_degree level free.right_degree
  proj_chain := by
    intro x
    have hp (y) : p y = level.retr (q (smooth.incl y)) := by rw [incl_natural, level.split]
    rw [hp x, hp (C.d x), level.retr_chain, free.proj_chain, smooth.incl_chain]
  inv_chain := by
    intro y
    simp only [ContinuousLinearMap.comp_apply, smooth.retr_chain, free.inv_chain, level.incl_chain]
  left_homotopy := by
    intro x
    simp only [ContinuousLinearMap.comp_apply, ← incl_natural, smooth.retr_chain,
      ← smooth.incl_chain]
    simpa only [map_sub, map_add, smooth.split] using
      congrArg smooth.retr (free.left_homotopy (smooth.incl x))
  right_homotopy := by
    intro y
    simp only [ContinuousLinearMap.comp_apply, retr_natural, level.retr_chain,
      ← level.incl_chain]
    simpa only [map_sub, map_add, level.split] using
      congrArg level.retr (free.right_homotopy (level.incl y))

end HomDescent
