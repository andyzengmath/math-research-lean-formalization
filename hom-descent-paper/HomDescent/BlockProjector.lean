module

public import HomDescent.FreeTower

/-!
# Projecting ambient Hom operators in a Banach chart

Insert fixed bounded endomorphisms on both sides of the total operator
and restrict back to the free generators. This gives a bounded map on
the full block space at the same level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

variable (W : FreeTower)

/-- The finite graded sum is continuous in the operator norm. -/
theorem operator_continuous (n) : Continuous (W.operator n) := by
  let f : W.A.blocks.X n →L[ℂ] (W.L.M n →L[ℂ] W.L.N n) :=
    ∑ k ∈ W.A.blocks.support,
      ((W.L.src n).hom (W.L.tgt n) k).subtypeL.comp
        ((W.L.coord n k).toContinuousLinearMap.comp (W.A.blocks.part n k))
  have eq : ⇑(W.operator n) = ⇑f := by
    funext x
    unfold f
    erw [operator, LinearMap.sum_apply, sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  rw [eq]
  exact f.continuous

theorem ofReading_continuous (n) : Continuous (W.ofReading n) :=
  (W.G.op n).symm.continuous.comp
    ((W.X.out n).symm.toContinuousLinearMap.postcomp (σ := RingHom.id ℂ) W.G.B).continuous

variable (n : ℕ) (s : W.L.M n →L[ℂ] W.L.M n) (t : W.L.N n →L[ℂ] W.L.N n)

/-- In a corner, `s` and `t` are the two degree-zero module projectors. -/
def project : W.tower.X n →L[ℂ] W.tower.X n :=
  let d : W.tower.X n →L[ℂ] (W.L.M n →L[ℂ] W.L.N n) :=
    ⟨W.operator n, W.operator_continuous n⟩
  let a := (s.comp (W.X.gen n)).precomp (τ := RingHom.id ℂ) (W.L.N n)
  let p := (t.postcomp (σ := RingHom.id ℂ) W.G.B).comp (a.comp d)
  ⟨(W.ofReading n).comp p.toLinearMap, (W.ofReading_continuous n).comp p.continuous⟩

theorem project_generator (x : W.tower.X n) (b : W.G.B) :
    W.operator n (W.project n s t x) (W.X.gen n b) =
      t (W.operator n x (s (W.X.gen n b))) :=
  W.ofReading_apply n (t.comp ((W.operator n x).comp (s.comp (W.X.gen n)))) b

end HomDescent.FreeTower
