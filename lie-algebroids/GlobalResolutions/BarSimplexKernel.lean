module

public import GlobalResolutions.BarSimplexForms

@[expose] public section

/-!
# Tangent kernel of a simplex operator

The nonzero columns have disjoint supports. The exact kernel criterion
allows a form to be evaluated after a loss of rank by testing each
argument against the surviving coordinates.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p q a : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (σ : SimplexMap p q)

/-- Exactly the indices of repeated vertices may vary in a kernel vector. -/
theorem linear_eq_zero_iff (v : Times q) : σ.linear v = 0 ↔
    ∀ i : Fin q, σ i.castSucc < σ i.succ → v i = 0 := by
  constructor
  · intro hv i hi
    let j : Fin p := ⟨(σ i.castSucc).val, hi.trans_le (Fin.le_last _)⟩
    rw [← σ.linear_between (i := j) (j := i) le_rfl hi v, hv, Pi.zero_apply]
  · intro hv
    have he : v = ∑ i, v i • (Pi.single i 1 : Times q) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    rcases (SSet.stdSimplex.monotone_apply σ (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt
      with h | h
    · rw [σ.linear_zero_of_repeat i h, smul_zero]
    · rw [hv i h, zero_smul]

theorem map_eq_iff (x y : Times q) : σ.map x = σ.map y ↔
    ∀ i : Fin q, σ i.castSucc < σ i.succ → x i = y i := by
  rw [map, map, add_left_inj, ← sub_eq_zero, ← map_sub, linear_eq_zero_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem pullForm_zero_of_kernel (f : Form E A p a) (y : E × Times q)
    (v : Fin a → Times q) (j : Fin a) (h : σ.linear (v j) = 0) :
    σ.pullForm f y v = 0 :=
  (f (y.1, σ.map y.2)).map_coord_zero (m := σ.linear ∘ v) j h

theorem pull_zero_of_kernel (f : Forms E A p) (b : Fin (q + 1)) (y : E × Times q)
    (v : Fin b.val → Times q) (j : Fin b.val) (h : σ.linear (v j) = 0) :
    σ.pull f b y v = 0 :=
  σ.pullForm_zero_of_kernel _ y v j h

theorem pull_degeneracy (i : Fin (q + 1)) (f : Forms E A p) :
    pull ((Δ[p] : SSet.{0}).σ i σ) f = (collapse i).pull (σ.pull f) :=
  σ.pull_comp (collapse i) f

theorem pull_omit (i : Fin (q + 2)) (τ : SimplexMap p (q + 1)) (f : Forms E A p) :
    pull ((Δ[p] : SSet.{0}).δ i τ) f = (Face.omitVertex i).pull (τ.pull f) := by
  rw [← pull_face]
  exact τ.pull_comp _ f

end GlobalResolutions.Kernel.Bar.SimplexMap
