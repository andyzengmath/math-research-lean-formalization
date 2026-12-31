module

public import GlobalResolutions.CEArityProjection
public import GlobalResolutions.CEPerfectPairing

@[expose] public section

/-!
# Finite decomposition into symmetric-power components
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Projection to arity k within weight n. -/
def arityPart (n k : ℕ) : Module.End A (piece A G n) :=
  (arityProjection A G k).restrict (p := piece A G n) (q := piece A G n)
    fun _ hx => arityProjection_homogeneous A G k hx

theorem arityPart_apply (n k : ℕ) (x : piece A G n) :
    (arityPart A G n k x).val = arityProjection A G k x.val := rfl

theorem sum_arityPart (n : ℕ) (x : piece A G n) :
    (∑ k : Fin (n + 1), arityPart A G n k.val x) = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact sum_arityProjection A G n ((mem_piece A G).mp x.property) le_rfl

/-- The arity-k component of the weight-n piece. -/
def aritySpace (n k : ℕ) : Submodule A (piece A G n) :=
  LinearMap.range (arityPart A G n k)

theorem mem_aritySpace (n k : ℕ) {x : piece A G n} :
    x ∈ aritySpace A G n k ↔ arityPart A G n k x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (arityProjection_idempotent A G k y.val)
  · exact fun h => ⟨x, h⟩

theorem arityPart_on_space (n k l : ℕ) (x : aritySpace A G n l) :
    arityPart A G n k x.val = if l = k then x.val else 0 := by
  split
  · subst k
    exact (mem_aritySpace A G n l).mp x.property
  · rename_i h
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact Subtype.ext (arityProjection_orthogonal A G (Ne.symm h) y.val)

theorem aritySpace_eq_bot (n k : ℕ) (h : n < k) : aritySpace A G n k = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  rw [← sum_arityPart A G n z]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : k ≠ i.val := by omega
  exact (arityPart_on_space A G n i.val k ⟨z, hz⟩).trans (ite_eq_right hne)

/-- The projections and addition of the resulting summands are inverse maps. -/
def arityDecomposition (n : ℕ) :
    piece A G n ≃ₗ[A] (∀ k : Fin (n + 1), aritySpace A G n k.val) where
  toLinearMap := LinearMap.pi fun k : Fin (n + 1) => (arityPart A G n k.val).rangeRestrict
  invFun y := ∑ k, (y k).val
  left_inv := sum_arityPart A G n
  right_inv y := by
    funext k
    apply Subtype.ext
    change arityPart A G n k.val (∑ i, (y i).val) = (y k).val
    rw [map_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · exact (mem_aritySpace A G n k.val).mp (y k).property
    · intro i _ hi
      exact (arityPart_on_space A G n k.val i.val (y i)).trans
        (ite_eq_right (fun h => hi (Fin.ext h)))

theorem arityDecomposition_apply (n : ℕ) (x : piece A G n) (k : Fin (n + 1)) :
    (arityDecomposition A G n x k).val = arityPart A G n k.val x := rfl

theorem arityDecomposition_symm_apply (n : ℕ) (y : ∀ k : Fin (n + 1), aritySpace A G n k.val) :
    (arityDecomposition A G n).symm y = ∑ k, (y k).val := rfl

/-- Each arity is a retract of the full weight piece. -/
theorem aritySpace_finite_projective (n k : ℕ)
    (h : Module.Finite A (piece A G n) ∧ Module.Projective A (piece A G n)) :
    Module.Finite A (aritySpace A G n k) ∧ Module.Projective A (aritySpace A G n k) := by
  let _ := h.1
  let _ := h.2
  let p : piece A G n →ₗ[A] aritySpace A G n k := (arityPart A G n k).rangeRestrict
  let i := (aritySpace A G n k).subtype
  have hi : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext ((mem_aritySpace A G n k).mp x.property)
  exact ⟨Module.Finite.of_surjective p (LinearMap.surjective_of_comp_eq_id i p hi),
    Module.Projective.of_split i p hi⟩

variable [Algebra ℝ A] [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem input_aritySpace_finite_projective (n k : ℕ) :
    Module.Finite A (aritySpace A G n k) ∧ Module.Projective A (aritySpace A G n k) :=
  aritySpace_finite_projective A G n k (input_piece_finite_projective A G n)

theorem cochain_aritySpace_finite_projective (n k : ℕ) :
    Module.Finite A (aritySpace A (duals A G) n k) ∧
      Module.Projective A (aritySpace A (duals A G) n k) :=
  aritySpace_finite_projective A (duals A G) n k (cochain_piece_finite_projective A G n)

end GlobalResolutions.Kernel.CE
