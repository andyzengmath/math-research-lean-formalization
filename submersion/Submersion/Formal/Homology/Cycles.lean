module

public import Submersion.Formal.Homology.Specialization
public import Submersion.Formal.Homology.Homotopy

/-!
# Lifting a boundary modulo the extended ideal

Subtract a lifted boundary. The difference has a regular
divisor, and the quotient is again a cycle. The homotopy now
exhibits the difference itself as a boundary.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open Function TensorProduct

variable {R S X Y Z W : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
  {I : Ideal R} {d : X →ₗ[R] Y} {f : Y →ₗ[R] Z} {g : Z →ₗ[R] W}

theorem divisible_cycle [Module.Flat R Z] (h : Common (algebraMap R S) I)
    (steps : ∀ r ∈ I, ScalarStep r d f)
    {t : S ⊗[R] Y} (cycle : f.lTensor S t = 0)
    (zero : (reduction I S).rTensor Y t = 0) :
    ∃ w : S ⊗[R] X, d.lTensor S w = t := by
  obtain ⟨r, hr, _, reg, u, _, rfl⟩ := multiple h (reduce_kernel h zero)
  rw [map_smul] at cycle
  exact (steps r hr).boundary ((regular_tensor reg).right_eq_zero_of_smul cycle)

theorem exact_after_tensor [Module.Flat R Z] (h : Common (algebraMap R S) I)
    (e : Exact d f) (flat : (induced I S).Flat)
    (modI : Exact (d.lTensor (R ⧸ I)) (f.lTensor (R ⧸ I)))
    (steps : ∀ r ∈ I, ScalarStep r d f) : Exact (d.rTensor S) (f.rTensor S) := by
  rw [LinearMap.rTensor_exact_iff_lTensor_exact]
  refine LinearMap.exact_of_comp_of_mem_range (tensor_complex e S) ?_
  intro t cycle
  have down : f.lTensor (fiber I S) ((reduction I S).rTensor Y t) = 0 := by
    rw [reduce_diff, cycle, map_zero]
  obtain ⟨x, eq⟩ := (fiber_exact flat modI _).mp down
  obtain ⟨v, rfl⟩ := reduce_surjective I S X x
  have zero : (reduction I S).rTensor Y (t - d.lTensor S v) = 0 := by
    rw [map_sub, ← reduce_diff, eq, sub_self]
  have closed : f.lTensor S (t - d.lTensor S v) = 0 := by
    rw [map_sub, cycle, ← LinearMap.comp_apply, tensor_complex e, LinearMap.zero_apply, sub_self]
  obtain ⟨w, hw⟩ := divisible_cycle h steps closed zero
  exact ⟨w+v, by rw [map_add, hw, sub_add_cancel]⟩

theorem exact_step [Module.Flat R Z] (h : Common (algebraMap R S) I)
    (flat : (induced I S).Flat) (e : Exact d f) (e' : Exact f g) (c : Cancel I g)
    (steps : ∀ r ∈ I, ScalarStep r d f) : Exact (d.rTensor S) (f.rTensor S) :=
  exact_after_tensor h e flat (reduced_exact h e e' c) steps

end Submersion.Formal.Homology
