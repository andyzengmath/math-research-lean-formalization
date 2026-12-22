module

public import Submersion.Formal.Removal
public import Submersion.Interval.Germs

/-!
# Exact formal removal on one product neighborhood

The representatives of the columns can be fixed in advance.
After lifting the multipliers we define the remainder by exact
subtraction and retain every mixed derivative on a common slice.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open Division

variable {d q s : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (a : Fin q → Smooth (Coord d))
  (C : Fin s → Fin q → Smooth (Coord d)) (B : Fin q → Smooth (Coord d × P))

def remainder (H : Fin s → Smooth (Coord d × P)) (i : Fin q) :=
  B i - ∑ j, projection _ P (C j i) * H j

theorem product_removal
    (h : Columns (fun i ↦ germ (𝓝 0) (a i)) (fun j i ↦ germ (𝓝 0) (C j i)))
    (rel : (∑ i, pointProjection _ P (germ (𝓝 0) (a i)) * germ (𝓝 0) (B i)) = 0) :
    ∃ (H : Fin s → Smooth (Coord d × P)) (R : Fin q → Smooth (Coord d × P)),
    ∃ U ∈ 𝓝 (0 : Coord d), ∃ V ∈ 𝓝 (0:P), IsOpen U ∧ IsOpen V ∧
      (∀ x ∈ U, ∀ j, ∑ i, (a i).val x * (C j i).val x = 0) ∧
      (∀ x ∈ U, ∀ y ∈ V, ∀ i, (B i).val (x,y) =
        (∑ j, (C j i).val x * (H j).val (x,y)) + (R i).val (x,y)) ∧
      (∀ x ∈ U, ∀ y ∈ V, ∑ i, (a i).val x * (R i).val (x,y) = 0) ∧
      ∀ i, FlatAlong ((U ×ˢ V) ∩ Division.over P {0}) (R i).val := by
  obtain ⟨u, v, eq, exactR, flat⟩ := h.remove (fun i ↦ germ _ (B i)) rel
  choose H lift using fun j ↦ germ_surjective _ (u j)
  let R := remainder C B H
  have comm (f : Smooth (Coord d)) :
      germ (𝓝 0) (projection _ P f) = pointProjection _ P (germ _ f) := rfl
  have er (i) : germ (𝓝 0) (R i) = v i := by
    dsimp only [R, remainder]
    rw [map_sub, map_sum, sub_eq_iff_eq_add']
    simp only [map_mul, comm, lift]
    exact eq i
  have fzero : ∀ᶠ y in 𝓝 (0:P), ∀ i, joint d P (R i) y = 0 := by
    apply eventually_all.mpr
    intro i
    apply (jointMap_zero _).mp
    rw [er]
    rw [← RingHom.mem_ker, uniform_kernel]
    exact flat i
  have cols : ∀ᶠ x in 𝓝 (0 : Coord d), ∀ j, ∑ i, (a i).val x * (C j i).val x = 0 := by
    apply eventually_all.mpr
    intro j
    have e : germ (𝓝 0) (∑ i, a i * C j i) = germ _ 0 := by
      rw [map_sum, map_zero]
      simp_rw [map_mul]
      exact h.relation j
    filter_upwards [germ_eq.mp e] with t ht
    rw [Interval.sum_apply] at ht
    exact ht
  have zero : germ (𝓝 0) (∑ i, projection _ P (a i) * R i) = germ _ 0 := by
    simpa only [map_sum, map_mul, comm, er, map_zero] using exactR
  obtain ⟨L, hl, W, hw, sub⟩ := mem_nhds_prod_iff.mp (germ_eq.mp zero)
  obtain ⟨U, left, ou, p⟩ := mem_nhds_iff.mp (inter_mem hl cols)
  obtain ⟨V, right, ov, z⟩ := mem_nhds_iff.mp (inter_mem hw fzero)
  refine ⟨H, R, U, ou.mem_nhds p, V, ov.mem_nhds z, ou, ov, fun _ hx ↦ (left hx).2,
    ?_, ?_, ?_⟩
  · intro x _ y _ i
    change _ = _ + ((B i).val (x,y) - (∑ j, projection _ P (C j i) * H j).val (x,y))
    rw [Interval.sum_apply]
    exact (add_sub_cancel _ _).symm
  · intro x hx y hy
    have e : (∑ i, projection _ P (a i) * R i).val (x,y) = 0 :=
      sub (show (x,y) ∈ L ×ˢ W from ⟨(left hx).1,(right hy).1⟩)
    rw [Interval.sum_apply] at e
    exact e
  intro i t ht
  have hi : ∀ y ∈ V, joint d P (R i) y = 0 := fun _ hy ↦ (right hy).2 i
  exact (joint_zero_iff ov).mp hi t ⟨⟨mem_univ _,ht.1.2⟩, ht.2⟩

end Submersion.Formal
