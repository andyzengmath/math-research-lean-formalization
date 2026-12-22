module

public import Submersion.Compression.Damping
public import Submersion.Compression.Boxes
public import Submersion.Interval.Germs

/-!
# One smooth relation encoding the whole sequence

Two positive weights suffice, one on the union of the base boxes
and one on the union of the products. The base used by both
vectors at a joint point always comes from the same input.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Division

variable {d q : ℕ}

abbrev Rows (d q : ℕ) := ℕ → Fin q → Smooth (Coord d)
abbrev Columns (d q : ℕ) := ℕ → Fin q → Smooth (Coord d × ℝ)
abbrev BasePatch (a : Rows d q) :=
  Patch (box d) (fun n i ↦ (a n i).val ∘ unpack n)
abbrev JointPatch (b : Columns d q) :=
  Patch (product d) (fun n i ↦ (b n i).val ∘ unpackJoint n)

theorem base_patch [NeZero d] (a : Rows d q) : Nonempty (BasePatch a) := by
  refine patch (open_box d) (fun _ _ _ ↦ distinct) (compact_union (fun _ _ ↦ bound_box)) ?_
  intro n i
  exact (show ContDiff ℝ ∞ (a n i).val from (a n i).2).comp_contDiffOn (smooth_unpack n)

theorem joint_patch (b : Columns d q) : Nonempty (JointPatch b) := by
  refine patch (open_product d) (fun _ _ _ h k ↦ unique h.2 k.2)
    (compact_union (fun _ _ ↦ bound_product)) ?_
  intro n i
  exact (show ContDiff ℝ ∞ (b n i).val from (b n i).2).comp_contDiffOn (smooth_unpackJoint n)

variable {a : Rows d q} {b : Columns d q} (A : BasePatch a) (B : JointPatch b)

theorem exact_pair (h : ∀ n, ∑ i, projection (Coord d) ℝ (a n i) * b n i = 0) :
    ∑ i, projection (Coord d) ℝ (A.value i) * B.value i = 0 := by
  apply Subtype.ext
  funext z
  rw [Interval.sum_apply]
  change ∑ i, (A.value i).val z.1 * (B.value i).val z = 0
  by_cases hz : z ∈ ⋃ n, product d n
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have r := congrArg (fun g : Smooth (Coord d × ℝ) ↦ g.val (unpackJoint n z)) (h n)
    simp only [Interval.sum_apply] at r
    change ∑ i, (a n i).val (unpack n z.1) * (b n i).val (unpackJoint n z) = 0 at r
    refine Eq.trans (b := A.weight.val z.1 * B.weight.val z *
      ∑ i, (a n i).val (unpack n z.1) * (b n i).val (unpackJoint n z)) ?_
      (by rw [r, mul_zero])
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [A.entry n i _ hn.1, B.entry n i _ hn]
    simp only [Function.comp_apply]
    ring
  exact Finset.sum_eq_zero fun i _ ↦ by rw [(B.flat i).zero hz, mul_zero]

theorem base_flat [NeZero d] (i : Fin q) : FlatAlong {0} (A.value i).val := by
  intro x hx
  refine A.flat i _ ?_
  rw [mem_compl_iff, mem_iUnion]
  exact fun ⟨_,hn⟩ ↦ box_pos hn hx

theorem joint_flat [NeZero d] (i : Fin q) :
    FlatAlong (Division.over ℝ {0}) (B.value i).val := by
  intro x hx
  refine B.flat i _ ?_
  rw [mem_compl_iff, mem_iUnion]
  exact fun ⟨_,hn⟩ ↦ box_pos hn.1 hx

theorem read_base (n i) (x : Coord d) :
    (A.value i).val (pack n x) = A.weight.val (pack n x) * (a n i).val x := by
  rw [A.entry n i _ (pack_mem n x), Function.comp_apply, unpack_pack]

theorem read_joint (n i) (x : Coord d × ℝ) :
    (B.value i).val (packJoint n x) = B.weight.val (packJoint n x) * (b n i).val x := by
  rw [B.entry n i _ (packJoint_mem n x), Function.comp_apply, unpack_packJoint]

end Submersion.Compression
