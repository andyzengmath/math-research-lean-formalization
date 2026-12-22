module

public import Submersion.Compression.Encoding
public import Submersion.Compression.Through

/-!
# Compression and whole-copy extraction

Pull the representatives back over each sufficiently late copy.
A positive base weight cancels from the syzygy equations. Only
the joint coefficients require division by a weight.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Division

variable {d q k : ℕ} {a : Rows d q} {b : Columns d q}
  (A : BasePatch a) (B : JointPatch b)

def coefficient (n : ℕ) (g : Smooth (Coord d × ℝ)) : Smooth (Coord d × ℝ) :=
  ⟨(g.val ∘ packJoint n) / (B.weight.val ∘ packJoint n),
    ((show ContDiff ℝ ∞ g.val from g.2).comp (smooth_packJoint n)).div
      ((show ContDiff ℝ ∞ B.weight.val from B.weight.2).comp (smooth_packJoint n))
      (fun z ↦ (B.pos _ _ (packJoint_mem n z)).ne')⟩

theorem one_copy (n : ℕ) (C : Fin q → Fin k → Smooth (Coord d))
    (H : Fin k → Smooth (Coord d × ℝ))
    (rel : ∀ x ∈ box d n, ∀ j, ∑ i, (A.value i).val x * (C i j).val x = 0)
    (eq : ∀ z ∈ product d n, ∀ i,
      (B.value i).val z = ∑ j, (C i j).val z.1 * (H j).val z) :
    Through (projection (Coord d) ℝ) (a n) (b n) k := by
  refine ⟨fun i j ↦ pull (pack n) (smooth_pack n) (C i j), coefficient B n ∘ H, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext z
    rw [Interval.sum_apply]
    have p := (B.pos n _ (packJoint_mem n z)).ne'
    apply mul_left_cancel₀ p
    rw [← read_joint B, eq _ (packJoint_mem _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (C i j).val (pack n z.1) * (H j).val (packJoint n z) =
      B.weight.val (packJoint n z) * ((C i j).val (pack n z.1) *
        ((H j).val (packJoint n z) / B.weight.val (packJoint n z)))
    rw [mul_left_comm (B.weight.val _), mul_div_cancel₀ _ p]
  intro j
  apply Subtype.ext
  funext x
  rw [Interval.sum_apply]
  change ∑ i, (a n i).val x * (C i j).val (pack n x) = 0
  apply mul_left_cancel₀ (A.pos _ _ (pack_mem n x)).ne'
  rw [Finset.mul_sum, mul_zero]
  simp_rw [← mul_assoc, ← read_base A]
  exact rel _ (pack_mem n x) j

theorem extract (h : Through (pointProjection (Coord d) ℝ)
    (germ (𝓝 0) ∘ A.value) (germ (𝓝 0) ∘ B.value) k) :
    ∀ᶠ n in atTop, Through (projection (Coord d) ℝ) (a n) (b n) k := by
  obtain ⟨C,H,r,e⟩ := local_equations h
  have rows := whole_copy (U := box d) (fun _ _ ↦ bound_box) r
  have cols := whole_copy (U := product d) (fun _ _ ↦ bound_product) e
  filter_upwards [rows, cols] with n hn kn
  exact one_copy A B n C H hn kn

/-- One global pair works for all finite presentation widths. -/
theorem compress [NeZero d] (a : Rows d q) (b : Columns d q)
    (rel : ∀ n, ∑ i, projection (Coord d) ℝ (a n i) * b n i = 0) :
    ∃ (u : Fin q → Smooth (Coord d)) (v : Fin q → Smooth (Coord d × ℝ)),
      (∑ i, projection (Coord d) ℝ (u i) * v i = 0) ∧
      (∀ i, FlatAlong {0} (u i).val) ∧
      (∀ i, FlatAlong (Division.over ℝ {0}) (v i).val) ∧
      ∀ N, Through (pointProjection (Coord d) ℝ) (germ (𝓝 0) ∘ u) (germ (𝓝 0) ∘ v) N →
        ∀ᶠ n in atTop, Through (projection (Coord d) ℝ) (a n) (b n) N := by
  obtain ⟨U⟩ := base_patch a
  obtain ⟨V⟩ := joint_patch b
  exact ⟨U.value, V.value, exact_pair U V rel, base_flat U, joint_flat V,
    fun _ ↦ extract U V⟩

theorem global_of_germ [NeZero d] (h : (pointProjection (Coord d) ℝ).Flat) :
    (projection (Coord d) ℝ).Flat := by
  rw [flat_iff_factors] at h ⊢
  intro q a b rel
  obtain ⟨u,v,r,_,_,read⟩ := compress (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ rel)
  have e : ∑ i, pointProjection (Coord d) ℝ (germ _ (u i)) * germ (𝓝 0) (v i) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using! congrArg (germ (𝓝 (0 : Coord d × ℝ))) r
  obtain ⟨N,p⟩ := (factors_iff _ _ _).mp (h (germ _ ∘ u) (germ _ ∘ v) e)
  obtain ⟨_,w⟩ := (read N p).exists
  exact ⟨N,w⟩

end Submersion.Compression
