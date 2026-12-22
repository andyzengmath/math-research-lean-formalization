module

public import Submersion.Fiber.TileRecovery
public import Submersion.Graph.Summand
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The plane-fiber module splits in the line-fiber module

A single partition on the plane assembles the output functions.
For inputs from the encoder, every contributing tile gives
the original value.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

open scoped Manifold
open Metric Function

abbrev Partition := SmoothPartitionOfUnity ℕ 𝓘(ℝ, Plane) Plane univ
def balls (n : ℕ) := ball (0:Plane) (size n)

theorem partition : ∃ ρ : Partition, ρ.IsSubordinate balls := by
  apply SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _ (fun _ ↦ isOpen_ball)
  intro v _
  obtain ⟨n,h⟩ := exists_nat_gt ‖v‖
  refine mem_iUnion.mpr ⟨n,?_⟩
  rw [mem_ball, dist_zero_right, size]
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Partition)

def gather (g : Smooth (E × ℝ)) (z : E × Plane) :=
  ∑ n ∈ ρ.finsupport z.2, ρ n z.2 * output g n z

theorem gather_add (g h : Smooth (E × ℝ)) (z : E × Plane) :
    gather ρ (g+h) z = gather ρ g z + gather ρ h z := by
  simp only [gather, output_add, mul_add, Finset.sum_add_distrib]

theorem gather_scale (a : Smooth E) (g : Smooth (E × ℝ)) (z : E × Plane) :
    gather ρ (projection E ℝ a * g) z = a.val z.1 * gather ρ g z := by
  simp only [gather, output_scale, mul_left_comm (ρ _ _) (a.val _), Finset.mul_sum]

variable [FiniteDimensional ℝ E]

theorem smooth_gather (g : Smooth (E × ℝ)) : ContDiff ℝ ∞ (gather ρ g) := by
  let F (n : ℕ) (z : E × Plane) := ρ n z.2 * output g n z
  have s (n) : ContDiff ℝ ∞ (F n) :=
    ((ρ n).contMDiff.contDiff.comp contDiff_snd).mul (smooth_output g n)
  have lf : LocallyFinite (fun i ↦ support (F i)) := by
    refine (ρ.locallyFinite.preimage_continuous (continuous_snd (X := E))).subset ?_
    intro n z hz
    exact left_ne_zero_of_mul hz
  have e : gather ρ g = fun z ↦ ∑ᶠ n, F n z :=
    funext fun z ↦ ρ.sum_finsupport_smul_eq_finsum z.2 (fun i y ↦ output g i (z.1,y))
  rw [e]
  exact (contMDiff_finsum (f := F) (fun i ↦ (s i).contMDiff) lf).contDiff

def receive (g : Smooth (E × ℝ)) : Smooth (E × Plane) :=
  ⟨gather ρ g, smooth_gather ρ g⟩

theorem receive_transmit (h : ρ.IsSubordinate balls) (f : Smooth (E × Plane)) :
    receive ρ (transmit f) = f := by
  apply Subtype.ext
  funext z
  change gather ρ (transmit f) z = f.val z
  calc
    _ = ∑ n ∈ ρ.finsupport z.2, ρ n z.2 * f.val z := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have b : z.2 ∈ balls i := h i (subset_tsupport (ρ i) ((ρ.mem_finsupport _).mp hi))
      rw [recovered _ _ _ b]
    _ = f.val z := by rw [← Finset.sum_mul, ρ.sum_finsupport _ (mem_univ _), one_mul]

/-- A fixed pair of module maps, independent of the relation or row. -/
theorem plane_retract : Graph.Summand (projection E Plane) (projection E ℝ) := by
  let _ := (projection E Plane).toAlgebra
  let _ := (projection E ℝ).toAlgebra
  obtain ⟨w,h⟩ := partition
  let i : Smooth (E × Plane) →ₗ[Smooth E] Smooth (E × ℝ) :=
    { toFun := transmit
      map_add' := transmit_add
      map_smul' := transmit_scale }
  let r : Smooth (E × ℝ) →ₗ[Smooth E] Smooth (E × Plane) :=
    { toFun := receive w
      map_add' := fun f g ↦ Subtype.ext (funext (gather_add w f g))
      map_smul' := fun a g ↦ Subtype.ext (funext (gather_scale w a g)) }
  exact ⟨i, r, LinearMap.ext fun f ↦ receive_transmit w h f⟩

end Submersion.Fiber
