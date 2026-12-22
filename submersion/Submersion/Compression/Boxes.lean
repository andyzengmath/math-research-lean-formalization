module

public import Submersion.Compression.Windows

/-!
# Copies of the whole base and of its product with the line

The base boxes are disjoint in positive dimension. Their
products shrink uniformly to the origin, including the images
of arbitrarily large arguments.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Metric

def box (d n : ℕ) : Set (Coord d) := {x | ∀ i, x i ∈ window n}
def product (d n : ℕ) : Set (Coord d × ℝ) := box d n ×ˢ window n

variable {d m n : ℕ}

theorem open_box (d n : ℕ) : IsOpen (box d n) := by
  have eq : box d n = ⋂ i, (fun x : Coord d ↦ x i) ⁻¹' window n := by
    ext
    simp [box]
  rw [eq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

theorem open_product (d n : ℕ) : IsOpen (product d n) :=
  (open_box d n).prod isOpen_Ioo

theorem distinct [NeZero d] {x : Coord d} (h : x ∈ box d n) (k : x ∈ box d m) : n = m :=
  unique (h 0) (k 0)

theorem box_pos [NeZero d] {x : Coord d} (h : x ∈ box d n) : x ≠ 0 := by
  have p := (radius_pos n).trans (h 0).1
  intro e
  simp [e] at p

theorem bound_box {x : Coord d} (h : x ∈ box d n) : ‖x‖ < 3 * radius n :=
  (pi_norm_lt_iff (by have := radius_pos n; positivity)).mpr fun i ↦ window_bound (h i)

theorem bound_product {x : Coord d × ℝ} (h : x ∈ product d n) : ‖x‖ < 3 * radius n := by
  rw [Prod.norm_def]
  exact max_lt (bound_box h.1) (window_bound h.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_union [FiniteDimensional ℝ E] {U : ℕ → Set E}
    (h : ∀ ⦃n x⦄, x ∈ U n → ‖x‖ < 3 * radius n) :
    IsCompact (closure (⋃ n, U n)) := by
  refine (isCompact_closedBall (0:E) 3).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  rw [mem_closedBall, dist_zero_right]
  linarith [h hn, radius_le n]

omit [NormedSpace ℝ E] in
theorem whole_copy {U : ℕ → Set E} (h : ∀ ⦃n x⦄, x ∈ U n → ‖x‖ < 3 * radius n)
    {P : E → Prop} (p : ∀ᶠ x in 𝓝 0, P x) : ∀ᶠ n in atTop, ∀ x ∈ U n, P x := by
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp p
  filter_upwards [narrow ε he] with n hn x hx
  exact sub (mem_ball.mpr (by rw [dist_zero_right]; exact (h hx).trans hn))

def pack (n : ℕ) (x : Coord d) : Coord d := fun i ↦ embed n (x i)
def unpack (n : ℕ) (x : Coord d) : Coord d := fun i ↦ recover n (x i)
def packJoint (n : ℕ) (z : Coord d × ℝ) := (pack n z.1, embed n z.2)
def unpackJoint (n : ℕ) (z : Coord d × ℝ) := (unpack n z.1, recover n z.2)

theorem pack_mem (n : ℕ) (x : Coord d) : pack n x ∈ box d n := fun i ↦ embed_mem n (x i)

theorem packJoint_mem (n : ℕ) (x : Coord d × ℝ) : packJoint n x ∈ product d n :=
  ⟨pack_mem _ _, embed_mem _ _⟩

theorem unpack_pack (n : ℕ) (x : Coord d) : unpack n (pack n x) = x :=
  funext fun i ↦ recover_embed n (x i)

theorem unpack_packJoint (n : ℕ) (x : Coord d × ℝ) : unpackJoint n (packJoint n x) = x :=
  Prod.ext (unpack_pack n x.1) (recover_embed n x.2)

theorem smooth_pack (n : ℕ) : ContDiff ℝ ∞ (pack (d := d) n) :=
  contDiff_pi.mpr fun i ↦ (embed_smooth n).comp (contDiff_apply ℝ _ i)

theorem smooth_packJoint (n : ℕ) : ContDiff ℝ ∞ (packJoint (d := d) n) :=
  ((smooth_pack n).comp contDiff_fst).prodMk ((embed_smooth n).comp contDiff_snd)

theorem smooth_unpack (n : ℕ) : ContDiffOn ℝ ∞ (unpack n) (box d n) :=
  contDiffOn_pi.mpr fun i ↦ (recover_smooth n).comp (contDiff_apply ℝ _ i).contDiffOn
    fun _ hx ↦ hx i

theorem smooth_unpackJoint (n : ℕ) : ContDiffOn ℝ ∞ (unpackJoint n) (product d n) := by
  have b : MapsTo Prod.fst (product d n) (box d n) := fun _ hx ↦ hx.1
  have p : MapsTo Prod.snd (product d n) (window n) := fun _ hx ↦ hx.2
  exact ((smooth_unpack n).comp contDiffOn_fst b).prodMk
    ((recover_smooth n).comp contDiffOn_snd p)

end Submersion.Compression
