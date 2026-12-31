module

public import GlobalResolutions.ProjectedCompression
public import GlobalResolutions.FrameTensorValues

@[expose] public section

/-!
# Frame comparisons from projected differentials on tensor fibers
-/

open Set CategoryTheory GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator Simplicial

namespace GlobalResolutions.Kernel.Bar.Projected

open ProjectiveFrame GradedIndex

variable {k : ℕ} {G A : Type*} [CommRing A]
    {M : Fin (k + 1) → G → Type*} [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype G] [DecidableEq G] {ev : E × Times p → A →+* ℝ}
    {d : Fin (k + 1) → G → ℕ} {S : Set E} {x : E}
    (Q : GradedSplit A M) (F : GradedFrame (S ×ˢ ordered p) (Q.evaluated ev) d)
    (δ : G → ℤ) (hx : x ∈ S)
    {m : Fin k → ℤ}
    {D : Fin (k + 1) → Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p →
      Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p}
    {φ : Fin k → Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p}
    (hop : ∀ j, Operator (obj Q.n d) (grade Q.n d δ) (freeLabel j) x
      (asForm (gradedProjection (Q.evaluated ev) d j)) (D j))
    (hr : ∀ i, SmoothSliceAt (φ i) x)
    (hφ : ∀ i, FramedSlot (obj Q.n d) (grade Q.n d δ)
      (freeLabel i.succ) (freeLabel i.castSucc) (m i) (φ i) x)

include F hx hop hr hφ

/-- The evaluated idempotents supply every projection hypothesis on the slice. -/
theorem graded_word :
    WordAt (obj Q.n d) (grade Q.n d δ) freeLabel m
      (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) D φ x := by
  have hp := F.projection_function δ hx
  have hi := F.imageFrame δ hx
  exact ⟨fun j => ⟨hp.smooth j, hp.zero j, hi.image_idem j⟩, hp.slot, hop, hr, hφ⟩

variable {T : Set E} (H : GradedFrame (T ×ˢ ordered p) (Q.evaluated ev) d) (hy : x ∈ T)

include H hy

/-- The two choices of coordinates give the same object maps on actual tensor fibers. -/
theorem object_tensorMap_eq (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    let f := word (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) D φ
    Q.tensorMap H δ hy a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel (H.compress m f) x a).val q σ) =
    Q.tensorMap F δ hx a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel (F.compress m f) x a).val q σ) := by
  have w := graded_word Q F δ hx hop hr hφ
  exact Q.object_tensorMap_eq F δ hx H hy w.framed w.smooth w.preserves w.flat a q σ

/-- Positive arity, with the initial fiber at the last vertex and the final one at the first. -/
theorem taylor_tensorMap_eq (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    let f := word (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) D φ
    Q.tensorMap H δ hy (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m (H.compress m f) x).val q σ) =
    Q.tensorMap F δ hx (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m (F.compress m f) x).val q σ) := by
  have w := graded_word Q F δ hx hop hr hφ
  exact Q.taylor_tensorMap_eq F δ hx H hy w.framed w.smooth w.preserves w.flat hk q σ

end GlobalResolutions.Kernel.Bar.Projected
