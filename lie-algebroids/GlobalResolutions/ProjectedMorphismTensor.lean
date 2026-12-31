module

public import GlobalResolutions.ProjectedTensor
public import GlobalResolutions.ProjectedWordCoordinates
public import GlobalResolutions.ProjectedCochainCongruence

@[expose] public section

/-!
# Projected maps on the tensor fibers of a fixed graded splitting
-/

open Set CategoryTheory GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator Simplicial

namespace GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt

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
    {Φ : Fin k → Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p →
      Forms E (Matrix (GradedIndex Q.n d) (GradedIndex Q.n d) ℝ) p}
    (hop : ∀ j, Operator (obj Q.n d) (grade Q.n d δ) (freeLabel j) x
      (asForm (gradedProjection (Q.evaluated ev) d j)) (D j))
    (hm : ∀ i, Morphism (obj Q.n d) (grade Q.n d δ)
      (freeLabel i.succ) (freeLabel i.castSucc) (m i) x
      (asForm (gradedProjection (Q.evaluated ev) d i.succ))
      (asForm (gradedProjection (Q.evaluated ev) d i.castSucc)) (Φ i))

include F hx hop hm

/-- The evaluated splitting supplies the projection and grading hypotheses. -/
theorem of_graded_frame :
    MorphismWordAt (obj Q.n d) (grade Q.n d δ) freeLabel m
      (fun j => asForm (gradedProjection (Q.evaluated ev) d j)) D Φ x := by
  have hp := F.projection_function δ hx
  have hi := F.imageFrame δ hx
  exact ⟨fun j => ⟨hp.smooth j, hp.zero j, hi.image_idem j⟩, hp.slot, hop, hm⟩

/-- The projected operations in the chosen frame compute the compressed word. -/
theorem graded_coordinates :
    let P := fun j => asForm (gradedProjection (Q.evaluated ev) d j)
    ∀ i, EqOnSlice x (F.compress m (word P D (representatives P Φ)) i)
      (coordinates D Φ (fun j => asForm (F.columns j)) (fun j => asForm (F.rows j)) i) :=
  (of_graded_frame Q F δ hx hop hm).compressed (F.imageFrame δ hx)

variable {T : Set E} (H : GradedFrame (T ×ˢ ordered p) (Q.evaluated ev) d) (hy : x ∈ T)

include H hy

/-- The object map, with the edge correction, between the two tensor fibers. -/
theorem object_tensorMap_eq (a : Fin (k + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    let f := coordinates D Φ (fun j => asForm (F.columns j)) (fun j => asForm (F.rows j))
    let g := coordinates D Φ (fun j => asForm (H.columns j)) (fun j => asForm (H.rows j))
    Q.tensorMap H δ hy a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel g x a).val q σ) =
    Q.tensorMap F δ hx a a ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩
      ((objectCochain (obj Q.n d) frameLabel f x a).val q σ) := by
  have w := (of_graded_frame Q F δ hx hop hm).wordAt
  have he := Projected.object_tensorMap_eq Q F δ hx hop w.regular w.arrows H hy a q σ
  dsimp only at he
  rw [objectCochain_congr (graded_coordinates Q H δ hy hop hm (.inl a)),
    objectCochain_congr (graded_coordinates Q F δ hx hop hm (.inl a))] at he
  exact he

/-- Every positive Taylor arity, from the last vertex to the first. -/
theorem taylor_tensorMap_eq (hk : 0 < k) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    let f := coordinates D Φ (fun j => asForm (F.columns j)) (fun j => asForm (F.rows j))
    let g := coordinates D Φ (fun j => asForm (H.columns j)) (fun j => asForm (H.rows j))
    Q.tensorMap H δ hy (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m g x).val q σ) =
    Q.tensorMap F δ hx (Fin.last k) 0 ⟨vertex (σ 0), vertex_mem_ordered _⟩
      ⟨vertex (σ (Fin.last q)), vertex_mem_ordered _⟩ ((faceSeries m f x).val q σ) := by
  have w := (of_graded_frame Q F δ hx hop hm).wordAt
  have he := Projected.taylor_tensorMap_eq Q F δ hx hop w.regular w.arrows H hy hk q σ
  dsimp only at he
  rw [faceSeries_congr (graded_coordinates Q H δ hy hop hm),
    faceSeries_congr (graded_coordinates Q F δ hx hop hm)] at he
  exact he

end GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
