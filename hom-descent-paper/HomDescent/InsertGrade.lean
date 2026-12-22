module

public import HomDescent.TensorAction
public import HomDescent.SignedTensor

/-!
# Degree support of projective insertions

The image and vanishing conditions on generators pass to the closed spans
of the corresponding pure tensors by continuity.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Projective

universe u v w a b d

variable {E : Type u} {C : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] (P : Projective.{u,v,w} E C)

theorem piece_mono (R S : E → C → Prop) (h : ∀ a c, R a c → S a c) :
    P.piece R ≤ P.piece S := by
  unfold piece
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨a, c, hac, rfl⟩
  exact ⟨a, c, h a c hac, rfl⟩

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- A fiber map with values in `V` sends every tensor to the corresponding closed piece. -/
theorem right_piece (Q : Projective.{u,d,w} E D) (g : C →L[ℂ] D)
    (V : Submodule ℂ D) (h : ∀ c, g c ∈ V) (x : P.X) :
    P.right Q g x ∈ Q.piece (fun _ d ↦ d ∈ V) := by
  let T := (Q.piece (fun _ d ↦ d ∈ V)).comap (P.right Q g).toLinearMap
  have closed : IsClosed (T : Set P.X) :=
    (Submodule.isClosed_topologicalClosure _).preimage (P.right Q g).continuous
  have incl : Submodule.span ℂ (Set.range fun p : E × C ↦ P.tmul p.1 p.2) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    change P.right Q g (P.tmul a c) ∈ Q.piece (fun _ d ↦ d ∈ V)
    rw [P.right_tmul]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, g c, h c, rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ incl closed) (P.dense x)

variable {F : Type a} {G : Type b}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  (W : Projective.{a,d,w} F D) (Z : Projective.{b,d,w} G D)
  (μ : E →L[ℂ] F →L[ℂ] G) (s : C →L[ℂ] W.X)

/-- Insertion on the piece selected by the source fiber subspace. -/
theorem insert_piece_of (U : Submodule ℂ G) (V : Submodule ℂ D) (B : Submodule ℂ C)
    (hμ : ∀ a w, μ a w ∈ U) (hs : ∀ c ∈ B, s c ∈ W.piece (fun _ d ↦ d ∈ V))
    (x : P.X) (hx : x ∈ P.piece (fun _ c ↦ c ∈ B)) :
    P.insert W Z μ s x ∈ Z.piece (fun a d ↦ a ∈ U ∧ d ∈ V) := by
  let T := (Z.piece (fun a d ↦ a ∈ U ∧ d ∈ V)).comap (P.insert W Z μ s).toLinearMap
  have closed : IsClosed (T : Set P.X) :=
    (Submodule.isClosed_topologicalClosure _).preimage (P.insert W Z μ s).continuous
  suffices incl : P.piece (fun _ c ↦ c ∈ B) ≤ T from incl hx
  refine Submodule.topologicalClosure_minimal _ ?_ closed
  apply Submodule.span_le.mpr
  rintro _ ⟨a, c, hc, rfl⟩
  change P.insert W Z μ s (P.tmul a c) ∈ Z.piece (fun a d ↦ a ∈ U ∧ d ∈ V)
  rw [P.insert_tmul]
  refine W.map_piece Z (μ a) ?_ (hs c hc)
  exact fun w _ hd ↦ ⟨hμ a w, hd⟩

/-- A uniform fiber condition controls insertion on the entire completed tensor. -/
theorem insert_piece (U : Submodule ℂ G) (V : Submodule ℂ D)
    (hμ : ∀ a w, μ a w ∈ U) (hs : ∀ c, s c ∈ W.piece (fun _ d ↦ d ∈ V)) (x : P.X) :
    P.insert W Z μ s x ∈ Z.piece (fun a d ↦ a ∈ U ∧ d ∈ V) := by
  refine P.insert_piece_of W Z μ s U V ⊤ hμ (fun c _ ↦ hs c) x ?_
  have incl : Submodule.span ℂ (Set.range fun p : E × C ↦ P.tmul p.1 p.2) ≤
      P.piece (fun _ c ↦ c ∈ (⊤ : Submodule ℂ C)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨a, c, Submodule.mem_top, rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ incl
    (Submodule.isClosed_topologicalClosure _)) (P.dense x)

/-- If the generator map kills the selected fiber, insertion kills the entire piece. -/
theorem insert_zero_of (B : Submodule ℂ C) (hs : ∀ c ∈ B, s c = 0)
    (x : P.X) (hx : x ∈ P.piece (fun _ c ↦ c ∈ B)) : P.insert W Z μ s x = 0 := by
  suffices incl : P.piece (fun _ c ↦ c ∈ B) ≤ (P.insert W Z μ s).ker from
    LinearMap.mem_ker.mp (incl hx)
  refine Submodule.topologicalClosure_minimal _ ?_ (P.insert W Z μ s).isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨a, c, hc, rfl⟩
  change P.insert W Z μ s (P.tmul a c) = 0
  rw [P.insert_tmul, hs c hc, map_zero]

end HomDescent.Projective
