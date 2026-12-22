module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

@[expose] public section

/-!
# From boundary extension to a simplicial contraction

The final simplicial step of the mapping-space argument in Theorem 5.2.
The dimension-zero extension supplies the vertex. Lifting against the
inclusion of the two ends of a cylinder gives a contraction to that vertex.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

namespace GlobalResolutions.Boundary

universe u

/-- The two disjoint copies of a simplicial set at the ends of its cylinder. -/
def ends (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n × Bool
  map θ := ↾fun a => (X.map θ a.1, a.2)
  map_id := by intro n; ext x <;> simp
  map_comp := by intros; ext x <;> simp

/-- Specify the two endpoint maps separately. -/
def pair {X Y : SSet.{u}} (f g : X ⟶ Y) : ends X ⟶ Y where
  app n := ↾fun a => if a.2 then g.app n a.1 else f.app n a.1
  naturality := by
    intro m n θ
    ext ⟨x, b⟩
    cases b
    · exact congr($(f.naturality θ) x)
    · exact congr($(g.naturality θ) x)

noncomputable def inclusion (X : SSet.{u}) : ends X ⟶ X ⊗ Δ[1] :=
  pair ι₀ ι₁

instance (X : SSet.{u}) : Mono (inclusion X) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (inclusion X) ?_
  intro n
  induction n using Opposite.rec with
  | op n =>
    cases n with
    | mk m =>
      rw [mono_iff_injective]
      rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ h
      · have heq : x = y := congrArg (fun z : (X ⊗ Δ[1]) _⦋m⦌ => z.1) h
        exact Prod.ext heq rfl
      · have h' : (0 : Fin 2) = 1 := congrArg (fun z => z.2 0) h
        contradiction
      · have h' : (1 : Fin 2) = 0 := congrArg (fun z => z.2 0) h
        contradiction
      · have heq : x = y := congrArg (fun z : (X ⊗ Δ[1]) _⦋m⦌ => z.1) h
        exact Prod.ext heq rfl

variable {X Y : SSet.{u}}

/-- A filler of every boundary gives extension along every inclusion. -/
theorem extend
    (fill : ∀ n (a : (∂Δ[n] : SSet) ⟶ Y), ∃ b : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ b = a) :
    (MorphismProperty.monomorphisms SSet).rlp (terminal.from Y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  obtain ⟨c, hc⟩ := fill n a
  exact CommSq.HasLift.mk' ⟨c, hc, terminal.hom_ext _ _⟩

/-- Any two maps into such a simplicial set are simplicially homotopic. -/
theorem homotopic
    (h : (MorphismProperty.monomorphisms SSet).rlp (terminal.from Y))
    (f g : X ⟶ Y) : Nonempty (SSet.Homotopy f g) := by
  have : HasLiftingProperty (inclusion X) (terminal.from Y) :=
    h (inclusion X) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (pair f g) (inclusion X) (terminal.from Y)
      (terminal.from (X ⊗ Δ[1])) := ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨sq.lift, ?_, ?_, ?_⟩⟩
  · ext n x
    exact congr($(sq.fac_left).app n (x, false))
  · ext n x
    exact congr($(sq.fac_left).app n (x, true))
  · ext n x
    exact False.elim x.1.property

/-- In particular the mapping space is Kan and contractible, with a
simplicial homotopy to a constant map. -/
theorem kan_and_contraction
    (fill : ∀ n (a : (∂Δ[n] : SSet) ⟶ Y), ∃ b : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ b = a) :
    KanComplex Y ∧ ∃ y : Y _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 Y) (SSet.const y)) := by
  have h := extend fill
  refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).mpr ?_, ?_⟩
  · exact fun _ _ i hi => h i (J_le_monomorphisms _ hi)
  · have a : (∂Δ[0] : SSet.{u}) ⟶ Y := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot.to _
    obtain ⟨v, _⟩ := fill 0 a
    exact ⟨SSet.yonedaEquiv v, homotopic h _ _⟩

end GlobalResolutions.Boundary
