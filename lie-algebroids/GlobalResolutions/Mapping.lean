module

public import GlobalResolutions.Boundary
public import GlobalResolutions.Cotensor

@[expose] public section

/-!
# The unbounded lifting argument of Theorem 5.2

The strict category and its cotensors are parameters. The two representing
equivalences express corepresentability on a simplex and on a matching boundary.
The external inputs are cofibrancy of the source and preservation of trivial
fibrations by the relative cotensor construction. They are conditions on strict
arrows. The lifting property of the simplicial mapping space is derived here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u v w t

namespace GlobalResolutions

variable {C : Type u} [Category.{v} C]

/-- Extension of maps out of a cofibrant object against strict trivial fibrations. -/
def LiftsAgainst (Q : C) (P : MorphismProperty C) : Prop :=
  ∀ {Y Z : C} (p : Y ⟶ Z), P p → ∀ a : Q ⟶ Z, ∃ b : Q ⟶ Y, b ≫ p = a

/-- The simplex and matching cotensors, including the empty boundary in degree zero.
In the paper Q is the strict cobar object. -/
structure Frame (Q : C) where
  maps : C ⥤ SSet.{w}
  cell : ℕ → C ⥤ C
  matching : ℕ → C ⥤ C
  restrict : ∀ n, cell n ⟶ matching n
  const₀ : 𝟭 C ⟶ cell 0
  cellRep : ∀ n (Y : C), (Δ[n] ⟶ maps.obj Y) ≃ (Q ⟶ (cell n).obj Y)
  matchRep : ∀ n (Y : C), ((∂Δ[n] : SSet) ⟶ maps.obj Y) ≃ (Q ⟶ (matching n).obj Y)
  cell_natural : ∀ n {Y Z : C} (p : Y ⟶ Z) (b : Δ[n] ⟶ maps.obj Y),
    cellRep n Z (b ≫ maps.map p) = cellRep n Y b ≫ (cell n).map p
  match_natural : ∀ n {Y Z : C} (p : Y ⟶ Z) (a : (∂Δ[n] : SSet) ⟶ maps.obj Y),
    matchRep n Z (a ≫ maps.map p) = matchRep n Y a ≫ (matching n).map p
  restrict_rep : ∀ n (Y : C) (b : Δ[n] ⟶ maps.obj Y),
    matchRep n Y (∂Δ[n].ι ≫ b) = cellRep n Y b ≫ (restrict n).app Y

namespace Frame

variable {Q Y Z : C} (S : Frame.{u,v,w} Q)

/-- A map to the degree-zero target, viewed as a constant mapping simplex. -/
def vertex (a : Q ⟶ Z) : (S.maps.obj Z) _⦋0⦌ :=
  SSet.yonedaEquiv ((S.cellRep 0 Z).symm (a ≫ S.const₀.app Z))

/-- A faithful underlying carrier with a natural anchor suffices for uniqueness.
The target cotensor has the literal linear fiber product as its carrier. -/
theorem unique_over_anchor
    (U : C ⥤ Type t) [U.Faithful] {k F T : Type t} [Field k]
    [AddCommGroup F] [Module k F] [AddCommGroup T] [Module k T]
    (anchor : U ⟶ (Functor.const C).obj T)
    (ρ : F →ₗ[k] T) (hρ : Function.Injective ρ)
    (Ω : ℕ → Type t) [∀ n, AddCommGroup (Ω n)] [∀ n, Module k (Ω n)]
    (e : ∀ n, Ω n)
    (ident : ∀ n, U.obj ((S.cell n).obj Z) ≃ Cotensor.pullback ρ (e n))
    (compatible : ∀ n x,
      Cotensor.projection ρ (e n) (ident n x) = anchor.app ((S.cell n).obj Z) x)
    (K : SSet.{w}) (a b : K ⟶ S.maps.obj Z) : a = b := by
  have unique (n : ℕ) (f g : Q ⟶ (S.cell n).obj Z) : f = g := by
    apply U.map_injective
    ext x
    apply (ident n).injective
    apply Cotensor.projection_injective ρ (e n) hρ
    rw [compatible, compatible]
    exact congr($(anchor.naturality f) x).trans congr($(anchor.naturality g) x).symm
  ext i x
  induction i using Opposite.rec with
  | op i =>
    cases i with
    | mk n =>
      apply SSet.yonedaEquiv.symm.injective
      apply (S.cellRep n Z).injective
      apply unique

section Lifting

variable [HasPullbacks C]

/-- The strict relative cotensor map to the matching pullback. -/
def relative (p : Y ⟶ Z) (n : ℕ) :
    (S.cell n).obj Y ⟶ pullback ((S.matching n).map p) ((S.restrict n).app Z) :=
  pullback.lift ((S.restrict n).app Y) ((S.cell n).map p)
    ((S.restrict n).naturality p).symm

/-- The relative cotensor hypothesis is used only for the given types of
boundaries, before any connective truncation. -/
def RelativePreserves (P : MorphismProperty C) : Prop :=
  ∀ {Y Z : C} (p : Y ⟶ Z), P p → ∀ n, P (S.relative p n)

variable {P : MorphismProperty C}

/-- Turn a square of simplicial sets into a single lifting problem in C. -/
theorem boundary_rlp {src tgt : C} (hq : LiftsAgainst Q P) (hr : S.RelativePreserves P)
    (p : src ⟶ tgt) (hp : P p) :
    SSet.modelCategoryQuillen.I.rlp (S.maps.map p) := by
  rintro D D' i ⟨n⟩
  constructor
  intro a b sq
  have compat : S.matchRep n src a ≫ (S.matching n).map p =
      S.cellRep n tgt b ≫ (S.restrict n).app tgt := by
    rw [← S.match_natural, ← S.restrict_rep, sq.w]
  obtain ⟨l, hl⟩ := hq _ (hr p hp n)
    (pullback.lift (S.matchRep n src a) (S.cellRep n tgt b) compat)
  refine CommSq.HasLift.mk' ⟨(S.cellRep n src).symm l, ?_, ?_⟩
  · apply (S.matchRep n src).injective
    rw [S.restrict_rep, Equiv.apply_symm_apply]
    simpa [relative] using congrArg (fun a => a ≫ pullback.fst _ _) hl
  · apply (S.cellRep n tgt).injective
    rw [S.cell_natural, Equiv.apply_symm_apply]
    simpa [relative] using congrArg (fun a => a ≫ pullback.snd _ _) hl

/-- The strict lifting problem supplies fillers in every simplicial dimension. -/
theorem fill (hq : LiftsAgainst Q P) (hr : S.RelativePreserves P)
    (p : Y ⟶ Z) (hp : P p) (a : Q ⟶ Z)
    (unique : ∀ (K : SSet.{w}) (f g : K ⟶ S.maps.obj Z), f = g) :
    ∀ n (f : (∂Δ[n] : SSet) ⟶ S.maps.obj Y), ∃ g : Δ[n] ⟶ S.maps.obj Y, ∂Δ[n].ι ≫ g = f := by
  intro n f
  have : HasLiftingProperty ∂Δ[n].ι (S.maps.map p) :=
    S.boundary_rlp hq hr p hp _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
  have sq : CommSq f ∂Δ[n].ι (S.maps.map p) (SSet.const (S.vertex a)) :=
    ⟨unique _ _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The mapping-space conclusion of Theorem 5.2 given its strict inputs and
uniqueness of maps to the augmented target. The vertex supplies existence. -/
theorem comparison (hq : LiftsAgainst Q P) (hr : S.RelativePreserves P)
    (p : Y ⟶ Z) (hp : P p) (a : Q ⟶ Z)
    (unique : ∀ (K : SSet.{w}) (f g : K ⟶ S.maps.obj Z), f = g) :
    (∀ (K : SSet.{w}) (f : K ⟶ S.maps.obj Y),
      f ≫ S.maps.map p = SSet.const (S.vertex a)) ∧
    SSet.KanComplex (S.maps.obj Y) ∧
    ∃ y : (S.maps.obj Y) _⦋0⦌,
      Nonempty (SSet.Homotopy (𝟙 (S.maps.obj Y)) (SSet.const y)) := by
  exact ⟨fun K _ => unique K _ _, Boundary.kan_and_contraction (S.fill hq hr p hp a unique)⟩

end Lifting

end Frame

end GlobalResolutions
