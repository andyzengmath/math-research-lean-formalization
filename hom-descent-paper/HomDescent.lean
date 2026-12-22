module

public import HomDescent.BalancedEquiv
public import HomDescent.Cohesive
public import HomDescent.CornerTopology
public import HomDescent.Examples
public import HomDescent.FreeConnection
public import HomDescent.InducedCorner
public import HomDescent.Jets
public import HomDescent.Nonclosed
public import HomDescent.PairDescent
public import HomDescent.PresentationTopology
public import HomDescent.ScalarSummand
public import HomDescent.TensorBaseChange
public import HomDescent.TensorCompletion

/-!
# Homotopy descent through shifted Banach completions

The constructions in `FormScale` start with the homogeneous seminorms and
smooth connections. `FormScale.Estimates.comparison` and `descent` treat free
modules. Their corner versions apply to closed summands, with `FormScale.cohesive`
constructing the enlargement for a graded summand of a finite free module.

For an existing presentation of the operator tower, the following results
give access to comparison and descent at the intermediate stages.
`BalancedFamily.OperatorPair.comparison` identifies balanced scalar extension
with evaluation on the generator blocks. `BalancedFamily.descentFromOperators`
recovers the two supplied homotopy classes at the prescribed level.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {U V : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {C : Cochain U} {D : Cochain V} {p : U →L[ℂ] V}

namespace Shifted

variable (A : Shifted) (L : A.blocks.ModuleLevels)
  (G : L.differential.tower.Coordinates) (R : G.Regularizer)
  (E : L.ConnectionTerms G R) (t : A.Smoothing)

include E t in
/-- Comparison on the full block spaces at a prescribed absolute level. -/
theorem moduleComparison (j : ℕ) (hj : A.b + A.N ≤ j) :
    ∃ r, A.b + A.N + r = j ∧ (∀ i, A.index i r = j - (A.form i).val) ∧
      Nonempty (Comparison L.differential.tower.limitC (L.differential.tower.C r)
        (L.differential.tower.eval r)) :=
  A.comparison_at L.differential E.insertions.formDegree t j hj

/-- Supply the two compatible corner maps to use the module comparison in descent. -/
def presentation (bound : R.N = A.N) (r : ℕ)
    (smooth : CochainRetract C L.differential.tower.limitC)
    (completed : CochainRetract D (L.differential.tower.C r))
    (incl : ∀ x, L.differential.tower.eval r (smooth.incl x) = completed.incl (p x))
    (retr : ∀ x, p (smooth.retr x) = completed.retr (L.differential.tower.eval r x)) :
    Presentation A.b A.N (A.b + A.N + r) C D p where
  coefficients := A
  base := rfl
  topForm := rfl
  offset := r
  level := rfl
  smoothers := t
  hom := L.differential
  forms := E.insertions.formDegree
  bound := bound
  smooth := smooth
  completed := completed
  incl_natural := incl
  retr_natural := retr

universe ui us uc ue ux ua ub ud

/-- Comparison from the source and target generator components. Each component
uses only coefficient multiplication, fiber maps and their projection squares. -/
theorem comparisonFromGenerators (A : Shifted.{ui,us,uc,ue,ux}) (L : A.blocks.ModuleLevels)
    (G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower) (R : G.Regularizer)
    (X : GeneratorCoordinates A.factors L G R) (connection : FreeConnection X)
    (t : A.Smoothing) (j : ℕ) (hj : A.b + A.N ≤ j) :
    ∃ r, A.b + A.N + r = j ∧ (∀ i, A.index i r = j - (A.form i).val) ∧
      Nonempty (Comparison L.differential.tower.limitC (L.differential.tower.C r)
        (L.differential.tower.eval r)) :=
  A.moduleComparison L G R connection.terms t j hj

end Shifted

/-- Theorem 2.3 in the operator presentation. Here `p` is the specified projection,
`F` is its comparison inverse, and `H` and `K` act at the smooth and finite levels. -/
theorem homComparison {b N j : ℕ} (P : Presentation b N j C D p) :
    ∃ (F : V →L[ℂ] U) (H : U →L[ℂ] U) (K : V →L[ℂ] V),
      HasDegree C D p 0 ∧ HasDegree D C F 0 ∧
      HasDegree C C H (-1) ∧ HasDegree D D K (-1) ∧
      (∀ x, D.d (p x) = p (C.d x)) ∧ (∀ y, C.d (F y) = F (D.d y)) ∧
      (∀ x, x - F (p x) = C.d (H x) + H (C.d x)) ∧
      (∀ y, y - p (F y) = D.d (K y) + K (D.d y)) :=
  let c := P.compare
  ⟨c.inv, c.left, c.right, c.proj_degree, c.inv_degree, c.left_degree, c.right_degree,
    c.proj_chain, c.inv_chain, c.left_homotopy, c.right_homotopy⟩

/-- Corollary 2.4 for a given module projection. Both projected maps recover
the supplied homotopy classes at the same level. For balanced tensor models,
`BalancedFamily.descent` constructs the projection and names the extensions. -/
theorem moduleDescent {Obj : Type*} {K : Type*} {K' : Type*}
    [Ring K] [Algebra ℂ K] [TopologicalSpace K]
    [Ring K'] [Algebra ℂ K'] [TopologicalSpace K']
    {A : Curved.Coefficients K} {A' : Curved.Coefficients K'}
    {S : HomCoordinates Obj A} {T : HomCoordinates Obj A'}
    (q : ModuleProjection S.realization T.realization) {P R : Obj} {b N j : ℕ}
    (pr : Presentation b N j (S.cochain P R) (T.cochain P R) (q.proj P R))
    (rp : Presentation b N j (S.cochain R P) (T.cochain R P) (q.proj R P))
    (pp : Presentation b N j (S.cochain P P) (T.cochain P P) (q.proj P P))
    (rr : Presentation b N j (S.cochain R R) (T.cochain R R) (q.proj R R))
    (e : Curved.ModuleHomotopyEquiv (T.conn P) (T.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      (∃ f : T.Space P →L[ℂ] T.Space R,
        (∀ x, f (q.vector P x) = q.vector R (l.f.val x)) ∧
        Curved.Recovers (T.conn P) (T.conn R) e.f.val f) ∧
      (∃ g : T.Space R →L[ℂ] T.Space P,
        (∀ x, g (q.vector R x) = q.vector P (l.g.val x)) ∧
        Curved.Recovers (T.conn R) (T.conn P) e.g.val g) := by
  obtain ⟨l, hf, hg⟩ := representedDescent q.toHomProjection S.realization T.realization
    S.identifies T.identifies pr rp pp rr e
  exact ⟨l, ⟨_, q.onOperator_extends S.identifies l.f, hf⟩,
    ⟨_, q.onOperator_extends S.identifies l.g, hg⟩⟩

namespace BalancedFamily

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D₁ : Curved.Coefficients A} {D₂ : Curved.Coefficients K} {Obj : Type*}
  {S : HomCoordinates Obj D₁} {T : HomCoordinates Obj D₂}
  {E : BalancedFamily S T} {b N j : ℕ}

namespace OperatorPair

variable {X Y : Obj} (P : E.OperatorPair b N j X Y)

/-- The balanced extension map in the given generator or corner topologies. -/
def projection : S.E X Y →L[ℂ] T.E X Y := ⟨E.change X Y, P.continuous⟩

/-- Construct the analytic presentation for exactly this scalar extension.
Both squares follow from the identifications on module vectors. -/
def presentation :
    Presentation b N j (S.cochain X Y) (T.cochain X Y) P.projection := by
  let W := P.ambient.W
  have q := W.A.presentation W.L W.G W.R W.connection.terms W.smoothers
    (p := P.projection) W.bound P.ambient.offset P.smoothRetract P.levelRetract
    P.inclusion P.retraction
  change Presentation P.ambient.W.A.b P.ambient.W.A.N
    (P.ambient.W.A.b + P.ambient.W.A.N + P.ambient.offset)
    (S.cochain X Y) (T.cochain X Y) P.projection at q
  rw [P.ambient.base, P.ambient.forms, P.ambient.level] at q
  exact q

/-- Theorem 2.3 for a realized pair. This constructs the continuous chain
inverse and both homotopies for the canonical balanced projection. -/
def comparison : Comparison (S.cochain X Y) (T.cochain X Y) P.projection :=
  P.presentation.compare

end OperatorPair

/-- Corollary 2.4 from the four generator towers and their module realizations
at the same level. Only the indicated pairs require operator topologies. -/
theorem descentFromOperators {P R : Obj}
    (pr : E.OperatorPair b N j P R) (rp : E.OperatorPair b N j R P)
    (pp : E.OperatorPair b N j P P) (rr : E.OperatorPair b N j R R)
    (e : Curved.ModuleHomotopyEquiv (T.conn P) (T.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      Curved.Recovers (T.conn P) (T.conn R) e.f.val (E.extend P R l.f).val ∧
      Curved.Recovers (T.conn R) (T.conn P) e.g.val (E.extend R P l.g).val :=
  E.descentFour pr.continuous rp.continuous pp.continuous rr.continuous
    pr.presentation rp.presentation pp.presentation rr.presentation e

end BalancedFamily

end HomDescent
