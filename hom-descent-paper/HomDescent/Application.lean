module

public import HomDescent.Comparison
public import HomDescent.Corner
public import HomDescent.Descent
public import HomDescent.FormDegree
public import HomDescent.Shifted

/-!
# Comparison and descent for the operator presentation

The input here is the bounded form-degree presentation on the generator
blocks of Sections 3 and 5, with a split presentation for Hom corners.
A single absolute level is used throughout the descent.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Shifted

variable (A : Shifted) (D : A.blocks.Differential) (P : D.tower.FormDegree)
  (t : A.Smoothing)

/-- The comparison on full operator blocks at relative level `r`. -/
def freeComparison (r : ℕ) :
    Comparison D.tower.limitC (D.tower.C r) (D.tower.eval r) :=
  P.parametrix.lifts.comparison (t.onBlocks.onOperators D) r

include P t in
/-- Evaluation at any prescribed shifted completion, including the initial level. -/
theorem comparison_at (j : ℕ) (hj : A.b + A.N ≤ j) :
    ∃ r, A.b + A.N + r = j ∧
      (∀ i, A.index i r = j - (A.form i).val) ∧
      Nonempty (Comparison D.tower.limitC (D.tower.C r) (D.tower.eval r)) := by
  let r := j - (A.b + A.N)
  have eq : A.b + A.N + r = j := Nat.add_sub_of_le hj
  exact ⟨r, eq, fun i ↦ by rw [A.index_eq, eq], ⟨A.freeComparison D P t r⟩⟩

end Shifted

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Data for a pair of modules in the paper's operator presentation.
The smooth and level maps identify the Hom complexes with split subcomplexes
of the free blocks. They can both be identities in the free case. -/
structure Presentation.{ui,ub,uc,ue,ut} (b N j : ℕ) (C : Cochain E) (L : Cochain F)
    (p : E →L[ℂ] F) where
  coefficients : Shifted.{ui,ub,uc,ue,ut}
  base : coefficients.b = b
  topForm : coefficients.N = N
  offset : ℕ
  level : b + N + offset = j
  smoothers : coefficients.Smoothing
  hom : coefficients.blocks.Differential
  forms : hom.tower.FormDegree
  bound : forms.N = N
  smooth : CochainRetract C hom.tower.limitC
  completed : CochainRetract L (hom.tower.C offset)
  incl_natural : ∀ x, hom.tower.eval offset (smooth.incl x) = completed.incl (p x)
  retr_natural : ∀ x, p (smooth.retr x) = completed.retr (hom.tower.eval offset x)

variable {b N j : ℕ} {C : Cochain E} {L : Cochain F} {p : E →L[ℂ] F}

/-- Every block uses precisely the index given by the common absolute level. -/
theorem Presentation.index (H : Presentation b N j C L p) (i : H.coefficients.I) :
    H.coefficients.index i H.offset = j - (H.coefficients.form i).val := by
  have level : H.coefficients.b + H.coefficients.N + H.offset = j := by
    rw [H.base, H.topForm, H.level]
  rw [H.coefficients.index_eq, level]

/-- Theorem 2.3 from the bounded operator data and the two naturality squares. -/
def Presentation.compare (H : Presentation b N j C L p) : Comparison C L p :=
  (H.coefficients.freeComparison H.hom H.forms H.smoothers H.offset).compress
    H.smooth H.completed p H.incl_natural H.retr_natural

variable {Obj : Type*} {A B : DGFamily Obj} (q : HomProjection A B) {P R : Obj}

/-- Corollary 2.4 on the four presented Hom complexes. The returned equivalence
recovers the two given maps modulo boundaries at the same level. -/
theorem presentedDescent
    (pr : Presentation b N j (A.cochain P R) (B.cochain P R) (q.proj P R))
    (rp : Presentation b N j (A.cochain R P) (B.cochain R P) (q.proj R P))
    (pp : Presentation b N j (A.cochain P P) (B.cochain P P) (q.proj P P))
    (rr : Presentation b N j (A.cochain R R) (B.cochain R R) (q.proj R R))
    (e : HomotopyEquiv B P R) :
    ∃ l : HomotopyEquiv A P R,
      Nonempty (Primitive (B.cochain P R) (e.f.val - q.proj P R l.f.val)) ∧
      Nonempty (Primitive (B.cochain R P) (e.g.val - q.proj R P l.g.val)) :=
  ⟨q.descend pr.compare rp.compare pp.compare rr.compare e,
    ⟨pr.compare.recover e.f⟩, ⟨rp.compare.recover e.g⟩⟩

end HomDescent
