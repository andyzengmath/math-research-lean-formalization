module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Matrices of bounded generator maps

For each pair of output indices, sum over the finitely many source
coordinates. Restricting to a single source summand recovers each entry.
-/

@[expose] public section

noncomputable section
namespace HomDescent.OperatorMatrix

universe ui uj uk ub uy

variable {I : Type ui} {J : Type uj} {K : Type uk} (B : I → Type ub) (Y : J → K → Type uy)
  [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℂ (B i)]
  [∀ j k, NormedAddCommGroup (Y j k)] [∀ j k, NormedSpace ℂ (Y j k)]

abbrev Entries := ∀ z : I × J × K, B z.1 →L[ℂ] Y z.2.1 z.2.2

variable [Fintype I]

/-- Sum the entries in one output row after restricting the input. -/
def row (j : J) (k : K) : Entries B Y →L[ℂ] ((∀ i, B i) →L[ℂ] Y j k) :=
  ∑ i : I, ((ContinuousLinearMap.proj i : (∀ s, B s) →L[ℂ] B i).precomp
    (τ := RingHom.id ℂ) (Y j k)).comp (ContinuousLinearMap.proj (i, j, k))

def assemble : Entries B Y →L[ℂ] ((∀ i, B i) →L[ℂ] (∀ j k, Y j k)) :=
  (ContinuousLinearMap.piEquivL ℂ (∀ i, B i) (fun j ↦ ∀ k, Y j k)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.piEquivL ℂ (∀ i, B i) (Y j)).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ row B Y j k))

theorem assemble_apply (x : Entries B Y) (v : ∀ i, B i) (j : J) (k : K) :
    assemble B Y x v j k = ∑ i, x (i, j, k) (v i) := by
  change row B Y j k x v = _
  rw [row, sum_apply, sum_apply]
  rfl

variable [DecidableEq I]

/-- Evaluate on one input summand and project to one output coordinate. -/
def extract : ((∀ i, B i) →L[ℂ] (∀ j k, Y j k)) →L[ℂ] Entries B Y :=
  ContinuousLinearMap.pi fun z : I × J × K ↦
    let get : (∀ j k, Y j k) →L[ℂ] Y z.2.1 z.2.2 :=
      (ContinuousLinearMap.proj z.2.2 : (∀ k, Y z.2.1 k) →L[ℂ] Y z.2.1 z.2.2).comp
        (ContinuousLinearMap.proj z.2.1)
    (get.postcomp (σ := RingHom.id ℂ) (B z.1)).comp
      ((ContinuousLinearMap.single ℂ B z.1).precomp (τ := RingHom.id ℂ) (∀ j k, Y j k))

theorem assemble_single (x : Entries B Y) (i : I) (v : B i) (j : J) (k : K) :
    assemble B Y x (Pi.single i v) j k = x (i, j, k) v := by
  rw [assemble_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, map_zero]

/-- A matrix with finitely many source summands gives one continuous operator. -/
def equiv : Entries B Y ≃L[ℂ] ((∀ i, B i) →L[ℂ] (∀ j k, Y j k)) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (assemble B Y) (extract B Y)
    (by
      apply ContinuousLinearMap.ext
      intro f
      apply ContinuousLinearMap.ext
      intro v
      funext j k
      change assemble B Y (extract B Y f) v j k = f v j k
      rw [assemble_apply]
      have h : (∑ i, f (Pi.single i (v i))) = f v := by
        rw [← map_sum, Finset.univ_sum_single]
      have e := congrFun (congrFun h j) k
      rw [Finset.sum_apply, Finset.sum_apply] at e
      exact e)
    (by
      apply ContinuousLinearMap.ext
      intro x
      funext z
      rcases z with ⟨i, j, k⟩
      apply ContinuousLinearMap.ext
      intro v
      exact assemble_single B Y x i v j k)

theorem equiv_apply (x : Entries B Y) (v : ∀ i, B i) (j : J) (k : K) :
    equiv B Y x v j k = ∑ i, x (i, j, k) (v i) :=
  assemble_apply B Y x v j k

end HomDescent.OperatorMatrix
