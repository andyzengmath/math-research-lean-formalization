module

public import GlobalResolutions.ProjectedMorphismWord
public import GlobalResolutions.BarInputCochain

@[expose] public section

/-!
# Source operations before taking frame coordinates
-/

open CategoryTheory GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain matrixCoeff)
open scoped Matrix.Norms.Operator Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

open Change

variable {k p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (m : Fin k → ℤ)
    (D : Fin (k + 1) → Forms E R p → Forms E R p)
    (Φ : Fin k → Forms E R p → Forms E R p)
    (C B : Fin (k + 1) → Forms E R p) (x : E)

/-- Differentiate each map on the projected modules, then evaluate it on the frame. -/
def commutatorCochain : Cochain (Δ[p] : SSet.{0}) R :=
  ∑ i : Fin k, koszul (beforeDegree m (1 + i.val) + i.val) •
    faceSeries ((dMap i).degrees m (m i + 1)) ((dMap i).replace (coordinates D Φ C B)
      (product 0 (B i.succ) (commutator (m i) (D i.succ) (Φ i) (D i.castSucc) (C i.castSucc)))) x

/-- Compose adjacent maps on the projected modules before evaluating on the frame. -/
def compositeCochain : Cochain (Δ[p] : SSet.{0}) R :=
  ∑ a : Fin (k - 1),
    let i : Fin k := ⟨a.val + 1, by omega⟩
    let j : Fin k := ⟨a.val, by omega⟩
    let c := mapPair (k := k) a
    koszul a.val • faceSeries (c.degrees m (m i + m j))
      (c.replace (coordinates D Φ C B) (product 0 (B i.succ) ((Φ i ∘ Φ j) (C j.castSucc)))) x

end GlobalResolutions.Kernel.Bar.Projected
