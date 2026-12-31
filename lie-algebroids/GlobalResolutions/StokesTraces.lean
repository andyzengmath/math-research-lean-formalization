module

public import GlobalResolutions.StokesMaps

@[expose] public section

/-!
# Integrals on the faces in time-first order

Each face carries volume in its own parameters. At a collision the
tangent is obtained from the omitted-vertex map on the time simplex.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Stokes

variable {n m : ℕ} {A : Type*}

/-- Evaluation on the tangent basis of a time face. -/
def timeTrace
    (W : Times (n + 1) × Times (m + 1) →
      (Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) → A)
    (k : Fin (n + 2)) (w : Times n × Times (m + 1)) : A :=
  W (timeFace _ k w) (timeTangent _ k ∘ timeAxes n m)

/-- Evaluation on the tangent basis of a fixed height. -/
def heightTrace {N : ℕ}
    (W : Times N × Times (m + 1) → (Fin (N + m) → Times N × Times (m + 1)) → A)
    (j : Fin (m + 1)) (c : ℝ) (w : Times N × Times m) : A :=
  W (heightFace _ j c w) (heightTangent _ j ∘ axes N m)

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The oriented sum with the simplex first and cube second. -/
def boundary
    (W : Times (n + 1) × Times (m + 1) →
      (Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) → A) : A :=
  (∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val •
    ∫ w, timeTrace W k w ∂measure n (m + 1)) +
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ (n + 1 + j.val) •
    ((∫ w, heightTrace W j 1 w ∂measure (n + 1) m) -
      ∫ w, heightTrace W j 0 w ∂measure (n + 1) m)

end GlobalResolutions.Kernel.Stokes
