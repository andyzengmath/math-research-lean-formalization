module

public import GlobalResolutions.BarPlain
public import GlobalResolutions.BarPrefix
public import GlobalResolutions.EdgeKernel

@[expose] public section

/-!
# Ordered integrals for the two possible form degrees on an edge

We use reversed times, with the one-form evaluated on the positive tangent.
For a single function, the two neighboring collisions and the two extreme
faces have different signs. All products below preserve the order of the word.
-/

open MeasureTheory
open scoped Classical
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def eval (w : List (ℝ → A)) (t : Times w.length) : A :=
  (List.ofFn fun i => w.get i (t i)).prod

omit [NormedAlgebra ℝ A] in
theorem eval_cons (u : ℝ → A) (r : List (ℝ → A)) (t : Times (u :: r).length) :
    eval (u :: r) t = u (t 0) * eval r (fun j => t j.succ) := by
  rw [eval, List.ofFn_succ, List.prod_cons]
  rfl

/-- Evaluate after identifying the length of a list with the time dimension. -/
def evalCast (w : List (ℝ → A)) {n : ℕ} (h : w.length = n) (t : Times n) : A :=
  eval w (fun j => t (Fin.cast h j))

def integral (w : List (ℝ → A)) : A :=
  ∫ t in ordered w.length, eval w t

theorem integral_evalCast (w : List (ℝ → A)) {n : ℕ} (h : w.length = n) :
    (∫ t in ordered n, evalCast w h t) = integral w := by
  subst n
  rfl

@[simp] theorem integral_nil [CompleteSpace A] : integral ([] : List (ℝ → A)) = 1 := by
  simp [integral, eval, measureReal_def, ordered_volume]

def factor (g : Forms E A 1) (x : E) (s : ℝ) : A :=
  g 1 (x, fun _ => 1 - s) (fun _ => 1)

def value (g : Forms E A 1) (x : E) (s : ℝ) : A :=
  g 0 (x, fun _ => 1 - s) 0

def letters (j : Counts k) (f : Input k → Forms E A 1) (x : E) : List (ℝ → A) :=
  (labels j).map fun a => factor (f a) x

def mergeLeft (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A)) : A :=
  if h : l = [] then 0 else integral (l.dropLast ++ (l.getLast h * u) :: r)

def mergeRight (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A)) : A :=
  match r with
  | [] => 0
  | a :: b => integral (l ++ (u * a) :: b)

def endpoints (l : List (ℝ → A)) (u : ℝ → A) (r : List (ℝ → A)) : A :=
  (if r = [] then integral l * u 0 else 0) - (if l = [] then u 1 * integral r else 0)

end GlobalResolutions.Kernel.Bar.Edge
