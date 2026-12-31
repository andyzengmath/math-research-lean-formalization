module

public import GlobalResolutions.CEContractionLaws
public import GlobalResolutions.CEConvention

@[expose] public section

/-!
# The action of suspended inputs on split cochains

In slot i we contract the dual generators against a suspended vector.
Evaluation includes exactly the triangular suspension sign. Multiplication
in the input algebra acts by composition, so the last letter acts first.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- A suspended vector viewed as a functional on normalized symbols. -/
def suspendedEval (i : ℕ) : G i →ₗ[A] duals A G i →ₗ[A] A :=
  (xi i : duals A G i →ₗ[A] duals A G i).flip

theorem suspendedEval_apply (i) (x : G i) (l : duals A G i) :
    suspendedEval A G i x l = normSign i • l x := rfl

def insertInput (i : ℕ) : G i →ₗ[A] Module.End A (Split A (duals A G)) :=
  (contract A (duals A G) i).comp (suspendedEval A G i)

theorem insertInput_apply (i) (x : G i) (f : Split A (duals A G)) :
    insertInput A G i x f = contract A (duals A G) i (suspendedEval A G i x) f := rfl

theorem insertInput_mul (i) (x : G i) {p : ℤ} {f : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) p f) (g : Split A (duals A G)) :
    insertInput A G i x (f * g) =
      insertInput A G i x f * g + koszul (degree i * p) • (f * insertInput A G i x g) :=
  contract_mul A (duals A G) i (suspendedEval A G i x) hf g

theorem insertInput_degree (i) (x : G i) {p : ℤ} {f : Split A (duals A G)}
    (hf : Homogeneous A (duals A G) p f) :
    Homogeneous A (duals A G) (p - degree i) (insertInput A G i x f) :=
  contract_homogeneous A (duals A G) i (suspendedEval A G i x) hf

theorem insertInput_signed :
    Signed A G (T := Module.End A (Split A (duals A G))) (insertInput A G) := by
  intro i j x y
  apply LinearMap.ext
  exact fun f => contract_comm A (duals A G) i j
    (suspendedEval A G i x) (suspendedEval A G j y) f

def inputAction : Split A G →ₐ[A] Module.End A (Split A (duals A G)) :=
  lift A G (T := Module.End A (Split A (duals A G))) (insertInput A G)
    (insertInput_signed A G)

theorem inputAction_symbol (i) (x : G i) :
    inputAction A G (symbol A G i x) = insertInput A G i x := by
  rw [inputAction, lift_symbol]

end GlobalResolutions.Kernel.CE
