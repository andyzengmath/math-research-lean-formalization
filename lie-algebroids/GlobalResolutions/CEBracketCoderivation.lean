module

public import GlobalResolutions.CESuspendedComponent
import GlobalResolutions.CEPrimitives

@[expose] public section

/-!
# The unshuffle coderivation of an antisymmetric family
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

def BracketLaw.coderivation (h : BracketLaw G l) : Module.End ℝ (Split ℝ G) :=
  coderivationLift G h.component

theorem BracketLaw.coderivation_degree (h : BracketLaw G l) :
    HasWeightShift G (-1) h.coderivation :=
  hasWeightShift_coderivationLift G _ h.component_degree

theorem BracketLaw.coderivation_law (h : BracketLaw G l) :
    CoderivationLaw G (-1) h.coderivation :=
  coderivationLaw_coderivationLift G _ h.component_degree

theorem BracketLaw.coderivation_one (h : BracketLaw G l) : h.coderivation 1 = 0 :=
  h.coderivation_degree.map_one_of_neg (by decide)

theorem BracketLaw.coderivation_projection (h : BracketLaw G l) (z : Split ℝ G) :
    cogeneratorProjection ℝ G (h.coderivation z) = h.component z :=
  cogeneratorProjection_coderivationLift G _ z

/-- In arity one the exponent is zero. This holds on the full direct sum. -/
theorem BracketLaw.component_letter (h : BracketLaw G l) (x : ⨁ i, G i) :
    h.component (linearPart ℝ G x) = l [x] := by
  have hs : slotSign G 0 x = x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]
    | of i x => rw [slotSign_of, Nat.cast_zero, zero_mul, koszul_zero, one_smul]
    | add x y hx hy => rw [map_add, hx, hy]
  simpa only [mixedWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    applyDecalage, decalageInputs, List.length_nil, Nat.add_zero, hs] using
    h.component_mixed [x]

theorem BracketLaw.coderivation_unary (h : BracketLaw G l)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) (x : ⨁ i, G i) :
    h.coderivation (linearPart ℝ G x) = -linearPart ℝ G (d x) := by
  rw [coderivation, coderivationLift, LinearMap.comp_apply, coproduct_linearPart,
    map_add, insertComponent_tmul, insertComponent_tmul, mul_one, h.component_one,
    map_zero, zero_mul, add_zero, h.component_letter, hu, map_neg]

end GlobalResolutions.Kernel.CE
