module

public import GlobalResolutions.CECochainDegree

@[expose] public section

/-!
# The differential term from precomposition
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sign on the input extends the homogeneous formula to a single
real linear operator on arbitrary cochains. -/
def preDifferential (b : Module.End ℝ (Split ℝ G)) :
    Module.End ℝ (Split ℝ G →ₗ[ℝ] V) :=
  LinearMap.lcomp ℝ V (b.comp (weightSign G (-1)))

theorem preDifferential_apply (b : Module.End ℝ (Split ℝ G)) (f : Split ℝ G →ₗ[ℝ] V)
    (z : Split ℝ G) :
    preDifferential G b f z = f (b (weightSign G (-1) z)) := rfl

variable {G} {b : Module.End ℝ (Split ℝ G)} {p : ℤ} {f : Split ℝ G →ₗ[ℝ] V}

theorem CochainDegree.preDifferential (hf : CochainDegree G p f)
    (hb : HasWeightShift G (-1) b) :
    CochainDegree G (p + 1) (CE.preDifferential G b f) := by
  intro d z hz h
  rw [preDifferential_apply, weightSign_apply G _ hz, map_zsmul, map_zsmul,
    hf (hb hz) (by omega), smul_zero]

theorem CochainDegree.preDifferential_eq (hf : CochainDegree G p f)
    (hb : HasWeightShift G (-1) b) :
    CE.preDifferential G b f = koszul (p + 1) • f.comp b := by
  have hs : CochainDegree G (p + 1) (f.comp b) := by
    intro d z hz h
    exact hf (hb hz) (by omega)
  exact hs.sign

theorem HasWeightShift.preDifferential_sq (hb : HasWeightShift G (-1) b)
    (f : Split ℝ G →ₗ[ℝ] V) :
    preDifferential G b (preDifferential G b f) = -(f.comp (b ^ 2)) := by
  apply LinearMap.ext
  intro z
  rw [preDifferential_apply, preDifferential_apply, hb.weightSign_odd (by decide),
    weightSign_neg_one_twice, map_neg, map_neg, LinearMap.neg_apply, LinearMap.comp_apply,
    pow_two]
  rfl

end GlobalResolutions.Kernel.CE
