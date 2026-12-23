import Hopf.NormalImmersion
import Hopf.NormalProjected

/-!
# The Jacobi array on the varying normal space
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

def graphNormal (M : Tensor) (f : Param → Param) (x z : Param) (r : ℝ) :=
  let p := immersion f r
  project (M (p x)) (d eU p x) (d eV p x) (ver z)

def graphShape (M : Tensor) (f : Param → Param) (x i j z : Param) (r : ℝ) : ℝ :=
  lowerGraph M f x i j r (graphNormal M f x z r)

variable {M : Tensor} {x : Param} {f : Param → Param}

theorem projected_graph (h : Adapted M x) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (i j z : Param) :
    HasDerivAt (graphShape M f x i j z) (jacobi (coeff M) f x i j z) 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a,
        M (immersion f r x) (d a (immersion f r) x) (graphNormal M f x z r) = 0 := by
  let A := fun r ↦ M (immersion f r x)
  let u := fun a r ↦ d a (immersion f r) x
  have hp : ContDiffAt ℝ ∞ (fun r ↦ immersion f r x) 0 := by
    unfold immersion
    fun_prop
  have h₀ : immersion f 0 x = hor x := by simp [immersion]
  have ha : ContDiffAt ℝ ∞ A 0 := by
    have hm := h.smooth.self_of_nhds
    rw [← h₀] at hm
    exact hm.comp (0 : ℝ) (f := fun r ↦ immersion f r x) hp
  have hd := hf.self_of_nhds.differentiableAt (by simp)
  have hu (k : Param) : ContDiffAt ℝ ∞ (u k) 0 := by
    simp only [u, d_immersion hd]
    fun_prop
  have hu₀ (k : Param) : u k 0 = hor k := by simp [u, d_immersion hd]
  have hs : ∀ᶠ r in 𝓝 (0 : ℝ), sym (A r) :=
    hp.continuousAt.eventually (by simpa only [h₀] using h.symmetric)
  have ha₀ : A 0 = M (hor x) := congrArg M h₀
  obtain ⟨hn,hz,ho⟩ := smooth_project h z ha (hu eU) (hu eV) ha₀ (hu₀ _) (hu₀ _) hs
  refine ⟨h.hasDerivAt_lowerGraph hf i j z (hn.differentiableAt (by simp)) hz, ?_⟩
  filter_upwards [ho] with r hr a
  have he : a = a.1 • eU + a.2 • eV := by ext <;> simp [eU, eV]
  have hu' : A r (d eU (immersion f r) x) (graphNormal M f x z r) = 0 := hr.1
  have hv' : A r (d eV (immersion f r) x) (graphNormal M f x z r) = 0 := hr.2
  change A r (d a (immersion f r) x) _ = 0
  rw [he]
  simp only [d, map_add, map_smul, add_apply, smul_apply]
  change a.1 • A r (d eU (immersion f r) x) _ + a.2 • A r (d eV (immersion f r) x) _ = 0
  simp [hu', hv']

end Hopf.Ambient.Normal
