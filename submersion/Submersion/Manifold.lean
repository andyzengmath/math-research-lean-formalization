module

public import Submersion.Euclidean
public import Submersion.Stalk
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Submersion

/-!
# Smooth manifolds and their ordinary function rings

Chart coordinates are centered at the chosen source point and its image.
A smooth cutoff permits the use of global representatives of smooth germs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff Manifold

namespace Submersion.Mfld

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X]

/-- The ordinary ring of real smooth functions on a manifold modeled on `E`. -/
def functions : Subring (X → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}
  zero_mem' := show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : X ↦ (0 : ℝ)) from contMDiff_const
  one_mem' := show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : X ↦ (1 : ℝ)) from contMDiff_const
  add_mem' := fun {f g} hf hg ↦
    (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f from hf).add (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g from hg)
  neg_mem' := fun {f} hf ↦ (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f from hf).neg
  mul_mem' := fun {f g} hf hg ↦
    (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f from hf).smul (show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g from hg)

variable {E X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y]
  {p : X → Y}

theorem smooth (f : functions E X) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f.val := f.property

def pull (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) :
    functions F Y →+* functions E X where
  toFun f := ⟨f.val ∘ p, (smooth f).comp hp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def stalkPull (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (x : X) :
    Stalk.ring (functions F Y) (p x) →+* Stalk.ring (functions E X) x :=
  Stalk.pull _ _ _ _ p (hp.continuous.tendsto x) (fun f ↦ ⟨pull hp f, EventuallyEq.rfl⟩)

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Germ representatives smooth on a neighborhood extend across the rest of the manifold. -/
theorem extend {x : X} {g : X → ℝ}
    (hg : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g z) :
    ∃ f : functions E X, f.val =ᶠ[𝓝 x] g := by
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp hg
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ χ z • g z) := by
    apply contMDiff_of_tsupport
    intro z hz
    have hgz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g z := hχ (tsupport_smul_subset_left χ g hz)
    exact χ.contMDiffAt.smul hgz
  refine ⟨⟨fun z ↦ χ z • g z, h⟩, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with z hz
  exact show χ z • g z = g z by rw [hz, Pi.one_apply, one_smul]

theorem global_of_stalk (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (x : X) {q : ℕ}
    (h : Obstruction (stalkPull hp x) q) : Obstruction (pull hp) q := by
  refine Stalk.global_of_stalk _ x _ (p x) _ _ (fun a ↦ rfl) ?_ h
  intro U hU
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp hU
  exact ⟨⟨χ, χ.contMDiff⟩, χ.eventuallyEq_one, (subset_tsupport χ).trans hχ⟩

/-- A chart followed by any fixed linear change of coordinates gives a ring isomorphism
on germs. Its formula on global representatives records the precise choice of coordinates. -/
theorem chart_equiv [FiniteDimensional ℝ F] {x : X} (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hx : x ∈ c.source)
    (e : E ≃L[ℝ] F) :
    ∃ u : SmoothGerm (𝓝 (0 : F)) ≃+* Stalk.ring (functions E X) x,
      ∀ a : Smooth F, (u (germ (𝓝 0) a)).val =
        (↑(fun z ↦ a.val (e (c z - c x))) : Germ (𝓝 x) ℝ) := by
  let P (z : X) := e (c z - c x)
  let V (w : F) := e.symm w + c x
  let Q (w : F) := c.symm (V w)
  have tp : Tendsto P (𝓝 x) (𝓝 0) := by
    simpa [P, Function.comp_def] using
      (e.continuous.continuousAt.comp ((c.continuousAt hx).sub continuousAt_const)
        (x := x) : ContinuousAt (e ∘ (fun z ↦ c z - c x)) x).tendsto
  have sv : ContDiff ℝ ∞ V := e.symm.contDiff.add contDiff_const
  have tv : Tendsto V (𝓝 0) (𝓝 (c x)) := by simpa [V] using sv.continuous.tendsto 0
  have hit := tv.eventually (c.open_target.mem_nhds (c.map_source hx))
  have tq : Tendsto Q (𝓝 0) (𝓝 x) := by
    simpa only [Q, Function.comp_def, c.left_inv hx] using
      (c.symm.continuousAt (c.map_source hx)).tendsto.comp tv
  have forward (f : Smooth F) : ∃ g : functions E X, g.val =ᶠ[𝓝 x] (f.val ∘ P) := by
    apply extend
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    have sc := contMDiffAt_of_mem_maximalAtlas hc hz
    have sp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ P z :=
      e.contDiff.contMDiff.contMDiffAt.comp z (sc.sub contMDiffAt_const)
    exact (show ContDiff ℝ ∞ f.val from f.property).contMDiff.contMDiffAt.comp z sp
  have backward (f : functions E X) : ∃ g : Smooth F, g.val =ᶠ[𝓝 0] (f.val ∘ Q) := by
    let U := {w | V w ∈ c.target}
    have sf : ContDiffOn ℝ ∞ (f.val ∘ Q) (id ⁻¹' U) := by
      intro w hw
      have sq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ Q w :=
        (contMDiffAt_symm_of_mem_maximalAtlas hc hw).comp w sv.contMDiff.contMDiffAt
      exact ((smooth f).contMDiffAt.comp w sq).contDiffAt.contDiffWithinAt
    simpa only [Filter.comap_id] using
      (extend_near (show U ∈ 𝓝 0 from hit) contDiff_id sf)
  let up := Stalk.pull (functions E X) x (smoothRing F) 0 P tp forward
  let down := Stalk.pull (smoothRing F) 0 (functions E X) x Q tq backward
  refine ⟨RingEquiv.ofRingHom up down ?_ ?_, fun _ ↦ rfl⟩
  · apply RingHom.ext
    intro a
    obtain ⟨a, rfl⟩ := Stalk.onto _ _ a
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun z ↦ a.val (Q (P z))) =ᶠ[𝓝 x] a.val by
      filter_upwards [c.open_source.mem_nhds hx] with z hz
      simp [P, Q, V, c.left_inv hz])
  · apply RingHom.ext
    intro a
    obtain ⟨a, rfl⟩ := Stalk.onto _ _ a
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun w ↦ a.val (P (Q w))) =ᶠ[𝓝 0] a.val by
      filter_upwards [hit] with w hw
      simp only [P, Q, c.right_inv hw, V, add_sub_cancel_right, e.apply_symm_apply])

end Submersion.Mfld
