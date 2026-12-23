import Hopf.TubeBasic
import Hopf.CheegerCalculus

/-!
# A chart adapted to a smooth parametrization
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

private theorem smooth_inverse_chart {h : B → B} {a : B} (hs : Tube.SmoothNear h a)
    (hi : Function.Injective (fderiv ℝ h a)) :
    ∃ d : OpenPartialHomeomorph B B, (d : B → B) = h ∧
      a ∈ d.source ∧ Tube.SmoothNear d.symm (h a) := by
  let V := ((fderiv ℝ h a).toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt h V.toContinuousLinearMap a :=
    (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let d := hs.self_of_nhds.toOpenPartialHomeomorph h hd hn
  have ha : a ∈ d.source := hs.self_of_nhds.mem_toOpenPartialHomeomorph_source hd hn
  have ht : h a ∈ d.target := d.map_source ha
  have inv : (fderiv ℝ h a).IsInvertible := ⟨V, hd.fderiv.symm⟩
  have nearInv := (hs.self_of_nhds.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds
  refine ⟨d, rfl, ha, ?_⟩
  filter_upwards [d.open_target.eventually_mem ht, (d.tendsto_symm ha).eventually
    (hs.and nearInv)] with y hy hys
  obtain ⟨W, hW⟩ := hys.2
  have dy : HasFDerivAt h W.toContinuousLinearMap (d.symm y) := by
    rw [hW]
    exact (hys.1.differentiableAt (by simp)).hasFDerivAt
  exact d.contDiffAt_symm hy dy hys.1

/-- A smooth immersion into a charted set gives local inverse coordinates on the set. -/
theorem adapted_chart {K : Set X} (z : ↥K) {e : OpenPartialHomeomorph (↥K) B}
    (hz : z ∈ e.source)
    (he : ∀ y ∈ e.target, ContDiffAt ℝ ∞ (fun x ↦ (e.symm x).val) y)
    (hf : ∃ f : X → B, Tube.SmoothNear f z.val ∧ ∀ q : ↥K, e q = f q.val)
    (g : B → X) (a : B) (ha : g a = z.val)
    (hg : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x ∧ g x ∈ K)
    (hi : Function.Injective (fderiv ℝ g a)) :
    ∃ c : OpenPartialHomeomorph (↥K) B, z ∈ c.source ∧ c z = a ∧
      (∀ x ∈ c.target, (c.symm x).val = g x ∧ ContDiffAt ℝ ∞ g x) ∧
      ∀ q ∈ c.source, ∃ f : X → B, Tube.SmoothNear f q.val ∧ ∀ p : ↥K, c p = f p.val := by
  obtain ⟨f, sf, ef⟩ := hf
  let h := f ∘ g
  let j (y : B) := (e.symm y).val
  have h0 : e z = h a := by
    change e z = f (g a)
    rw [ha, ef]
  have cg := hg.self_of_nhds.1.continuousAt
  have sf' : Tube.SmoothNear f (g a) := ha ▸ sf
  have nearF := cg.eventually sf'.eventually_nhds
  have sh : Tube.SmoothNear h a := by
    filter_upwards [hg, nearF] with x hx hf
    exact hf.self_of_nhds.comp x hx.1
  obtain ⟨O, hO, hsrc⟩ := isOpen_induced_iff.mp e.open_source
  have gaO : g a ∈ O := by
    rw [ha]
    exact (show z ∈ Subtype.val ⁻¹' O by rwa [hsrc])
  have recover : j ∘ h =ᶠ[𝓝 a] g := by
    filter_upwards [hg, cg.eventually (hO.eventually_mem gaO)] with x hx hxO
    let q : K := ⟨g x, hx.2⟩
    have hq : q ∈ e.source := hsrc ▸ hxO
    change (e.symm (f q.val)).val = q.val
    rw [← ef q, e.left_inv hq]
  have dj : DifferentiableAt ℝ j (h a) :=
    (he _ (h0 ▸ e.map_source hz)).differentiableAt (by simp)
  have ih : Function.Injective (fderiv ℝ h a) := by
    intro u v huv
    apply hi
    rw [← recover.fderiv_eq, fderiv_comp a dj (sh.self_of_nhds.differentiableAt (by simp))]
    exact congrArg (fderiv ℝ j (h a)) huv
  obtain ⟨d, dh, haD, sd⟩ := smooth_inverse_chart sh ih
  let c₀ : OpenPartialHomeomorph (↥K) B :=
    { toPartialEquiv := e.toPartialEquiv.trans d.symm.toPartialEquiv
      open_source := e.isOpen_inter_preimage d.open_target
      open_target := d.isOpen_inter_preimage e.open_target
      continuousOn_toFun := fun _ hq ↦
        ((d.continuousAt_symm hq.2).comp (e.continuousAt hq.1)).continuousWithinAt
      continuousOn_invFun := fun _ hx ↦
        ((e.continuousAt_symm hx.2).comp (d.continuousAt hx.1)).continuousWithinAt }
  have da : d a = e z := (congrFun dh a).trans h0.symm
  have hz₀ : z ∈ c₀.source := ⟨hz, show e z ∈ d.target from da ▸ d.map_source haD⟩
  have cz : c₀ z = a := by
    change d.symm (e z) = a
    rw [← da, d.left_inv haD]
  have nearD := sh.self_of_nhds.continuousAt.eventually sd.eventually_nhds
  have ok := (recover.and hg).and (nearF.and nearD)
  obtain ⟨U, hU, hoU, haU⟩ := mem_nhds_iff.mp ok
  let c := (c₀.symm.restrOpen U hoU).symm
  have back (x : B) (hx : x ∈ c.target) : (c.symm x).val = g x := by
    change j (d x) = g x
    rw [congrFun dh x]
    exact (hU hx.2).1.1
  have hzc : z ∈ c.source := ⟨hz₀, show c₀ z ∈ U from cz.symm ▸ haU⟩
  refine ⟨c, hzc, cz, fun x hx ↦ ⟨back x hx, (hU hx.2).1.2.1⟩, ?_⟩
  intro q hq
  have ht := c.map_source hq
  have eqg : g (c q) = q.val := (back _ ht).symm.trans (congrArg Subtype.val (c.left_inv hq))
  have sfq : Tube.SmoothNear f q.val := eqg ▸ (hU ht.2).2.1
  have sdq : Tube.SmoothNear d.symm (f q.val) := by
    rw [← eqg]
    exact (hU ht.2).2.2
  refine ⟨d.symm ∘ f, ?_, fun p ↦ congrArg d.symm (ef p)⟩
  filter_upwards [sfq, sfq.self_of_nhds.continuousAt.eventually sdq] with b hb hfb
  exact hfb.comp b hb

end Hopf.Ambient.Reduction
