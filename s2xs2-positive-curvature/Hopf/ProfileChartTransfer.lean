import Hopf.CheegerAtlas

open Filter
open scoped Topology

namespace Hopf.Ambient.Reduction

variable {Z B V Y : Type} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace V]
  [TopologicalSpace Y]

/-- Pull local injectivity and the neighborhood image condition back through a parameter chart. -/
theorem chart_transfer {e : OpenPartialHomeomorph Z B} {z : Z} (hz : z ∈ e.source)
    (f : Z × V → Y) (v : V)
    (h : let g := fun q : B × V ↦ f (e.symm q.1, q.2)
         let a := (e z, v)
         (∀ᶠ p : (B × V) × (B × V) in 𝓝 (a, a), g p.1 = g p.2 → p.1 = p.2) ∧
           ∀ᶠ b in 𝓝 a, 𝓝 (g b) ≤ map g (𝓝 b)) :
    (∀ᶠ p : (Z × V) × (Z × V) in 𝓝 ((z, v), (z, v)), f p.1 = f p.2 → p.1 = p.2) ∧
      ∀ᶠ b in 𝓝 (z, v), 𝓝 (f b) ≤ map f (𝓝 b) := by
  let d : Z × V → B × V := fun b ↦ (e b.1, b.2)
  let r : B × V → Z × V := fun q ↦ (e.symm q.1, q.2)
  have hc : ContinuousAt d (z, v) :=
    ((e.continuousAt hz).comp continuousAt_fst).prodMk continuousAt_snd
  have hs : ∀ᶠ b : Z × V in 𝓝 (z, v), b.1 ∈ e.source :=
    continuousAt_fst.eventually (e.open_source.eventually_mem hz)
  have left (b : Z × V) (hb : b.1 ∈ e.source) : r (d b) = b :=
    Prod.ext (e.left_inv hb) rfl
  constructor
  · have hp : ContinuousAt (Prod.map d d) ((z, v), (z, v)) := hc.prodMap hc
    have hl := hs.mono fun b hb ↦ left b hb
    filter_upwards [hp.eventually h.1, continuousAt_fst.eventually hl,
      continuousAt_snd.eventually hl] with p hinj h₁ h₂
    change f (r (d p.1)) = f (r (d p.2)) → d p.1 = d p.2 at hinj
    rw [h₁, h₂] at hinj
    exact fun heq ↦ h₁.symm.trans ((congrArg r (hinj heq)).trans h₂)
  · filter_upwards [hc.eventually h.2, hs] with b hmap hb
    change 𝓝 (f (r (d b))) ≤ map (f ∘ r) (𝓝 (d b)) at hmap
    rw [left b hb, ← Filter.map_map] at hmap
    have hr : Tendsto r (𝓝 (d b)) (𝓝 b) :=
      ((e.tendsto_symm hb).comp (continuous_fst.tendsto (d b))).prodMk_nhds
        (continuous_snd.tendsto (d b))
    exact hmap.trans (Filter.map_mono hr)

end Hopf.Ambient.Reduction
