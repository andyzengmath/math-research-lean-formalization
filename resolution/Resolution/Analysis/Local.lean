module

public import Resolution.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Topology.Germ

/-!
# The smooth germs form a local ring

The value of a germ at the point is a ring homomorphism to the real numbers, and its kernel is the
ideal of the germs that vanish at the point. A smooth function that does not vanish at the point has
a smooth inverse near it. So the smooth germs form a local ring. The ideal is contained in the
Jacobson radical of this ring, and Nakayama's lemma applies to it. The composition with a smooth map
is a homomorphism of the rings of smooth germs.
-/

@[expose] public section

open Filter Topology

namespace Resolution

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The value at `p` of a smooth germ at `p`. -/
def germEval (p : X) : SmoothGerm p →+* ℝ where
  toFun g := Filter.Germ.value g.1
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl
  map_zero' := rfl
  map_add' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl

theorem germEval_germAt {p : X} {f : X → ℝ} (hf : SmoothNear f p) :
    germEval p (germAt hf) = f p :=
  rfl

/-- The composition of the smooth germs at `q p` with a map `q` that is smooth near `p`. -/
def germComp {q : Y → X} {p : Y} (hq : SmoothNear q p) : SmoothGerm (q p) →+* SmoothGerm p where
  toFun g := ⟨g.1.compTendsto q hq.contDiffAt.continuousAt, by
    obtain ⟨_, f, hf, rfl⟩ := g
    exact ⟨fun x ↦ f (q x), hf.comp hq, rfl⟩⟩
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl
  map_zero' := rfl
  map_add' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl

theorem germComp_germAt {q : Y → X} {p : Y} (hq : SmoothNear q p) {f : X → ℝ}
    (hf : SmoothNear f (q p)) : germComp hq (germAt hf) = germAt (hf.comp hq) :=
  rfl

/-- The ideal of the smooth germs at `p` that vanish at the point `p`. -/
def vanishingIdeal (p : X) : Ideal (SmoothGerm p) := RingHom.ker (germEval p)

variable {p : X}

theorem germAt_mem_vanishingIdeal {f : X → ℝ} {hf : SmoothNear f p} :
    germAt hf ∈ vanishingIdeal p ↔ f p = 0 := Iff.rfl

theorem vanishingIdeal_ne_top (p : X) : vanishingIdeal p ≠ ⊤ := RingHom.ker_ne_top _

/-- The smooth germs that vanish at the point form a maximal ideal. The ring of smooth germs is
local by `isLocalRing_smoothGerm`, so this is its only maximal ideal. -/
theorem isMaximal_vanishingIdeal (p : X) : (vanishingIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨germAt (.const r), rfl⟩

/-- The germ of a function that does not vanish at the point is invertible. -/
theorem isUnit_germAt {f : X → ℝ} {hf : SmoothNear f p} (h : f p ≠ 0) : IsUnit (germAt hf) := by
  refine IsUnit.of_mul_eq_one (germAt (hf.inv h)) ?_
  refine (germAt_eq_iff (hf := hf.mul (hf.inv h)) (hg := .const 1)).mpr ?_
  filter_upwards [hf.contDiffAt.continuousAt.eventually_ne h] with x hx
  exact mul_inv_cancel₀ hx

/-- The smooth germs at a point form a local ring. -/
theorem isLocalRing_smoothGerm (p : X) : IsLocalRing (SmoothGerm p) := by
  have : IsLocalHom (germEval p) := ⟨fun a ha ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_germAt a
    exact isUnit_germAt ha.ne_zero⟩
  exact (germEval p).domain_isLocalRing

/-- The germs that vanish at the point lie in the Jacobson radical. -/
theorem vanishingIdeal_le_jacobson (p : X) : vanishingIdeal p ≤ Ring.jacobson (SmoothGerm p) := by
  have := isLocalRing_smoothGerm p
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact IsLocalRing.le_maximalIdeal (vanishingIdeal_ne_top p)

/-- Let `f` be continuous at `p`, and let `γ` be a curve with `γ 0 = p`. If `f` vanishes at the
points `γ t` with `t > 0` that satisfy a condition `R` which holds near `p`, then `f p = 0`. -/
theorem eq_zero_of_curve {X : Type} [TopologicalSpace X] {f : X → ℝ} {p : X} {R : X → Prop}
    (hf : ContinuousAt f p) (hR : ∀ᶠ x in 𝓝 p, R x) {γ : ℝ → X} (hγ : Continuous γ)
    (start : γ 0 = p) (zero : ∀ t > 0, R (γ t) → f (γ t) = 0) : f p = 0 := by
  subst start
  exact tendsto_nhds_unique_of_frequently_eq (hf.comp hγ.continuousAt) tendsto_const_nhds
    (((frequently_gt_nhds 0).and_eventually (hγ.continuousAt.eventually hR)).mono
      fun t ht ↦ zero t ht.1 ht.2)

end Resolution
