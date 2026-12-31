module

public import GlobalResolutions.TestOpen
public import Mathlib.CategoryTheory.Sites.Grothendieck

@[expose] public section

/-!
# The open-cover topology on the smooth test category

A covering sieve contains a neighborhood inclusion at each point. Restriction
to the preimage of a neighborhood supplies pullback stability for every smooth
map, also between opens of different dimensions.
-/

open CategoryTheory Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.TestOpen

variable {U V : TestOpen}

/-- The open in `U` cut out by an ambient open `W`. -/
def cut (U : TestOpen) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) : TestOpen :=
  ⟨U.dim, U.domain ∩ W, U.isOpen.inter ho⟩

def incl (U : TestOpen) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) : U.cut W ho ⟶ U :=
  ofSmooth (SmoothParameter.restrict inter_subset_left)

theorem ambient_incl (U : TestOpen) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) :
    EqOn (U.incl W ho).ambient id (U.domain ∩ W) :=
  fun _ hx => ambient_apply (U.incl W ho) hx

theorem ambient_incl_comp (f : U ⟶ V) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) :
    EqOn (U.incl W ho ≫ f).ambient f.ambient (U.domain ∩ W) :=
  (ambient_comp _ _).trans ((ambient_incl U W ho).comp_left (g := f.ambient))

/-- Factor through an open containing the image. -/
def lift (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W)
    (h : MapsTo f.ambient U.domain W) : U ⟶ V.cut W ho :=
  ofSmooth (g := f.ambient) ⟨f.smooth.maps.inter h, f.smooth.smooth⟩

theorem ambient_lift (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W)
    (h : MapsTo f.ambient U.domain W) : EqOn (lift f W ho h).ambient f.ambient U.domain :=
  fun _ hx => ambient_apply (lift f W ho h) hx

theorem lift_incl (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W)
    (h : MapsTo f.ambient U.domain W) : lift f W ho h ≫ V.incl W ho = f := by
  apply hom_ext
  refine (ambient_comp _ _).trans ?_
  exact ((ambient_incl V W ho).comp_right (lift f W ho h).smooth.maps).trans
    (ambient_lift f W ho h)

theorem isOpen_preimage (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W) :
    IsOpen (U.domain ∩ f.ambient ⁻¹' W) :=
  f.smooth.contDiffOn.continuousOn.isOpen_inter_preimage U.isOpen ho

/-- Restrict a smooth map to the preimage of a target open. -/
def pull (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W) :
    U.cut _ (isOpen_preimage f W ho) ⟶ V.cut W ho :=
  lift (U.incl _ (isOpen_preimage f W ho) ≫ f) W ho (by
    intro x hx
    rw [ambient_incl_comp f _ (isOpen_preimage f W ho) hx]
    exact hx.2.2)

theorem ambient_pull (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W) :
    EqOn (pull f W ho).ambient f.ambient (U.domain ∩ (U.domain ∩ f.ambient ⁻¹' W)) := by
  unfold pull
  exact (ambient_lift _ _ _ _).trans (ambient_incl_comp _ _ _)

theorem pull_incl (f : U ⟶ V) (W : Set (Fin V.dim → ℝ)) (ho : IsOpen W) :
    pull f W ho ≫ V.incl W ho = U.incl _ (isOpen_preimage f W ho) ≫ f := by
  unfold pull
  exact lift_incl _ _ _ _

/-- The ordinary open-cover topology, expressed using neighborhood inclusions. -/
def testTopology : GrothendieckTopology TestOpen where
  sieves U := {S | ∀ x ∈ U.domain, ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W),
    x ∈ W ∧ S (U.incl W ho)}
  top_mem' _ x _ := ⟨univ, isOpen_univ, mem_univ x, Sieve.top_apply _⟩
  pullback_stable' := by
    intro V U S f hS x hx
    obtain ⟨W, ho, hxW, hW⟩ := hS (f.ambient x) (f.smooth.maps hx)
    refine ⟨_, isOpen_preimage f W ho, ⟨hx, hxW⟩, ?_⟩
    rw [Sieve.pullback_apply, ← pull_incl]
    exact S.downward_closed hW (pull f W ho)
  transitive' := by
    intro U S hS R h x hx
    obtain ⟨W, ho, hxW, hW⟩ := hS x hx
    obtain ⟨T, ht, hxT, hT⟩ := h hW x ⟨hx, hxW⟩
    refine ⟨W ∩ T, ho.inter ht, ⟨hxW, hxT⟩, ?_⟩
    let j : U.cut (W ∩ T) (ho.inter ht) ⟶ (U.cut W ho).cut T ht :=
      ofSmooth (SmoothParameter.restrict fun _ hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
    rw [Sieve.pullback_apply] at hT
    exact R.downward_closed hT j

theorem mem_testTopology {S : Sieve U} :
    S ∈ testTopology U ↔ ∀ x ∈ U.domain, ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W),
      x ∈ W ∧ S (U.incl W ho) :=
  Iff.rfl

/-- The empty family covers precisely the empty test opens. -/
theorem bot_mem_testTopology_iff : (⊥ : Sieve U) ∈ testTopology U ↔ U.domain = ∅ := by
  rw [mem_testTopology, eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    obtain ⟨_, _, _, hbot⟩ := h x hx
    exact hbot
  · exact fun h x hx => (h x hx).elim

end GlobalResolutions.Kernel.Bar.TestOpen
