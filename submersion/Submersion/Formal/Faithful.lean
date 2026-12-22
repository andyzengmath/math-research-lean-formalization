module

public import Submersion.Formal.Uniform

/-!
# Faithful flatness of the uniform coefficient ring

A relation among finitely many uniform series holds on a
single neighborhood. The scalar syzygies generate all the
pointwise solutions there. Evaluation at zero splits the base
map.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {P σ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {q s : ℕ}

theorem lift_uniform (C : Fin q → Fin s → MvPowerSeries σ ℝ)
    (B : Fin q → Uniform σ P) (F : Fin q → P → MvPowerSeries σ ℝ)
    {V : Set P} (h : V ∈ 𝓝 (0:P)) (reg : ∀ i, Regular V (F i))
    (eq : ∀ i, Germ.coeRingHom (𝓝 0) (F i) = (B i).val)
    (pt : ∀ᶠ y in 𝓝 (0:P), ∃ u : Fin s → MvPowerSeries σ ℝ,
      ∀ i, F i y = ∑ j, C i j * u j) :
    ∃ H : Fin s → Uniform σ P, ∀ i, B i = ∑ j, constant σ P (C i j) * H j := by
  obtain ⟨U, m, ok⟩ := eventually_iff_exists_mem.mp pt
  obtain ⟨G, r, val⟩ := solve_on (V ∩ U) C F (fun i ↦ (reg i).mono inter_subset_left)
    (fun y hy ↦ ok _ hy.2)
  refine ⟨fun j ↦ represent (inter_mem h m) (r j), fun i ↦ ?_⟩
  apply (uniformRing σ P).subtype_injective
  rw [map_sum]
  simp only [map_mul, Subring.subtype_apply, ← eq]
  let L (j) (y) := C i j * G j y
  have e : F i =ᶠ[𝓝 0] ∑ j, L j := by
    filter_upwards [inter_mem h m] with y hy
    rw [Finset.sum_apply]
    exact val i _ hy
  have a := (show Germ.coeRingHom (𝓝 0) (F i) = Germ.coeRingHom (𝓝 0) (∑ j, L j) from
    Germ.coe_eq.mpr e)
  rw [map_sum] at a
  exact a

theorem uniform_flat (σ P : Type) [Finite σ] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (constant σ P).Flat := by
  rw [flat_iff_factors]
  intro q a B rel
  obtain ⟨s, C, ker, gen⟩ := relation_columns a
  obtain ⟨V, h, F, r, eq⟩ := uniform_representatives B
  let D (i) (y) := a i * F i y
  have v : Germ.coeRingHom (𝓝 0) (∑ i, D i) = Germ.coeRingHom (𝓝 0) 0 := by
    rw [map_sum, map_zero]
    have e (i) : Germ.coeRingHom (𝓝 0) (D i) = (constant σ P (a i)).val * (B i).val := by
      rw [← eq]
      rfl
    simp_rw [e]
    simpa only [map_sum, map_mul, map_zero, Subring.subtype_apply] using
      congrArg (uniformRing σ P).subtype rel
  have pointwise : ∀ᶠ y in 𝓝 (0:P), ∃ u : Fin s → MvPowerSeries σ ℝ,
      ∀ i, F i y = ∑ j, C i j * u j := by
    filter_upwards [show (∑ i, D i) =ᶠ[𝓝 0] (0 : P → MvPowerSeries σ ℝ) from
      Germ.coe_eq.mp v] with y hy
    rw [Finset.sum_apply] at hy
    exact gen (fun i ↦ F i y) hy
  obtain ⟨H, u⟩ := lift_uniform C B F h r eq pointwise
  exact ⟨s, C, H, u, ker⟩

theorem faithful_of_retraction {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : S →+* R) (e : ψ.comp φ = RingHom.id R) (flat : φ.Flat) :
    φ.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨flat, fun p ↦ ⟨p.comap ψ, ?_⟩⟩
  rw [← PrimeSpectrum.comap_comp_apply, e, PrimeSpectrum.comap_id]

theorem uniform_faithfully_flat (σ P : Type) [Finite σ] [NormedAddCommGroup P]
    [NormedSpace ℝ P] : (constant σ P).FaithfullyFlat :=
  faithful_of_retraction _ (specialize σ P) specialize_constant (uniform_flat σ P)

end Submersion.Formal
