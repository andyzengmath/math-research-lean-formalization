module

public import Submersion.Relations
public import Submersion.Smooth

/-!
# Finite witnesses under restriction and extension

A germ relation only holds on some neighborhood. A cutoff in the source turns it
into a global relation while retaining all the germs. The argument covers the
stalk-to-global step in both the higher-dimensional and interval papers.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace Submersion

variable {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

theorem Obstruction.congr {φ : A →+* B} {ψ : A' →+* B'} {n : ℕ} (h : Obstruction φ n)
    (f : A ≃+* A') (g : B ≃+* B') (comm : ∀ a, g (φ a) = ψ (f a)) : Obstruction ψ n := by
  refine h.retract f.toRingHom g.toRingHom f.symm.toRingHom g.symm.toRingHom comm
    (fun a ↦ ?_) f.symm_apply_apply g.symm_apply_apply
  change g.symm (ψ a) = φ (f.symm a)
  apply g.injective
  rw [g.apply_symm_apply, comm, f.apply_symm_apply]

namespace Stalk

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (R : Subring (X → ℝ)) (x : X) (S : Subring (Y → ℝ)) (y : Y)

/-- Germs of sections, with equality on a single open neighborhood. -/
def ring : Subring (Germ (𝓝 x) ℝ) := ((Germ.coeRingHom (𝓝 x)).comp R.subtype).range

def restrict : R →+* ring R x := ((Germ.coeRingHom (𝓝 x)).comp R.subtype).rangeRestrict

theorem onto : Surjective (restrict R x) := RingHom.rangeRestrict_surjective _

theorem restrict_eq (f g : R) : restrict R x f = restrict R x g ↔ f.val =ᶠ[𝓝 x] g.val :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- Precomposition when every composite has a section agreeing with it near the point. -/
def pull (p : X → Y) (ht : Tendsto p (𝓝 x) (𝓝 y))
    (preserves : ∀ f : S, ∃ g : R, g.val =ᶠ[𝓝 x] (f.val ∘ p)) :
    ring S y →+* ring R x where
  toFun f := ⟨f.val.compTendsto p ht, by
    obtain ⟨f, rfl⟩ := onto S y f
    obtain ⟨g, hg⟩ := preserves f
    exact ⟨g, hg.germ_eq⟩⟩
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := onto S y a
    obtain ⟨b, rfl⟩ := onto S y b
    rfl
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨a, rfl⟩ := onto S y a
    obtain ⟨b, rfl⟩ := onto S y b
    rfl

/-- Lift the row and column at a stalk without increasing the number of generators. -/
theorem global_of_stalk (φ : S →+* R) (ψ : ring S y →+* ring R x)
    (comm : ∀ a, restrict R x (φ a) = ψ (restrict S y a))
    (cut : ∀ U ∈ 𝓝 x, ∃ χ : R, χ.val =ᶠ[𝓝 x] 1 ∧ support χ.val ⊆ U)
    {q : ℕ} (h : Obstruction ψ q) : Obstruction φ q := by
  obtain ⟨u, v, rel, bad⟩ := h
  choose a ha using fun i ↦ onto S y (u i)
  choose b hb using fun i ↦ onto R x (v i)
  let f := ∑ i, φ (a i) * b i
  have near : restrict R x f = restrict R x 0 := by
    simpa only [f, map_sum, map_mul, comm, ha, hb, map_zero] using rel
  obtain ⟨χ, hχ, supp⟩ := cut _ ((restrict_eq R x f 0).mp near)
  have one : restrict R x χ = 1 := (restrict_eq R x χ 1).mpr hχ
  refine ⟨a, fun i ↦ b i * χ, ?_, fun frame ↦ bad ?_⟩
  · simp_rw [← mul_assoc, ← Finset.sum_mul]
    apply Subtype.ext
    funext z
    change f.val z * χ.val z = 0
    by_cases hz : χ.val z = 0
    · exact mul_eq_zero_of_right _ hz
    · exact mul_eq_zero_of_left (supp hz) _
  · have factor := frame.map (restrict S y) (restrict R x) comm
    simpa only [Function.comp_def, map_mul, one, ha, hb, mul_one] using factor

end Stalk
end Submersion
