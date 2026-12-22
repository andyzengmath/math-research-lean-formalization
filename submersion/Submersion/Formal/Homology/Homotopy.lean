module

public import Submersion.Formal.Homology.Reduction
public import Mathlib.Algebra.Module.Projective

/-!
# Multiplication by a scalar killing the resolved module

Two adjacent homotopy maps suffice in each degree. Starting
with the augmentation, projectivity extends the homotopy by
one degree, and tensoring preserves its identity.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open Function TensorProduct

variable {R X Y Z W : Type} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
  {d : X →ₗ[R] Y} {f : Y →ₗ[R] Z} {g : Z →ₗ[R] W} {r : R}

def ScalarStep (r : R) (d : X →ₗ[R] Y) (f : Y →ₗ[R] Z) : Prop :=
  ∃ (s : Y →ₗ[R] X) (t : Z →ₗ[R] Y), d.comp s + t.comp f = r • LinearMap.id

theorem projective_lift [Module.Projective R Y] (e : Exact d f) (u : Y →ₗ[R] Y)
    (h : ∀ y, f (u y) = 0) : ∃ s : Y →ₗ[R] X, d.comp s = u := by
  let v := u.codRestrict d.range fun y ↦ (e _).mp (h y)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict v
    (LinearMap.range_eq_top.mp d.range_rangeRestrict)
  exact ⟨s, LinearMap.ext fun y ↦ congrArg Subtype.val (LinearMap.congr_fun hs y)⟩

theorem start [Module.Projective R Y] (e : Exact d f) (kill : ∀ z : Z, r • z = 0) :
    ScalarStep r d f := by
  obtain ⟨s, hs⟩ := projective_lift e (r • LinearMap.id) fun y ↦ by
    rw [LinearMap.smul_apply, map_smul, kill]
  exact ⟨s, 0, by rw [hs, LinearMap.zero_comp, add_zero]⟩

theorem advance [Module.Projective R Y] (e : Exact d f) (e' : Exact f g)
    (u : ScalarStep r f g) : ScalarStep r d f := by
  obtain ⟨s, t, h⟩ := u
  have cycle (y) : f ((r • LinearMap.id - s.comp f : Y →ₗ[R] Y) y) = 0 := by
    have eq := LinearMap.congr_fun h (f y)
    have z : g (f y) = 0 := LinearMap.congr_fun e'.linearMap_comp_eq_zero y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, z, map_zero, add_zero,
      LinearMap.smul_apply, LinearMap.id_apply] at eq
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub, map_smul, eq, sub_self]
  obtain ⟨v, hv⟩ := projective_lift e _ cycle
  exact ⟨v, s, by rw [hv, sub_add_cancel]⟩

theorem ScalarStep.boundary (u : ScalarStep r d f) {M : Type} [AddCommGroup M] [Module R M]
    {t : M ⊗[R] Y} (ht : f.lTensor M t = 0) :
    ∃ z : M ⊗[R] X, d.lTensor M z = r • t := by
  obtain ⟨s, l, e⟩ := u
  have eq := LinearMap.congr_fun (congrArg (LinearMap.lTensor M) e) t
  rw [LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
    LinearMap.lTensor_comp_apply, ht, map_zero, add_zero, LinearMap.lTensor_smul,
    LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply] at eq
  exact ⟨_, eq⟩

end Submersion.Formal.Homology
