module

public import Submersion.Relations

/-!
# Ordinary tensor injectivity for every principal ideal

A tensor over a cyclic ideal can be written as a single pure tensor
with the chosen generator. A one-term factorization of an annihilated
coefficient moves its scalar annihilator to the left side.
-/

@[expose] public section

noncomputable section

namespace Submersion.Division

open TensorProduct

variable {A B : Type} [CommRing A] [CommRing B]

def ann (a : A) : Ideal A := (Ideal.span ({a} : Set A)).annihilator

theorem mem_ann {a b : A} : b ∈ ann a ↔ a * b = 0 := by
  rw [ann, Submodule.mem_annihilator]
  constructor
  · intro h
    rw [mul_comm]
    exact h a (Ideal.mem_span_singleton_self a)
  · intro h x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change b * (a*y) = 0
    rw [← mul_assoc, mul_comm b, h, zero_mul]

def OneTerm (φ : A →+* B) : Prop :=
  ∀ (a : A) (b : B), φ a * b = 0 → ∃ r : A, ∃ v : B, a * r = 0 ∧ b = φ r * v

theorem OneTerm.kernel {φ : A →+* B} (h : OneTerm φ) (a : A) :
    ann (φ a) = (ann a).map φ := by
  apply le_antisymm
  · intro b hb
    obtain ⟨r, v, hr, rfl⟩ := h a b (mem_ann.mp hb)
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (mem_ann.mpr hr))
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, mem_ann, ← map_mul, mem_ann.mp hr, map_zero]

def principalGen (a : A) : Ideal.span ({a} : Set A) := ⟨a, Ideal.mem_span_singleton_self _⟩

theorem cyclic (φ : A →+* B) (a : A) :
    letI := φ.toAlgebra
    ∀ t : (Ideal.span ({a} : Set A)) ⊗[A] B, ∃ b : B, t = principalGen a ⊗ₜ[A] b := by
  let _ := φ.toAlgebra
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x b =>
    obtain ⟨d, e⟩ := Ideal.mem_span_singleton.mp x.property
    have eq : x = d • principalGen a := by
      apply Subtype.ext
      exact e.trans (mul_comm _ _)
    exact ⟨d • b, by rw [eq, smul_tmul]⟩
  | add u v hu hv =>
    obtain ⟨b, rfl⟩ := hu
    obtain ⟨c, rfl⟩ := hv
    exact ⟨b+c, (tmul_add _ _ _).symm⟩

theorem OneTerm.injective {φ : A →+* B} (h : OneTerm φ) (J : Ideal A) [J.IsPrincipal] :
    letI := φ.toAlgebra
    Function.Injective (multiply φ J) := by
  let _ := φ.toAlgebra
  obtain ⟨a, eq⟩ := Submodule.IsPrincipal.principal J
  change J = Ideal.span ({a} : Set A) at eq
  subst J
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t killed
  obtain ⟨b, rfl⟩ := cyclic φ a t
  change φ a * b = 0 at killed
  obtain ⟨r, v, hr, rfl⟩ := h a b killed
  have z : r • principalGen a = 0 := by
    apply Subtype.ext
    exact (mul_comm r a).trans hr
  change principalGen a ⊗ₜ[A] (r • v) = 0
  rw [← smul_tmul, z, zero_tmul]

end Submersion.Division
