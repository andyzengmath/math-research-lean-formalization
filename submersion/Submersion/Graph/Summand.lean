module

public import Submersion.Compression.Through
public import Mathlib.RingTheory.Flat.Basic

/-!
# Passing fixed-width presentations through a split module map

The maps concern only addition and the action of base functions.
The base syzygies themselves pass through unchanged.
-/

@[expose] public section

noncomputable section

namespace Submersion.Graph

open Compression

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {φ : A →+* B} {ψ : A →+* C} {q k : ℕ}

def Summand (φ : A →+* B) (ψ : A →+* C) : Prop :=
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  ∃ (i : B →ₗ[A] C) (r : C →ₗ[A] B), r.comp i = LinearMap.id

theorem Summand.flat (h : Summand φ ψ) (f : ψ.Flat) : φ.Flat := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ : Module.Flat A C := f
  obtain ⟨i,r,e⟩ := h
  exact Module.Flat.of_retract i r e

theorem Summand.transfer (h : Summand φ ψ) (a : Fin q → A) (b : Fin q → B)
    (rel : ∑ j, φ (a j) * b j = 0) :
    ∃ c : Fin q → C, (∑ j, ψ (a j) * c j = 0) ∧
      ∀ (n : ℕ) (D : Fin q → Fin n → A) (H : Fin n → C),
        (∀ j, c j = ∑ l, ψ (D j l) * H l) →
          ∃ G : Fin n → B, ∀ j, b j = ∑ l, φ (D j l) * G l := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  obtain ⟨i,r,e⟩ := h
  refine ⟨i ∘ b, ?_, fun n D H eq ↦ ⟨r ∘ H, fun j ↦ ?_⟩⟩
  · change ∑ j, a j • i (b j) = 0
    change ∑ j, a j • b j = 0 at rel
    rw [← map_zero i, ← rel, map_sum]
    simp only [map_smul]
  · have t : i (b j) = ∑ l, D j l • H l := eq j
    have z : r (i (b j)) = b j := LinearMap.congr_fun e (b j)
    rw [t, map_sum] at z
    simp only [map_smul] at z
    exact z.symm

theorem Summand.width (h : Summand φ ψ)
    (full : ∀ (a : Fin q → A) (c : Fin q → C), (∑ j, ψ (a j) * c j = 0) →
      Through ψ a c k) (a : Fin q → A) (b : Fin q → B) (rel : ∑ j, φ (a j) * b j = 0) :
    Through φ a b k := by
  obtain ⟨c, hc, back⟩ := h.transfer a b rel
  obtain ⟨D, H, eq, syz⟩ := full a c hc
  obtain ⟨G, e⟩ := back k D H eq
  exact ⟨D, G, e, syz⟩

end Submersion.Graph
