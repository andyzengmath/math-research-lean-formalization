module

public import GlobalResolutions.CEWeightedEuler
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Finite reconstruction systems for a graded CE pairing

A contraction lowers the weight by the degree of its slot. Applying the
smaller reconstruction systems inside the weighted Euler sum produces
homogeneous vectors and their partners at every weight.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A]
    {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Reconstruction on the weight-`n` part by a finite family with homogeneous partners. -/
def Expansion (P : Split A E →ₗ[A] Split A G →ₗ[A] A) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u : J → Split A G) (v : J → Split A E),
    (∀ j, Homogeneous A G n (u j)) ∧ (∀ j, Homogeneous A E n (v j)) ∧
    ∀ c, Homogeneous A G n c → (∑ j, P (v j) c • u j) = c

private theorem expansion_zero (P : Split A E →ₗ[A] Split A G →ₗ[A] A)
    (hcoeff : ∀ a, P 1 (algebraMap A (Split A G) a) = a) :
    Expansion P 0 := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
  · intro _
    simpa using Homogeneous.coeff (E := G) (1 : A)
  · intro _
    simpa using Homogeneous.coeff (E := E) (1 : A)
  · intro c hc
    rw [Fintype.sum_unique, ← hc.constant (by simp), hcoeff, Algebra.smul_def, mul_one]

/-- The adjoints of the contractions supply the homogeneous partners. The Euler
factor is inverted over the reals only for a positive weight. -/
theorem expansion_of_weighted_euler [Algebra ℝ A]
    (P : Split A E →ₗ[A] Split A G →ₗ[A] A)
    (m : ℕ → ℕ) (u : ∀ i, Fin (m i) → G i) (l : ∀ i, Fin (m i) → (G i →ₗ[A] A))
    (z : ∀ i, Fin (m i) → Split A E)
    (hcoeff : ∀ a, P 1 (algebraMap A (Split A G) a) = a)
    (hu : ∀ i x, (∑ k, l i k x • u i k) = x)
    (hz : ∀ i k, Homogeneous A E (degree i) (z i k))
    (hadj : ∀ i k f c, P (f * z i k) c = P f (contract A G i (l i k) c))
    (n : ℕ) : Expansion P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact expansion_zero P hcoeff
    have lower (i : Fin n) : Expansion P (n - (i.val + 1)) := ih _ (by omega)
    unfold Expansion at lower
    choose J hJ U V hU hV hrec using lower
    have weight (i : Fin n) : ((n - (i.val + 1) : ℕ) : ℤ) = n - degree i.val := by
      unfold degree
      omega
    refine ⟨Σ i : Fin n, Fin (m i.val) × J i, inferInstance,
      fun t => (n : ℝ)⁻¹ • degree t.1.val •
        (symbol A G t.1.val (u t.1.val t.2.1) * U t.1 t.2.2),
      fun t => V t.1 t.2.2 * z t.1.val t.2.1, ?_, ?_, ?_⟩
    · rintro ⟨i, k, j⟩
      have h := Homogeneous.mul (.gen i.val (u i.val k)) (hU i j)
      rw [weight, add_sub_cancel] at h
      exact (part A G n).smul_mem _ ((part A G n).smul_of_tower_mem (degree i.val) h)
    · rintro ⟨i, k, j⟩
      have h := Homogeneous.mul (hV i j) (hz i.val k)
      rwa [weight, sub_add_cancel] at h
    · intro c hc
      trans (n : ℝ)⁻¹ • (n : ℤ) • c
      · rw [Fintype.sum_sigma, ← weighted_euler A G m u l hu n hc, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Fintype.sum_prod_type, ← Finset.sum_zsmul, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        have hDc : Homogeneous A G (n - (i.val + 1) : ℕ) (contract A G i.val (l i.val k) c) := by
          rw [weight]
          exact contract_homogeneous A G _ _ hc
        rw [← hrec i _ hDc, Finset.mul_sum, ← Finset.sum_zsmul, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hadj, smul_comm _ (n : ℝ)⁻¹, smul_comm _ (degree i.val), mul_smul_comm]
      · rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
          inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

end GlobalResolutions.Kernel.CE
