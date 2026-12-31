module

public import GlobalResolutions.CERules

@[expose] public section

/-!
# The prescribed triangular matrices descend through the signed quotient
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

namespace Rules

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    (r : Rules A E)

theorem jet_exists :
    ∃ F : Split A E →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Split A E),
      (∀ a, F (algebraMap A (Split A E) a) = r.jetBase a) ∧
      (∀ i x, F (symbol A E i x) = r.jetSymbol i x) := by
  apply lift_centralizer A E r.jetBase r.jetSymbol
  · intro a i x
    have h := jet_comm (gradedComm A E) (coeff_mem A E a)
      (r.base_degree a) (symbol_mem A E i x) (r.letter_degree i x)
    rw [zero_mul, koszul_zero, one_smul] at h
    exact h
  · intro i a x
    rw [jetSymbol_apply, jetBase_apply, jetSymbol_apply, jet_mul,
      (grading A E).grade.parity_of_mem (coeff_mem A E a),
      koszul_zero, one_smul, map_smul, Algebra.smul_def, balance]
  · intro i j x y
    exact jet_comm (gradedComm A E) (symbol_mem A E i x) (r.letter_degree i x)
      (symbol_mem A E j y) (r.letter_degree j y)

theorem jet_existsUnique :
    ∃! F : Split A E →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Split A E),
      (∀ a, F (algebraMap A (Split A E) a) = r.jetBase a) ∧
      (∀ i x, F (symbol A E i x) = r.jetSymbol i x) := by
  obtain ⟨F, h, k⟩ := r.jet_exists
  refine ⟨F, ⟨h, k⟩, ?_⟩
  rintro G ⟨hG, kG⟩
  apply AlgHom.ext
  intro z
  induction z using induction A E with
  | coeff a => exact (hG a).trans (h a).symm
  | gen i x => exact (kG i x).trans (k i x).symm
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The unique real-algebra map realizing the triangular coefficient and symbol rules. -/
def jetMap : Split A E →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Split A E) :=
  r.jet_existsUnique.exists.choose

theorem jetMap_spec :
    ((∀ a, r.jetMap (algebraMap A (Split A E) a) = r.jetBase a) ∧
      (∀ i x, r.jetMap (symbol A E i x) = r.jetSymbol i x)) ∧
    ∀ F : Split A E →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Split A E),
      ((∀ a, F (algebraMap A (Split A E) a) = r.jetBase a) ∧
        (∀ i x, F (symbol A E i x) = r.jetSymbol i x)) → F = r.jetMap := by
  have h := r.jet_existsUnique.exists.choose_spec
  exact ⟨h, fun _ hF => r.jet_existsUnique.unique hF h⟩

def derivation : Split A E →ₗ[ℝ] Split A E :=
  (Matrix.entryLinearMap ℝ _ (0 : Fin 2) (1 : Fin 2)).comp r.jetMap.toLinearMap

theorem derivation_coeff (a : A) :
    r.derivation (algebraMap A (Split A E) a) = r.base a := by
  change r.jetMap _ 0 1 = _
  rw [r.jetMap_spec.1.1, jetBase_apply, jet_entry]

theorem derivation_symbol (i) (x : E i) : r.derivation (symbol A E i x) = r.letterD i x := by
  change r.jetMap _ 0 1 = _
  rw [r.jetMap_spec.1.2, jetSymbol_apply, jet_entry]

theorem jetMap_apply (z : Split A E) :
    r.jetMap z = jet (grading A E) (z, r.derivation z) := by
  induction z using induction A E with
  | coeff a =>
    rw [derivation_coeff, ← jetBase_apply]
    exact r.jetMap_spec.1.1 a
  | gen i x =>
    rw [derivation_symbol, ← jetSymbol_apply]
    exact r.jetMap_spec.1.2 i x
  | add x y hx hy =>
    rw [map_add, hx, hy, ← map_add, map_add r.derivation]
    rfl
  | mul x y hx hy =>
    have hd : r.derivation (x * y) =
        r.derivation x * y + (grading A E).grade.parity x * r.derivation y := by
      change r.jetMap (x * y) 0 1 = _
      rw [map_mul, hx, hy, jet_mul, jet_entry]
    rw [map_mul, hx, hy, jet_mul, hd]

end Rules

end GlobalResolutions.Kernel.CE
