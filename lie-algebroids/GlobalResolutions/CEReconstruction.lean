module

public import GlobalResolutions.CEDualFamilies
public import GlobalResolutions.CEExpansion
public import GlobalResolutions.CEPairingAdjoint

@[expose] public section

/-!
# Reconstruction of both halves of the normalized pairing

The same finite dual systems work on the input and cochain algebras.
The adjoint formulas account for the suspension sign in each direction.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, Module.Finite A (G i)] [∀ i, Module.Projective A (G i)]

theorem input_expansion (n : ℕ) : Expansion (pairing A G) n := by
  obtain ⟨m, u, l, hu, _⟩ := exists_dual_families A G
  refine expansion_of_weighted_euler (pairing A G) m u l
    (fun i k => unsigned A G i (l i k)) ?_ hu ?_ ?_ n
  · intro a
    rw [pairing_coeff, map_one, mul_one]
  · intro i k
    rw [unsigned, LinearMap.comp_apply]
    exact .gen _ _
  · exact fun i k => pairing_adjoint_unsigned A G i (l i k)

theorem cochain_expansion (n : ℕ) : Expansion (pairing A G).flip n := by
  obtain ⟨m, u, l, _, hl⟩ := exists_dual_families A G
  refine expansion_of_weighted_euler (pairing A G).flip m l
    (fun i k => Module.Dual.eval A (G i) (u i k))
    (fun i k => symbol A G i (normSign i • u i k)) ?_ hl ?_ ?_ n
  · intro a
    rw [LinearMap.flip_apply, pairing_one, AlgHom.commutes]
    rfl
  · exact fun i k => Homogeneous.gen i (normSign i • u i k)
  · exact fun i k c f => pairing_last_unsigned A G i (u i k) f c

end GlobalResolutions.Kernel.CE
