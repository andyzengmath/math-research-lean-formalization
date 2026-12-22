module

public import Submersion.Formal.Borel

/-!
# The uniform formal quotient in every finite base dimension

Both equivalences are induced by Taylor expansion. Their
compatibility transports faithful flatness to the natural
homomorphism of quotient rings.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def quotientMap (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Base d ⧸ flatIdeal d →+* Joint d P ⧸ extended d P :=
  Ideal.quotientMap _ (pointProjection _ _) Ideal.le_comap_map

def baseEquiv (d : ℕ) : Base d ⧸ flatIdeal d ≃+* Series d :=
  RingHom.quotientKerEquivOfSurjective (base_surjective d)

theorem baseEquiv_apply (x : Base d) :
    baseEquiv d (Ideal.Quotient.mk (flatIdeal d) x) = baseMap d x :=
  RingHom.quotientKerEquivOfSurjective_apply_mk _ _

variable [FiniteDimensional ℝ P]

def uniformEquiv (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : Joint d P ⧸ extended d P ≃+* Uniform (Fin d) P :=
  (Ideal.quotEquivOfEq uniform_kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective (joint_surjective d P))

theorem uniformEquiv_apply (x : Joint d P) :
    uniformEquiv d P (Ideal.Quotient.mk (extended d P) x) = jointMap d P x := by
  rw [uniformEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem quotient_compatible (x : Base d ⧸ flatIdeal d) :
    uniformEquiv d P (quotientMap d P x) = constant (Fin d) P (baseEquiv d x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change uniformEquiv d P (Ideal.Quotient.mk _ (pointProjection _ _ a)) = _
  rw [uniformEquiv_apply, compatible, baseEquiv_apply]

theorem quotient_faithfully_flat (d : ℕ) (P : Type) [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] : (quotientMap d P).FaithfullyFlat := by
  have e : quotientMap d P = (uniformEquiv d P).symm.toRingHom.comp
      ((constant (Fin d) P).comp (baseEquiv d).toRingHom) := by
    apply RingHom.ext
    intro x
    change _ = (uniformEquiv d P).symm (constant (Fin d) P (baseEquiv d x))
    rw [← quotient_compatible, RingEquiv.symm_apply_apply]
  rw [e]
  apply RingHom.FaithfullyFlat.stableUnderComposition
  · exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      (RingHom.FaithfullyFlat.of_bijective (baseEquiv d).bijective)
      (uniform_faithfully_flat _ _)
  · exact RingHom.FaithfullyFlat.of_bijective (uniformEquiv d P).symm.bijective

end Submersion.Formal
