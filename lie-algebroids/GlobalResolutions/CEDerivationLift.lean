module

public import GlobalResolutions.CEJetLift
public import GlobalResolutions.CEDerivations

@[expose] public section

/-!
# A degree-one derivation is determined by its coefficient and symbol rules
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

namespace Rules

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    (r : Rules A E)

theorem derivation_leibniz : Leibniz (grading A E) r.derivation := by
  intro d x hx y
  change r.jetMap (x * y) 0 1 = _
  rw [map_mul, jetMap_apply, jetMap_apply, jet_mul, jet_entry,
    (grading A E).grade.parity_of_mem hx, smul_mul_assoc]

theorem derivation_degree {d : ℤ} {x : Split A E} (hx : x ∈ (grading A E).grade.part d) :
    r.derivation x ∈ (grading A E).grade.part (d + 1) := by
  change Homogeneous A E d x at hx
  induction hx with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | coeff a =>
    rw [derivation_coeff]
    exact r.base_degree a
  | gen i x =>
    rw [derivation_symbol]
    exact r.letter_degree i x
  | add _ _ hu hv =>
    rw [map_add]
    exact add_mem hu hv
  | @mul d k u v hu hv hdu hdv =>
    have hu' := (mem_grading A E).mpr hu
    have hv' := (mem_grading A E).mpr hv
    have first := (grading A E).mul_mem hdu hv'
    have second := (grading A E).mul_mem hu' hdv
    rw [add_right_comm d 1 k] at first
    rw [← add_assoc] at second
    rw [r.derivation_leibniz hu']
    exact add_mem first (((grading A E).grade.part _).toAddSubgroup.zsmul_mem second _)

theorem derivation_unique (D : Split A E →ₗ[ℝ] Split A E) (hD : Leibniz (grading A E) D)
    (hb : ∀ a, D (algebraMap A (Split A E) a) = r.base a)
    (hs : ∀ i x, D (symbol A E i x) = r.letterD i x) : D = r.derivation := by
  let F : ScalarMap (grading A E) (grading A E) := ⟨AlgHom.id _ _, fun hx => hx⟩
  apply LinearMap.ext
  exact (intertwines_iff F D r.derivation hD r.derivation_leibniz).mpr
    ⟨fun a => (hb a).trans (r.derivation_coeff a).symm,
      fun i x => (hs i x).trans (r.derivation_symbol i x).symm⟩

end Rules

end GlobalResolutions.Kernel.CE
