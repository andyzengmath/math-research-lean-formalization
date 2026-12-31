module

public import GlobalResolutions.CEJet

@[expose] public section

/-!
# Signed interchange of two letters with prescribed derivatives
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {R : Type*} [Ring R] [Algebra ℝ R] {γ : RingGrade R}

theorem jet_comm (hc : γ.GradedComm) {i j : ℤ} {x y u v : R}
    (hx : x ∈ γ.grade.part i) (hu : u ∈ γ.grade.part (i + 1))
    (hy : y ∈ γ.grade.part j) (hv : v ∈ γ.grade.part (j + 1)) :
    jet γ (x, u) * jet γ (y, v) =
      koszul (i * j) • (jet γ (y, v) * jet γ (x, u)) := by
  have first : u * y = koszul (i * j) • (γ.grade.parity y * u) := by
    rw [hc hu hy, γ.grade.parity_of_mem hy, add_mul, one_mul, koszul_add,
      mul_smul, smul_mul_assoc]
  have second : γ.grade.parity x * v = koszul (i * j) • (v * x) := by
    rw [γ.grade.parity_of_mem hx, smul_mul_assoc, hc hx hv, mul_add, mul_one,
      koszul_add, mul_comm (koszul (i * j)), mul_smul, smul_smul, koszul_sq, one_smul]
  rw [jet_mul, jet_mul, ← map_zsmul]
  apply congrArg (jet γ)
  refine Prod.ext (hc hx hy) ?_
  change u * y + γ.grade.parity x * v =
    koszul (i * j) • (v * x + γ.grade.parity y * u)
  rw [first, second, zsmul_add, add_comm]

end GlobalResolutions.Kernel.CE
