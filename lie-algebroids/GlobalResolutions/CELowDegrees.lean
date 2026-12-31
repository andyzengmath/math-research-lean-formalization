module

public import GlobalResolutions.CEGrading
public import GlobalResolutions.CEGenerators

@[expose] public section

/-!
# The first two homogeneous parts

Coefficients form the entire degree-zero part, and symbols from the
first slot form the entire degree-one part. The presentation has no
nonzero elements of negative homogeneous degree.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

theorem Homogeneous.neg {d : ℤ} {x : Split A E} (hx : Homogeneous A E d x)
    (hd : d < 0) : x = 0 := by
  induction hx with
  | zero => rfl
  | coeff => omega
  | gen => unfold degree at hd; omega
  | add _ _ hx hy => rw [hx hd, hy hd, zero_add]
  | @mul d k x y _ _ hx hy =>
    rcases lt_or_ge d 0 with h | h
    · rw [hx h, zero_mul]
    · rw [hy (by omega), mul_zero]

theorem Homogeneous.constant {d : ℤ} {x : Split A E} (hx : Homogeneous A E d x)
    (hd : d = 0) : algebraMap A (Split A E) (constantTerm A E x) = x := by
  induction hx with
  | zero => rw [map_zero, map_zero]
  | coeff a => exact congrArg (algebraMap A (Split A E)) ((constantTerm A E).commutes a)
  | gen => unfold degree at hd; omega
  | add _ _ hx hy => rw [map_add, map_add, hx hd, hy hd]
  | @mul d k x y h₁ h₂ hx hy =>
    rcases lt_trichotomy d 0 with h | h | h
    · rw [h₁.neg h, zero_mul, map_zero, map_zero]
    · rw [map_mul, map_mul, hx h, hy (by omega)]
    · rw [h₂.neg (by omega), mul_zero, map_zero, map_zero]

theorem Homogeneous.linear {d : ℤ} {x : Split A E} (hx : Homogeneous A E d x)
    (hd : d = 1) : ∃ v : E 0, symbol A E 0 v = x := by
  induction hx with
  | zero => exact ⟨0, map_zero _⟩
  | coeff => omega
  | gen i v =>
    unfold degree at hd
    obtain rfl : i = 0 := by omega
    exact ⟨v, rfl⟩
  | add _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx hd
    obtain ⟨v, rfl⟩ := hy hd
    exact ⟨u + v, map_add _ _ _⟩
  | @mul d k x y h₁ h₂ hx hy =>
    by_cases hl : d < 0
    · exact ⟨0, by rw [map_zero, h₁.neg hl, zero_mul]⟩
    by_cases hr : k < 0
    · exact ⟨0, by rw [map_zero, h₂.neg hr, mul_zero]⟩
    rcases show d = 0 ∨ k = 0 by omega with h | h
    · obtain ⟨v, hv⟩ := hy (by omega)
      exact ⟨constantTerm A E x • v, by
        rw [map_smul, Algebra.smul_def, h₁.constant h, hv]⟩
    · obtain ⟨v, hv⟩ := hx (by omega)
      exact ⟨constantTerm A E y • v, by
        rw [map_smul, Algebra.smul_def, Algebra.commutes, h₂.constant h, hv]⟩

variable [Algebra ℝ A]

theorem degree_zero {x : Split A E} :
    x ∈ (grading A E).grade.part 0 ↔ ∃! a, algebraMap A (Split A E) a = x := by
  constructor
  · intro h
    have hx := ((mem_grading A E).mp h).constant rfl
    exact ⟨_, hx, fun _ ha => coeff_injective A E (ha.trans hx.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact coeff_mem A E a

theorem degree_one {x : Split A E} :
    x ∈ (grading A E).grade.part 1 ↔ ∃! v, symbol A E 0 v = x := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := ((mem_grading A E).mp h).linear rfl
    exact ⟨v, hv, fun _ hw => symbol_injective A E 0 (hw.trans hv.symm)⟩
  · rintro ⟨v, rfl, _⟩
    exact symbol_mem A E 0 v

end GlobalResolutions.Kernel.CE
