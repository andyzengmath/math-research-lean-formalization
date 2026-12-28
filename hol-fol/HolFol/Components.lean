module

public import HolFol.Morphism

/-!
# The equations with few inputs

The definitions of an `L∞`-algebroid and of an `L∞`-morphism contain one equation for each number of
inputs. Here we write out the equations of an `L∞`-algebroid with one, two and three inputs in terms
of the shifted brackets, and the equations of an `L∞`-morphism with one and two inputs in terms of
its Taylor coefficients. They are the usual ones.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
variable {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'}

/-- A coderivation on a word with one letter. -/
theorem coder_ι₁ {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] W} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr m f)
    (hf1 : f 1 = 0) {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) :
    coder f (ι 𝓦.gr x) = ι 𝓦.gr (f (ι 𝓦.gr x)) := by
  have h := coder_ι_mul hf hx 1
  rwa [mul_one, coder_one, coder_one, hf1, map_zero, mul_zero, smul_zero, add_zero, curry_apply,
    mul_one] at h

/-- A coderivation on a word with two letters. -/
theorem coder_ι₂ {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] W} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr m f)
    (hf1 : f 1 = 0) {i j : ℤ} {x y : W} (hx : x ∈ 𝓦.gr i) (hy : y ∈ 𝓦.gr j) :
    coder f (ι 𝓦.gr x * ι 𝓦.gr y) = ι 𝓦.gr (f (ι 𝓦.gr x * ι 𝓦.gr y)) +
      ((m + i) * j).negOnePow • (ι 𝓦.gr y * ι 𝓦.gr (f (ι 𝓦.gr x))) +
      (m * i).negOnePow • (ι 𝓦.gr x * ι 𝓦.gr (f (ι 𝓦.gr y))) := by
  have h := coder_ι_mul (isHomog_curry hf hx) hy 1
  rw [mul_one, coder_one, coder_one, curry_apply, curry_apply, curry_apply, mul_one, mul_one] at h
  rw [coder_ι_mul hf hx, coder_ι₁ hf hf1 hy, h]

/-- The Jacobi identity with one input. -/
theorem LInfAlgebroid.jacobi₁ (s : LInfAlgebroid 𝓦) {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) :
    s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x))) = 0 := by
  have h := s.jacobi (ι 𝓦.gr x)
  rwa [coder_ι₁ s.isHomog_q s.q_one hx] at h

/-- The Jacobi identity with two inputs. -/
theorem LInfAlgebroid.jacobi₂ (s : LInfAlgebroid 𝓦) {i j : ℤ} {x y : W} (hx : x ∈ 𝓦.gr i)
    (hy : y ∈ 𝓦.gr j) :
    s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x * ι 𝓦.gr y))) + s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x)) * ι 𝓦.gr y) +
      i.negOnePow • s.q (ι 𝓦.gr x * ι 𝓦.gr (s.q (ι 𝓦.gr y))) = 0 := by
  have h := s.jacobi (ι 𝓦.gr x * ι 𝓦.gr y)
  have hq : s.q (ι 𝓦.gr x) ∈ 𝓦.gr (1 + i) := by
    rw [add_comm]; exact s.isHomog_q _ _ (ι_mem_gr hx)
  rwa [coder_ι₂ s.isHomog_q s.q_one hx hy, ← ι_mul_ι hq hy, one_mul, map_add, map_add,
    map_units_smul] at h

/-- A coderivation on a word with three letters. -/
theorem coder_ι₃ {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] W} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr m f)
    (hf1 : f 1 = 0) {i j l : ℤ} {x y z : W} (hx : x ∈ 𝓦.gr i) (hy : y ∈ 𝓦.gr j)
    (hz : z ∈ 𝓦.gr l) :
    coder f (ι 𝓦.gr x * (ι 𝓦.gr y * ι 𝓦.gr z)) =
      ι 𝓦.gr (f (ι 𝓦.gr x * (ι 𝓦.gr y * ι 𝓦.gr z))) +
      ((m + i + j) * l).negOnePow • (ι 𝓦.gr z * ι 𝓦.gr (f (ι 𝓦.gr x * ι 𝓦.gr y))) +
      ((m + i) * j).negOnePow • (ι 𝓦.gr y * (ι 𝓦.gr (f (ι 𝓦.gr x * ι 𝓦.gr z)) +
        ((m + i) * l).negOnePow • (ι 𝓦.gr z * ι 𝓦.gr (f (ι 𝓦.gr x))))) +
      (m * i).negOnePow • (ι 𝓦.gr x * (ι 𝓦.gr (f (ι 𝓦.gr y * ι 𝓦.gr z)) +
        ((m + j) * l).negOnePow • (ι 𝓦.gr z * ι 𝓦.gr (f (ι 𝓦.gr y))) +
        (m * j).negOnePow • (ι 𝓦.gr y * ι 𝓦.gr (f (ι 𝓦.gr z))))) := by
  have hfx := isHomog_curry hf hx
  have h₁ := coder_ι_mul (isHomog_curry hfx hy) hz 1
  have h₂ := coder_ι_mul hfx hz 1
  simp only [mul_one, coder_one, curry_apply] at h₁ h₂
  rw [coder_ι_mul hf hx, coder_ι₂ hf hf1 hy hz, coder_ι_mul hfx hy, h₁, h₂]

/-- The Jacobi identity with three inputs. -/
theorem LInfAlgebroid.jacobi₃ (s : LInfAlgebroid 𝓦) {i j l : ℤ} {x y z : W} (hx : x ∈ 𝓦.gr i)
    (hy : y ∈ 𝓦.gr j) (hz : z ∈ 𝓦.gr l) :
    s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x * (ι 𝓦.gr y * ι 𝓦.gr z)))) +
      s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x)) * (ι 𝓦.gr y * ι 𝓦.gr z)) +
      i.negOnePow • s.q (ι 𝓦.gr x * (ι 𝓦.gr (s.q (ι 𝓦.gr y)) * ι 𝓦.gr z)) +
      (i + j).negOnePow • s.q (ι 𝓦.gr x * (ι 𝓦.gr y * ι 𝓦.gr (s.q (ι 𝓦.gr z)))) +
      s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x * ι 𝓦.gr y)) * ι 𝓦.gr z) +
      (j * l).negOnePow • s.q (ι 𝓦.gr (s.q (ι 𝓦.gr x * ι 𝓦.gr z)) * ι 𝓦.gr y) +
      (i * (j + l)).negOnePow • s.q (ι 𝓦.gr (s.q (ι 𝓦.gr y * ι 𝓦.gr z)) * ι 𝓦.gr x) = 0 := by
  have h := s.jacobi (ι 𝓦.gr x * (ι 𝓦.gr y * ι 𝓦.gr z))
  have mem {n : ℤ} {c : GSym 𝓦.gr} (hc : c ∈ GSym.gr 𝓦.gr n) : s.q c ∈ 𝓦.gr (1 + n) := by
    rw [add_comm]; exact s.isHomog_q _ _ hc
  have mem₂ {n n' : ℤ} {u v : W} (hu : u ∈ 𝓦.gr n) (hv : v ∈ 𝓦.gr n') :=
    mem (ι_mul_mem_gr hu (ι_mem_gr hv))
  have hxz := ι_mul_ι (mem₂ hx hz) hy
  have hyz := ι_mul_ι (mem₂ hy hz) hx
  rw [coder_ι₃ s.isHomog_q s.q_one hx hy hz, ι_mul_ι hz (mem₂ hx hy),
    ι_mul_ι hz (mem (ι_mem_gr hx)), ι_mul_ι hz (mem (ι_mem_gr hy))] at h
  rw [hxz, hyz, ← h]
  simp only [mul_add, mul_smul_comm, smul_add, map_add, map_units_smul, ← mul_assoc,
    ι_mul_ι hy (mem (ι_mem_gr hx)), smul_mul_assoc, one_mul]
  simp only [← mul_smul, ← Int.negOnePow_add]
  rw [show (j * l + (1 + (i + l)) * j).negOnePow = ((1 + i) * j).negOnePow by sign,
    show (i * j + i * l + (1 + (j + l)) * i).negOnePow = i.negOnePow by sign,
    show ((1 + i + j) * l + (l * 1 + (l * i + l * j))).negOnePow = (0 : ℤ).negOnePow by sign,
    show ((1 + i) * j + ((1 + i) * l + (l * 1 + l * i + (j * 1 + j * i)))).negOnePow =
      (0 : ℤ).negOnePow by sign,
    show (i + ((1 + j) * l + (l * 1 + l * j))).negOnePow = i.negOnePow by sign,
    Int.negOnePow_zero, one_smul, one_smul]
  abel

section Morphism

variable [Algebra ℚ k] {s : LInfAlgebroid 𝓦} {s' : LInfAlgebroid 𝓦'}

/-- The equation of an `L∞`-morphism with one input. -/
theorem LInfHom.map_q₁ (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) {i : ℤ} {x : W}
    (hx : x ∈ 𝓦.gr i) :
    s'.q (ι 𝓦'.gr (F.F (ι 𝓦.gr x))) = F.F (ι 𝓦.gr (s.q (ι 𝓦.gr x))) := by
  have h := expo_ι_mul (ℳ := 𝓦'.gr) F.isHomog_F F.F_one x 1
  rw [ins_one, GSym.curry_apply, LinearMap.compl₂_apply, expo_one F.F_one, mulι_apply, mul_one,
    mul_one] at h
  rw [← h, F.map_q, coder_ι₁ s.isHomog_q s.q_one hx]

/-- The equation of an `L∞`-morphism with two inputs. -/
theorem LInfHom.map_q₂ (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) {i j : ℤ} {x y : W}
    (hx : x ∈ 𝓦.gr i) (hy : y ∈ 𝓦.gr j) :
    s'.q (ι 𝓦'.gr (F.F (ι 𝓦.gr x * ι 𝓦.gr y))) +
      s'.q (ι 𝓦'.gr (F.F (ι 𝓦.gr x)) * ι 𝓦'.gr (F.F (ι 𝓦.gr y))) =
    F.F (ι 𝓦.gr (s.q (ι 𝓦.gr x * ι 𝓦.gr y))) + F.F (ι 𝓦.gr (s.q (ι 𝓦.gr x)) * ι 𝓦.gr y) +
      i.negOnePow • F.F (ι 𝓦.gr x * ι 𝓦.gr (s.q (ι 𝓦.gr y))) := by
  have h₁ := expo_ι_mul (ℳ := 𝓦'.gr) F.isHomog_F F.F_one y 1
  rw [ins_one, GSym.curry_apply, LinearMap.compl₂_apply, expo_one F.F_one, mulι_apply, mul_one,
    mul_one] at h₁
  have h₂ := expo_ι_mul (ℳ := 𝓦'.gr) F.isHomog_F F.F_one x (ι 𝓦.gr y)
  have h₃ := ins_ι_mul (isHomog_curry F.isHomog_F hx)
    ((mulι (𝒲 := 𝓦'.gr)).compl₂ (expo (ℳ := 𝓦'.gr) F.F)) hy 1
  have hF : F.F (ι 𝓦.gr x) ∈ 𝓦'.gr i := by
    simpa using F.isHomog_F _ _ (ι_mem_gr hx)
  have hq : s.q (ι 𝓦.gr x) ∈ 𝓦.gr (1 + i) := by
    rw [add_comm]; exact s.isHomog_q _ _ (ι_mem_gr hx)
  rw [mul_one, ins_one, ins_one] at h₃
  simp only [LinearMap.comp_apply, GSym.curry_apply, LinearMap.compl₂_apply, mulι_apply, mul_one,
    sg_apply hF, map_units_smul, LinearMap.smul_apply, expo_one F.F_one, h₁] at h₃
  rw [negOnePow_smul_smul, show ((0 + i) * j + j * i).negOnePow = (0 : ℤ).negOnePow by sign,
    Int.negOnePow_zero, one_smul] at h₃
  rw [← map_add, ← h₃, ← h₂, F.map_q, coder_ι₂ s.isHomog_q s.q_one hx hy, ← ι_mul_ι hq hy, one_mul,
    map_add, map_add, map_units_smul]

end Morphism

end HolFol
