module

public import HolFol.Coder

/-!
# Derivations of the graded-symmetric algebra

An operator `δ` on letters extends to a derivation `GSym.der δ` of `GSym 𝒲`, which is the
coderivation of `δ ∘ letter`. It is the part of `coder q` which preserves the number of letters,
where `δ` is the unary part of `q`.
-/

@[expose] public section

namespace HolFol

open DirectSum TensorProduct

variable {k : Type*} [CommRing k]
variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {X : Type*} [AddCommGroup X] [Module k X]

namespace GSym

/-- To show that a sum over the terms of the coproduct of a homogeneous element `c` lies in a
submodule, it is enough to consider pairs of homogeneous elements whose degrees add up to the degree
of `c`. -/
theorem lift_comul_mem_gr {i : ℤ} {c : GSym 𝒲} (hc : c ∈ gr 𝒲 i)
    (Φ : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] X) (S : Submodule k X)
    (h : ∀ j l, j + l = i → ∀ a ∈ gr 𝒲 j, ∀ b ∈ gr 𝒲 l, Φ a b ∈ S) :
    TensorProduct.lift Φ (comul c) ∈ S := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    induction hl generalizing Φ with
    | one =>
      rw [comul_one, TensorProduct.lift.tmul]
      exact h 0 0 rfl _ (one_mem_wt _) _ (one_mem_wt _)
    | @cons i x hx l c hc ih =>
      have key : TensorProduct.lift Φ (comul (ι 𝒲 x * c)) = TensorProduct.lift
          (Φ ∘ₗ mulι x + Φ.compl₂ (mulι x) ∘ₗ sg (gr 𝒲) i) (comul c) := by
        rw [comul_ι_mul, ← LinearMap.comp_apply]
        refine LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ ?_) _
        simp [comulStep_tmul hx]
      rw [key]
      refine ih _ fun j j' hj a ha b hb ↦ ?_
      have hl : (List.map (fun i : ℤ ↦ i) (i :: l)).sum = i + (List.map (fun i : ℤ ↦ i) l).sum := by
        rw [List.map_cons, List.sum_cons]
      refine add_mem (h (i + j) j' (by rw [hl, ← hj]; ring) _ (ι_mul_mem_gr hx ha) _ hb) ?_
      exact h j (i + j') (by rw [hl, ← hj]; ring) _ (sg_mem ha i) _ (ι_mul_mem_gr hx hb)

@[simp]
theorem der_one (δ : W →ₗ[k] W) : der δ (1 : GSym 𝒲) = 0 := by
  rw [der, coder_one, LinearMap.comp_apply, letter_one, map_zero, map_zero]

@[simp]
theorem der_ι (δ : W →ₗ[k] W) (x : W) : der δ (ι 𝒲 x) = ι 𝒲 (δ x) := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous x =>
    have h := comul_ι_mul (𝒲 := 𝒲) (x : W) 1
    rw [mul_one, comul_one, comulStep_tmul x.2, mul_one, sg_one] at h
    simp [der, coder, ins, h]

theorem der_ι_mul {δ : W →ₗ[k] W} {m : ℤ} (hδ : IsHomog 𝒲 𝒲 m δ) {i : ℤ} {x : W} (hx : x ∈ 𝒲 i)
    (c : GSym 𝒲) :
    der δ (ι 𝒲 x * c) = ι 𝒲 (δ x) * c + (m * i).negOnePow • (ι 𝒲 x * der δ c) := by
  have hf : IsHomog (gr 𝒲) 𝒲 m (δ ∘ₗ letter 𝒲) := by simpa using hδ.comp isHomog_letter
  have h : TensorProduct.lift (mulι (𝒲 := 𝒲) ∘ₗ curry (δ ∘ₗ letter 𝒲) x) =
      mulι (δ x) ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
        LinearMap.rTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [letter_ι_mul]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lid_comul, mulι_apply] at h'
  rw [der, coder_ι_mul hf hx, ← h']
  rfl

theorem isHomog_der {δ : W →ₗ[k] W} {m : ℤ} (hδ : IsHomog 𝒲 𝒲 m δ) :
    IsHomog (gr 𝒲) (gr 𝒲) m (der δ) :=
  isHomog_coder (by simpa using hδ.comp isHomog_letter)

theorem der_mem_ar (δ : W →ₗ[k] W) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) : der δ c ∈ ar 𝒲 n := by
  refine lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_
  rw [LinearMap.comp_apply, mulι_apply, LinearMap.comp_apply]
  by_cases hi : i = 1
  · rw [show n = j + 1 by omega]
    exact ι_mul_mem_ar_succ _ hb
  · rw [letter_eq_zero hi ha, map_zero, map_zero, zero_mul]
    exact zero_mem _

theorem der_der {δ : W →ₗ[k] W} (hδ : IsHomog 𝒲 𝒲 1 δ) (hδ' : ∀ x, δ (δ x) = 0) (c : GSym 𝒲) :
    der δ (der δ c) = 0 := by
  have hf : IsHomog (gr 𝒲) 𝒲 1 (δ ∘ₗ letter 𝒲) := by simpa using hδ.comp isHomog_letter
  have h := LinearMap.congr_fun (coder_comp_coder hf (by simp)) c
  rw [show (δ ∘ₗ letter 𝒲) ∘ₗ coder (δ ∘ₗ letter 𝒲) = 0 from
    LinearMap.ext fun c ↦ by simp [hδ'], coder_zero] at h
  exact h

omit [Decomposition 𝒲] in
/-- A map vanishes on words without letters if it vanishes at `1`. -/
theorem vanishLE_zero_of_map_one {f : GSym 𝒲 →ₗ[k] X} (hf : f 1 = 0) :
    VanishLE 0 f := fun s hs c hc ↦ by
  obtain rfl : s = 0 := by omega
  rw [eq_counit_smul_one hc, map_smul, hf, smul_zero]

omit [Decomposition 𝒲] in
/-- A map vanishes on words with at most one letter if it vanishes at `1` and at all letters. -/
theorem vanishLE_one_of_map_letters {f : GSym 𝒲 →ₗ[k] X} (hf : f 1 = 0) (hf' : ∀ x, f (ι 𝒲 x) = 0) :
    VanishLE 1 f := fun s hs c hc ↦ by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · exact vanishLE_zero_of_map_one hf 0 le_rfl c hc
  obtain rfl : s = 1 := by omega
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, h1⟩ := h
    cases hl with
    | one => exact hf
    | cons _ hc =>
      cases hc with
      | one => rw [mul_one, hf']
      | cons _ _ => simp at h1

/-- If `q 1 = 0`, then `coder q` does not raise the number of letters. -/
theorem coder_mem_arLE_self {q : GSym 𝒲 →ₗ[k] W} (hq : q 1 = 0) {n : ℕ} {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 n) : coder q c ∈ arLE 𝒲 n :=
  coder_mem_arLE (r := 0) (vanishLE_zero_of_map_one hq) hc

/-- If `f` vanishes on words with at most `n` letters, then on words with `n + 1` letters only the
unary part `δ` of `q` contributes to `f ∘ coder q`. -/
theorem VanishLE.comp_coder {f : GSym 𝒲 →ₗ[k] X} {n : ℕ} (hf : VanishLE n f)
    {q : GSym 𝒲 →ₗ[k] W} (hq : q 1 = 0) {δ : W →ₗ[k] W} (hδ : ∀ x, q (ι 𝒲 x) = δ x)
    {r : ℕ} (hr : r ≤ n + 1) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 r) : f (GSym.coder q c) = f (der δ c) := by
  have hq' : VanishLE 1 (q - δ ∘ₗ letter 𝒲) :=
    vanishLE_one_of_map_letters (by simp [hq]) fun x ↦ by simp [hδ]
  have e : GSym.coder q c = der δ c + GSym.coder (q - δ ∘ₗ letter 𝒲) c := by
    rw [coder_sub, der, LinearMap.sub_apply, add_sub_cancel]
  rw [e, map_add, add_eq_left]
  cases r with
  | zero => rw [hq'.coder 0 (Nat.zero_le 1) c hc, map_zero]
  | succ r =>
    have hf' : VanishLE r f := fun s hs ↦ hf s (by omega)
    exact hf'.apply_eq_zero (coder_mem_arLE hq' hc)

omit [Decomposition 𝒲] in
/-- Induction for elements with at most `n` letters: a property which is additive holds for them if
it holds for elements with exactly `s` letters, for every `s ≤ n`. -/
theorem arLE_induction {n : ℕ} {P : GSym 𝒲 → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (h : ∀ s ≤ n, ∀ c ∈ ar 𝒲 s, P c) {c : GSym 𝒲}
    (hc : c ∈ arLE 𝒲 n) : P c := by
  exact Submodule.iSup_induction (fun s : Fin (n + 1) ↦ ar 𝒲 s) (motive := P) hc
    (fun s c hc ↦ h s (by omega) c hc) h0 hadd

end GSym

end HolFol
