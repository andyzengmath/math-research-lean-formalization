module

public import HolFol.Coproduct

/-!
# Coderivations of the graded-symmetric algebra

For `f : GSym 𝒲 → W`, the coderivation `GSym.coder f` applies `f` to a part of a word and multiplies
the result with the remaining letters, summed over all parts with the Koszul sign. For homogeneous
maps the graded commutator of coderivations is again a coderivation (`GSym.coder_bracket`). If `q`
has degree one and `q 1 = 0`, then `(coder q)² = coder (q ∘ coder q)` (`GSym.coder_comp_coder`), so
that the equation `q ∘ coder q = 0`, which contains all higher Jacobi identities, says that the
square of `coder q` is zero.
-/

@[expose] public section

namespace HolFol

open DirectSum TensorProduct

variable {k : Type*} [CommRing k]
variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {M : Type*} [AddCommGroup M] [Module k M] {ℳ : ℤ → Submodule k M} [Decomposition ℳ]
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

namespace GSym

/-- The map `x ↦ (c ↦ f (x c))`. -/
noncomputable def curry (f : GSym 𝒲 →ₗ[k] X) : W →ₗ[k] GSym 𝒲 →ₗ[k] X := mulι.compr₂ f

omit [Decomposition 𝒲] in
@[simp]
theorem curry_apply (f : GSym 𝒲 →ₗ[k] X) (x : W) (c : GSym 𝒲) : curry f x c = f (ι 𝒲 x * c) := rfl

omit [Decomposition 𝒲] in
theorem isHomog_curry {𝒳 : ℤ → Submodule k X} {m : ℤ} {f : GSym 𝒲 →ₗ[k] X}
    (hf : IsHomog (gr 𝒲) 𝒳 m f) {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) :
    IsHomog (gr 𝒲) 𝒳 (m + i) (curry f x) := fun j c hc ↦ by
  have := hf _ _ (ι_mul_mem_gr hx hc)
  rwa [curry_apply, show j + (m + i) = i + j + m by ring]

/-- The sum of `b (f c') c''` over the terms `c' ⊗ c''` of the coproduct of `c`. -/
noncomputable def ins (f : GSym 𝒲 →ₗ[k] X) (b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z) : GSym 𝒲 →ₗ[k] Z :=
  TensorProduct.lift (b ∘ₗ f) ∘ₗ comul

@[simp]
theorem ins_one (f : GSym 𝒲 →ₗ[k] X) (b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z) : ins f b 1 = b (f 1) 1 := by
  simp [ins]

theorem ins_ι_mul {𝒳 : ℤ → Submodule k X} [Decomposition 𝒳] {m : ℤ} {f : GSym 𝒲 →ₗ[k] X}
    (hf : IsHomog (gr 𝒲) 𝒳 m f) (b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z) {i : ℤ} {x : W} (hx : x ∈ 𝒲 i)
    (c : GSym 𝒲) :
    ins f b (ι 𝒲 x * c) =
      ins (curry f x) b c + (m * i).negOnePow • ins f (b.compl₂ (mulι x) ∘ₗ sg 𝒳 i) c := by
  have h : TensorProduct.lift (b ∘ₗ f) ∘ₗ comulStep (𝒲 := 𝒲) x =
      TensorProduct.lift (b ∘ₗ curry f x) +
        (m * i).negOnePow • TensorProduct.lift ((b.compl₂ (mulι x) ∘ₗ sg 𝒳 i) ∘ₗ f) :=
    TensorProduct.ext' fun a c ↦ by
      have e : f (sg (gr 𝒲) i a) = (m * i).negOnePow • sg 𝒳 i (f a) := by
        rw [hf.sg_apply, negOnePow_smul_smul, negOnePow_congr (b := 0) (by
          rw [sub_zero, mul_comm m i]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul]
      simp only [LinearMap.comp_apply, comulStep_tmul hx, map_add, TensorProduct.lift.tmul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₂_apply, mulι_apply, e,
        map_units_smul, curry_apply]
  rw [ins, LinearMap.comp_apply, comul_ι_mul, ← LinearMap.comp_apply, h]
  rfl

/-- The coderivation of `GSym 𝒲` which is determined by `f : GSym 𝒲 → W`. -/
noncomputable def coder (f : GSym 𝒲 →ₗ[k] W) : GSym 𝒲 →ₗ[k] GSym 𝒲 := ins f mulι

theorem coder_add (f g : GSym 𝒲 →ₗ[k] W) : coder (f + g) = coder f + coder g := by
  rw [coder, coder, coder, ins, ins, ins, ← LinearMap.add_comp]
  congr 1
  exact TensorProduct.ext' fun a b ↦ by simp

theorem coder_smul (r : k) (f : GSym 𝒲 →ₗ[k] W) : coder (r • f) = r • coder f := by
  rw [coder, coder, ins, ins, ← LinearMap.smul_comp]
  congr 1
  exact TensorProduct.ext' fun a b ↦ by simp

@[simp]
theorem coder_zero : coder (0 : GSym 𝒲 →ₗ[k] W) = 0 := by
  simpa using coder_smul (0 : k) (0 : GSym 𝒲 →ₗ[k] W)

theorem coder_neg (f : GSym 𝒲 →ₗ[k] W) : coder (-f) = -coder f := by
  ext c
  have := LinearMap.congr_fun (coder_smul (-1 : k) f) c
  rwa [neg_one_smul, LinearMap.smul_apply, neg_one_smul] at this

theorem coder_sub (f g : GSym 𝒲 →ₗ[k] W) : coder (f - g) = coder f - coder g := by
  rw [sub_eq_add_neg, coder_add, coder_neg, sub_eq_add_neg]

theorem coder_units_smul (u : ℤˣ) (f : GSym 𝒲 →ₗ[k] W) : coder (u • f) = u • coder f := by
  induction u using units_cases with
  | h => simp
  | h' => rw [Units.neg_smul, one_smul, coder_neg, Units.neg_smul, one_smul]

@[simp]
theorem coder_one (f : GSym 𝒲 →ₗ[k] W) : coder f 1 = ι 𝒲 (f 1) := by
  simp [coder]

theorem coder_ι_mul {m : ℤ} {f : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f) {i : ℤ} {x : W}
    (hx : x ∈ 𝒲 i) (c : GSym 𝒲) :
    coder f (ι 𝒲 x * c) = coder (curry f x) c + (m * i).negOnePow • (ι 𝒲 x * coder f c) := by
  have h : TensorProduct.lift (((mulι (𝒲 := 𝒲)).compl₂ (mulι x) ∘ₗ sg 𝒲 i) ∘ₗ f) =
      mulι x ∘ₗ TensorProduct.lift (mulι ∘ₗ f) := by
    refine tensor_ext (gr 𝒲) fun j a ha b ↦ ?_
    have hfa := hf j a ha
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.compl₂_apply, mulι_apply,
      sg_apply hfa, map_units_smul, LinearMap.smul_apply]
    rw [← mul_assoc, ← mul_assoc, ι_mul_ι hx hfa, smul_mul_assoc]
  have h' : ins f ((mulι (𝒲 := 𝒲)).compl₂ (mulι x) ∘ₗ sg 𝒲 i) c = ι 𝒲 x * coder f c := by
    rw [ins, h]; rfl
  rw [coder, ins_ι_mul hf mulι hx, h']
  rfl

/-- The coderivation of a map which vanishes on `1` on one letter. -/
theorem coder_ι {m : ℤ} {f : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f) (hf1 : f 1 = 0)
    (x : W) : coder f (ι 𝒲 x) = ι 𝒲 (f (ι 𝒲 x)) := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous i x =>
    have h := coder_ι_mul hf x.2 1
    rwa [mul_one, coder_one, coder_one, hf1, map_zero, mul_zero, smul_zero, add_zero, curry_apply,
      mul_one] at h

/-- The coderivation of a map which vanishes on `1` on two letters. -/
theorem coder_ι_mul_ι {m : ℤ} {f : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f)
    (hf1 : f 1 = 0) {i j : ℤ} {x y : W} (hx : x ∈ 𝒲 i) (hy : y ∈ 𝒲 j) :
    coder f (ι 𝒲 x * ι 𝒲 y) = ι 𝒲 (f (ι 𝒲 x * ι 𝒲 y)) +
      ((m + i) * j).negOnePow • (ι 𝒲 y * ι 𝒲 (f (ι 𝒲 x))) +
        (m * i).negOnePow • (ι 𝒲 x * ι 𝒲 (f (ι 𝒲 y))) := by
  have h := coder_ι_mul (isHomog_curry hf hx) hy 1
  rw [mul_one, coder_one, coder_one, curry_apply, curry_apply, curry_apply, mul_one, mul_one] at h
  rw [coder_ι_mul hf hx, coder_ι hf hf1, h]

theorem isHomog_coder {m : ℤ} {f : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f) :
    IsHomog (gr 𝒲) (gr 𝒲) m (coder f) := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hl generalizing m f with
    | one => rw [coder_one]; exact ι_mem_gr (hf _ _ (one_mem_wt _))
    | @cons i x hx l c hc ih =>
      rw [coder_ι_mul hf hx]
      refine add_mem ?_ (units_smul_mem _ _ ?_)
      · have := ih (isHomog_curry hf hx)
        rwa [show (List.map (fun i ↦ i) (i :: l)).sum + m = (List.map (fun i ↦ i) l).sum + (m + i)
          by simp; ring]
      · have := ι_mul_mem_gr hx (ih hf)
        rwa [show (List.map (fun i ↦ i) (i :: l)).sum + m = i + ((List.map (fun i ↦ i) l).sum + m)
          by simp; ring]

/-- The part of arity one of `coder f c` is `f c`. -/
@[simp]
theorem letter_coder (f : GSym 𝒲 →ₗ[k] W) (c : GSym 𝒲) : letter 𝒲 (coder f c) = f c := by
  have h : letter 𝒲 ∘ₗ TensorProduct.lift (mulι (𝒲 := 𝒲) ∘ₗ f) =
      f ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [letter_ι_mul]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rid_comul] at h'
  exact h'

/-- A map applied to a coderivation is a sum over the terms of the coproduct. -/
theorem apply_coder_eq_lift (g : GSym 𝒲 →ₗ[k] X) (f : GSym 𝒲 →ₗ[k] W) (c : GSym 𝒲) :
    g (coder f c) = TensorProduct.lift (curry g ∘ₗ f) (comul c) :=
  LinearMap.congr_fun (f := g ∘ₗ TensorProduct.lift (mulι ∘ₗ f))
    (g := TensorProduct.lift (curry g ∘ₗ f)) (TensorProduct.ext' fun a b ↦ by simp) (comul c)

/-- A coderivation has no component of arity zero. -/
theorem counit_coder (f : GSym 𝒲 →ₗ[k] W) (c : GSym 𝒲) : counit 𝒲 (coder f c) = 0 := by
  have h : counit 𝒲 ∘ₗ TensorProduct.lift (mulι (𝒲 := 𝒲) ∘ₗ f) = 0 :=
    TensorProduct.ext' fun a b ↦ by simp [counit_ι_mul]
  exact LinearMap.congr_fun h (comul c)

theorem curry_comp_coder {m : ℤ} {g : GSym 𝒲 →ₗ[k] W} (hg : IsHomog (gr 𝒲) 𝒲 m g)
    (f : GSym 𝒲 →ₗ[k] X) {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) :
    curry (f ∘ₗ coder g) x =
      f ∘ₗ coder (curry g x) + (m * i).negOnePow • (curry f x ∘ₗ coder g) := by
  ext c
  simp [coder_ι_mul hg hx]

/-- The graded commutator of two coderivations is a coderivation. -/
theorem coder_bracket {m n : ℤ} {f g : GSym 𝒲 →ₗ[k] W} (hf : IsHomog (gr 𝒲) 𝒲 m f)
    (hg : IsHomog (gr 𝒲) 𝒲 n g) :
    coder f ∘ₗ coder g - (m * n).negOnePow • (coder g ∘ₗ coder f) =
      coder (f ∘ₗ coder g - (m * n).negOnePow • (g ∘ₗ coder f)) := by
  suffices h : ∀ (c : GSym 𝒲) (m n : ℤ) (f g : GSym 𝒲 →ₗ[k] W), IsHomog (gr 𝒲) 𝒲 m f →
      IsHomog (gr 𝒲) 𝒲 n g → coder f (coder g c) - (m * n).negOnePow • coder g (coder f c) =
        coder (f ∘ₗ coder g - (m * n).negOnePow • (g ∘ₗ coder f)) c from
    LinearMap.ext fun c ↦ h c m n f g hf hg
  intro c
  induction c using GSym.induction with
  | one =>
    intro m n f g hf hg
    have e : ∀ y : W, ι 𝒲 y = ι 𝒲 y * 1 := fun y ↦ (mul_one _).symm
    have hf1 := hf _ _ (one_mem_wt _)
    have hg1 := hg _ _ (one_mem_wt _)
    rw [zero_add] at hf1 hg1
    rw [coder_one, coder_one, coder_one, e (g 1), e (f 1), coder_ι_mul hf hg1, coder_ι_mul hg hf1]
    simp only [coder_one, curry_apply, mul_one, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_sub, map_units_smul]
    rw [ι_mul_ι hf1 hg1, mul_comm n m]
    rcases Int.units_eq_one_or (m * n).negOnePow with h | h <;>
      simp only [h, one_smul, Units.neg_smul] <;> abel
  | add c c' h h' =>
    intro m n f g hf hg
    rw [map_add, map_add, map_add, map_add, map_add, ← h m n f g hf hg, ← h' m n f g hf hg]
    simp only [smul_add]
    abel
  | smul r c h =>
    intro m n f g hf hg
    rw [map_smul, map_smul, map_smul, map_smul, map_smul, ← h m n f g hf hg, smul_sub,
      smul_comm r]
  | mul i x hx c h =>
    intro m n f g hf hg
    have h₁ := h m n f g hf hg
    have h₂ := h m (n + i) f (curry g x) hf (isHomog_curry hg hx)
    have h₃ := h (m + i) n (curry f x) g (isHomog_curry hf hx) hg
    have hfg : IsHomog (gr 𝒲) 𝒲 (m + n) (f ∘ₗ coder g - (m * n).negOnePow • (g ∘ₗ coder f)) := by
      refine .sub ?_ (.units_smul ?_ _)
      · rw [add_comm]; exact hf.comp (isHomog_coder hg)
      · exact hg.comp (isHomog_coder hf)
    rw [coder_ι_mul hfg hx, ← h₁]
    have e : curry (f ∘ₗ coder g - (m * n).negOnePow • (g ∘ₗ coder f)) x =
        (f ∘ₗ coder (curry g x) - (m * (n + i)).negOnePow • (curry g x ∘ₗ coder f)) +
          (n * i).negOnePow •
            (curry f x ∘ₗ coder g - ((m + i) * n).negOnePow • (g ∘ₗ coder (curry f x))) := by
      ext c
      simp only [curry_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply, coder_ι_mul hg hx, coder_ι_mul hf hx, map_add, map_units_smul,
        smul_add, smul_sub, negOnePow_smul_smul]
      rw [negOnePow_congr (a := n * i + (m + i) * n) (b := m * n) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto), mul_add]
      abel
    rw [e, coder_add, coder_units_smul, LinearMap.add_apply, LinearMap.smul_apply, ← h₂, ← h₃]
    simp only [coder_ι_mul hg hx, coder_ι_mul hf hx, map_add, map_units_smul, smul_add, smul_sub,
      negOnePow_smul_smul, mul_add, mul_sub, mul_smul_comm]
    rw [negOnePow_congr (a := n * i + (m + i) * n) (b := m * n) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto),
      show n * i + m * i = (m + n) * i by ring,
      show m * n + (m * i + n * i) = (m + n) * i + m * n by ring]
    abel

/-- For a map `q` of degree one with `q 1 = 0`, the square of `coder q` is the coderivation of
`q ∘ coder q`. -/
theorem coder_comp_coder {q : GSym 𝒲 →ₗ[k] W} (hq : IsHomog (gr 𝒲) 𝒲 1 q) (hq1 : q 1 = 0) :
    coder q ∘ₗ coder q = coder (q ∘ₗ coder q) := by
  refine hom_ext ?_ fun i x hx c hc ↦ ?_
  · simp [hq1]
  · have hqq : IsHomog (gr 𝒲) 𝒲 (1 + 1) (q ∘ₗ coder q) := hq.comp (isHomog_coder hq)
    have h := LinearMap.congr_fun (coder_bracket hq (isHomog_curry hq hx)) c
    rw [LinearMap.comp_apply] at hc
    rw [coder_ι_mul hqq hx, curry_comp_coder hq q hx, LinearMap.comp_apply, coder_ι_mul hq hx,
      map_add, map_units_smul, coder_ι_mul hq hx, hc]
    rw [negOnePow_congr (a := 1 * (1 + i)) (b := 1 * i + 1) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto), Int.negOnePow_succ] at h
    simp only [Units.neg_smul, sub_neg_eq_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply] at h
    rw [← h, smul_add, negOnePow_smul_smul, ← add_mul, add_assoc]

/-- The coproduct is graded cocommutative: a sum over the terms of the coproduct does not change
when the two factors are exchanged with the Koszul sign. -/
theorem comul_comm (c : GSym 𝒲) (Ψ Ψ' : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] X)
    (h : ∀ i j, ∀ a ∈ gr 𝒲 i, ∀ b ∈ gr 𝒲 j, Ψ' a b = (i * j).negOnePow • Ψ b a) :
    TensorProduct.lift Ψ' (comul c) = TensorProduct.lift Ψ (comul c) := by
  induction c using GSym.induction generalizing Ψ Ψ' with
  | one => simpa using h 0 0 1 (one_mem_wt _) 1 (one_mem_wt _)
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc Ψ Ψ' h, hc' Ψ Ψ' h]
  | smul r c hc => rw [map_smul, map_smul, map_smul, hc Ψ Ψ' h]
  | mul i x hx c hc =>
    have key : ∀ Φ : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] X, TensorProduct.lift Φ (comul (ι 𝒲 x * c)) =
        TensorProduct.lift (Φ ∘ₗ mulι x + Φ.compl₂ (mulι x) ∘ₗ sg (gr 𝒲) i) (comul c) := by
      intro Φ
      rw [comul_ι_mul, ← LinearMap.comp_apply]
      refine LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ ?_) _
      simp [comulStep_tmul hx]
    rw [key, key]
    refine hc _ _ fun j l a ha b hb ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, mulι_apply,
      sg_apply ha, sg_apply hb, map_units_smul, LinearMap.smul_apply]
    rw [h _ _ _ (ι_mul_mem_gr hx ha) _ hb, h _ _ _ ha _ (ι_mul_mem_gr hx hb), smul_add,
      negOnePow_smul_smul, negOnePow_smul_smul, add_comm]
    congr 2 <;> sign

section Map

variable (p : W →ₗ[k] M) (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i)

/-- The algebra map `GSym 𝒲 → GSym ℳ` induced by a linear map of degree zero. -/
noncomputable def map : GSym 𝒲 →ₐ[k] GSym ℳ :=
  lift (ι ℳ ∘ₗ p) fun i j x hx y hy ↦ ι_mul_ι (hp i x hx) (hp j y hy)

omit [Decomposition 𝒲] [Decomposition ℳ] in
@[simp]
theorem map_ι (x : W) : map p hp (ι 𝒲 x) = ι ℳ (p x) := lift_ι _ _ _

omit [Decomposition 𝒲] [Decomposition ℳ] in
theorem map_ι_mul (x : W) (c : GSym 𝒲) : map p hp (ι 𝒲 x * c) = ι ℳ (p x) * map p hp c := by
  rw [map_mul, map_ι]

variable {p} in
omit [Decomposition ℳ] in
theorem counit_map (c : GSym 𝒲) : counit ℳ (map p hp c) = counit 𝒲 c := by
  refine LinearMap.congr_fun (f := counit ℳ ∘ₗ (map p hp).toLinearMap) (g := counit 𝒲)
    (hom_ext (by simp) fun i x _ c _ ↦ ?_) c
  simp [counit_ι_mul]

variable {p} in
omit [Decomposition ℳ] in
theorem letter_map (c : GSym 𝒲) : letter ℳ (map p hp c) = p (letter 𝒲 c) := by
  refine LinearMap.congr_fun (f := letter ℳ ∘ₗ (map p hp).toLinearMap) (g := p ∘ₗ letter 𝒲)
    (hom_ext (by simp) fun i x _ c _ ↦ ?_) c
  simp [letter_ι_mul, counit_map]

omit [Decomposition 𝒲] [Decomposition ℳ] in
theorem map_mem_wt {Γ : Type*} [AddCommMonoid Γ] (w : ℤ → Γ) {γ : Γ} {c : GSym 𝒲}
    (hc : c ∈ wt 𝒲 w γ) : map p hp c ∈ wt ℳ w γ := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    refine Word.mem_wt w ?_
    induction hl with
    | one => rw [map_one]; exact .one
    | cons hx _ ih => rw [map_mul, map_ι]; exact .cons (hp _ _ hx) ih

theorem map_sg (m : ℤ) (c : GSym 𝒲) : map p hp (sg (gr 𝒲) m c) = sg (gr ℳ) m (map p hp c) := by
  have h : IsHomog (gr 𝒲) (gr ℳ) 0 (map p hp).toLinearMap := fun i c hc ↦ by
    rw [add_zero]; exact map_mem_wt p hp _ hc
  simpa using (h.sg_apply m c).symm

theorem comul_map (c : GSym 𝒲) :
    comul (map p hp c) =
      TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap (comul c) := by
  refine LinearMap.congr_fun (f := comul ∘ₗ (map p hp).toLinearMap) (g := TensorProduct.map
    (map p hp).toLinearMap (map p hp).toLinearMap ∘ₗ comul) (hom_ext (by simp) ?_) c
  intro i x hx c hc
  have h : TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap ∘ₗ comulStep x =
      comulStep (𝒲 := ℳ) (p x) ∘ₗ
        TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by simp [comulStep_tmul hx, comulStep_tmul (hp i x hx), map_sg]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h' hc ⊢
  rw [map_mul, map_ι, comul_ι_mul, comul_ι_mul, hc, h']

/-- The composition `ins f b` is compatible with a map of words, if the two factors are. -/
theorem ins_map {X X' Z Z' : Type*} [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
    [AddCommGroup Z] [Module k Z] [AddCommGroup Z'] [Module k Z'] (e : X →ₗ[k] X')
    (g : Z →ₗ[k] Z') {f : GSym 𝒲 →ₗ[k] X} {b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z} {f' : GSym ℳ →ₗ[k] X'}
    {b' : X' →ₗ[k] GSym ℳ →ₗ[k] Z'} (hf : ∀ c, e (f c) = f' (map p hp c))
    (hb : ∀ x c, g (b x c) = b' (e x) (map p hp c)) (c : GSym 𝒲) :
    g (ins f b c) = ins f' b' (map p hp c) := by
  have h : g ∘ₗ TensorProduct.lift (b ∘ₗ f) = TensorProduct.lift (b' ∘ₗ f') ∘ₗ
      TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap :=
    TensorProduct.ext' fun u v ↦ (hb _ _).trans (congrArg (b' · _) (hf u))
  exact (LinearMap.congr_fun h (comul c)).trans
    (congrArg (TensorProduct.lift (b' ∘ₗ f')) (comul_map p hp c).symm)

/-- If `p` is a strict morphism from `f` to `g`, then the induced map commutes with the
coderivations. -/
theorem map_coder {f : GSym 𝒲 →ₗ[k] W} {g : GSym ℳ →ₗ[k] M}
    (h : ∀ c, p (f c) = g (map p hp c)) (c : GSym 𝒲) :
    map p hp (coder f c) = coder g (map p hp c) := by
  have h' : (map p hp).toLinearMap ∘ₗ TensorProduct.lift (mulι ∘ₗ f) =
      TensorProduct.lift (mulι ∘ₗ g) ∘ₗ
        TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by simp [h]
  have e := LinearMap.congr_fun h' (comul c)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at e
  rw [coder, ins, LinearMap.comp_apply, e, ← comul_map]
  rfl

end Map

/-- The map of words of the identity is the identity. -/
theorem map_id_apply {p : W →ₗ[k] W} (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ 𝒲 i) (hp' : ∀ x, p x = x)
    (c : GSym 𝒲) : map p hp c = c :=
  LinearMap.congr_fun (f := (map p hp).toLinearMap) (g := .id)
    (hom_ext (by simp) fun i x _ c hc ↦ by
      rw [AlgHom.toLinearMap_apply] at hc ⊢
      rw [map_mul, map_ι, hp', hc]
      rfl) c

omit [Decomposition ℳ] in
/-- The map of words of a composition is the composition of the maps of words. -/
theorem map_map {P : Type*} [AddCommGroup P] [Module k P] {𝒰 : ℤ → Submodule k P} {p : W →ₗ[k] M}
    (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i) {p' : M →ₗ[k] P} (hp' : ∀ i, ∀ x ∈ ℳ i, p' x ∈ 𝒰 i)
    (c : GSym 𝒲) :
    map p' hp' (map p hp c) =
      map (p' ∘ₗ p) (fun i x hx ↦ hp' i _ (hp i x hx) : ∀ i, ∀ x ∈ 𝒲 i, (p' ∘ₗ p) x ∈ 𝒰 i) c :=
  LinearMap.congr_fun (f := (map p' hp').toLinearMap ∘ₗ (map p hp).toLinearMap)
    (g := (map (p' ∘ₗ p) _).toLinearMap)
    (hom_ext (by simp) fun i x _ c hc ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply] at hc ⊢
      rw [map_mul, map_ι, map_mul, map_ι, hc, map_mul, map_ι]
      rfl) c

section Arity

theorem sg_mem_ar {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) (m : ℤ) : sg (gr 𝒲) m c ∈ ar 𝒲 n := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [sg_apply (hl.mem_wt fun i : ℤ ↦ i)]
    exact units_smul_mem _ _ (hl.mem_wt _)

omit [Decomposition 𝒲] in
theorem ι_mul_mem_ar {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    ι 𝒲 x * c ∈ ar 𝒲 (n + 1) := by
  rw [add_comm]
  exact mul_mem_wt _ (ι_mem_wt (w := fun _ ↦ 1) hx) hc

/-- The product of an arbitrary letter and a word with `n` letters has `n + 1` letters. -/
theorem ι_mul_mem_ar_succ (x : W) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    ι 𝒲 x * c ∈ ar 𝒲 (n + 1) := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | homogeneous x => exact ι_mul_mem_ar x.2 hc
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy

omit [Decomposition 𝒲] in
theorem eq_counit_smul_one {c : GSym 𝒲} (hc : c ∈ ar 𝒲 0) : c = counit 𝒲 c • 1 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
  | smul r a _ ha => rw [map_smul, smul_assoc, ← ha]
  | mem c h =>
    obtain ⟨l, hl, h0⟩ := h
    cases hl with
    | one => rw [counit_one, one_smul]
    | cons _ _ => simp at h0

/-- To show that a sum over the terms of the coproduct of `c` lies in a submodule, it is enough to
consider pairs of elements whose arities add up to the arity of `c`. -/
theorem lift_comul_mem {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n)
    (Φ : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] X) (S : Submodule k X)
    (h : ∀ i j, i + j = n → ∀ a ∈ ar 𝒲 i, ∀ b ∈ ar 𝒲 j, Φ a b ∈ S) :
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
      have hl : (List.map (fun _ : ℤ ↦ 1) (i :: l)).sum = (List.map (fun _ : ℤ ↦ 1) l).sum + 1 := by
        rw [List.map_cons, List.sum_cons, add_comm]
      refine add_mem (h (j + 1) j' (by rw [hl, ← hj]; ring) _ (ι_mul_mem_ar hx ha) _ hb) ?_
      exact h j (j' + 1) (by rw [hl, ← hj]; ring) _ (sg_mem_ar ha i) _ (ι_mul_mem_ar hx hb)

/-- The map `f` vanishes on all words with at most `n` letters. -/
def VanishLE (n : ℕ) (f : GSym 𝒲 →ₗ[k] X) : Prop := ∀ s ≤ n, ∀ c ∈ ar 𝒲 s, f c = 0

variable (𝒲) in
/-- The span of the words with at most `n` letters. -/
def arLE (n : ℕ) : Submodule k (GSym 𝒲) := ⨆ s : Fin (n + 1), ar 𝒲 s

omit [Decomposition 𝒲] in
theorem ar_le_arLE {s n : ℕ} (h : s ≤ n) : ar 𝒲 s ≤ arLE 𝒲 n :=
  le_iSup (fun s : Fin (n + 1) ↦ ar 𝒲 s) ⟨s, by omega⟩

omit [Decomposition 𝒲] in
theorem VanishLE.apply_eq_zero {n : ℕ} {f : GSym 𝒲 →ₗ[k] X} (hf : VanishLE n f) {c : GSym 𝒲}
    (hc : c ∈ arLE 𝒲 n) : f c = 0 := by
  have : arLE 𝒲 n ≤ LinearMap.ker f := iSup_le fun s c hc ↦ hf s (by omega) c hc
  exact this hc

/-- If `f` vanishes on words with at most `r` letters, then its coderivation lowers the arity by
at least `r`. -/
theorem coder_mem_arLE {r n : ℕ} {f : GSym 𝒲 →ₗ[k] W} (hf : VanishLE r f) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 (n + r)) : coder f c ∈ arLE 𝒲 n := by
  refine lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_
  rw [LinearMap.comp_apply, mulι_apply]
  by_cases hi : i ≤ r
  · rw [hf i hi a ha, map_zero, zero_mul]; exact zero_mem _
  · exact ar_le_arLE (s := j + 1) (by omega) (ι_mul_mem_ar_succ _ hb)

theorem VanishLE.coder {n : ℕ} {f : GSym 𝒲 →ₗ[k] W} (hf : VanishLE n f) :
    VanishLE n (coder f) := fun s hs c hc ↦ by
  refine (Submodule.mem_bot k).1 (lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_)
  rw [LinearMap.comp_apply, hf i (by omega) a ha, map_zero]
  exact zero_mem _

omit [Decomposition ℳ] in
/-- On words of the lowest arity on which `f` does not vanish, the sum of `f c' * E c''` over the
terms of the coproduct is `f`, if `E 1 = 1`. The two cases used for `E` are the identity and
`GSym.expo F`. -/
theorem ins_mulι_compl₂_of_vanishLE {E : GSym 𝒲 →ₗ[k] GSym ℳ} (hE : E 1 = 1) {n : ℕ}
    {f : GSym 𝒲 →ₗ[k] M} (hf : VanishLE n f) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 (n + 1)) :
    ins f ((mulι (𝒲 := ℳ)).compl₂ E) c = ι ℳ (f c) := by
  let Φ : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] GSym ℳ := LinearMap.mk₂ k
    (fun a b ↦ ι ℳ (f (counit 𝒲 b • a))) (fun _ _ _ ↦ by simp) (fun r a b ↦ by simp [smul_comm r])
    (fun _ _ _ ↦ by simp [add_smul]) (fun r a b ↦ by simp [mul_smul])
  have hΦ : TensorProduct.lift Φ (comul c) = ι ℳ (f c) := by
    have e : TensorProduct.lift Φ = ι ℳ ∘ₗ f ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
        LinearMap.lTensor (GSym 𝒲) (counit 𝒲) := TensorProduct.ext' fun a b ↦ by simp [Φ]
    rw [e]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rid_comul]
  rw [← hΦ, ← sub_eq_zero]
  have e : ins f ((mulι (𝒲 := ℳ)).compl₂ E) c - TensorProduct.lift Φ (comul c) =
      TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ E ∘ₗ f - Φ) (comul c) := by
    rw [ins, LinearMap.comp_apply, ← LinearMap.sub_apply]
    exact LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ by simp) _
  rw [e]
  refine (Submodule.mem_bot k).1 (lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_)
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, mulι_apply]
  change ι ℳ (f a) * E b - ι ℳ (f (counit 𝒲 b • a)) = 0
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · conv_lhs => rw [eq_counit_smul_one hb]
    simp [hE]
  · simp [hf i (by omega) a ha]

/-- On words of the lowest arity on which `f` does not vanish, the coderivation is `f`. -/
theorem coder_apply_of_vanishLE {n : ℕ} {f : GSym 𝒲 →ₗ[k] W} (hf : VanishLE n f) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 (n + 1)) : GSym.coder f c = ι 𝒲 (f c) :=
  ins_mulι_compl₂_of_vanishLE (E := .id) rfl hf hc

end Arity

section Glue

/-- Two linear maps agree if they agree on all words with `n` letters, for every `n`. -/
theorem hom_ext_ar {f g : GSym 𝒲 →ₗ[k] X} (h : ∀ n, ∀ c ∈ ar 𝒲 n, f c = g c) : f = g := by
  ext c
  induction c using Decomposition.inductionOn (ar 𝒲) with
  | zero => simp
  | homogeneous x => exact h _ _ x.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A submodule which contains all products of homogeneous letters contains all words. -/
theorem mem_of_word {S : Submodule k (GSym 𝒲)} (h : ∀ l c, Word l c → c ∈ S) (c : GSym 𝒲) :
    c ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).1 <| LinearMap.congr_fun (hom_ext_ar (f := S.mkQ) (g := 0)
    fun n _ hc ↦ (Submodule.Quotient.mk_eq_zero S).2 <|
      (Submodule.span_le.2 fun c ⟨l, hl, _⟩ ↦ h l c hl : ar 𝒲 n ≤ S) hc) c

/-- The map which is `f n` on words with `n` letters. -/
noncomputable def glue (f : ℕ → GSym 𝒲 →ₗ[k] X) : GSym 𝒲 →ₗ[k] X :=
  DirectSum.toModule k ℕ X (fun n ↦ f n ∘ₗ (ar 𝒲 n).subtype) ∘ₗ
    (decomposeLinearEquiv (ar 𝒲)).toLinearMap

theorem glue_apply (f : ℕ → GSym 𝒲 →ₗ[k] X) {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    glue f c = f n c := by
  simp only [glue, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [decompose_of_mem (ar 𝒲) hc, ← lof_eq_of k, toModule_lof]
  rfl

omit [Decomposition 𝒲] in
theorem letter_eq_zero {n : ℕ} (hn : n ≠ 1) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) : letter 𝒲 c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    cases hl with
    | one => simp
    | cons _ hc =>
      cases hc with
      | one => simp at hn
      | cons _ _ => simp [letter_ι_mul]

/-- The extension of an operator `δ` on letters to a derivation of `GSym 𝒲`. -/
noncomputable def der (δ : W →ₗ[k] W) : GSym 𝒲 →ₗ[k] GSym 𝒲 := coder (δ ∘ₗ letter 𝒲)

end Glue

end GSym

open GSym in
omit [Decomposition 𝒲] in
/-- An element of arity one is a letter. -/
theorem eq_ι_letter_of_mem_ar_one {c : GSym 𝒲} (hc : c ∈ ar 𝒲 1) : c = ι 𝒲 (letter 𝒲 c) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ← ha, ← hb]
  | smul r a _ ha => rw [map_smul, map_smul, ← ha]
  | mem c h =>
    obtain ⟨l, hl, hl1⟩ := h
    cases hl with
    | one => simp at hl1
    | cons _ hc =>
      cases hc with
      | one => rw [mul_one, letter_ι]
      | cons _ _ => simp at hl1

end HolFol
