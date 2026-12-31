module

public import HolFol.Der
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The coalgebra map determined by a linear map of degree zero

Let `F : GSym 𝒲 → M` be a linear map of degree zero with `F 1 = 0`. The map
`GSym.expo F : GSym 𝒲 → GSym ℳ` is a map of coalgebras whose part of arity one is `F`
(`GSym.letter_expo`). On a word it is the sum over all partitions of the word into nonempty parts of
the products of the values of `F` on the parts. It is the exponential of `ι ∘ F` for the convolution
product. An `L∞`-morphism is given by such a map which commutes with the coderivations.
-/

@[expose] public section

namespace HolFol

open DirectSum TensorProduct

variable {k : Type*} [CommRing k]
variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {M : Type*} [AddCommGroup M] [Module k M] {ℳ : ℤ → Submodule k M} [Decomposition ℳ]
variable {P : Type*} [AddCommGroup P] [Module k P] {𝒰 : ℤ → Submodule k P} [Decomposition 𝒰]
variable {X : Type*} [AddCommGroup X] [Module k X]

namespace GSym

/-- The letters are primitive. -/
theorem comul_ι_eq (x : W) : comul (ι 𝒲 x) = ι 𝒲 x ⊗ₜ 1 + 1 ⊗ₜ ι 𝒲 x := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | @homogeneous i x =>
    have h := comul_ι_mul (x : W) (1 : GSym 𝒲)
    rw [comul_one, comulStep_tmul x.2, mul_one, sg_one] at h
    exact h

/-- The coproduct is coassociative. -/
theorem comul_coassoc (c : GSym 𝒲) :
    TensorProduct.assoc k _ _ _ (LinearMap.rTensor (GSym 𝒲) comul (comul c)) =
      LinearMap.lTensor (GSym 𝒲) comul (comul c) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
    LinearMap.rTensor (GSym 𝒲) comul ∘ₗ comul) (g := LinearMap.lTensor (GSym 𝒲) comul ∘ₗ comul)
    (hom_ext (by simp) ?_) c
  intro i x hx c hc
  let S : GSym 𝒲 ⊗[k] (GSym 𝒲 ⊗[k] GSym 𝒲) →ₗ[k] GSym 𝒲 ⊗[k] (GSym 𝒲 ⊗[k] GSym 𝒲) :=
    TensorProduct.map (mulι x) .id + TensorProduct.map (sg (gr 𝒲) i) (comulStep x)
  have h₁ : LinearMap.lTensor (GSym 𝒲) comul ∘ₗ comulStep x =
      S ∘ₗ LinearMap.lTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a b ↦ by simp [S, comulStep_tmul hx, comul_ι_mul]
  have h₂ : (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) comul ∘ₗ
      comulStep x = S ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
        LinearMap.rTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a b ↦ by
      have e : ∀ t : GSym 𝒲 ⊗[k] GSym 𝒲,
          TensorProduct.assoc k _ _ _ (comulStep x t ⊗ₜ[k] b) +
            TensorProduct.assoc k _ _ _
              (TensorProduct.map (sg (gr 𝒲) i) (sg (gr 𝒲) i) t ⊗ₜ[k] (ι 𝒲 x * b)) =
          S (TensorProduct.assoc k _ _ _ (t ⊗ₜ[k] b)) := by
        intro t
        induction t using TensorProduct.inductionOn with
        | add t t' ht ht' =>
          simp only [map_add, TensorProduct.add_tmul] at ht ht' ⊢
          rw [← ht, ← ht']
          abel
        | tmul u v =>
          simp only [S, comulStep_tmul hx, TensorProduct.add_tmul, map_add,
            TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.add_apply, mulι_apply,
            LinearMap.id_apply, TensorProduct.tmul_add, add_assoc]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        comulStep_tmul hx, map_add, comul_ι_mul, comul_sg_eq_map]
      exact e _
  have h₁' := LinearMap.congr_fun h₁ (comul c)
  have h₂' := LinearMap.congr_fun h₂ (comul c)
  simp only [LinearMap.comp_apply] at h₁' h₂' hc ⊢
  rw [comul_ι_mul, h₁', h₂', hc]

/-- The map `coder q` is a coderivation: it satisfies the co-Leibniz rule with Koszul signs. -/
theorem comul_coder {m : ℤ} {q : GSym 𝒲 →ₗ[k] W} (hq : IsHomog (gr 𝒲) 𝒲 m q) (c : GSym 𝒲) :
    comul (coder q c) =
      TensorProduct.map (coder q) .id (comul c) +
        TensorProduct.map (sg (gr 𝒲) m) (coder q) (comul c) := by
  induction c using GSym.induction generalizing m q with
  | one => simp [comul_ι_eq]
  | add c c' h h' =>
    rw [map_add, map_add, map_add, map_add, map_add, h hq, h' hq]
    abel
  | smul r c h => rw [map_smul, map_smul, map_smul, map_smul, map_smul, h hq, smul_add]
  | mul i x hx c h =>
    have key : (TensorProduct.map (coder q) .id + TensorProduct.map (sg (gr 𝒲) m) (coder q)) ∘ₗ
        comulStep x =
        (TensorProduct.map (coder (curry q x)) .id +
          TensorProduct.map (sg (gr 𝒲) (m + i)) (coder (curry q x))) +
        (m * i).negOnePow • (comulStep x ∘ₗ
          (TensorProduct.map (coder q) .id + TensorProduct.map (sg (gr 𝒲) m) (coder q))) :=
      TensorProduct.ext' fun a b ↦ by
        have e : coder q (sg (gr 𝒲) i a) = (m * i).negOnePow • sg (gr 𝒲) i (coder q a) := by
          rw [(isHomog_coder hq).sg_apply, negOnePow_smul_smul, negOnePow_congr (b := 0) (by
            rw [sub_zero, mul_comm m i]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul]
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          comulStep_tmul hx, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
          coder_ι_mul hq hx, sg_ι_mul hx, sg_sg, e, TensorProduct.add_tmul, TensorProduct.tmul_add,
          add_comm m i]
        rcases Int.units_eq_one_or (m * i).negOnePow with h | h <;>
          simp only [h, one_smul, Units.neg_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
            neg_add] <;> abel
    have key' := LinearMap.congr_fun key (comul c)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at key'
    rw [coder_ι_mul hq hx, map_add, map_units_smul, comul_ι_mul, comul_ι_mul, key', h hq,
      h (isHomog_curry hq hx)]

/-- The convolution product `∑ f c' * g c''` of two linear maps with values in `GSym ℳ`. -/
noncomputable def conv (f g : GSym 𝒲 →ₗ[k] GSym ℳ) : GSym 𝒲 →ₗ[k] GSym ℳ :=
  LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f g ∘ₗ comul

/-- The convolution powers. -/
noncomputable def convPow (f : GSym 𝒲 →ₗ[k] GSym ℳ) : ℕ → GSym 𝒲 →ₗ[k] GSym ℳ
  | 0 => (Algebra.linearMap k (GSym ℳ)) ∘ₗ counit 𝒲
  | j + 1 => conv f (convPow f j)

section Tools

/-- Graded cocommutativity for linear maps on the tensor product. -/
theorem comul_swap_tensor (c : GSym 𝒲) {K K' : GSym 𝒲 ⊗[k] GSym 𝒲 →ₗ[k] X}
    (h : ∀ i j, ∀ a ∈ gr 𝒲 i, ∀ b ∈ gr 𝒲 j, K' (a ⊗ₜ b) = (i * j).negOnePow • K (b ⊗ₜ a)) :
    K' (comul c) = K (comul c) := by
  have h' := comul_comm c (TensorProduct.curry K) (TensorProduct.curry K') h
  have e : ∀ K : GSym 𝒲 ⊗[k] GSym 𝒲 →ₗ[k] X, TensorProduct.lift (TensorProduct.curry K) = K :=
    fun K ↦ TensorProduct.ext' fun a b ↦ rfl
  rwa [e, e] at h'

/-- Two linear maps on the tensor product agree on `comul c` if they agree on the pairs of elements
whose arities add up to the arity of `c`. -/
theorem comul_congr_of_arity {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n)
    {K K' : GSym 𝒲 ⊗[k] GSym 𝒲 →ₗ[k] X}
    (h : ∀ i j, i + j = n → ∀ a ∈ ar 𝒲 i, ∀ b ∈ ar 𝒲 j, K (a ⊗ₜ b) = K' (a ⊗ₜ b)) :
    K (comul c) = K' (comul c) := by
  have h' := lift_comul_mem hc (TensorProduct.curry (K - K')) ⊥ fun i j hij a ha b hb ↦ by
    rw [Submodule.mem_bot, TensorProduct.curry_apply, LinearMap.sub_apply, h i j hij a ha b hb,
      sub_self]
  have e : TensorProduct.lift (TensorProduct.curry (K - K')) = K - K' :=
    TensorProduct.ext' fun a b ↦ rfl
  rwa [e, Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h'

/-- Two linear maps agree if they agree on `1` and agree on `x c` whenever they agree on all words
which are not longer than `c`. -/
theorem hom_ext_of_shorter {f g : GSym 𝒲 →ₗ[k] X} (one : f 1 = g 1)
    (mul : ∀ n i, ∀ x ∈ 𝒲 i, ∀ c ∈ ar 𝒲 n, (∀ s ≤ n, ∀ b ∈ ar 𝒲 s, f b = g b) →
      f (ι 𝒲 x * c) = g (ι 𝒲 x * c)) : f = g := by
  refine hom_ext_ar fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    induction hc using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, map_smul, ha]
    | mem c h =>
      obtain ⟨l, hl, rfl⟩ := h
      cases hl with
      | one => exact one
      | @cons i x hx l c hc =>
        refine mul _ i x hx c (hc.mem_wt fun _ ↦ 1) fun s hs b hb ↦ ih s ?_ b hb
        rw [List.map_cons, List.sum_cons]
        omega

end Tools

section Conv

variable (f g h : GSym 𝒲 →ₗ[k] GSym ℳ)

omit [Decomposition ℳ] in
theorem conv_apply (c : GSym 𝒲) :
    conv f g c = LinearMap.mul' k (GSym ℳ) (TensorProduct.map f g (comul c)) := rfl

omit [Decomposition ℳ] in
theorem conv_add_right : conv f (g + h) = conv f g + conv f h := by
  ext c
  simp only [conv_apply, TensorProduct.map_add_right, LinearMap.add_apply, map_add]

omit [Decomposition ℳ] in
theorem conv_smul_right (r : k) : conv f (r • g) = r • conv f g := by
  ext c
  simp only [conv_apply, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]

omit [Decomposition ℳ] in
@[simp]
theorem conv_zero_right : conv f (0 : GSym 𝒲 →ₗ[k] GSym ℳ) = 0 := by
  ext c
  simp only [conv_apply, TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]

omit [Decomposition ℳ] in
theorem conv_sum_right {α : Type*} (s : Finset α) (g : α → GSym 𝒲 →ₗ[k] GSym ℳ) :
    conv f (∑ j ∈ s, g j) = ∑ j ∈ s, conv f (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conv_add_right, ih]

omit [Decomposition ℳ] in
theorem conv_assoc : conv (conv f g) h = conv f (conv g h) := by
  ext c
  have e₁ : LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map (conv f g) h =
      (LinearMap.mul' k (GSym ℳ) ∘ₗ
        TensorProduct.map f (LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map g h)) ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, conv_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.mul'_apply]
      generalize comul a = t
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => simp only [map_add, add_mul, TensorProduct.add_tmul, ht, ht']
      | tmul u v => simp [mul_assoc]
  have e₂ : LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (conv g h) =
      (LinearMap.mul' k (GSym ℳ) ∘ₗ
        TensorProduct.map f (LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map g h)) ∘ₗ
        LinearMap.lTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a b ↦ by simp [conv_apply]
  have e₁' := LinearMap.congr_fun e₁ (comul c)
  have e₂' := LinearMap.congr_fun e₂ (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comul_coassoc] at e₁' e₂'
  rw [conv_apply, conv_apply, e₁', e₂']

variable {f g}

omit [Decomposition ℳ] in
/-- Convolution with a map `f` of degree zero is graded commutative. -/
theorem conv_sg_comm (hf : IsHomog (gr 𝒲) (gr ℳ) 0 f) {i : ℤ} (hg : IsHomog (gr 𝒲) (gr ℳ) i g) :
    conv (f ∘ₗ sg (gr 𝒲) i) g = conv g f := by
  ext c
  refine comul_swap_tensor (K := LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map g f)
    (K' := LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map (f ∘ₗ sg (gr 𝒲) i) g) c
    fun j l a ha b hb ↦ ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, sg_apply ha,
    map_units_smul, smul_mul_assoc]
  rw [gr_mul_comm (hf _ _ ha) (hg _ _ hb), negOnePow_smul_smul]
  congr 1
  sign

omit [Decomposition ℳ] in
/-- The Leibniz rule for the composition of a convolution product with a coderivation or with the
multiplication by a letter. -/
theorem conv_comp {i : ℤ} {T : GSym 𝒲 →ₗ[k] GSym 𝒲}
    (hT : ∀ c, comul (T c) = TensorProduct.map T .id (comul c) +
      TensorProduct.map (sg (gr 𝒲) i) T (comul c)) (f g : GSym 𝒲 →ₗ[k] GSym ℳ) :
    conv f g ∘ₗ T = conv (f ∘ₗ T) g + conv (f ∘ₗ sg (gr 𝒲) i) (g ∘ₗ T) := by
  ext c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, conv_apply, hT, map_add,
    TensorProduct.map_map, LinearMap.comp_id]

omit [Decomposition ℳ] in
/-- The derivative of a convolution power. -/
theorem convPow_comp (hf : IsHomog (gr 𝒲) (gr ℳ) 0 f) {i : ℤ} {T : GSym 𝒲 →ₗ[k] GSym 𝒲}
    (hTi : IsHomog (gr 𝒲) (gr 𝒲) i T) (hT0 : ∀ c, counit 𝒲 (T c) = 0)
    (hT : ∀ c, comul (T c) = TensorProduct.map T .id (comul c) +
      TensorProduct.map (sg (gr 𝒲) i) T (comul c)) (j : ℕ) :
    convPow f (j + 1) ∘ₗ T = ((j + 1 : ℕ) : k) • conv (f ∘ₗ T) (convPow f j) := by
  have hfT : IsHomog (gr 𝒲) (gr ℳ) i (f ∘ₗ T) := by
    have := hf.comp hTi
    rwa [add_zero] at this
  induction j with
  | zero =>
    have e : convPow f 0 ∘ₗ T = 0 := by
      ext c
      simp [convPow, hT0]
    change conv f (convPow f 0) ∘ₗ T = _
    rw [conv_comp hT, e, conv_zero_right]
    simp
  | succ j ih =>
    rw [convPow, conv_comp hT, ih, conv_smul_right, ← conv_assoc, conv_sg_comm hf hfT, conv_assoc]
    change conv (f ∘ₗ T) (convPow f (j + 1)) + ((j + 1 : ℕ) : k) • conv (f ∘ₗ T) (convPow f (j + 1))
      = _
    rw [Nat.cast_succ (j + 1), add_smul, one_smul, add_comm]

omit [Decomposition ℳ] in
theorem convPow_eq_zero (hf : f 1 = 0) {n j : ℕ} (hj : n < j) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    convPow f j c = 0 := by
  induction j generalizing n c with
  | zero => omega
  | succ j ih =>
    refine comul_congr_of_arity
      (K := LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (convPow f j))
      (K' := 0) hc fun i l hil a ha b hb ↦ ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.zero_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [eq_counit_smul_one ha, map_smul, hf, smul_zero, zero_mul]
    · rw [ih (by omega) hb, mul_zero]

omit [Decomposition ℳ] in
theorem isHomog_convPow (hf : IsHomog (gr 𝒲) (gr ℳ) 0 f) (j : ℕ) :
    IsHomog (gr 𝒲) (gr ℳ) 0 (convPow f j) := by
  induction j with
  | zero =>
    intro i c hc
    induction hc using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | mem c h =>
      obtain ⟨l, hl, rfl⟩ := h
      cases hl with
      | one => simpa [convPow] using one_mem_wt (𝒲 := ℳ) fun i : ℤ ↦ i
      | cons hx hc => simp [convPow]
  | succ j ih =>
    intro i c hc
    have h := lift_comul_mem_gr hc
      (TensorProduct.curry (LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (convPow f j)))
      (gr ℳ (i + 0)) fun j l hjl a ha b hb ↦ by
        have := mul_mem_wt _ (hf _ _ ha) (ih _ _ hb)
        rwa [show j + 0 + (l + 0) = i + 0 by rw [← hjl]; ring] at this
    have e : TensorProduct.lift (TensorProduct.curry
        (LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (convPow f j))) =
        LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (convPow f j) :=
      TensorProduct.ext' fun a b ↦ rfl
    rwa [e] at h

omit [Decomposition ℳ] in
theorem conv_add_left (f f' g : GSym 𝒲 →ₗ[k] GSym ℳ) :
    conv (f + f') g = conv f g + conv f' g := by
  ext c
  simp only [conv_apply, TensorProduct.map_add_left, LinearMap.add_apply, map_add]

omit [Decomposition ℳ] in
theorem ins_mulι_compl₂ (f : GSym 𝒲 →ₗ[k] M) (g : GSym 𝒲 →ₗ[k] GSym ℳ) (c : GSym 𝒲) :
    ins f ((mulι (𝒲 := ℳ)).compl₂ g) c = conv (ι ℳ ∘ₗ f) g c := by
  have e : TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ g ∘ₗ f) =
      LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map (ι ℳ ∘ₗ f) g :=
    TensorProduct.ext' fun a b ↦ rfl
  exact LinearMap.congr_fun e (comul c)

/-- A linear map `Z` for which `Z (x c)` is the sum of `B (F (x c')) (Z c'')` is determined by its
value at `1`. -/
theorem ins_curry_unique (F : GSym 𝒲 →ₗ[k] M) (B : M →ₗ[k] X →ₗ[k] X) {Z Z' : GSym 𝒲 →ₗ[k] X}
    (one : Z 1 = Z' 1)
    (h : ∀ i, ∀ x ∈ 𝒲 i, ∀ c, Z (ι 𝒲 x * c) = ins (curry F x) (B.compl₂ Z) c)
    (h' : ∀ i, ∀ x ∈ 𝒲 i, ∀ c, Z' (ι 𝒲 x * c) = ins (curry F x) (B.compl₂ Z') c) : Z = Z' :=
  hom_ext_of_shorter one fun n i x hx c hc ih ↦ by
    rw [h i x hx, h' i x hx]
    refine comul_congr_of_arity (K := TensorProduct.lift (B.compl₂ Z ∘ₗ curry F x))
      (K' := TensorProduct.lift (B.compl₂ Z' ∘ₗ curry F x)) hc fun j l hjl a _ b hb ↦ ?_
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.compl₂_apply]
    rw [ih l (by omega) b hb]

omit [Decomposition 𝒲] in
theorem arLE_le_arLE_succ (n : ℕ) : arLE 𝒲 n ≤ arLE 𝒲 (n + 1) :=
  iSup_le fun s ↦ ar_le_arLE (by omega)

end Conv

variable [Algebra ℚ k]

/-- The map of coalgebras whose part of arity one is `F`, where `F` has degree zero and `F 1 = 0`.
On words with `n` letters it is the sum of the first `n + 1` terms of the exponential series. -/
noncomputable def expo (F : GSym 𝒲 →ₗ[k] M) : GSym 𝒲 →ₗ[k] GSym ℳ :=
  glue fun n ↦ ∑ j ∈ Finset.range (n + 1),
    algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j

variable {F G : GSym 𝒲 →ₗ[k] M}

section Series

omit [Decomposition ℳ] in
/-- On words with `n` letters `expo F` is the sum of the first `N` terms of the exponential series,
for every `N > n`. -/
theorem expo_apply_of_mem (hF1 : F 1 = 0) {n N : ℕ} (hn : n < N) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    expo (ℳ := ℳ) F c = ∑ j ∈ Finset.range N,
      algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j c := by
  have hf : (ι ℳ ∘ₗ F) 1 = 0 := by simp [hF1]
  rw [expo, glue_apply _ hc, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 hn) fun j _ hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [convPow_eq_zero hf (by omega) hc, smul_zero]

omit [Decomposition ℳ] in
theorem expo_apply_of_mem_arLE (hF1 : F 1 = 0) {n N : ℕ} (hn : n < N) {c : GSym 𝒲}
    (hc : c ∈ arLE 𝒲 n) :
    expo (ℳ := ℳ) F c = ∑ j ∈ Finset.range N,
      algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j c := by
  refine arLE_induction (P := fun c ↦ expo (ℳ := ℳ) F c = ∑ j ∈ Finset.range N,
      algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j c) (by simp) ?_ ?_ hc
  · intro a b ha hb
    simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
  · exact fun s hs c hc ↦ expo_apply_of_mem hF1 (by omega) hc

omit [Algebra ℚ k] [Decomposition 𝒲] [Decomposition ℳ] in
theorem isHomog_ι_comp (hF : IsHomog (gr 𝒲) ℳ 0 F) : IsHomog (gr 𝒲) (gr ℳ) 0 (ι ℳ ∘ₗ F) :=
  fun i c hc ↦ ι_mem_gr (hF i c hc)

omit [Decomposition ℳ] in
/-- The exponential series and an operator `T` which satisfies the co-Leibniz rule. The two cases
used are the multiplication by a letter and a coderivation. -/
theorem expo_comp_apply (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) {i : ℤ}
    {T : GSym 𝒲 →ₗ[k] GSym 𝒲} (hTi : IsHomog (gr 𝒲) (gr 𝒲) i T) (hT0 : ∀ c, counit 𝒲 (T c) = 0)
    (hT : ∀ c, comul (T c) = TensorProduct.map T .id (comul c) +
      TensorProduct.map (sg (gr 𝒲) i) T (comul c))
    (har : ∀ n, ∀ c ∈ ar 𝒲 n, T c ∈ arLE 𝒲 (n + 1)) (c : GSym 𝒲) :
    expo (ℳ := ℳ) F (T c) = conv (ι ℳ ∘ₗ F ∘ₗ T) (expo F) c := by
  refine LinearMap.congr_fun (f := expo F ∘ₗ T) (g := conv (ι ℳ ∘ₗ F ∘ₗ T) (expo F))
    (hom_ext_ar fun n c hc ↦ ?_) c
  have e : conv (ι ℳ ∘ₗ F ∘ₗ T) (expo F) c = conv (ι ℳ ∘ₗ F ∘ₗ T)
      (∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j) c := by
    refine comul_congr_of_arity (K := LinearMap.mul' k (GSym ℳ) ∘ₗ
      TensorProduct.map (ι ℳ ∘ₗ F ∘ₗ T) (expo F)) (K' := LinearMap.mul' k (GSym ℳ) ∘ₗ
      TensorProduct.map (ι ℳ ∘ₗ F ∘ₗ T) (∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ k (1 / (j.factorial : ℚ)) • convPow (ι ℳ ∘ₗ F) j)) hc
      fun i l hil a ha b hb ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      expo_apply_of_mem hF1 (show l < n + 1 by omega) hb, LinearMap.sum_apply]
    rfl
  have h0 : convPow (ι ℳ ∘ₗ F) 0 (T c) = 0 := by simp [convPow, hT0]
  rw [e, conv_sum_right, LinearMap.sum_apply, LinearMap.comp_apply,
    expo_apply_of_mem_arLE hF1 (Nat.lt_succ_self (n + 1)) (har n c hc), Finset.sum_range_succ', h0,
    smul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := LinearMap.congr_fun (convPow_comp (isHomog_ι_comp hF) hTi hT0 hT j) c
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, conv_smul_right, LinearMap.smul_apply, smul_smul, LinearMap.comp_assoc]
  congr 1
  rw [← map_natCast (algebraMap ℚ k), ← map_mul, Nat.factorial_succ]
  congr 1
  push_cast
  rw [one_div_mul_eq_div, div_mul_cancel_left₀ (Nat.cast_add_one_ne_zero j), one_div]

end Series

omit [Decomposition ℳ] in
@[simp]
theorem expo_one (hF : F 1 = 0) : expo (ℳ := ℳ) F 1 = 1 := by
  rw [expo_apply_of_mem hF Nat.zero_lt_one (one_mem_wt _)]
  simp [convPow]

omit [Decomposition ℳ] in
/-- The value of `expo F` at `x c` is the sum over the part of the word which contains `x`. -/
theorem expo_ι_mul (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (x : W) (c : GSym 𝒲) :
    expo (ℳ := ℳ) F (ι 𝒲 x * c) = ins (curry F x) ((mulι (𝒲 := ℳ)).compl₂ (expo F)) c := by
  rw [ins_mulι_compl₂]
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp [conv_apply]
  | add x y hx hy =>
    rw [map_add, add_mul, map_add, hx, hy, map_add, LinearMap.comp_add, conv_add_left]
    rfl
  | @homogeneous i x =>
    refine expo_comp_apply hF hF1 (T := mulι (x : W)) (i := i) ?_ (fun c ↦ counit_ι_mul _ c) ?_ ?_ c
    · intro j c hc
      rw [add_comm]
      exact ι_mul_mem_gr x.2 hc
    · intro c
      rw [mulι_apply, comul_ι_mul, ← LinearMap.add_apply]
      exact LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ by simp [comulStep_tmul x.2]) _
    · exact fun n c hc ↦ ar_le_arLE le_rfl (ι_mul_mem_ar x.2 hc)

omit [Decomposition ℳ] in
/-- The coalgebra map of `F` on one letter. -/
theorem expo_ι (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (x : W) :
    expo (ℳ := ℳ) F (ι 𝒲 x) = ι ℳ (F (ι 𝒲 x)) := by
  have h := expo_ι_mul hF hF1 x 1
  rwa [mul_one, ins_one, curry_apply, mul_one, LinearMap.compl₂_apply, expo_one hF1, mulι_apply,
    mul_one] at h

omit [Decomposition ℳ] in
theorem isHomog_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) :
    IsHomog (gr 𝒲) (gr ℳ) 0 (expo (ℳ := ℳ) F) := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [expo_apply_of_mem hF1 (Nat.lt_succ_self _) (hl.mem_wt fun _ ↦ 1)]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _
      (isHomog_convPow (isHomog_ι_comp hF) j _ _ (hl.mem_wt _))

omit [Decomposition ℳ] in
theorem counit_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (c : GSym 𝒲) :
    counit ℳ (expo F c) = counit 𝒲 c := by
  refine LinearMap.congr_fun (f := counit ℳ ∘ₗ expo F) (hom_ext (by simp [hF1]) ?_) c
  intro i x _ c _
  have e : counit ℳ ∘ₗ TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) = 0 :=
    TensorProduct.ext' fun a b ↦ by simp
  rw [LinearMap.comp_apply, expo_ι_mul hF hF1, counit_ι_mul]
  exact LinearMap.congr_fun e (comul c)

omit [Decomposition ℳ] in
@[simp]
theorem letter_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (c : GSym 𝒲) :
    letter ℳ (expo F c) = F c := by
  refine LinearMap.congr_fun (f := letter ℳ ∘ₗ expo F) (hom_ext (by simp [hF1]) ?_) c
  intro i x _ c _
  have e : letter ℳ ∘ₗ TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) =
      curry F x ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [letter_ι_mul, counit_expo hF hF1]
  have e' := LinearMap.congr_fun e (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rid_comul] at e'
  rw [LinearMap.comp_apply, expo_ι_mul hF hF1]
  exact e'

/-- The map `expo F ⊗ expo F` on the coproduct satisfies the same recursion as the coproduct of
`expo F`. -/
theorem map_expo_comul_ι_mul (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) {i : ℤ} {x : W}
    (hx : x ∈ 𝒲 i) (c : GSym 𝒲) :
    TensorProduct.map (expo F) (expo F) (comul (ι 𝒲 x * c)) =
      ins (curry F x)
        ((comulStep (𝒲 := ℳ)).compl₂ (TensorProduct.map (expo F) (expo F) ∘ₗ comul)) c := by
  have hg : IsHomog (gr 𝒲) ℳ i (curry F x) := by simpa using isHomog_curry hF hx
  have he := isHomog_expo hF hF1
  have hs : ∀ a, expo F (sg (gr 𝒲) i a) = sg (gr ℳ) i (expo F a) := fun a ↦ by
    simpa using (he.sg_apply i a).symm
  have hu : ∀ (u : ℤˣ) (y z : GSym ℳ), (u • y) ⊗ₜ[k] z = u • (y ⊗ₜ[k] z) := fun u y z ↦
    map_units_smul ((TensorProduct.mk k (GSym ℳ) (GSym ℳ)).flip z) u y
  let N : GSym 𝒲 ⊗[k] GSym 𝒲 →ₗ[k] GSym ℳ :=
    LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map (ι ℳ ∘ₗ curry F x) (expo F)
  have hN : ∀ a, expo F (ι 𝒲 x * a) = N (comul a) := fun a ↦ by
    rw [expo_ι_mul hF hF1, ins_mulι_compl₂]; rfl
  let A₁ : GSym 𝒲 ⊗[k] (GSym 𝒲 ⊗[k] GSym 𝒲) →ₗ[k] GSym ℳ ⊗[k] GSym ℳ :=
    TensorProduct.map N (expo F) ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap
  let A₂ : GSym 𝒲 ⊗[k] (GSym 𝒲 ⊗[k] GSym 𝒲) →ₗ[k] GSym ℳ ⊗[k] GSym ℳ :=
    TensorProduct.map (sg (gr ℳ) i ∘ₗ expo F) N
  let L : GSym 𝒲 ⊗[k] (GSym 𝒲 ⊗[k] GSym 𝒲) →ₗ[k] GSym ℳ ⊗[k] GSym ℳ :=
    TensorProduct.lift ((comulStep (𝒲 := ℳ) ∘ₗ curry F x).compl₂
      (TensorProduct.map (expo F) (expo F)))
  have h₁ : TensorProduct.map (expo F) (expo F) ∘ₗ comulStep x =
      A₁ ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) comul +
        A₂ ∘ₗ LinearMap.lTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a b ↦ by
      simp only [A₁, A₂, LinearMap.comp_apply, LinearMap.add_apply, comulStep_tmul hx, map_add,
        TensorProduct.map_tmul, hN, hs, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h₂ : L ∘ₗ LinearMap.lTensor (GSym 𝒲) comul = TensorProduct.lift
      ((comulStep (𝒲 := ℳ)).compl₂ (TensorProduct.map (expo F) (expo F) ∘ₗ comul) ∘ₗ curry F x) :=
    TensorProduct.ext' fun a b ↦ rfl
  have h₃ : (L - A₁) ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
      LinearMap.rTensor (GSym 𝒲) comul =
      A₂ ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) comul :=
    TensorProduct.ext' fun a d ↦ by
      refine comul_swap_tensor a
        (K := A₂ ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          (TensorProduct.mk k (GSym 𝒲 ⊗[k] GSym 𝒲) (GSym 𝒲)).flip d)
        (K' := (L - A₁) ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          (TensorProduct.mk k (GSym 𝒲 ⊗[k] GSym 𝒲) (GSym 𝒲)).flip d) fun j l a ha b hb ↦ ?_
      have hbe := he l b hb
      have hae := hg j a ha
      simp only [L, A₁, A₂, N, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        TensorProduct.map_tmul, comulStep_tmul hae, LinearMap.mul'_apply, sg_apply hbe,
        add_sub_cancel_left]
      rw [hu, hu, negOnePow_smul_smul]
      congr 1
      sign
  have h₁' := LinearMap.congr_fun h₁ (comul c)
  have h₂' := LinearMap.congr_fun h₂ (comul c)
  have h₃' := LinearMap.congr_fun h₃ (comul c)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearEquiv.coe_toLinearMap, comul_coassoc] at h₁' h₂' h₃'
  rw [comul_ι_mul, h₁', ← h₃', add_sub_cancel, h₂']
  rfl

/-- The map `expo F` is a map of coalgebras. -/
theorem comul_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (c : GSym 𝒲) :
    comul (expo (ℳ := ℳ) F c) = TensorProduct.map (expo F) (expo F) (comul c) := by
  refine LinearMap.congr_fun (f := comul ∘ₗ expo (ℳ := ℳ) F)
    (g := TensorProduct.map (expo F) (expo F) ∘ₗ comul)
    (ins_curry_unique F (comulStep (𝒲 := ℳ)) (by simp [hF1]) ?_
      fun i x hx c ↦ map_expo_comul_ι_mul hF hF1 hx c) c
  intro i x _ c
  have e : comul ∘ₗ TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) =
      TensorProduct.lift ((comulStep (𝒲 := ℳ)).compl₂ (comul ∘ₗ expo F) ∘ₗ curry F x) :=
    TensorProduct.ext' fun a b ↦ by simp [comul_ι_mul]
  rw [LinearMap.comp_apply, expo_ι_mul hF hF1]
  exact LinearMap.congr_fun e (comul c)

omit [Decomposition ℳ] in
/-- The composition of `expo F` with a coderivation of the source. -/
theorem expo_coder (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) {q : GSym 𝒲 →ₗ[k] W}
    (hq : IsHomog (gr 𝒲) 𝒲 1 q) (hq1 : q 1 = 0) (c : GSym 𝒲) :
    expo (ℳ := ℳ) F (coder q c) = ins (F ∘ₗ coder q) ((mulι (𝒲 := ℳ)).compl₂ (expo F)) c := by
  rw [ins_mulι_compl₂]
  refine expo_comp_apply hF hF1 (isHomog_coder hq) (fun c ↦ ?_) (comul_coder hq)
    (fun n c hc ↦ arLE_le_arLE_succ n (coder_mem_arLE_self hq1 hc)) c
  have e : counit 𝒲 ∘ₗ TensorProduct.lift (mulι (𝒲 := 𝒲) ∘ₗ q) = 0 :=
    TensorProduct.ext' fun a b ↦ by simp
  exact LinearMap.congr_fun e (comul c)

/-- The composition of a coderivation of the target with `expo F`. -/
theorem coder_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (q : GSym ℳ →ₗ[k] M)
    (c : GSym 𝒲) :
    coder q (expo F c) = ins (q ∘ₗ expo F) ((mulι (𝒲 := ℳ)).compl₂ (expo F)) c := by
  have e : TensorProduct.lift (mulι (𝒲 := ℳ) ∘ₗ q) ∘ₗ TensorProduct.map (expo F) (expo F) =
      TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ q ∘ₗ expo F) :=
    TensorProduct.ext' fun a b ↦ rfl
  rw [coder, ins, LinearMap.comp_apply, comul_expo hF hF1]
  exact LinearMap.congr_fun e (comul c)

omit [Decomposition ℳ] in
/-- The change of `expo F` in the lowest arity in which `F` is changed. -/
theorem expo_add_apply (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (hG : IsHomog (gr 𝒲) ℳ 0 G)
    {n : ℕ} (hG' : VanishLE n G) {r : ℕ} (hr : r ≤ n + 1) {c : GSym 𝒲} (hc : c ∈ ar 𝒲 r) :
    expo (ℳ := ℳ) (F + G) c = expo F c + ι ℳ (G c) := by
  have hG1 : G 1 = 0 := hG' 0 (Nat.zero_le n) 1 (one_mem_wt _)
  have hFG1 : (F + G) 1 = 0 := by rw [LinearMap.add_apply, hF1, hG1, add_zero]
  induction r using Nat.strong_induction_on generalizing c with
  | _ r ih =>
    induction hc using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]; abel
    | smul r a _ ha => rw [map_smul, map_smul, map_smul, map_smul, ha, smul_add]
    | mem c h =>
      obtain ⟨l, hl, rfl⟩ := h
      cases hl with
      | one => rw [expo_one hFG1, expo_one hF1, hG1, map_zero, add_zero]
      | @cons i x hx l c hc =>
        rw [List.map_cons, List.sum_cons] at hr ih
        rw [expo_ι_mul (hF.add hG) hFG1, expo_ι_mul hF hF1]
        have e := comul_congr_of_arity (hc.mem_wt fun _ ↦ 1)
          (K := TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo (F + G)) ∘ₗ curry (F + G) x))
          (K' := TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) +
            ι ℳ ∘ₗ curry G x ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
              LinearMap.lTensor (GSym 𝒲) (counit 𝒲)) fun j s hjs a ha b hb ↦ by
            have hb' := ih s (by omega) (by omega) hb
            rw [hG' s (by omega) b hb, map_zero, add_zero] at hb'
            have hab : ι ℳ (G (ι 𝒲 x * a)) * expo F b =
                ι ℳ (G (ι 𝒲 x * (counit 𝒲 b • a))) := by
              rcases Nat.eq_zero_or_pos s with rfl | hs
              · conv_lhs => rw [eq_counit_smul_one hb]
                simp [expo_one hF1]
              · have h0 := hG' (j + 1) (by omega) _ (ι_mul_mem_ar hx ha)
                rw [mul_smul_comm, map_smul, h0]
                simp
            simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.compl₂_apply,
              LinearMap.add_apply, curry_apply, mulι_apply, map_add, hb', hab,
              LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          rid_comul] at e
        exact e

omit [Decomposition ℳ] [Decomposition 𝒰] in
/-- Composition with a linear map of degree zero of the targets. -/
theorem map_expo (hF : IsHomog (gr 𝒲) ℳ 0 F) (hF1 : F 1 = 0) (p : M →ₗ[k] P)
    (hp : ∀ i, ∀ x ∈ ℳ i, p x ∈ 𝒰 i) (c : GSym 𝒲) :
    map p hp (expo F c) = expo (ℳ := 𝒰) (p ∘ₗ F) c := by
  have hpF : IsHomog (gr 𝒲) 𝒰 0 (p ∘ₗ F) := fun i c hc ↦ hp _ _ (hF i c hc)
  have hpF1 : (p ∘ₗ F) 1 = 0 := by rw [LinearMap.comp_apply, hF1, map_zero]
  refine LinearMap.congr_fun (f := (map p hp).toLinearMap ∘ₗ expo F)
    (ins_curry_unique F (mulι (𝒲 := 𝒰) ∘ₗ p) (by simp [hF1]) ?_ ?_) c
  · intro i x _ c
    have e : (map p hp).toLinearMap ∘ₗ
        TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo F) ∘ₗ curry F x) =
        TensorProduct.lift ((mulι (𝒲 := 𝒰) ∘ₗ p).compl₂ ((map p hp).toLinearMap ∘ₗ expo F) ∘ₗ
          curry F x) := TensorProduct.ext' fun a b ↦ by simp
    rw [LinearMap.comp_apply, expo_ι_mul hF hF1]
    exact LinearMap.congr_fun e (comul c)
  · intro i x _ c
    have e : TensorProduct.lift ((mulι (𝒲 := 𝒰)).compl₂ (expo (p ∘ₗ F)) ∘ₗ curry (p ∘ₗ F) x) =
        TensorProduct.lift ((mulι (𝒲 := 𝒰) ∘ₗ p).compl₂ (expo (p ∘ₗ F)) ∘ₗ curry F x) :=
      TensorProduct.ext' fun a b ↦ rfl
    rw [expo_ι_mul hpF hpF1]
    exact LinearMap.congr_fun e (comul c)

omit [Algebra ℚ k] [Decomposition 𝒰] in
/-- The convolution powers are natural for the maps of words of linear maps of degree zero. -/
theorem convPow_map {p : W →ₗ[k] M} (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i) (f : GSym ℳ →ₗ[k] GSym 𝒰)
    (j : ℕ) (c : GSym 𝒲) :
    convPow f j (map p hp c) = convPow (f ∘ₗ (map p hp).toLinearMap) j c := by
  induction j generalizing c with
  | zero => exact congrArg (algebraMap k (GSym 𝒰)) (counit_map hp c)
  | succ j ih =>
    have h : TensorProduct.map f (convPow f j) ∘ₗ
        TensorProduct.map (map p hp).toLinearMap (map p hp).toLinearMap =
          TensorProduct.map (f ∘ₗ (map p hp).toLinearMap)
            (convPow (f ∘ₗ (map p hp).toLinearMap) j) := TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, ih]
    change LinearMap.mul' k (GSym 𝒰) (TensorProduct.map f (convPow f j) (comul (map p hp c))) =
      LinearMap.mul' k (GSym 𝒰) (TensorProduct.map (f ∘ₗ (map p hp).toLinearMap)
        (convPow (f ∘ₗ (map p hp).toLinearMap) j) (comul c))
    rw [comul_map, ← h, LinearMap.comp_apply]

omit [Decomposition 𝒰] in
/-- Composition of `expo G` with the map of words induced by a linear map of the source. -/
theorem expo_map {p : W →ₗ[k] M} (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i) (G : GSym ℳ →ₗ[k] P)
    (c : GSym 𝒲) :
    expo (ℳ := 𝒰) G (map p hp c) = expo (ℳ := 𝒰) (G ∘ₗ (map p hp).toLinearMap) c := by
  refine LinearMap.congr_fun (f := expo (ℳ := 𝒰) G ∘ₗ (map p hp).toLinearMap)
    (hom_ext_ar fun n c hc ↦ ?_) c
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, expo, glue_apply _ (map_mem_wt p hp _ hc),
    expo, glue_apply _ hc, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, convPow_map hp]
  rfl

omit [Decomposition ℳ] in
/-- For a linear map `p` of degree zero, extended by zero to words with more than one letter, `expo`
is the induced map of algebras. -/
theorem expo_comp_letter (p : W →ₗ[k] M) (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i) (c : GSym 𝒲) :
    expo (ℳ := ℳ) (p ∘ₗ letter 𝒲) c = map p hp c := by
  have hF : IsHomog (gr 𝒲) ℳ 0 (p ∘ₗ letter 𝒲) := fun i c hc ↦ hp _ _ (isHomog_letter i c hc)
  have hF1 : (p ∘ₗ letter 𝒲) 1 = 0 := by simp
  refine LinearMap.congr_fun (g := (map p hp).toLinearMap) (hom_ext (by simp [hF1]) ?_) c
  intro i x _ c hc
  have e : TensorProduct.lift ((mulι (𝒲 := ℳ)).compl₂ (expo (p ∘ₗ letter 𝒲)) ∘ₗ
      curry (p ∘ₗ letter 𝒲) x) = mulι (p x) ∘ₗ expo (p ∘ₗ letter 𝒲) ∘ₗ
        (TensorProduct.lid k _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a b ↦ by simp [letter_ι_mul]
  have e' := LinearMap.congr_fun e (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lid_comul, mulι_apply] at e'
  rw [AlgHom.toLinearMap_apply] at hc ⊢
  rw [expo_ι_mul hF hF1, map_mul, map_ι, ← hc]
  exact e'

end GSym

end HolFol
