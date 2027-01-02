module

public import HolFol.ChevalleyEilenberg
public import Resolution.Higher.Weights

/-!
# Linear vector fields on graded bundles

Let `A` be the algebra of functions on a space and let `W` be the graded module of sections of a
graded bundle. A derivation `E` of `A` and an operator `θ` of degree zero on `W` with
`θ (a x) = E(a) x + a θ(x)` define a linear vector field on the graded bundle. The functions on the
graded bundle are the multilinear cochains, linear maps from the words in the sections to `A`. The
vector field acts on them by `φ ↦ E ∘ φ - φ ∘ θ`, where `θ` acts on the words by the Leibniz rule
(`linearField`). This formula and the formulas below are defined for all linear maps.

* `linearField_cup`: the action is a derivation of degree zero of the algebra of functions. It
  preserves the multilinear functions (`isLin_linearField`).
* `linearField_comp_coder_iff`: the commutator of the vector field with the vertical vector field of
  an operation `f` is given by the commutator `θ ∘ f - f ∘ θ`.
* `commute_linearField_ceD_iff`: the vector field commutes with the homological vector field of a
  structure, its Chevalley–Eilenberg differential, if and only if it is compatible with all brackets
  and with all anchors. If it is compatible with the anchors, then its commutator with the brackets
  is multilinear (`isLin_linearField_q`).
* `linearField_comp_expo_iff`: the pullback of functions along an `L∞`-morphism intertwines two
  linear vector fields if and only if the Taylor coefficients of the morphism intertwine the
  operators on the sections.

The total Euler field of Section 8 of the paper is of this form. It is treated in
`Resolution/Higher/EulerOperator.lean` for modules with weights and in
`Resolution/Higher/SmoothEulerField.lean` for the smooth functions on a tube.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### Operators of degree zero on words -/

section Words

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} {θ : W →ₗ[k] W}

/-- An operator of degree zero on the letters as an operation with one input. -/
theorem isHomog_comp_letter (hθ : IsHomog 𝒲 𝒲 0 θ) : IsHomog (gr 𝒲) 𝒲 0 (θ ∘ₗ letter 𝒲) := by
  simpa using hθ.comp isHomog_letter

variable [Decomposition 𝒲]

/-- An operator of degree zero on the letters acts on the words by the Leibniz rule without
signs. -/
theorem der_ι_mul_of_isHomog_zero (hθ : IsHomog 𝒲 𝒲 0 θ) (x : W) (c : GSym 𝒲) :
    der θ (ι 𝒲 x * c) = ι 𝒲 (θ x) * c + ι 𝒲 x * der θ c := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]; abel
  | homogeneous x => rw [der_ι_mul hθ x.2, zero_mul, Int.negOnePow_zero, one_smul]

/-- The action of an operator of degree zero on the words is a coderivation: the coproduct of `θ c`
is the sum of the terms `θ c' ⊗ c''` and `c' ⊗ θ c''`. -/
theorem comul_der_of_isHomog_zero (hθ : IsHomog 𝒲 𝒲 0 θ) (c : GSym 𝒲) :
    comul (der θ c) =
      TensorProduct.map (der θ) .id (comul c) + TensorProduct.map .id (der θ) (comul c) := by
  have key := comul_coder (isHomog_comp_letter hθ) c
  rwa [sg_zero] at key

/-- The commutator of the action of an operator of degree zero on the words with the coderivation of
an operation. -/
theorem der_comp_coder_sub_of_isHomog_zero (hθ : IsHomog 𝒲 𝒲 0 θ) {m : ℤ} {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) :
    der θ ∘ₗ GSym.coder f - GSym.coder f ∘ₗ der θ = GSym.coder (θ ∘ₗ f - f ∘ₗ der θ) := by
  have key := coder_bracket (isHomog_comp_letter hθ) hf
  rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul] at key
  refine key.trans (congrArg (fun g ↦ GSym.coder (g - f ∘ₗ der θ)) ?_)
  exact LinearMap.ext fun c ↦ by simp

/-- The commutator of the action on the words with the coderivation of an operation `f` is `v` times
this coderivation if and only if `θ ∘ f - f ∘ θ = v f`. -/
theorem der_comp_coder_sub_eq_smul_iff (hθ : IsHomog 𝒲 𝒲 0 θ) {m v : ℤ} {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) :
    der θ ∘ₗ GSym.coder f - GSym.coder f ∘ₗ der θ = v • GSym.coder f ↔
      θ ∘ₗ f - f ∘ₗ der θ = v • f := by
  rw [der_comp_coder_sub_of_isHomog_zero hθ hf]
  refine ⟨fun e ↦ LinearMap.ext fun c ↦ ?_, fun e ↦ ?_⟩
  · have := congrArg (letter 𝒲) (LinearMap.congr_fun e c)
    rwa [letter_coder, LinearMap.smul_apply, map_zsmul, letter_coder] at this
  · rw [e, ← Int.cast_smul_eq_zsmul k, coder_smul, Int.cast_smul_eq_zsmul]

/-- If the operator `θ` multiplies the elements of weight `d` by `d`, then it multiplies the words
of total weight `D` by `D`. -/
theorem der_apply_of_mem_wordWeight (hθ : IsHomog 𝒲 𝒲 0 θ)
    (h : ∀ d, ∀ x ∈ 𝒰 d, θ x = d • x) {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    der θ c = D • c := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [map_smul, ha, smul_comm]
  | mem c hc =>
    induction hc with
    | one => simp
    | @cons i d D x c hx hx' hc ih =>
      rw [der_ι_mul hθ hx, h d x hx', ih, zero_mul, Int.negOnePow_zero, one_smul, map_zsmul,
        smul_mul_assoc, mul_smul_comm, ← add_smul]

/-- Let the operators `θ` and `θ'` multiply the elements of weight `d` by `d`. Then the commutator
of an operation of weight `v` with the operators is `v` times the operation on all words that have
a weight. -/
theorem HasWeight.comp_sub_comp_der_apply {N : Type*} [AddCommGroup N] [Module k N]
    {𝒩 : ℤ → Submodule k N} {θ' : N →ₗ[k] N} {v : ℤ} {f : GSym 𝒲 →ₗ[k] N}
    (hf : HasWeight 𝒲 𝒰 𝒩 v f) (hθ : IsHomog 𝒲 𝒲 0 θ) (h : ∀ d, ∀ x ∈ 𝒰 d, θ x = d • x)
    (h' : ∀ d, ∀ y ∈ 𝒩 d, θ' y = d • y) {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    (θ' ∘ₗ f - f ∘ₗ der θ) c = (v • f) c := by
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h' _ _ (hf D c hc),
    der_apply_of_mem_wordWeight hθ h hc, map_zsmul, add_smul, add_sub_cancel_left,
    LinearMap.smul_apply]

/-- Let the operator `θ` multiply the elements of weight `d` by `d`, and let the eigenvectors of
`θ'` for the eigenvalue `d` have the weight `d`. Then an operation has the weight `v` if its
commutator with the operators is `v` times the operation. -/
theorem HasWeight.of_comp_sub_comp_der {N : Type*} [AddCommGroup N] [Module k N]
    {𝒩 : ℤ → Submodule k N} {θ' : N →ₗ[k] N} {v : ℤ} {f : GSym 𝒲 →ₗ[k] N}
    (e : θ' ∘ₗ f - f ∘ₗ der θ = v • f) (hθ : IsHomog 𝒲 𝒲 0 θ)
    (h : ∀ d, ∀ x ∈ 𝒰 d, θ x = d • x) (h' : ∀ d y, θ' y = d • y → y ∈ 𝒩 d) :
    HasWeight 𝒲 𝒰 𝒩 v f := fun D c hc ↦ h' _ _ <| by
  have := LinearMap.congr_fun e c
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    der_apply_of_mem_wordWeight hθ h hc, map_zsmul, sub_eq_iff_eq_add'] at this
  rw [this, add_smul]

/-- A map of coalgebras commutes with the actions on the words if its Taylor coefficients commute
with them. -/
theorem expo_comp_der [Algebra ℚ k] {W' : Type*} [AddCommGroup W'] [Module k W']
    {𝒲' : ℤ → Submodule k W'} [Decomposition 𝒲'] {θ' : W' →ₗ[k] W'} (hθ : IsHomog 𝒲 𝒲 0 θ)
    {Φ : GSym 𝒲 →ₗ[k] W'} (hΦ : IsHomog (gr 𝒲) 𝒲' 0 Φ) (hΦ1 : Φ 1 = 0)
    (h : θ' ∘ₗ Φ = Φ ∘ₗ der θ) :
    GSym.expo (ℳ := 𝒲') Φ ∘ₗ der θ = der θ' ∘ₗ GSym.expo (ℳ := 𝒲') Φ := by
  refine LinearMap.ext fun c ↦ ?_
  have left : GSym.expo (ℳ := 𝒲') Φ (der θ c) =
      conv (ι 𝒲' ∘ₗ Φ ∘ₗ der θ) (GSym.expo (ℳ := 𝒲') Φ) c :=
    expo_comp_apply hΦ hΦ1 (isHomog_der hθ) (fun c ↦ counit_coder _ c)
      (comul_coder (isHomog_comp_letter hθ))
      (fun n c hc ↦ arLE_le_arLE_succ n (coder_mem_arLE_self (by simp) hc)) c
  have right : der θ' (GSym.expo (ℳ := 𝒲') Φ c) =
      conv (ι 𝒲' ∘ₗ (θ' ∘ₗ letter 𝒲') ∘ₗ GSym.expo (ℳ := 𝒲') Φ) (GSym.expo (ℳ := 𝒲') Φ) c :=
    (coder_expo hΦ hΦ1 _ c).trans (ins_mulι_compl₂ _ _ c)
  have e : (θ' ∘ₗ letter 𝒲') ∘ₗ GSym.expo (ℳ := 𝒲') Φ = Φ ∘ₗ der θ := by
    rw [← h]
    exact LinearMap.ext fun c ↦ congrArg θ' (letter_expo hΦ hΦ1 c)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, left, right, e]

end Words

/-! ### The action on the functions of the graded bundle -/

section Functions

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲] {A : Type*} [Ring A] [Algebra k A]
  {E : A →ₗ[k] A} {θ : W →ₗ[k] W}

variable (𝒲) in
/-- **A linear vector field on a graded bundle**, as an operator on the functions of the bundle.
These functions are the multilinear cochains `φ`, linear maps from the words in the sections to the
algebra `A` of functions on the base; the formula defines the operator on all linear maps. The
vector field is given by its action `E` on the functions of the base and by an operator `θ` on the
sections. The value of its action on `φ` at a word `c` is `E (φ c) - φ (θ c)`, where `θ` acts on the
words by the Leibniz rule. -/
def linearField (E : A →ₗ[k] A) (θ : W →ₗ[k] W) :
    (GSym 𝒲 →ₗ[k] A) →ₗ[k] GSym 𝒲 →ₗ[k] A where
  toFun φ := E ∘ₗ φ - φ ∘ₗ der θ
  map_add' φ ψ := by rw [LinearMap.comp_add, LinearMap.add_comp]; abel
  map_smul' r φ := by rw [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub]

theorem linearField_apply (φ : GSym 𝒲 →ₗ[k] A) (c : GSym 𝒲) :
    linearField 𝒲 E θ φ c = E (φ c) - φ (der θ c) := rfl

/-- On the functions of the base the vector field acts by `E`. -/
theorem linearField_constCochain (a : A) :
    linearField 𝒲 E θ (constCochain 𝒲 a) = constCochain 𝒲 (E a) := by
  ext c
  rw [linearField_apply, constCochain_apply, constCochain_apply, constCochain_apply, map_smul,
    der, counit_coder, zero_smul, sub_zero]

/-- The vector field maps the functions that are linear on the fibres to such functions. -/
theorem linearField_comp_letter (α : W →ₗ[k] A) :
    linearField 𝒲 E θ (α ∘ₗ letter 𝒲) = (E ∘ₗ α - α ∘ₗ θ) ∘ₗ letter 𝒲 := by
  ext c
  rw [linearField_apply, LinearMap.comp_apply, LinearMap.comp_apply, der, letter_coder]
  rfl

/-- The vector field preserves the degrees of the functions. -/
theorem isHomog_linearField (hθ : IsHomog 𝒲 𝒲 0 θ) {𝒟 : ℤ → Submodule k A} (hE : IsHomog 𝒟 𝒟 0 E)
    {n : ℤ} {φ : GSym 𝒲 →ₗ[k] A} (hφ : IsHomog (gr 𝒲) 𝒟 n φ) :
    IsHomog (gr 𝒲) 𝒟 n (linearField 𝒲 E θ φ) := by
  have left := hE.comp hφ
  have right := hφ.comp (isHomog_der hθ)
  rw [add_zero] at left
  rw [zero_add] at right
  exact left.sub right

/-- **The vector field is a derivation** of degree zero of the algebra of functions of the graded
bundle if `E` is a derivation of the algebra of functions of the base. -/
theorem linearField_cup (hθ : IsHomog 𝒲 𝒲 0 θ) (mul : ∀ a b, E (a * b) = E a * b + a * E b)
    (m : ℤ) (φ ψ : GSym 𝒲 →ₗ[k] A) :
    linearField 𝒲 E θ (cup m φ ψ) =
      cup m (linearField 𝒲 E θ φ) ψ + cup m φ (linearField 𝒲 E θ ψ) := by
  have sign (u : GSym 𝒲) : sg (gr 𝒲) m (der θ u) = der θ (sg (gr 𝒲) m u) := by
    have key := (isHomog_der hθ).sg_apply m u
    rwa [mul_zero, Int.negOnePow_zero, one_smul] at key
  have left : E ∘ₗ LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (gr 𝒲) m) ψ =
      LinearMap.mul' k A ∘ₗ TensorProduct.map (E ∘ₗ φ ∘ₗ sg (gr 𝒲) m) ψ +
        LinearMap.mul' k A ∘ₗ TensorProduct.map (φ ∘ₗ sg (gr 𝒲) m) (E ∘ₗ ψ) :=
    TensorProduct.ext' fun u v ↦ mul _ _
  have right (t : GSym 𝒲 ⊗[k] GSym 𝒲) :
      LinearMap.mul' k A (TensorProduct.map (φ ∘ₗ sg (gr 𝒲) m) ψ
        (TensorProduct.map (der θ) .id t + TensorProduct.map .id (der θ) t)) =
      LinearMap.mul' k A (TensorProduct.map (φ ∘ₗ der θ ∘ₗ sg (gr 𝒲) m) ψ t) +
        LinearMap.mul' k A (TensorProduct.map (φ ∘ₗ sg (gr 𝒲) m) (ψ ∘ₗ der θ) t) := by
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add] at ht ht' ⊢; rw [← add_add_add_comm, ht, ht']; abel
    | tmul u v => simp [sign]
  have split₁ : cup m (linearField 𝒲 E θ φ) ψ = cup m (E ∘ₗ φ) ψ - cup m (φ ∘ₗ der θ) ψ :=
    (congrArg (· ψ) (map_sub (cup m) _ _)).trans (LinearMap.sub_apply _ _ _)
  have split₂ : cup m φ (linearField 𝒲 E θ ψ) = cup m φ (E ∘ₗ ψ) - cup m φ (ψ ∘ₗ der θ) :=
    map_sub (cup m φ) _ _
  ext c
  have h₂ := right (comul c)
  rw [← comul_der_of_isHomog_zero hθ] at h₂
  rw [split₁, split₂]
  refine (congrArg₂ (· - ·) (LinearMap.congr_fun left (comul c)) h₂).trans ?_
  rw [LinearMap.add_apply, add_sub_add_comm]
  rfl

/-- **The commutator with an operation.** Composition with the coderivation of an operation `f` is,
up to a sign, the vertical vector field with the components `f`. Its commutator with the linear
vector field is the vertical vector field with the components `θ ∘ f - f ∘ θ`. -/
theorem linearField_comp_coder (hθ : IsHomog 𝒲 𝒲 0 θ) {m : ℤ} {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) (φ : GSym 𝒲 →ₗ[k] A) :
    linearField 𝒲 E θ (φ ∘ₗ GSym.coder f) - linearField 𝒲 E θ φ ∘ₗ GSym.coder f =
      φ ∘ₗ GSym.coder (θ ∘ₗ f - f ∘ₗ der θ) := by
  rw [← der_comp_coder_sub_of_isHomog_zero hθ hf]
  ext c
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, linearField_apply, map_sub]
  abel

/-- The commutator of the vector field with a sum over the terms of the coproduct. -/
private theorem linearField_ins (hθ : IsHomog 𝒲 𝒲 0 θ) (φ : GSym 𝒲 →ₗ[k] A)
    (b : A →ₗ[k] GSym 𝒲 →ₗ[k] A) :
    linearField 𝒲 E θ (ins φ b) - ins (linearField 𝒲 E θ φ) b =
      ins φ (linearField 𝒲 E θ ∘ₗ b - b ∘ₗ E) := by
  have key (t : GSym 𝒲 ⊗[k] GSym 𝒲) :
      E (TensorProduct.lift (b ∘ₗ φ) t) -
          TensorProduct.lift (b ∘ₗ φ) (TensorProduct.map (der θ) .id t +
            TensorProduct.map .id (der θ) t) -
        TensorProduct.lift (b ∘ₗ linearField 𝒲 E θ φ) t =
      TensorProduct.lift ((linearField 𝒲 E θ ∘ₗ b - b ∘ₗ E) ∘ₗ φ) t := by
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add] at ht ht' ⊢; rw [← ht, ← ht']; abel
    | tmul u v =>
      simp only [map_add, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.comp_apply,
        LinearMap.id_apply, LinearMap.sub_apply, linearField_apply, map_sub]
      abel
  ext c
  refine Eq.trans ?_ (key (comul c))
  rw [← comul_der_of_isHomog_zero hθ]
  rfl

end Functions

/-! ### The homological vector field -/

section Differential

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}
  {E : A →ₗ[k] A} {θ : W →ₗ[k] W}

/-- The commutator of a multilinear operation with the operators is multilinear. -/
theorem isLin_comp_sub_comp_der (hE : IsHomog 𝓐.gr 𝓐.gr 0 E) (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ)
    (smul : ∀ (a : A) (x : W), θ (a • x) = E a • x + a • θ x) {N : Type*} [AddCommGroup N]
    [Module k N] [Module A N] {θ' : N →ₗ[k] N}
    (smul' : ∀ (a : A) (y : N), θ' (a • y) = E a • y + a • θ' y) {n : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : IsLin 𝓦 n f) : IsLin 𝓦 n (θ' ∘ₗ f - f ∘ₗ der θ) := fun i a ha x c ↦ by
  have ha' : E a ∈ 𝓐.gr i := by simpa using hE i a ha
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [der_ι_mul_of_isHomog_zero hθ, der_ι_mul_of_isHomog_zero hθ, smul, hf ha, map_add, map_add,
    add_mul, map_add, hf ha, hf ha', hf ha, map_units_smul, smul']
  simp only [map_add, smul_sub, smul_add]
  abel

/-- The vector field maps multilinear functions to multilinear functions. -/
theorem isLin_linearField (hE : IsHomog 𝓐.gr 𝓐.gr 0 E) (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ)
    (mul : ∀ a b, E (a * b) = E a * b + a * E b)
    (smul : ∀ (a : A) (x : W), θ (a • x) = E a • x + a • θ x) {n : ℤ} {φ : GSym 𝓦.gr →ₗ[k] A}
    (hφ : IsLin 𝓦 n φ) : IsLin 𝓦 n (linearField 𝓦.gr E θ φ) :=
  isLin_comp_sub_comp_der hE hθ smul mul hφ

/-- **The commutator with the brackets of a structure.** If the vector field is compatible with the
anchors, then its commutator with the brackets is multilinear. The terms with the anchors in the
Leibniz rule cancel. -/
theorem isLin_linearField_q (hE : IsHomog 𝓐.gr 𝓐.gr 0 E) (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ)
    (smul : ∀ (a : A) (x : W), θ (a • x) = E a • x + a • θ x) (s : PreLInfAlgebroid 𝓦)
    (hQ : linearField 𝓦.gr E θ ∘ₗ s.Q = s.Q ∘ₗ E) : IsLin 𝓦 1 (θ ∘ₗ s.q - s.q ∘ₗ der θ) := by
  intro i a ha x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    have ha' : E a ∈ 𝓐.gr i := by simpa using hE i a ha
    have hx' : θ x ∈ 𝓦.gr j := by simpa using hθ j x hx
    have sign : sg (gr 𝓦.gr) j (der θ c) = der θ (sg (gr 𝓦.gr) j c) := by
      have key := (isHomog_der hθ).sg_apply j c
      rwa [mul_zero, Int.negOnePow_zero, one_smul] at key
    have anchor : E (s.Q a (sg (gr 𝓦.gr) j c)) =
        s.Q (E a) (sg (gr 𝓦.gr) j c) + s.Q a (der θ (sg (gr 𝓦.gr) j c)) :=
      sub_eq_iff_eq_add.1 (LinearMap.congr_fun (LinearMap.congr_fun hQ a) (sg (gr 𝓦.gr) j c))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [der_ι_mul_of_isHomog_zero hθ, der_ι_mul_of_isHomog_zero hθ, smul, map_add (ι 𝓦.gr),
      add_mul, map_add, map_add, map_add, s.leibniz ha hx, s.leibniz ha' hx, s.leibniz ha hx',
      s.leibniz ha hx, map_add, map_units_smul, smul, smul, anchor, sign, one_mul]
    simp only [smul_sub, smul_add, add_smul]
    abel

/-- The commutator of the vector field with the Chevalley–Eilenberg differential of a structure. It
is determined by the commutators of the anchors and of the brackets with the operators. -/
theorem linearField_ceD (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ) (s : PreLInfAlgebroid 𝓦) (n : ℤ)
    (φ : GSym 𝓦.gr →ₗ[k] A) :
    linearField 𝓦.gr E θ (s.ceD n φ) - s.ceD n (linearField 𝓦.gr E θ φ) =
      ins φ (linearField 𝓦.gr E θ ∘ₗ s.Q - s.Q ∘ₗ E) -
        n.negOnePow • (φ ∘ₗ GSym.coder (θ ∘ₗ s.q - s.q ∘ₗ der θ)) := by
  rw [← linearField_ins hθ, ← linearField_comp_coder (E := E) hθ s.isHomog_q, smul_sub,
    ← map_units_smul]
  change linearField 𝓦.gr E θ (ins φ s.Q - n.negOnePow • (φ ∘ₗ GSym.coder s.q)) -
    (ins (linearField 𝓦.gr E θ φ) s.Q -
      n.negOnePow • (linearField 𝓦.gr E θ φ ∘ₗ GSym.coder s.q)) = _
  rw [map_sub]
  abel

/-- A sum over the terms of the coproduct whose second factor vanishes. -/
private theorem ins_zero_right (φ : GSym 𝓦.gr →ₗ[k] A) :
    ins φ (0 : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) = 0 := by
  have zero : TensorProduct.lift (0 : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] A) = 0 :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [ins, LinearMap.zero_comp, zero, LinearMap.zero_comp]

/-- If the vector field is compatible with the brackets and with the anchors of a structure, then it
commutes with the Chevalley–Eilenberg differential of the structure. -/
theorem linearField_ceD_comm (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ) {s : PreLInfAlgebroid 𝓦}
    (hq : θ ∘ₗ s.q = s.q ∘ₗ der θ) (hQ : linearField 𝓦.gr E θ ∘ₗ s.Q = s.Q ∘ₗ E) (n : ℤ)
    (φ : GSym 𝓦.gr →ₗ[k] A) :
    linearField 𝓦.gr E θ (s.ceD n φ) = s.ceD n (linearField 𝓦.gr E θ φ) := by
  rw [← sub_eq_zero, linearField_ceD hθ, hq, hQ, sub_self, sub_self, GSym.coder_zero,
    LinearMap.comp_zero, smul_zero, sub_zero, ins_zero_right]

section Projective

variable [IsScalarTower k A W]

/-- The coordinate with the index `i` of a dual basis as a function that is linear on the fibres. -/
private theorem isHomog_coordinate (𝓑 : DualBasis 𝓦) (i : 𝓑.I) :
    IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (-𝓑.deg i) (𝓑.gradedCoord i ∘ₗ letter 𝓦.gr) := by
  simpa using (𝓑.isHomog_gradedCoord i).comp (isHomog_letter (𝒲 := 𝓦.gr))

/-- **The commutator of a linear vector field with a vertical vector field.** Let `𝓦` be graded
projective. Composition with the coderivation of an operation `f` is, up to a sign, the vertical
vector field with the components `f`. Its commutator with the linear vector field is `v` times the
vertical vector field if and only if `θ ∘ f - f ∘ θ = v f`. -/
theorem linearField_comp_coder_iff (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ) (𝓑 : DualBasis 𝓦) {m v : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] W} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr m f) :
    (∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
        linearField 𝓦.gr E θ (φ ∘ₗ GSym.coder f) - linearField 𝓦.gr E θ φ ∘ₗ GSym.coder f =
          v • (φ ∘ₗ GSym.coder f)) ↔
      θ ∘ₗ f - f ∘ₗ der θ = v • f := by
  simp only [linearField_comp_coder hθ hf]
  refine ⟨fun e ↦ LinearMap.ext fun c ↦ ?_, fun e n φ _ _ ↦ LinearMap.ext fun c ↦ ?_⟩
  · refine sub_eq_zero.1 (𝓑.eq_zero_of_gradedCoord fun i ↦ ?_)
    have := LinearMap.congr_fun (e _ _ (isHomog_coordinate 𝓑 i)
      (𝓑.isLin_gradedCoord_comp_letter i)) c
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, letter_coder, letter_coder, ← map_zsmul] at this
    rw [map_sub, sub_eq_zero, this]
    rfl
  · rw [e, ← Int.cast_smul_eq_zsmul k, coder_smul, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, Int.cast_smul_eq_zsmul]
    rfl

/-- **The commutator of a linear vector field with the homological vector field.** Let `𝓦` be graded
projective. The Chevalley–Eilenberg differential of a structure commutes with the linear vector
field on all functions of the graded bundle if and only if the vector field is compatible with all
brackets and with all anchors. -/
theorem commute_linearField_ceD_iff (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ) (𝓑 : DualBasis 𝓦)
    (s : PreLInfAlgebroid 𝓦) :
    (∀ (n : ℤ) (φ : GSym 𝓦.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦.gr) 𝓐.gr n φ → IsLin 𝓦 n φ →
        linearField 𝓦.gr E θ (s.ceD n φ) = s.ceD n (linearField 𝓦.gr E θ φ)) ↔
      θ ∘ₗ s.q = s.q ∘ₗ der θ ∧ linearField 𝓦.gr E θ ∘ₗ s.Q = s.Q ∘ₗ E := by
  refine ⟨fun e ↦ ?_, fun e n φ _ _ ↦ linearField_ceD_comm hθ e.1 e.2 n φ⟩
  have hQ : linearField 𝓦.gr E θ ∘ₗ s.Q = s.Q ∘ₗ E :=
    hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦ by
      have := e i _ (isHomog_constCochain ha) (isLin_constCochain i a)
      rwa [s.ceD_const, linearField_constCochain, s.ceD_const] at this
  refine ⟨sub_eq_zero.1 (LinearMap.ext fun c ↦ 𝓑.eq_zero_of_gradedCoord fun i ↦ ?_), hQ⟩
  have comm := e _ _ (isHomog_coordinate 𝓑 i) (𝓑.isLin_gradedCoord_comp_letter i)
  rw [← sub_eq_zero, linearField_ceD hθ, hQ, sub_self, ins_zero_right, zero_sub,
    neg_eq_zero] at comm
  have := LinearMap.congr_fun comm c
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, letter_coder,
    LinearMap.zero_apply] at this
  exact (smul_eq_zero_iff_eq _).1 this

end Projective

/-! ### Morphisms -/

/-- **Morphisms and linear vector fields.** Let the target be graded projective. The pullback of
functions along an `L∞`-morphism intertwines two linear vector fields if and only if the Taylor
coefficients of the morphism intertwine the operators on the sections. -/
theorem linearField_comp_expo_iff [Algebra ℚ k] {W' : Type*} [AddCommGroup W'] [Module k W']
    [Module A W'] [IsScalarTower k A W'] {𝓦' : GrModule 𝓐 W'} {θ' : W' →ₗ[k] W'}
    (hθ : IsHomog 𝓦.gr 𝓦.gr 0 θ) (𝓑 : DualBasis 𝓦') {Φ : GSym 𝓦.gr →ₗ[k] W'}
    (hΦ : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 Φ) (hΦ1 : Φ 1 = 0) :
    (∀ (n : ℤ) (φ : GSym 𝓦'.gr →ₗ[k] A), IsHomog (GSym.gr 𝓦'.gr) 𝓐.gr n φ → IsLin 𝓦' n φ →
        linearField 𝓦.gr E θ (φ ∘ₗ GSym.expo Φ) = linearField 𝓦'.gr E θ' φ ∘ₗ GSym.expo Φ) ↔
      θ' ∘ₗ Φ = Φ ∘ₗ der θ := by
  refine ⟨fun e ↦ LinearMap.ext fun c ↦ sub_eq_zero.1 (𝓑.eq_zero_of_gradedCoord fun i ↦ ?_),
    fun e n φ _ _ ↦ ?_⟩
  · have := LinearMap.congr_fun (e _ _ (isHomog_coordinate 𝓑 i)
      (𝓑.isLin_gradedCoord_comp_letter i)) c
    rw [linearField_comp_letter, linearField_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, letter_expo hΦ hΦ1, sub_right_inj] at this
    rw [map_sub, sub_eq_zero]
    exact this.symm
  · change E ∘ₗ φ ∘ₗ GSym.expo Φ - φ ∘ₗ GSym.expo Φ ∘ₗ der θ = _
    rw [expo_comp_der hθ hΦ hΦ1 e]
    rfl

end Differential

end Resolution
