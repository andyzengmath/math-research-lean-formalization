module

public import HolFol.Adapted

/-!
# The unshifted form of adapted kernel transfer

The preceding files use the shifted convention. Here we translate the main theorem into the
conventions of the paper.

* `HolFol.Shift 𝓐 E` is the shifted module `E[1]`, with `E[1] ^ i = E ^ (i + 1)`, the action
  `a • s x = (-1) ^ |a| s (a x)` and the differential `s x ↦ - s (d x)`.
* `HolFol.DGLieAlgebroid 𝓛` is the structure of a dg Lie algebroid over `𝓐` on the dg module `𝓛`,
  such as the Dolbeault dg Lie algebroid of a singular holomorphic foliation.
* `HolFol.QuadData` is the data of an `L∞`-algebroid with unary and binary brackets only and without
  higher anchors, and `HolFol.QuadData.toLInfAlgebroid` is this `L∞`-algebroid.
* `HolFol.DGLieAlgebroid.exists_toLInf` is the corresponding `L∞`-algebroid on `𝓛[1]`, with binary
  bracket `s x, s y ↦ (-1) ^ |x| s [x, y]`.
* `HolFol.exists_adapted_transfer` is the algebraic form of Theorem `thm:adapted-transfer`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The sign operator of a graded algebra fixes the elements of degree zero. -/
theorem Cdga.sg_of_mem_zero (𝓐 : Cdga k A) (m : ℤ) {a : A} (ha : a ∈ 𝓐.gr 0) :
    sg 𝓐.gr m a = a := by
  rw [sg_apply ha, mul_zero, Int.negOnePow_zero, one_smul]

namespace GSym

section Quad

variable {W : Type*} [AddCommGroup W] [Module k W] {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲]
variable {X Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]

/-- The insertion of a map which is supported on words without letters. -/
theorem ins_toSpanSingleton_counit (y : X) (b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z) (c : GSym 𝒲) :
    ins (LinearMap.toSpanSingleton k X y ∘ₗ counit 𝒲) b c = b y c := by
  have h : TensorProduct.lift (b ∘ₗ LinearMap.toSpanSingleton k X y ∘ₗ counit 𝒲) =
      b y ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ LinearMap.rTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a c ↦ by simp
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, lid_comul] at h'
  exact h'

/-- The insertion in a map which is supported on words without further letters. -/
theorem ins_of_counit (f : GSym 𝒲 →ₗ[k] X) {b : X →ₗ[k] GSym 𝒲 →ₗ[k] Z} {g : X →ₗ[k] Z}
    (hb : ∀ y c, b y c = counit 𝒲 c • g y) (c : GSym 𝒲) : ins f b c = g (f c) := by
  have h : TensorProduct.lift (b ∘ₗ f) =
      g ∘ₗ f ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ LinearMap.lTensor (GSym 𝒲) (counit 𝒲) :=
    TensorProduct.ext' fun a c ↦ by simp [hb]
  have h' := LinearMap.congr_fun h (comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rid_comul] at h'
  exact h'

/-- The action of a letter which is used to define `GSym.quad`. -/
noncomputable def quadStep (δ : W →ₗ[k] X) (B : W →ₗ[k] W →ₗ[k] X) :
    W →ₗ[k] Module.End k ((k × W) × X) :=
  LinearMap.mk₂ k (fun (x : W) (z : (k × W) × X) ↦ (lowStep k W x z.1, z.1.1 • δ x + B x z.1.2))
    (fun x y z ↦ Prod.ext (by rw [map_add]; rfl) (by
      change z.1.1 • δ (x + y) + B (x + y) z.1.2 =
        (z.1.1 • δ x + B x z.1.2) + (z.1.1 • δ y + B y z.1.2)
      rw [map_add, map_add, LinearMap.add_apply, smul_add, add_add_add_comm]))
    (fun r x z ↦ Prod.ext (by rw [map_smul]; rfl) (by
      change z.1.1 • δ (r • x) + B (r • x) z.1.2 = r • (z.1.1 • δ x + B x z.1.2)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_add, smul_comm r]))
    (fun x z z' ↦ Prod.ext (map_add (lowStep k W x) z.1 z'.1) (by
      change (z.1.1 + z'.1.1) • δ x + B x (z.1.2 + z'.1.2) =
        (z.1.1 • δ x + B x z.1.2) + (z'.1.1 • δ x + B x z'.1.2)
      rw [map_add, add_smul, add_add_add_comm]))
    (fun r x z ↦ Prod.ext (map_smul (lowStep k W x) r z.1) (by
      change (r * z.1.1) • δ x + B x (r • z.1.2) = r • (z.1.1 • δ x + B x z.1.2)
      rw [map_smul, mul_smul, smul_add]))

theorem quadStep_apply (δ : W →ₗ[k] X) (B : W →ₗ[k] W →ₗ[k] X) (x : W) (z : (k × W) × X) :
    quadStep δ B x z = (((0 : k), z.1.1 • x), z.1.1 • δ x + B x z.1.2) := rfl

omit [Decomposition 𝒲] in
theorem quadStep_comm (δ : W →ₗ[k] X) {B : W →ₗ[k] W →ₗ[k] X}
    (hB : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, B x y = (i * j).negOnePow • B y x)
    (i j : ℤ) (x : W) (hx : x ∈ 𝒲 i) (y : W) (hy : y ∈ 𝒲 j) :
    quadStep δ B x * quadStep δ B y = (i * j).negOnePow • (quadStep δ B y * quadStep δ B x) := by
  have key : ∀ x y z, (quadStep δ B x * quadStep δ B y) z = (((0 : k), (0 : W)), z.1.1 • B x y) :=
    fun x y z ↦ by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, quadStep_apply, quadStep_apply]
      simp
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.smul_apply, key, key, hB i j x hx y hy]
  rcases Int.units_eq_one_or (i * j).negOnePow with h | h <;>
    simp [h, Units.neg_smul]

/-- The map on words with the unary part `δ`, the graded-symmetric binary part `B` and no other
parts. -/
noncomputable def quad (δ : W →ₗ[k] X) (B : W →ₗ[k] W →ₗ[k] X)
    (hB : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, B x y = (i * j).negOnePow • B y x) : GSym 𝒲 →ₗ[k] X :=
  LinearMap.snd k (k × W) X ∘ₗ recOn (quadStep δ B) (quadStep_comm δ hB) (((1 : k), 0), 0)

variable (δ : W →ₗ[k] X) (B : W →ₗ[k] W →ₗ[k] X)
  (hB : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, B x y = (i * j).negOnePow • B y x)

omit [Decomposition 𝒲] in
@[simp]
theorem quad_one : quad δ B hB 1 = 0 := by
  rw [quad, LinearMap.comp_apply, recOn_one]; rfl

theorem quad_ι_mul (x : W) (c : GSym 𝒲) :
    quad δ B hB (ι 𝒲 x * c) = counit 𝒲 c • δ x + B x (letter 𝒲 c) := by
  have h : LinearMap.fst k (k × W) X ∘ₗ
      recOn (quadStep δ B) (quadStep_comm δ hB) (((1 : k), 0), 0) = low :=
    hom_ext (by rw [LinearMap.comp_apply, recOn_one, low_one]; rfl) fun i x hx c hc ↦ by
      rw [LinearMap.comp_apply] at hc ⊢
      rw [recOn_ι_mul, low_ι_mul, quadStep_apply, ← hc]
      rfl
  have h' := LinearMap.congr_fun h c
  rw [LinearMap.comp_apply] at h'
  rw [quad, LinearMap.comp_apply, recOn_ι_mul, quadStep_apply, counit, letter,
    LinearMap.comp_apply, LinearMap.comp_apply, ← h']
  rfl

@[simp]
theorem quad_ι (x : W) : quad δ B hB (ι 𝒲 x) = δ x := by
  simpa using quad_ι_mul δ B hB x 1

/-- The coderivation of `GSym.quad` on a word with first letter `x`. -/
theorem coder_quad_ι_mul {𝒳 : W →ₗ[k] W →ₗ[k] W} {δ : W →ₗ[k] W}
    (h𝒳 : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, 𝒳 x y = (i * j).negOnePow • 𝒳 y x)
    (hq : IsHomog (gr 𝒲) 𝒲 1 (quad δ 𝒳 h𝒳)) {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) (c : GSym 𝒲) :
    coder (quad δ 𝒳 h𝒳) (ι 𝒲 x * c) =
      ι 𝒲 (δ x) * c + der (𝒳 x) c + i.negOnePow • (ι 𝒲 x * coder (quad δ 𝒳 h𝒳) c) := by
  have h : curry (quad δ 𝒳 h𝒳) x =
      LinearMap.toSpanSingleton k W (δ x) ∘ₗ counit 𝒲 + 𝒳 x ∘ₗ letter 𝒲 :=
    LinearMap.ext fun c ↦ by rw [GSym.curry_apply, quad_ι_mul]; rfl
  rw [coder_ι_mul hq hx, h, coder_add, LinearMap.add_apply, one_mul, coder,
    ins_toSpanSingleton_counit]
  rfl

end Quad

end GSym

/-- The data of an `L∞`-algebroid with unary and binary brackets only and without higher anchors, in
the shifted convention. -/
structure QuadData {𝓐 : Cdga k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
    (𝓦 : GrModule 𝓐 W) where
  /-- The unary bracket. -/
  δ : W →ₗ[k] W
  /-- The binary bracket. -/
  B : W →ₗ[k] W →ₗ[k] W
  /-- The anchor. -/
  R : A →ₗ[k] W →ₗ[k] A
  δ_mem : ∀ {i x}, x ∈ 𝓦.gr i → δ x ∈ 𝓦.gr (i + 1)
  B_mem : ∀ {i j x y}, x ∈ 𝓦.gr i → y ∈ 𝓦.gr j → B x y ∈ 𝓦.gr (i + j + 1)
  R_mem : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → R a x ∈ 𝓐.gr (i + j + 1)
  B_symm : ∀ i j, ∀ x ∈ 𝓦.gr i, ∀ y ∈ 𝓦.gr j, B x y = (i * j).negOnePow • B y x
  R_mul : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ l, ∀ x ∈ 𝓦.gr l,
    R (a * b) x = (j * (i + 1)).negOnePow • (b * R a x) + i.negOnePow • (a * R b x)
  R_smul : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ l, ∀ x ∈ 𝓦.gr l,
    R b (a • x) = ((j + 1) * i).negOnePow • (a * R b x)
  δ_smul : ∀ {i a}, a ∈ 𝓐.gr i → ∀ x, δ (a • x) = i.negOnePow • a • δ x + 𝓐.d a • x
  B_smul : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → ∀ l, ∀ z ∈ 𝓦.gr l,
    B (a • x) z = i.negOnePow • a • B x z + (j * l).negOnePow • R a z • x
  δ_δ : ∀ x, δ (δ x) = 0
  δ_B : ∀ {i x}, x ∈ 𝓦.gr i → ∀ y, B (δ x) y + δ (B x y) + i.negOnePow • B x (δ y) = 0
  B_B : ∀ {i j x y}, x ∈ 𝓦.gr i → y ∈ 𝓦.gr j → ∀ z,
    B (B x y) z + ((i + 1) * j).negOnePow • B y (B x z) + i.negOnePow • B x (B y z) = 0
  d_R : ∀ {m a}, a ∈ 𝓐.gr m → ∀ i, ∀ x ∈ 𝓦.gr i,
    𝓐.d (R a x) + R (𝓐.d a) x + m.negOnePow • R a (δ x) = 0
  R_R : ∀ {m i a x}, a ∈ 𝓐.gr m → x ∈ 𝓦.gr i → ∀ j, ∀ z ∈ 𝓦.gr j,
    R (R a x) z + (i * j).negOnePow • R (R a z) x + m.negOnePow • R a (B x z) = 0

namespace QuadData

variable {𝓐 : Cdga k A} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {𝓦 : GrModule 𝓐 W} (D : QuadData 𝓦)

/-- The sum of the brackets. -/
noncomputable def q : GSym 𝓦.gr →ₗ[k] W := quad D.δ D.B D.B_symm

/-- The Chevalley–Eilenberg differential of functions. -/
noncomputable def Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
  LinearMap.mk₂ k (fun a c ↦ counit 𝓦.gr c • 𝓐.d a + D.R a (letter 𝓦.gr c))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_comm r])
    (fun _ _ _ ↦ by simp only [map_add, add_smul]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_assoc])

theorem q_one : D.q 1 = 0 := quad_one _ _ _

theorem q_ι_mul (x : W) (c : GSym 𝓦.gr) :
    D.q (ι 𝓦.gr x * c) = counit 𝓦.gr c • D.δ x + D.B x (letter 𝓦.gr c) := quad_ι_mul _ _ _ x c

theorem q_ι (x : W) : D.q (ι 𝓦.gr x) = D.δ x := quad_ι _ _ _ x

theorem Q_apply (a : A) (c : GSym 𝓦.gr) :
    D.Q a c = counit 𝓦.gr c • 𝓐.d a + D.R a (letter 𝓦.gr c) := rfl

theorem Q_ι_mul (a : A) (x : W) (c : GSym 𝓦.gr) :
    D.Q a (ι 𝓦.gr x * c) = counit 𝓦.gr c • D.R a x := by
  rw [Q_apply, counit_ι_mul, letter_ι_mul, zero_smul, zero_add, map_smul]

/-- A linear map on words is homogeneous if it is so on `1` and if the maps `c ↦ f (x c)` are so. -/
theorem isHomog_of_curry {X : Type*} [AddCommGroup X] [Module k X] {𝒳 : ℤ → Submodule k X} {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] X} (h1 : f 1 ∈ 𝒳 m)
    (h : ∀ i, ∀ x ∈ 𝓦.gr i, ∀ j, ∀ c ∈ GSym.gr 𝓦.gr j, f (ι 𝓦.gr x * c) ∈ 𝒳 (i + j + m)) :
    IsHomog (GSym.gr 𝓦.gr) 𝒳 m f := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h' =>
    obtain ⟨l, hl, rfl⟩ := h'
    cases hl with
    | one => simpa using h1
    | cons hx hc => simpa using h _ _ hx _ _ (hc.mem_wt fun i : ℤ ↦ i)

theorem isHomog_q : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 D.q :=
  isHomog_of_curry (by rw [q_one]; exact zero_mem _) fun i x hx j c hc ↦ by
    rw [q_ι_mul]
    refine add_mem ?_ (D.B_mem hx (by simpa using isHomog_letter j c hc))
    rw [show i + j + 1 = j + (i + 1) by ring]
    exact counit_smul_mem hc (D.δ_mem hx)

theorem isHomog_Q {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (D.Q a) :=
  isHomog_of_curry (by rw [Q_apply]; simpa using 𝓐.d_mem ha) fun l x hx j c hc ↦ by
    rw [Q_ι_mul, show l + j + (i + 1) = j + (i + l + 1) by ring]
    exact counit_smul_mem hc (D.R_mem ha hx)

/-- There are no brackets with more than two inputs. -/
theorem q_eq_zero {n : ℕ} (hn : 3 ≤ n) {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) : D.q c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    cases hl with
    | one => simp at hn
    | cons hx hc =>
      rw [q_ι_mul]
      cases hc with
      | one => simp at hn
      | cons hy hc =>
        rw [counit_ι_mul, letter_ι_mul, zero_smul, zero_add]
        cases hc with
        | one => simp at hn
        | cons hz hc => rw [counit_ι_mul, zero_smul, map_zero]

/-- The coderivation of the brackets on a word with first letter `x`. -/
theorem coder_q_ι_mul {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) (c : GSym 𝓦.gr) :
    coder D.q (ι 𝓦.gr x * c) =
      ι 𝓦.gr (D.δ x) * c + der (D.B x) c + i.negOnePow • (ι 𝓦.gr x * coder D.q c) :=
  coder_quad_ι_mul D.B_symm D.isHomog_q hx c

theorem counit_der (δ : W →ₗ[k] W) (c : GSym 𝓦.gr) : counit 𝓦.gr (der δ c) = 0 :=
  counit_coder _ c

theorem letter_der (δ : W →ₗ[k] W) (c : GSym 𝓦.gr) :
    letter 𝓦.gr (der δ c) = δ (letter 𝓦.gr c) := letter_coder _ c

/-- The higher Jacobi identities. -/
theorem jacobi (c : GSym 𝓦.gr) : D.q (coder D.q c) = 0 := by
  have h1 : coder D.q 1 = 0 := by rw [coder_one, q_one, map_zero]
  refine LinearMap.congr_fun (f := D.q ∘ₗ coder D.q) (g := 0) (hom_ext ?_ fun i x hx c _ ↦ ?_) c
  · rw [LinearMap.comp_apply, h1, map_zero, LinearMap.zero_apply]
  rw [LinearMap.comp_apply, coder_q_ι_mul D hx, map_add, map_add, map_units_smul, q_ι_mul, q_ι_mul,
    counit_coder, letter_coder, D.δ_δ, smul_zero, zero_add, zero_smul, zero_add,
    LinearMap.zero_apply]
  refine LinearMap.congr_fun (f := D.B (D.δ x) ∘ₗ letter 𝓦.gr + D.q ∘ₗ der (D.B x) +
    i.negOnePow • (D.B x ∘ₗ D.q)) (g := 0) (hom_ext ?_ fun j y hy c _ ↦ ?_) c
  · simp [q_one]
  have hBx : IsHomog 𝓦.gr 𝓦.gr (i + 1) (D.B x) := fun l z hz ↦ by
    rw [show l + (i + 1) = i + l + 1 by ring]; exact D.B_mem hx hz
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply]
  rw [der_ι_mul hBx hy, map_add, map_units_smul, q_ι_mul, q_ι_mul, q_ι_mul, letter_ι_mul,
    counit_der, letter_der, zero_smul, zero_add, map_smul, map_add, map_smul]
  have e₁ := congr_arg (counit 𝓦.gr c • ·) (D.δ_B hx y)
  have e₂ := D.B_B hx hy (letter 𝓦.gr c)
  simp only [smul_add, smul_zero] at e₁ ⊢
  rw [smul_comm (counit 𝓦.gr c) i.negOnePow] at e₁
  rw [← add_zero (0 : W)]
  nth_rewrite 1 [← e₁]
  rw [← e₂]
  abel

/-- The square of the Chevalley–Eilenberg differential on functions is zero. -/
theorem Q_Q {m : ℤ} {a : A} (ha : a ∈ 𝓐.gr m) (c : GSym 𝓦.gr) :
    ins (D.Q a) D.Q c + m.negOnePow • D.Q a (coder D.q c) = 0 := by
  have h1 : coder D.q 1 = 0 := by rw [coder_one, q_one, map_zero]
  refine LinearMap.congr_fun (f := ins (D.Q a) D.Q + m.negOnePow • (D.Q a ∘ₗ coder D.q)) (g := 0)
    (hom_ext ?_ fun i x hx c _ ↦ ?_) c
  · simp [h1, Q_apply, 𝓐.d_d]
  have hc : curry (D.Q a) x = LinearMap.toSpanSingleton k A (D.R a x) ∘ₗ counit 𝓦.gr :=
    LinearMap.ext fun c ↦ by rw [GSym.curry_apply, Q_ι_mul]; rfl
  have hb : ∀ (y : A) (c : GSym 𝓦.gr), (D.Q.compl₂ (mulι x) ∘ₗ sg 𝓐.gr i) y c =
      counit 𝓦.gr c • (D.R.flip x ∘ₗ sg 𝓐.gr i) y := fun y c ↦ Q_ι_mul D _ _ _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply]
  rw [ins_ι_mul (D.isHomog_Q ha) _ hx, hc, ins_toSpanSingleton_counit, ins_of_counit _ hb,
    coder_q_ι_mul D hx, map_add, map_add, map_units_smul, Q_ι_mul, Q_ι_mul, counit_coder,
    zero_smul, smul_zero, add_zero, Q_apply, Q_apply, Q_apply, counit_der, letter_der, zero_smul,
    zero_add, LinearMap.comp_apply, LinearMap.flip_apply]
  have key : ∀ z : W, D.R (D.R a x) z + ((m + 1) * i).negOnePow • D.R (sg 𝓐.gr i (D.R a z)) x +
      m.negOnePow • D.R a (D.B x z) = 0 := fun z ↦ by
    refine LinearMap.congr_fun (f := D.R (D.R a x) + ((m + 1) * i).negOnePow •
      (D.R.flip x ∘ₗ sg 𝓐.gr i ∘ₗ D.R a) + m.negOnePow • (D.R a ∘ₗ D.B x)) (g := 0)
      (hom_ext_of_mem (𝒲 := 𝓦.gr) fun j z hz ↦ ?_) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, LinearMap.flip_apply]
    rw [← D.R_R ha hx j z hz, sg_apply (D.R_mem ha hz), map_units_smul, LinearMap.smul_apply,
      negOnePow_smul_smul]
    congr 3
    sign
  have e₁ := congr_arg (counit 𝓦.gr c • ·) (D.d_R ha i x hx)
  have e₂ := key (letter 𝓦.gr c)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
    smul_zero] at e₁ ⊢
  rw [sg_apply (𝓐.d_mem ha), map_units_smul, LinearMap.smul_apply,
    smul_comm (counit 𝓦.gr c) (i * (m + 1)).negOnePow, negOnePow_smul_smul,
    negOnePow_congr (a := (m + 1) * i + i * (m + 1)) (b := 0) (by
      rw [sub_zero, mul_comm i]; exact ⟨_, rfl⟩), Int.negOnePow_zero, one_smul]
  rw [smul_comm (counit 𝓦.gr c) m.negOnePow] at e₁
  rw [← add_zero (0 : A)]
  nth_rewrite 1 [← e₁]
  rw [← e₂]
  abel

/-- The `L∞`-algebroid with the given unary and binary brackets and the given anchor. -/
noncomputable def toLInfAlgebroid [IsScalarTower k A W] : LInfAlgebroid 𝓦 where
  q := D.q
  Q := D.Q
  isHomog_q := D.isHomog_q
  q_one := D.q_one
  isHomog_Q := D.isHomog_Q
  Q_one a := by rw [Q_apply]; simp
  Q_mul {i j a b} ha hb c := by
    have h : ∀ x, D.R (a * b) x =
        (j * (i + 1)).negOnePow • (b * D.R a x) + i.negOnePow • (a * D.R b x) := fun x ↦ by
      induction x using Decomposition.inductionOn 𝓦.gr with
      | zero => simp
      | homogeneous x => exact D.R_mul ha hb _ x x.2
      | add x y hx hy => simp only [map_add, mul_add, smul_add, hx, hy]; abel
    rw [Q_apply, Q_apply, Q_apply, h, 𝓐.d_mul ha, 𝓐.comm (𝓐.d_mem ha) hb, mul_comm (i + 1) j]
    generalize (j * (i + 1)).negOnePow = u
    simp only [mul_add, smul_add, mul_smul_comm]
    rw [smul_comm (counit 𝓦.gr c) i.negOnePow, smul_comm (counit 𝓦.gr c) u]
    abel
  isLin_Q {j b} hb i a ha x c := by
    have h : D.R b (a • x) = ((j + 1) * i).negOnePow • (a * D.R b x) := by
      induction x using Decomposition.inductionOn 𝓦.gr with
      | zero => simp
      | homogeneous x => exact D.R_smul ha hb _ x x.2
      | add x y hx hy => simp only [map_add, mul_add, smul_add, hx, hy]
    rw [Q_ι_mul, Q_ι_mul, h, smul_comm (counit 𝓦.gr c), smul_eq_mul, mul_smul_comm]
  leibniz {i j a x} ha hx c := by
    have h : ∀ z, D.B (a • x) z = i.negOnePow • a • D.B x z + D.R a (sg 𝓦.gr j z) • x := fun z ↦ by
      induction z using Decomposition.inductionOn 𝓦.gr with
      | zero => simp
      | homogeneous z =>
        rw [D.B_smul ha hx _ z z.2, sg_apply z.2, map_units_smul, smul_assoc]
      | add x y hx hy => simp only [map_add, add_smul, smul_add, hx, hy]; abel
    have hl := isHomog_letter.sg_apply (𝒳 := GSym.gr 𝓦.gr) (𝒴 := 𝓦.gr) j c
    rw [mul_zero, Int.negOnePow_zero, one_smul] at hl
    rw [q_ι_mul, q_ι_mul, Q_apply, h, D.δ_smul ha, counit_sg, ← hl]
    simp only [smul_add, add_smul, smul_assoc]
    rw [smul_comm (counit 𝓦.gr c) i.negOnePow, smul_comm (counit 𝓦.gr c) a]
    abel
  Q_Q := D.Q_Q
  jacobi := D.jacobi

end QuadData

/-- The automorphism `a ↦ (-1) ^ |a| a` of the graded algebra. -/
noncomputable def Cdga.sgnHom (𝓐 : Cdga k A) : A →+* A where
  toFun := sg 𝓐.gr 1
  map_one' := 𝓐.sg_of_mem_zero 1 SetLike.GradedOne.one_mem
  map_mul' := 𝓐.sg_mul 1
  map_zero' := map_zero _
  map_add' := map_add _

/-- The shifted module `E[1]`. -/
@[nolint unusedArguments]
def Shift (_ : Cdga k A) (E : Type*) : Type _ := E

section Shift

variable (𝓐 : Cdga k A) (E : Type*) [AddCommGroup E] [Module k E] [Module A E]

noncomputable instance (E : Type*) [AddCommGroup E] : AddCommGroup (Shift 𝓐 E) :=
  inferInstanceAs (AddCommGroup E)

noncomputable instance : Module k (Shift 𝓐 E) := inferInstanceAs (Module k E)

/-- The action `a • s x = (-1) ^ |a| s (a x)`. -/
noncomputable instance (E : Type*) [AddCommGroup E] [Module A E] : Module A (Shift 𝓐 E) :=
  Module.compHom E 𝓐.sgnHom

/-- The identity map `x ↦ s x` from `E` to `E[1]`. -/
def shift : E ≃ₗ[k] Shift 𝓐 E := LinearEquiv.refl k E

variable {E}

theorem smul_shift (a : A) (x : E) : a • shift 𝓐 E x = shift 𝓐 E (sg 𝓐.gr 1 a • x) := rfl

omit [Module A E] in
/-- The shift commutes with signs. -/
theorem shift_units_smul (u : ℤˣ) (x : E) : shift 𝓐 E (u • x) = u • shift 𝓐 E x :=
  map_units_smul (shift 𝓐 E).toLinearMap u x

variable {𝓐} in
theorem smul_shift_of_mem {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (x : E) :
    a • shift 𝓐 E x = i.negOnePow • shift 𝓐 E (a • x) := by
  rw [smul_shift, sg_apply ha, one_mul, smul_assoc, shift_units_smul]

instance [IsScalarTower k A E] : IsScalarTower k A (Shift 𝓐 E) where
  smul_assoc r a x := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    rw [smul_shift, smul_shift, map_smul (sg 𝓐.gr 1) r a, smul_assoc, (shift 𝓐 E).map_smul r]

end Shift

variable {𝓐 : Cdga k A}
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]

/-- The homogeneous parts of a graded module, with the degrees moved by one. -/
theorem isInternal_add_one {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ℳ : ℤ → Submodule R M) [Decomposition ℳ] : IsInternal fun i ↦ ℳ (i + 1) := by
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top ℳ).1 (Decomposition.isInternal ℳ)
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h.1.comp (add_left_injective 1), ?_⟩
  rw [← h.2]
  exact (Equiv.addRight (1 : ℤ)).iSup_comp (g := ℳ)

/-- The homogeneous parts of `E[1]`. -/
noncomputable def shiftGr (𝓐 : Cdga k A) (ℰ : ℤ → Submodule k E) (i : ℤ) :
    Submodule k (Shift 𝓐 E) := (ℰ (i + 1)).map (shift 𝓐 E).toLinearMap

omit [Module A E] [IsScalarTower k A E] in
theorem mem_shiftGr {ℰ : ℤ → Submodule k E} {i : ℤ} {x : E} :
    shift 𝓐 E x ∈ shiftGr 𝓐 ℰ i ↔ x ∈ ℰ (i + 1) :=
  ⟨fun ⟨_, hy, h⟩ ↦ (shift 𝓐 E).injective h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

omit [Module A E] [IsScalarTower k A E] in
variable (𝓐) in
theorem isInternal_shiftGr (ℰ : ℤ → Submodule k E) [Decomposition ℰ] :
    IsInternal (shiftGr 𝓐 ℰ) := by
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (isInternal_add_one ℰ)
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h.1.map_orderIso (Submodule.orderIsoMapComap (shift 𝓐 E)), ?_⟩
  change ⨆ i, (ℰ (i + 1)).map (shift 𝓐 E).toLinearMap = ⊤
  rw [← Submodule.map_iSup, show ⨆ i, ℰ (i + 1) = ⊤ from h.2, Submodule.map_top, LinearEquiv.range]

noncomputable instance (ℰ : ℤ → Submodule k E) [Decomposition ℰ] :
    Decomposition (shiftGr 𝓐 ℰ) := IsInternal.chooseDecomposition _ (isInternal_shiftGr 𝓐 ℰ)

/-- The shift `E[1]` of a dg module, with the differential `s x ↦ - s (d x)`. -/
noncomputable def DGModule.shift (𝓔 : DGModule 𝓐 E) : DGModule 𝓐 (Shift 𝓐 E) where
  gr := shiftGr 𝓐 𝓔.gr
  smul_mem {i j a x} ha hx := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    rw [smul_shift, mem_shiftGr, add_assoc]
    exact 𝓔.smul_mem (sg_mem ha 1) (mem_shiftGr.1 hx)
  d := -((HolFol.shift 𝓐 E).toLinearMap ∘ₗ 𝓔.d ∘ₗ (HolFol.shift 𝓐 E).symm.toLinearMap)
  d_mem {i x} hx := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    change -HolFol.shift 𝓐 E (𝓔.d x) ∈ _
    exact neg_mem (mem_shiftGr.2 (𝓔.d_mem (mem_shiftGr.1 hx)))
  d_smul {i a} ha x := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    have h : ∀ x : E, (-((HolFol.shift 𝓐 E).toLinearMap ∘ₗ 𝓔.d ∘ₗ
      (HolFol.shift 𝓐 E).symm.toLinearMap)) (HolFol.shift 𝓐 E x) =
        -HolFol.shift 𝓐 E (𝓔.d x) := fun x ↦ rfl
    rw [smul_shift_of_mem ha, smul_shift_of_mem (𝓐.d_mem ha), map_units_smul, h, h, smul_neg,
      smul_neg a, smul_shift_of_mem ha, 𝓔.d_smul ha, map_add, shift_units_smul, Int.negOnePow_succ]
    rcases Int.units_eq_one_or i.negOnePow with h | h <;>
      simp only [h, one_smul, Units.neg_smul, smul_neg, neg_neg, neg_add]
  d_d x := by
    obtain ⟨x, rfl⟩ := (HolFol.shift 𝓐 E).surjective x
    change -HolFol.shift 𝓐 E (𝓔.d (-𝓔.d x)) = 0
    rw [map_neg, 𝓔.d_d, neg_zero, map_zero, neg_zero]

omit [IsScalarTower k A E] in
theorem DGModule.shift_d (𝓔 : DGModule 𝓐 E) (x : E) :
    𝓔.shift.d (HolFol.shift 𝓐 E x) = -HolFol.shift 𝓐 E (𝓔.d x) := rfl

omit [IsScalarTower k A E] in
theorem DGModule.shift_mem (𝓔 : DGModule 𝓐 E) {i : ℤ} {x : E} :
    HolFol.shift 𝓐 E x ∈ 𝓔.shift.gr i ↔ x ∈ 𝓔.gr (i + 1) := by
  exact mem_shiftGr

/-- The structure of a dg Lie–Rinehart algebra over `𝓐` on a dg module, as in Proposition
`prop:dol-lie-rinehart`: a graded Lie bracket for which the differential is a derivation, and an
anchor by derivations of `𝓐` which is compatible with the brackets and with the differentials, such
that the Leibniz rule holds. The module need not be projective. -/
structure DGLieAlgebroid (𝓛 : DGModule 𝓐 L) where
  /-- The bracket. -/
  bracket : L →ₗ[k] L →ₗ[k] L
  /-- The anchor. -/
  anchor : L →ₗ[k] A →ₗ[k] A
  bracket_mem : ∀ {i j x y}, x ∈ 𝓛.gr i → y ∈ 𝓛.gr j → bracket x y ∈ 𝓛.gr (i + j)
  anchor_mem : ∀ {i j x a}, x ∈ 𝓛.gr i → a ∈ 𝓐.gr j → anchor x a ∈ 𝓐.gr (i + j)
  bracket_skew : ∀ {i j x y}, x ∈ 𝓛.gr i → y ∈ 𝓛.gr j →
    bracket x y = -((i * j).negOnePow • bracket y x)
  jacobi : ∀ {i j x y}, x ∈ 𝓛.gr i → y ∈ 𝓛.gr j → ∀ z,
    bracket x (bracket y z) = bracket (bracket x y) z + (i * j).negOnePow • bracket y (bracket x z)
  d_bracket : ∀ {i x}, x ∈ 𝓛.gr i → ∀ y,
    𝓛.d (bracket x y) = bracket (𝓛.d x) y + i.negOnePow • bracket x (𝓛.d y)
  anchor_mul : ∀ {i j x a}, x ∈ 𝓛.gr i → a ∈ 𝓐.gr j → ∀ b,
    anchor x (a * b) = anchor x a * b + (i * j).negOnePow • (a * anchor x b)
  anchor_smul : ∀ a x b, anchor (a • x) b = a * anchor x b
  anchor_bracket : ∀ {i j x y}, x ∈ 𝓛.gr i → y ∈ 𝓛.gr j → ∀ a,
    anchor (bracket x y) a = anchor x (anchor y a) - (i * j).negOnePow • anchor y (anchor x a)
  anchor_d : ∀ {i x}, x ∈ 𝓛.gr i → ∀ a,
    anchor (𝓛.d x) a = 𝓐.d (anchor x a) - i.negOnePow • anchor x (𝓐.d a)
  leibniz : ∀ {i j x a}, x ∈ 𝓛.gr i → a ∈ 𝓐.gr j → ∀ y,
    bracket x (a • y) = anchor x a • y + (i * j).negOnePow • a • bracket x y

namespace DGLieAlgebroid

/-- Three signed terms which cancel, as in the identity for the anchor of a bracket. -/
private theorem signs_cancel {X : Type*} [AddCommGroup X] {α β γ ε : ℤˣ} (h : α = γ * ε)
    (h' : β = -γ) (x y : X) : α • x + β • y + γ • (y - ε • x) = 0 := by
  rw [h, h', smul_sub, smul_smul, Units.neg_smul]
  abel

/-- Three signed terms which cancel, as in the identity for the anchor of a differential. -/
private theorem signs_cancel'' {X : Type*} [AddCommGroup X] {α β γ ε : ℤˣ} (h : α = γ)
    (h' : β = -(γ * ε)) (x y : X) : α • x + β • y + -(γ • (x - ε • y)) = 0 := by
  rw [h, h', smul_sub, smul_smul, Units.neg_smul]
  abel

/-- Three signed terms which cancel, as in the Jacobi identity. -/
private theorem signs_cancel' {X : Type*} [AddCommGroup X] {α β γ ε : ℤˣ} (h : α = -γ)
    (h' : β = -(γ * ε)) (x y : X) : α • x + β • y + γ • (x + ε • y) = 0 := by
  rw [h, h', smul_add, smul_smul, Units.neg_smul, Units.neg_smul]
  abel

section Shifted

variable {𝓛 : DGModule 𝓐 L} (Λ : DGLieAlgebroid 𝓛)

omit [IsScalarTower k A L] in
/-- The Leibniz rule in the first variable. -/
theorem bracket_smul_left {i p l : ℤ} {a : A} {x z : L} (ha : a ∈ 𝓐.gr i) (hx : x ∈ 𝓛.gr p)
    (hz : z ∈ 𝓛.gr l) : Λ.bracket (a • x) z =
      a • Λ.bracket x z - ((i + p) * l).negOnePow • Λ.anchor z a • x := by
  rw [Λ.bracket_skew (𝓛.smul_mem ha hx) hz, Λ.leibniz hz ha, Λ.bracket_skew hx hz, smul_add,
    negOnePow_smul_smul, smul_neg, smul_comm a,
    negOnePow_congr (a := (i + p) * l + l * i) (b := p * l) (by
      simp only [Int.even_add, Int.even_sub, Int.even_mul]; tauto)]
  abel

/-- The shifted binary bracket `s x, s y ↦ (-1) ^ |x| s [x, y]`. -/
noncomputable def shiftBracket : Shift 𝓐 L →ₗ[k] Shift 𝓐 L →ₗ[k] Shift 𝓐 L :=
  LinearMap.mk₂ k (fun x y ↦ shift 𝓐 L
      (Λ.bracket (sg 𝓛.gr 1 ((shift 𝓐 L).symm x)) ((shift 𝓐 L).symm y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

omit [IsScalarTower k A L] in
theorem shiftBracket_apply {i : ℤ} {x : L} (hx : x ∈ 𝓛.gr i) (y : L) :
    Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L y) = i.negOnePow • shift 𝓐 L (Λ.bracket x y) := by
  change shift 𝓐 L (Λ.bracket (sg 𝓛.gr 1 x) y) = _
  rw [sg_apply hx, one_mul, map_units_smul, LinearMap.smul_apply, shift_units_smul]

/-- The anchor on the shifted module, `s x ↦ (-1) ^ (|a| (|x| - 1)) ρ x a`. -/
noncomputable def shiftAnchor : A →ₗ[k] Shift 𝓐 L →ₗ[k] A :=
  (DirectSum.toModule k ℤ (Shift 𝓐 L →ₗ[k] A) fun j ↦
    (j.negOnePow • (Λ.anchor ∘ₗ sg 𝓛.gr j ∘ₗ (shift 𝓐 L).symm.toLinearMap).flip) ∘ₗ
      (𝓐.gr j).subtype) ∘ₗ (decomposeLinearEquiv 𝓐.gr).toLinearMap

omit [IsScalarTower k A L] in
theorem shiftAnchor_apply {i j : ℤ} {a : A} {x : L} (ha : a ∈ 𝓐.gr j) (hx : x ∈ 𝓛.gr i) :
    Λ.shiftAnchor a (shift 𝓐 L x) = (j * (i - 1)).negOnePow • Λ.anchor x a := by
  have h : Λ.shiftAnchor a =
      (j.negOnePow • (Λ.anchor ∘ₗ sg 𝓛.gr j ∘ₗ (shift 𝓐 L).symm.toLinearMap).flip) a := by
    simp only [shiftAnchor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      decomposeLinearEquiv_apply]
    rw [decompose_of_mem 𝓐.gr ha, ← lof_eq_of k, toModule_lof]
    rfl
  rw [h]
  change j.negOnePow • Λ.anchor (sg 𝓛.gr j x) a = _
  rw [sg_apply hx, map_units_smul, LinearMap.smul_apply, negOnePow_smul_smul]
  congr 1
  sign

omit [IsScalarTower k A L] in
theorem shiftBracket_symm {i j : ℤ} {x y : L} (hx : x ∈ 𝓛.gr (i + 1)) (hy : y ∈ 𝓛.gr (j + 1)) :
    Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L y) =
      (i * j).negOnePow • Λ.shiftBracket (shift 𝓐 L y) (shift 𝓐 L x) := by
  rw [Λ.shiftBracket_apply hx, Λ.shiftBracket_apply hy, Λ.bracket_skew hx hy, map_neg,
    shift_units_smul, smul_neg, negOnePow_smul_smul, negOnePow_smul_smul, ← Units.neg_smul,
    ← Int.negOnePow_succ]
  congr 1
  sign

omit [IsScalarTower k A L] in
theorem shiftAnchor_mul {i j l : ℤ} {a b : A} {x : L} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j)
    (hx : x ∈ 𝓛.gr (l + 1)) : Λ.shiftAnchor (a * b) (shift 𝓐 L x) =
      (j * (i + 1)).negOnePow • (b * Λ.shiftAnchor a (shift 𝓐 L x)) +
        i.negOnePow • (a * Λ.shiftAnchor b (shift 𝓐 L x)) := by
  rw [Λ.shiftAnchor_apply (SetLike.mul_mem_graded ha hb) hx, Λ.shiftAnchor_apply ha hx,
    Λ.shiftAnchor_apply hb hx, Λ.anchor_mul hx ha, mul_smul_comm, mul_smul_comm,
    𝓐.comm hb (Λ.anchor_mem hx ha), smul_add, negOnePow_smul_smul, negOnePow_smul_smul,
    negOnePow_smul_smul, negOnePow_smul_smul]
  congr 2 <;> sign

omit [IsScalarTower k A L] in
theorem shiftAnchor_smul {i j l : ℤ} {a b : A} {x : L} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j)
    (hx : x ∈ 𝓛.gr (l + 1)) : Λ.shiftAnchor b (a • shift 𝓐 L x) =
      ((j + 1) * i).negOnePow • (a * Λ.shiftAnchor b (shift 𝓐 L x)) := by
  rw [smul_shift_of_mem ha, map_units_smul, Λ.shiftAnchor_apply hb (𝓛.smul_mem ha hx),
    Λ.shiftAnchor_apply hb hx, Λ.anchor_smul, mul_smul_comm, negOnePow_smul_smul,
    negOnePow_smul_smul]
  congr 1
  sign

omit [IsScalarTower k A L] in
theorem shiftBracket_smul {i j l : ℤ} {a : A} {x z : L} (ha : a ∈ 𝓐.gr i)
    (hx : x ∈ 𝓛.gr (j + 1)) (hz : z ∈ 𝓛.gr (l + 1)) :
    Λ.shiftBracket (a • shift 𝓐 L x) (shift 𝓐 L z) =
      i.negOnePow • a • Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L z) +
        (j * l).negOnePow • Λ.shiftAnchor a (shift 𝓐 L z) • shift 𝓐 L x := by
  rw [smul_shift_of_mem ha, map_units_smul, LinearMap.smul_apply,
    Λ.shiftBracket_apply (𝓛.smul_mem ha hx), Λ.shiftBracket_apply hx, Λ.shiftAnchor_apply ha hz,
    Λ.bracket_smul_left ha hx hz, map_sub, shift_units_smul, smul_comm a, smul_shift_of_mem ha,
    smul_assoc, smul_shift_of_mem (Λ.anchor_mem hz ha)]
  simp only [smul_sub, negOnePow_smul_smul]
  rw [sub_eq_add_neg, ← Units.neg_smul, ← Int.negOnePow_succ]
  congr 2 <;> sign

omit [IsScalarTower k A L] in
theorem shift_d_shiftBracket {i : ℤ} {x : L} (hx : x ∈ 𝓛.gr (i + 1)) (y : L) :
    Λ.shiftBracket (𝓛.shift.d (shift 𝓐 L x)) (shift 𝓐 L y) +
      𝓛.shift.d (Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L y)) +
        i.negOnePow • Λ.shiftBracket (shift 𝓐 L x) (𝓛.shift.d (shift 𝓐 L y)) = 0 := by
  rw [𝓛.shift_d, 𝓛.shift_d, map_neg, map_neg, LinearMap.neg_apply,
    Λ.shiftBracket_apply (𝓛.d_mem hx), Λ.shiftBracket_apply hx, Λ.shiftBracket_apply hx,
    map_units_smul, 𝓛.shift_d, Λ.d_bracket hx, map_add, shift_units_smul, Int.negOnePow_succ,
    Int.negOnePow_succ]
  rcases Int.units_eq_one_or i.negOnePow with h | h <;>
    simp only [h, one_smul, Units.neg_smul, smul_neg, neg_neg, neg_add] <;> abel

omit [IsScalarTower k A L] in
theorem shiftBracket_shiftBracket {i j : ℤ} {x y : L} (hx : x ∈ 𝓛.gr (i + 1))
    (hy : y ∈ 𝓛.gr (j + 1)) (z : L) :
    Λ.shiftBracket (Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L y)) (shift 𝓐 L z) +
      ((i + 1) * j).negOnePow •
        Λ.shiftBracket (shift 𝓐 L y) (Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L z)) +
      i.negOnePow •
        Λ.shiftBracket (shift 𝓐 L x) (Λ.shiftBracket (shift 𝓐 L y) (shift 𝓐 L z)) = 0 := by
  simp only [Λ.shiftBracket_apply hx, Λ.shiftBracket_apply hy, map_units_smul,
    LinearMap.smul_apply, Λ.shiftBracket_apply (Λ.bracket_mem hx hy), Λ.jacobi hx hy z, map_add,
    shift_units_smul, negOnePow_smul_smul]
  refine signs_cancel' ?_ ?_ _ _
  · rw [← Int.negOnePow_succ]; sign
  · rw [← Int.negOnePow_add, ← Int.negOnePow_succ]; sign

omit [IsScalarTower k A L] in
theorem d_shiftAnchor {m i : ℤ} {a : A} {x : L} (ha : a ∈ 𝓐.gr m) (hx : x ∈ 𝓛.gr (i + 1)) :
    𝓐.d (Λ.shiftAnchor a (shift 𝓐 L x)) + Λ.shiftAnchor (𝓐.d a) (shift 𝓐 L x) +
      m.negOnePow • Λ.shiftAnchor a (𝓛.shift.d (shift 𝓐 L x)) = 0 := by
  rw [𝓛.shift_d, map_neg, Λ.shiftAnchor_apply ha hx, Λ.shiftAnchor_apply (𝓐.d_mem ha) hx,
    Λ.shiftAnchor_apply ha (𝓛.d_mem hx), Λ.anchor_d hx, map_units_smul, smul_neg,
    negOnePow_smul_smul]
  exact signs_cancel'' (by sign) (by rw [← Int.negOnePow_add, ← Int.negOnePow_succ]; sign) _ _

omit [IsScalarTower k A L] in
theorem shiftAnchor_shiftAnchor {m i j : ℤ} {a : A} {x z : L} (ha : a ∈ 𝓐.gr m)
    (hx : x ∈ 𝓛.gr (i + 1)) (hz : z ∈ 𝓛.gr (j + 1)) :
    Λ.shiftAnchor (Λ.shiftAnchor a (shift 𝓐 L x)) (shift 𝓐 L z) +
      (i * j).negOnePow • Λ.shiftAnchor (Λ.shiftAnchor a (shift 𝓐 L z)) (shift 𝓐 L x) +
      m.negOnePow • Λ.shiftAnchor a (Λ.shiftBracket (shift 𝓐 L x) (shift 𝓐 L z)) = 0 := by
  simp only [Λ.shiftBracket_apply hx, Λ.shiftAnchor_apply ha hx, Λ.shiftAnchor_apply ha hz,
    map_units_smul, LinearMap.smul_apply, Λ.shiftAnchor_apply (Λ.anchor_mem hx ha) hz,
    Λ.shiftAnchor_apply (Λ.anchor_mem hz ha) hx,
    Λ.shiftAnchor_apply ha (Λ.bracket_mem hx hz), Λ.anchor_bracket hx hz, negOnePow_smul_smul]
  refine signs_cancel ?_ ?_ _ _
  · rw [← Int.negOnePow_add]; sign
  · rw [← Int.negOnePow_succ]
    exact negOnePow_congr ⟨i * j - m - 1, by ring⟩

/-- The shifted brackets and the shifted anchor of a dg Lie algebroid. -/
noncomputable def quadData : QuadData 𝓛.shift.toGrModule where
  δ := 𝓛.shift.d
  B := Λ.shiftBracket
  R := Λ.shiftAnchor
  δ_mem := 𝓛.shift.d_mem
  B_mem {i j x y} hx hy := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
    replace hx := 𝓛.shift_mem.1 hx
    replace hy := 𝓛.shift_mem.1 hy
    rw [Λ.shiftBracket_apply hx]
    refine units_smul_mem _ _ (𝓛.shift_mem.2 ?_)
    rw [show i + j + 1 + 1 = i + 1 + (j + 1) by ring]
    exact Λ.bracket_mem hx hy
  R_mem {i j a x} ha hx := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    replace hx := 𝓛.shift_mem.1 hx
    rw [Λ.shiftAnchor_apply ha hx, show i + j + 1 = j + 1 + i by ring]
    exact units_smul_mem _ _ (Λ.anchor_mem hx ha)
  B_symm i j x hx y hy := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
    exact Λ.shiftBracket_symm (𝓛.shift_mem.1 hx) (𝓛.shift_mem.1 hy)
  R_mul ha hb l x hx := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    exact Λ.shiftAnchor_mul ha hb (𝓛.shift_mem.1 hx)
  R_smul ha hb l x hx := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    exact Λ.shiftAnchor_smul ha hb (𝓛.shift_mem.1 hx)
  δ_smul ha x := by rw [𝓛.shift.d_smul ha x, add_comm]
  B_smul {i j a x} ha hx l z hz := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨z, rfl⟩ := (shift 𝓐 L).surjective z
    exact Λ.shiftBracket_smul ha (𝓛.shift_mem.1 hx) (𝓛.shift_mem.1 hz)
  δ_δ := 𝓛.shift.d_d
  δ_B {i x} hx y := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
    exact Λ.shift_d_shiftBracket (𝓛.shift_mem.1 hx) y
  B_B {i j x y} hx hy z := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨y, rfl⟩ := (shift 𝓐 L).surjective y
    obtain ⟨z, rfl⟩ := (shift 𝓐 L).surjective z
    exact Λ.shiftBracket_shiftBracket (𝓛.shift_mem.1 hx) (𝓛.shift_mem.1 hy) z
  d_R ha i x hx := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    exact Λ.d_shiftAnchor ha (𝓛.shift_mem.1 hx)
  R_R {m i a x} ha hx j z hz := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    obtain ⟨z, rfl⟩ := (shift 𝓐 L).surjective z
    exact Λ.shiftAnchor_shiftAnchor ha (𝓛.shift_mem.1 hx) (𝓛.shift_mem.1 hz)

end Shifted

/-- **The `L∞`-algebroid of a dg Lie algebroid.** On the shifted module `𝓛[1]` there is a structure
of an `L∞`-algebroid with unary bracket `s x ↦ - s (d x)`, binary bracket
`s x, s y ↦ (-1) ^ |x| s [x, y]`, no brackets with more than two inputs, anchor
`s x ↦ (-1) ^ (|a| (|x| - 1)) ρ x a`, and no higher anchors. -/
theorem exists_toLInf {𝓛 : DGModule 𝓐 L} (Λ : DGLieAlgebroid 𝓛) :
    ∃ ℓ : LInfAlgebroid 𝓛.shift.toGrModule,
      (∀ x, ℓ.q (ι 𝓛.shift.gr (shift 𝓐 L x)) = -shift 𝓐 L (𝓛.d x)) ∧
      (∀ i, ∀ x ∈ 𝓛.gr i, ∀ y, ℓ.q (ι 𝓛.shift.gr (shift 𝓐 L x) * ι 𝓛.shift.gr (shift 𝓐 L y)) =
        i.negOnePow • shift 𝓐 L (Λ.bracket x y)) ∧
      (∀ n ≥ 3, ∀ c ∈ ar 𝓛.shift.gr n, ℓ.q c = 0) ∧
      (∀ i j, ∀ x ∈ 𝓛.gr i, ∀ a ∈ 𝓐.gr j,
        ℓ.Q a (ι 𝓛.shift.gr (shift 𝓐 L x)) = (j * (i - 1)).negOnePow • Λ.anchor x a) ∧
      ℓ.StrictAnchor := by
  have hc : ∀ y : Shift 𝓐 L, counit 𝓛.shift.gr (ι 𝓛.shift.gr y) = 0 := fun y ↦ by
    simpa using counit_ι_mul (𝒲 := 𝓛.shift.gr) y 1
  refine ⟨Λ.quadData.toLInfAlgebroid, fun x ↦ ?_, fun i x hx y ↦ ?_, fun n hn c hc ↦ ?_,
    fun i j x hx a ha ↦ ?_, fun a x y c ↦ ?_⟩
  · exact Λ.quadData.q_ι _
  · refine (Λ.quadData.q_ι_mul _ _).trans ?_
    rw [hc, zero_smul, zero_add, letter_ι]
    exact Λ.shiftBracket_apply hx y
  · exact Λ.quadData.q_eq_zero hn hc
  · have h := Λ.quadData.Q_ι_mul a (shift 𝓐 L x) 1
    rw [mul_one, counit_one, one_smul] at h
    exact h.trans (Λ.shiftAnchor_apply ha hx)
  · refine (Λ.quadData.Q_ι_mul a x _).trans ?_
    rw [counit_ι_mul, zero_smul]

end DGLieAlgebroid

section Transfer

variable {A₀ : Type*} [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ E] [IsScalarTower A₀ A E] [Module A₀ L] [IsScalarTower A₀ A L]
variable {V : Type*} [AddCommGroup V] [Module A₀ V]
variable {L₀ : Type*} [AddCommGroup L₀] [Module A₀ L₀]

/-- The action of `A₀` on `E[1]`, through its image in `𝓐`. This is not a global instance, since for
`A₀ = k` it is a second `k`-module structure on `E[1]`, which is equal to the first one, but not by
definition. -/
@[reducible]
noncomputable def shiftModule (𝓐 : Cdga k A) (A₀ : Type*) [CommRing A₀] [Algebra A₀ A] (E : Type*)
    [AddCommGroup E] [Module A E] : Module A₀ (Shift 𝓐 E) :=
  Module.compHom (Shift 𝓐 E) (algebraMap A₀ A)

attribute [local instance low] shiftModule

theorem isScalarTower_shift (𝓐 : Cdga k A) (A₀ : Type*) [CommRing A₀] [Algebra A₀ A] (E : Type*)
    [AddCommGroup E] [Module A E] : IsScalarTower A₀ A (Shift 𝓐 E) where
  smul_assoc r a x := by
    change (r • a) • x = algebraMap A₀ A r • a • x
    rw [Algebra.smul_def, mul_smul]

attribute [local instance low] isScalarTower_shift

/-- The map `p[1] : E[1] → L[1]`. -/
noncomputable def shiftHom (𝓐 : Cdga k A) (p : E →ₗ[A] L) : Shift 𝓐 E →ₗ[A] Shift 𝓐 L where
  toFun x := shift 𝓐 L (p ((shift 𝓐 E).symm x))
  map_add' _ _ := by simp
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    rw [smul_shift, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul]
    rfl

section ShiftInc

omit [IsScalarTower k A E] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The shift is linear over `A₀`, since `A₀` maps to elements of degree zero. -/
theorem shift_smul_of_isFormAlgebra (h : 𝓐.IsFormAlgebra A₀) (r : A₀) (x : E) :
    shift 𝓐 E (r • x) = r • shift 𝓐 E x := by
  change _ = algebraMap A₀ A r • shift 𝓐 E x
  rw [smul_shift, 𝓐.sg_of_mem_zero 1 (h.algebraMap_mem r), algebraMap_smul]

/-- The composition of a linear map over `A₀` with the shift. -/
noncomputable def shiftInc (h : 𝓐.IsFormAlgebra A₀) (f : V →ₗ[A₀] E) : V →ₗ[A₀] Shift 𝓐 E where
  toFun v := shift 𝓐 E (f v)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r v := by rw [map_smul, shift_smul_of_isFormAlgebra h]; rfl

/-- The sign `a ↦ (-1) ^ |a| a` is an involution. -/
theorem Cdga.sg_one_sg_one (𝓐 : Cdga k A) (a : A) : sg 𝓐.gr 1 (sg 𝓐.gr 1 a) = a := by
  refine LinearMap.congr_fun (f := sg 𝓐.gr 1 ∘ₗ sg 𝓐.gr 1) (g := .id)
    (hom_ext_of_mem (𝒲 := 𝓐.gr) fun i a ha ↦ ?_) a
  rw [LinearMap.comp_apply, sg_apply (sg_mem ha 1), sg_apply ha, negOnePow_smul_smul,
    LinearMap.id_apply, negOnePow_congr (b := 0) (by simp), Int.negOnePow_zero, one_smul]

/-- The sign operator of `𝓐` as an automorphism over `A₀`. -/
noncomputable def sgnEquiv (h : 𝓐.IsFormAlgebra A₀) : A ≃ₗ[A₀] A :=
  LinearEquiv.ofInvolutive
    { toFun := sg 𝓐.gr 1
      map_add' := map_add _
      map_smul' := fun r a ↦ by
        rw [Algebra.smul_def, 𝓐.sg_mul, 𝓐.sg_of_mem_zero 1 (h.algebraMap_mem r),
          ← Algebra.smul_def]
        rfl } 𝓐.sg_one_sg_one

omit [IsScalarTower k A E] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The extension of the shifted inclusion is bijective, since it is the given extension composed
with the sign operator on `A`. -/
theorem bijective_extMap_shiftInc (h : 𝓐.IsFormAlgebra A₀) {f : V →ₗ[A₀] E}
    (hf : Function.Bijective (extMap (A := A) f)) :
    Function.Bijective (extMap (A := A) (shiftInc h f)) := by
  have e : ⇑(extMap (A := A) (shiftInc h f)) =
      shift 𝓐 E ∘ extMap (A := A) f ∘ LinearEquiv.rTensor V (sgnEquiv h) := funext fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a v => rfl
    | add t t' ht ht' =>
      simp only [Function.comp_apply] at ht ht' ⊢
      rw [map_add, ht, ht', map_add, map_add, map_add]
  rw [e]
  exact (shift 𝓐 E).bijective.comp (hf.comp (LinearEquiv.bijective _))

end ShiftInc

omit [IsScalarTower k A E] [IsScalarTower k A L] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The shift of an adapted resolution. -/
theorem AdaptedResolution.exists_shift (h : 𝓐.IsFormAlgebra A₀) {t : ℤ} {𝓔 : DGModule 𝓐 E}
    {𝓛 : DGModule 𝓐 L} (R : AdaptedResolution A₀ V L₀ t 𝓔 𝓛) :
    ∃ R' : AdaptedResolution A₀ V L₀ (t - 1) 𝓔.shift 𝓛.shift,
      R'.r = R.r ∧ R'.p = shiftHom 𝓐 R.p := by
  let R' : AdaptedResolution A₀ V L₀ (t - 1) 𝓔.shift 𝓛.shift :=
    { r := R.r
      gr := fun i ↦ R.gr (i + 1)
      decomposition := IsInternal.chooseDecomposition _ (isInternal_add_one R.gr)
      gr_eq_bot := fun i hi ↦ R.gr_eq_bot (i + 1) (by omega)
      projective := fun i ↦ R.projective (i + 1)
      incV := shiftInc h R.incV
      incV_mem := fun hv ↦ 𝓔.shift_mem.2 (R.incV_mem hv)
      bijective_incV := bijective_extMap_shiftInc h R.bijective_incV
      incL := shiftInc h R.incL
      incL_mem := fun l ↦ 𝓛.shift_mem.2 (by rw [sub_add_cancel]; exact R.incL_mem l)
      bijective_incL := bijective_extMap_shiftInc h R.bijective_incL
      d₀ := -R.d₀
      d₀_mem := fun hv ↦ neg_mem (R.d₀_mem hv)
      d_incV := fun v ↦ by
        have key : 𝓐.posPart E ≤ (𝓐.posPart (Shift 𝓐 E)).comap (shift 𝓐 E).toLinearMap :=
          Cdga.posPart_le fun i hi a ha x ↦ by
            have e : shift 𝓐 E (a • x) = a • i.negOnePow • shift 𝓐 E x := by
              rw [smul_comm a, smul_shift_of_mem ha, negOnePow_smul_smul, negOnePow_congr (b := 0)
                (by rw [sub_zero]; exact ⟨i, rfl⟩), Int.negOnePow_zero, one_smul]
            rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, e]
            exact Cdga.smul_mem_posPart hi ha _
        have e : 𝓔.shift.d (shiftInc h R.incV v) - shiftInc h R.incV ((-R.d₀) v) =
            -shift 𝓐 E (𝓔.d (R.incV v) - R.incV (R.d₀ v)) := by
          rw [LinearMap.neg_apply, map_neg, map_sub, sub_neg_eq_add, neg_sub, sub_eq_add_neg,
            add_comm]
          rfl
        rw [e]
        exact neg_mem (key (R.d_incV v))
      p₀ := R.p₀
      p₀_eq_zero := fun hi hv ↦ R.p₀_eq_zero (by omega) hv
      p₀_surjective := R.p₀_surjective
      p₀_d₀ := fun v ↦ by rw [LinearMap.neg_apply, map_neg, R.p₀_d₀, neg_zero]
      exact_p₀ := fun v hv h0 ↦ by
        rw [sub_add_cancel] at hv
        obtain ⟨u, hu, rfl⟩ := R.exact_p₀ v hv h0
        exact ⟨-u, neg_mem (by rwa [sub_add_cancel]), by rw [LinearMap.neg_apply, map_neg, neg_neg]⟩
      d₀_d₀ := fun v ↦ by
        rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, R.d₀_d₀, neg_zero, neg_zero]
      exact_d₀ := fun i hi v hv h0 ↦ by
        obtain ⟨u, hu, rfl⟩ := R.exact_d₀ (i + 1) (by omega) v hv
          (by rwa [LinearMap.neg_apply, neg_eq_zero] at h0)
        refine ⟨-u, neg_mem ?_, by rw [LinearMap.neg_apply, map_neg, neg_neg]⟩
        rwa [show i + 1 - 1 = i - 1 + 1 by ring] at hu
      p := shiftHom 𝓐 R.p
      p_incV := fun v ↦ congrArg (shift 𝓐 L) (R.p_incV v)
      p_d := fun x ↦ by
        obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
        change shift 𝓐 L (R.p (-𝓔.d x)) = -shift 𝓐 L (𝓛.d (R.p x))
        rw [map_neg, R.p_d, map_neg] }
  exact ⟨R', rfl, rfl⟩

/-- **Adapted kernel transfer** (the algebraic form of Theorem `thm:adapted-transfer`). Let
`p : 𝓔 → 𝓛` be an adapted resolution of length `r` of a dg Lie algebroid. Then there is an
`L∞`-algebroid on `𝓔`, given by its shifted brackets `s.q` and anchors `s.Q` on `𝓔[1]`, such that

* the unary bracket is the given differential;
* the anchor is the anchor of `𝓛` composed with `p`, and there are no higher anchors;
* `p l₂(x, y) = [p x, p y]`, where `s l₂(x, y)` is `(-1) ^ |x|` times the shifted binary bracket;
* `p l_n = 0` for `n ≥ 3`;
* `l_n = 0` for `n > r + 2`.

The theorem `HolFol.exists_adapted_transfer_strict` says the same in terms of strict morphisms. That
`p` is a quasi-isomorphism is `HolFol.AdaptedResolution.isQuasiIso`. Continuity and locality of the
brackets are not part of the statement. -/
theorem exists_adapted_transfer [Algebra ℚ k] (h : 𝓐.IsFormAlgebra A₀) {𝓔 : DGModule 𝓐 E}
    {𝓛 : DGModule 𝓐 L} (Λ : DGLieAlgebroid 𝓛) (R : AdaptedResolution A₀ V L₀ 0 𝓔 𝓛) :
    ∃ s : LInfAlgebroid 𝓔.shift.toGrModule,
      (∀ x, s.q (ι 𝓔.shift.gr (shift 𝓐 E x)) = -shift 𝓐 E (𝓔.d x)) ∧
      (∀ i j, ∀ x ∈ 𝓔.gr i, ∀ a ∈ 𝓐.gr j,
        s.Q a (ι 𝓔.shift.gr (shift 𝓐 E x)) = (j * (i - 1)).negOnePow • Λ.anchor (R.p x) a) ∧
      s.StrictAnchor ∧
      (∀ i, ∀ x ∈ 𝓔.gr i, ∀ y,
        R.p ((shift 𝓐 E).symm
          (s.q (ι 𝓔.shift.gr (shift 𝓐 E x) * ι 𝓔.shift.gr (shift 𝓐 E y)))) =
            i.negOnePow • Λ.bracket (R.p x) (R.p y)) ∧
      (∀ n ≥ 3, ∀ c ∈ ar 𝓔.shift.gr n, R.p ((shift 𝓐 E).symm (s.q c)) = 0) ∧
      ∀ n > R.r + 2, ∀ c ∈ ar 𝓔.shift.gr n, s.q c = 0 := by
  obtain ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ := Λ.exists_toLInf
  have H := R.exists_shift h
  rw [zero_sub] at H
  obtain ⟨R', hr, hp⟩ := H
  obtain ⟨s, hs₁, hs, hs₂⟩ := R'.exists_lInfAlgebroid h ℓ fun x ↦ by
    obtain ⟨x, rfl⟩ := (shift 𝓐 L).surjective x
    exact h₁ x
  obtain ⟨hs₂, hs₃⟩ := hs₂ h₅
  have hp' : ∀ x, R'.p.restrictScalars k (shift 𝓐 E x) = shift 𝓐 L (R.p x) := fun x ↦ by
    rw [hp]; rfl
  have hp'' : ∀ y, R.p ((shift 𝓐 E).symm y) = (shift 𝓐 L).symm (R'.p y) := fun y ↦ by
    rw [hp]; rfl
  refine ⟨s, fun x ↦ hs₁ _, fun i j x hx a ha ↦ ?_, hs₂, fun i x hx y ↦ ?_, fun n hn c hc ↦ ?_,
    fun n hn ↦ hs₃ n (by rwa [hr])⟩
  · rw [hs.map_Q, GSym.map_ι, hp']
    exact h₄ i j _ (R.p_mem i x hx) a ha
  · rw [hp'', hs.map_q, map_mul, GSym.map_ι, GSym.map_ι, hp', hp', h₂ i _ (R.p_mem i x hx),
      ← shift_units_smul, LinearEquiv.symm_apply_apply]
  · rw [hp'', hs.map_q, h₃ n hn _ (GSym.map_mem_wt _ _ _ hc), map_zero]

end Transfer

end HolFol
