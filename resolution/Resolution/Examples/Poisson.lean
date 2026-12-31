module

public import Resolution.Examples.Isotropy
public import Resolution.Examples.LieModels
public import Resolution.Quadratic.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Poisson structure of a quadratic-orbit family in three variables

Let `B` be a smooth family of symmetric forms on `ℝ³` and `f = B ξ`. The bracket
`{g, h} = f · (∇g × ∇h)`, where `∇` is the gradient in the fibre directions, is a Poisson bracket:
it is skew symmetric, and it satisfies the Leibniz rule and the Jacobi identity. The functions of
the parameter and the quadratic form `B(ξ, ξ)` are Casimir functions, and the Hamiltonian fields
generate the quadratic-orbit module of `B`.

Let `B` be diagonal with the entries `b`. The cotangent Lie algebra at a point `(s, 0)` is the sum
of `ℝ³` with the bracket `[u, v]ᵢ = bᵢ(s) (u × v)ᵢ` and of the covectors of the parameter space,
which are central. The first summand alone is the isotropy of the module at every point `(s, y)`
where `f` vanishes and where every smooth solution `c` of `c × f = 0` near this point vanishes.
Such a `c` is a relation between the Hamiltonian fields of the three coordinates.

These are the general parts of Example 9.4 and of the remarks after Proposition 9.6 of the paper.
-/

@[expose] public section

noncomputable section

open Filter Matrix MvPolynomial Topology TopologicalSpace VectorField
open scoped ContDiff Matrix

namespace Resolution

/-! ### The bracket over a ring with vertical derivations -/

namespace QuadraticData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (A : QuadraticData 𝕜 R 3)

/-- The bracket `{g, h} = f · (∇g × ∇h)`, where `f` is the covector `B(ξ, ·)`. -/
def poisson (g h : R) : R :=
  A.gradient ⬝ᵥ crossProduct (fun i ↦ A.vertical i g) fun i ↦ A.vertical i h

/-- The bracket in components. -/
private theorem poisson_apply (g h : R) : A.poisson g h =
    A.gradient 0 * (A.vertical 1 g * A.vertical 2 h - A.vertical 2 g * A.vertical 1 h) +
      A.gradient 1 * (A.vertical 2 g * A.vertical 0 h - A.vertical 0 g * A.vertical 2 h) +
      A.gradient 2 * (A.vertical 0 g * A.vertical 1 h - A.vertical 1 g * A.vertical 0 h) := by
  simp [poisson, cross_apply, dotProduct, Fin.sum_univ_three]

/-- **The Jacobi identity.** It holds because the family of forms is symmetric and its coefficients
are constant in the fibre directions. -/
theorem poisson_jacobi (g h k : R) :
    A.poisson g (A.poisson h k) + A.poisson h (A.poisson k g) + A.poisson k (A.poisson g h) =
      0 := by
  have comm (i j : Fin 3) (r : R) :
      A.vertical i (A.vertical j r) = A.vertical j (A.vertical i r) := by
    have h := DFunLike.congr_fun (A.vertical_comm i j) r
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
  have symm (i j : Fin 3) : A.form i j = A.form j i := A.symm.apply j i
  simp only [poisson_apply, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    A.vertical_gradient, comm 1 0, comm 2 0, comm 2 1, symm 1 0, symm 2 0, symm 2 1]
  ring

end QuadraticData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}

/-! ### The values of the fields -/

/-- Where the covector `f = B ξ` is nonzero, the values of the fields `Xᵢⱼ` span its kernel in the
space of the vertical vectors (Example 9.4). -/
theorem mem_span_quadraticField_iff {B : Matrix (Fin n) (Fin n) (smoothOn V)} {x : E × Coord n}
    {k : Fin n} (hk : value (gradient B k) x ≠ 0) (v : E × Coord n) :
    v ∈ Submodule.span ℝ (Set.range fun a : Fin n × Fin n ↦ quadraticField B a.1 a.2 x) ↔
      v.1 = 0 ∧ ∑ i, v.2 i * value (gradient B i) x = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v h =>
      obtain ⟨a, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      simp [quadraticField, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
      ring
    | zero => simp
    | add v w _ _ hv hw =>
      exact ⟨by simp [hv.1, hw.1], by simp [add_mul, Finset.sum_add_distrib, hv.2, hw.2]⟩
    | smul t v _ hv => exact ⟨by simp [hv.1], by simp [mul_assoc, ← Finset.mul_sum, hv.2]⟩
  · rintro ⟨h₁, h₂⟩
    have eq : v = ∑ i, (v.2 i / value (gradient B k) x) • quadraticField B k i x := by
      refine Prod.ext (by simp [quadraticField, Prod.fst_sum, h₁]) (_root_.funext fun j ↦ ?_)
      have zero : ∑ i, v.2 i / value (gradient B k) x * value (gradient B i) x = 0 := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h₂, zero_div]
      simp [quadraticField, Prod.snd_sum, mul_sub, zero, hk, Pi.single_apply]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)

variable {B : Matrix (Fin 3) (Fin 3) (smoothOn V)}

/-! ### The bracket of smooth functions -/

/-- The covector `f = B ξ` at a point. -/
def gradientVector (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (x : E × Coord 3) : Coord 3 :=
  fun i ↦ value (gradient B i) x

/-- The gradient of a function in the fibre directions. -/
def verticalGradient (g : E × Coord 3 → ℝ) (x : E × Coord 3) : Coord 3 :=
  fun i ↦ fderiv ℝ g x (0, Pi.single i 1)

/-- The bracket `{g, h} = f · (∇g × ∇h)`. -/
def poissonBracket (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (g h : E × Coord 3 → ℝ)
    (x : E × Coord 3) : ℝ :=
  gradientVector B x ⬝ᵥ crossProduct (verticalGradient g x) (verticalGradient h x)

/-- The Hamiltonian field `f × ∇g` of the function `g`. It is the image of `dg` under `π♯`, with the
convention `β(π♯ α) = π(α, β)`. -/
def hamiltonianField (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (g : E × Coord 3 → ℝ)
    (x : E × Coord 3) : E × Coord 3 :=
  (0, crossProduct (gradientVector B x) (verticalGradient g x))

theorem smoothNear_verticalGradient {g : E × Coord 3 → ℝ} {p : E × Coord 3}
    (hg : SmoothNear g p) (i : Fin 3) : SmoothNear (fun x ↦ verticalGradient g x i) p :=
  hg.fderiv_apply (.const _)

/-- The components of the cross product of the vertical gradients of two smooth functions are
smooth. -/
private theorem poisson_smoothNear_cross {g h : E × Coord 3 → ℝ} {p : E × Coord 3}
    (hg : SmoothNear g p) (hh : SmoothNear h p) (i : Fin 3) :
    SmoothNear (fun x ↦ crossProduct (verticalGradient g x) (verticalGradient h x) i) p := by
  have a := smoothNear_verticalGradient hg
  have b := smoothNear_verticalGradient hh
  fin_cases i
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))

theorem smoothNear_poissonBracket (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) {s : V} {y : Coord 3}
    {g h : E × Coord 3 → ℝ} (hg : SmoothNear g ((s : E), y)) (hh : SmoothNear h ((s : E), y)) :
    SmoothNear (poissonBracket B g h) ((s : E), y) :=
  .sum (s := Finset.univ) fun i _ ↦
    (smoothNear_value (gradient B i) s y).mul (poisson_smoothNear_cross hg hh i)

/-- The derivative in a vertical direction is given by the gradient in the fibre directions. -/
private theorem poisson_fderiv_vertical (h : E × Coord 3 → ℝ) (x : E × Coord 3) (w : Coord 3) :
    fderiv ℝ h x (0, w) = w ⬝ᵥ verticalGradient h x := by
  rw [vertical_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

/-- The derivative of `h` along the Hamiltonian field of `g` is `{g, h}`. -/
theorem fderiv_hamiltonianField (g h : E × Coord 3 → ℝ) (x : E × Coord 3) :
    fderiv ℝ h x (hamiltonianField B g x) = poissonBracket B g h x := by
  rw [hamiltonianField, poisson_fderiv_vertical, poissonBracket]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The bracket of functions in components. -/
private theorem poisson_bracket_apply (B : Matrix (Fin 3) (Fin 3) (smoothOn V))
    (g h : E × Coord 3 → ℝ) (x : E × Coord 3) : poissonBracket B g h x =
      value (gradient B 0) x * (verticalGradient g x 1 * verticalGradient h x 2 -
          verticalGradient g x 2 * verticalGradient h x 1) +
        value (gradient B 1) x * (verticalGradient g x 2 * verticalGradient h x 0 -
          verticalGradient g x 0 * verticalGradient h x 2) +
        value (gradient B 2) x * (verticalGradient g x 0 * verticalGradient h x 1 -
          verticalGradient g x 1 * verticalGradient h x 0) := by
  simp [poissonBracket, gradientVector, cross_apply, dotProduct, Fin.sum_univ_three]

/-- The germ of the bracket of two smooth functions is the bracket of their germs. -/
theorem poisson_germAt (sym : B.IsSymm) {s : V} {y : Coord 3} {g h : E × Coord 3 → ℝ}
    (hg : SmoothNear g ((s : E), y)) (hh : SmoothNear h ((s : E), y)) :
    (quadraticData sym s y).poisson (germAt hg) (germAt hh) =
      germAt (smoothNear_poissonBracket B hg hh) := by
  have grad : (quadraticData sym s y).gradient =
      fun i ↦ germAt (smoothNear_value (gradient B i) s y) := by
    funext i
    rw [← toGerm_apply]
    simp only [QuadraticData.gradient, gradient, quadraticData, map_sum, map_mul]
  refine (Subtype.ext ((Germ.coe_eq.mpr (.of_forall (poisson_bracket_apply B g h))).trans ?_)).symm
  rw [QuadraticData.poisson_apply, grad]
  rfl

theorem poissonBracket_skew (g h : E × Coord 3 → ℝ) (x : E × Coord 3) :
    poissonBracket B g h x = -poissonBracket B h g x := by
  simp only [poisson_bracket_apply]
  ring

/-- The Leibniz rule for the bracket of functions. -/
theorem poissonBracket_mul {g h k : E × Coord 3 → ℝ} {x : E × Coord 3}
    (hh : DifferentiableAt ℝ h x) (hk : DifferentiableAt ℝ k x) :
    poissonBracket B g (fun z ↦ h z * k z) x =
      poissonBracket B g h x * k x + h x * poissonBracket B g k x := by
  have leibniz : verticalGradient (fun z ↦ h z * k z) x =
      h x • verticalGradient k x + k x • verticalGradient h x := by
    funext i
    simp [verticalGradient, fderiv_fun_mul hh hk]
  simp only [poisson_bracket_apply, leibniz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Jacobi identity** for the bracket of functions. -/
theorem poissonBracket_jacobi (sym : B.IsSymm) {s : V} {y : Coord 3} {g h k : E × Coord 3 → ℝ}
    (hg : SmoothNear g ((s : E), y)) (hh : SmoothNear h ((s : E), y))
    (hk : SmoothNear k ((s : E), y)) :
    poissonBracket B g (poissonBracket B h k) ((s : E), y) +
      poissonBracket B h (poissonBracket B k g) ((s : E), y) +
        poissonBracket B k (poissonBracket B g h) ((s : E), y) = 0 := by
  have jacobi := (quadraticData sym s y).poisson_jacobi (germAt hg) (germAt hh) (germAt hk)
  simp only [poisson_germAt] at jacobi
  exact (Germ.coe_eq.mp (congrArg Subtype.val jacobi)).self_of_nhds

/-- The gradient of a coordinate in the fibre directions. -/
theorem verticalGradient_coordinate (i : Fin 3) (x : E × Coord 3) :
    verticalGradient (fun z ↦ z.2 i) x = Pi.single i 1 :=
  funext fun _ ↦ (fderiv_coordinate i x _).trans (Pi.single_comm _ _ _)

/-- The brackets of the coordinates are `{ξᵢ, ξᵢ₊₁} = fᵢ₊₂`. -/
theorem poissonBracket_coordinate (i : Fin 3) (x : E × Coord 3) :
    poissonBracket B (fun z ↦ z.2 i) (fun z ↦ z.2 (i + 1)) x = value (gradient B (i + 2)) x := by
  simp only [poisson_bracket_apply, verticalGradient_coordinate]
  fin_cases i <;> simp

/-- The functions of the parameter are Casimir functions. -/
theorem poissonBracket_of_base (g : E → ℝ) (h : E × Coord 3 → ℝ) (x : E × Coord 3) :
    poissonBracket B (fun z ↦ g z.1) h x = 0 := by
  have zero : verticalGradient (fun z : E × Coord 3 ↦ g z.1) x = 0 := by
    funext i
    by_cases d : DifferentiableAt ℝ (fun z : E × Coord 3 ↦ g z.1) x
    · rw [verticalGradient, ← d.lineDeriv_eq_fderiv]
      simp [lineDeriv]
    · simp [verticalGradient, fderiv_zero_of_not_differentiableAt d]
  simp [poissonBracket, zero]

/-- The quadratic form `B(ξ, ξ)`, which is twice the function `Q` of the paper, is a Casimir
function. -/
theorem poissonBracket_quadraticForm (sym : B.IsSymm) (h : E × Coord 3 → ℝ) (s : V) (y : Coord 3) :
    poissonBracket B (value (quadraticForm B)) h ((s : E), y) = 0 := by
  have grad (i : Fin 3) : verticalGradient (value (quadraticForm B)) ((s : E), y) i =
      2 * value (gradient B i) ((s : E), y) := by
    rw [verticalGradient, fderiv_value_quadraticForm sym]
    simp [Pi.single_apply]
  simp only [poisson_bracket_apply, grad]
  ring

/-! ### The module of the Hamiltonian fields -/

/-- The field `Xᵢ₊₁,ᵢ₊₂` is the negative of the Hamiltonian field of the coordinate `ξᵢ`. -/
theorem quadraticField_eq_neg_hamiltonianField (i : Fin 3) (x : E × Coord 3) :
    quadraticField B (i + 1) (i + 2) x = -hamiltonianField B (fun z ↦ z.2 i) x := by
  rw [hamiltonianField, verticalGradient_coordinate]
  refine Prod.ext (by simp [quadraticField]) (_root_.funext fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [quadraticField, cross_apply, gradientVector]

/-- A combination of the Hamiltonian fields of the coordinates is the cross product of `f` with the
vector of the coefficients. -/
private theorem poisson_sum_smul_hamiltonianField (B : Matrix (Fin 3) (Fin 3) (smoothOn V))
    (c : Coord 3) (x : E × Coord 3) :
    ∑ i, c i • hamiltonianField B (fun z ↦ z.2 i) x =
      (0, crossProduct (gradientVector B x) c) := by
  simp only [hamiltonianField, verticalGradient_coordinate]
  refine Prod.ext (by simp [Prod.fst_sum]) (_root_.funext fun j ↦ ?_)
  fin_cases j <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

/-- The Hamiltonian field of `g` is the combination of the Hamiltonian fields of the coordinates
with the vertical derivatives of `g` as coefficients. -/
theorem hamiltonianField_eq_sum (g : E × Coord 3 → ℝ) (x : E × Coord 3) :
    hamiltonianField B g x =
      ∑ i, verticalGradient g x i • hamiltonianField B (fun z ↦ z.2 i) x :=
  (poisson_sum_smul_hamiltonianField B _ x).symm

/-- The Hamiltonian field of the coordinate `ξᵢ` is `Xᵢ₊₂,ᵢ₊₁`. -/
theorem hamiltonianField_coordinate (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (i : Fin 3) :
    (hamiltonianField B fun z ↦ z.2 i) = quadraticField B (i + 2) (i + 1) := by
  funext x
  rw [← neg_eq_iff_eq_neg.mpr (quadraticField_eq_neg_hamiltonianField i x)]
  simp [quadraticField]

/-- The Hamiltonian fields of the three coordinates generate the quadratic-orbit module. -/
theorem quadraticModule_eq_generated_hamiltonianField
    (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (p : E × Coord 3) :
    quadraticModule B p = generated (fun i : Fin 3 ↦ hamiltonianField B fun z ↦ z.2 i) p := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a, rfl⟩
    -- the vector `fᵢ eⱼ - fⱼ eᵢ` is the cross product `f × (eⱼ × eᵢ)`
    refine mem_generated_iff.mpr ⟨fun k _ ↦ crossProduct (Pi.single (finProdFinEquiv.symm a).2 1)
      (Pi.single (finProdFinEquiv.symm a).1 1) k, fun _ ↦ .const _, .of_forall fun x ↦ ?_⟩
    refine Eq.trans ?_ (poisson_sum_smul_hamiltonianField B _ x).symm
    rw [cross_cross_eq_smul_sub_smul']
    simp [quadraticField, gradientVector]
  · rintro _ ⟨i, rfl⟩
    simp only [hamiltonianField_coordinate]
    exact Submodule.subset_span
      ⟨finProdFinEquiv (i + 2, i + 1), by simp only [Equiv.symm_apply_apply]⟩

/-- **The Hamiltonian foliation.** The quadratic-orbit module is generated by all Hamiltonian
fields. -/
theorem quadraticModule_eq_span_hamiltonianField (B : Matrix (Fin 3) (Fin 3) (smoothOn V))
    (p : E × Coord 3) :
    quadraticModule B p = Submodule.span (SmoothGerm p)
      {Y | ∃ g : E × Coord 3 → ℝ, SmoothNear g p ∧
        Y = (hamiltonianField B g : Germ (𝓝 p) (E × Coord 3))} := by
  rw [quadraticModule_eq_generated_hamiltonianField]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, .of_contDiff (contDiff_pi.mp contDiff_snd i), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact mem_generated_iff.mpr
      ⟨_, smoothNear_verticalGradient hg, .of_forall (hamiltonianField_eq_sum g)⟩

/-! ### Diagonal families -/

variable {b : Fin 3 → smoothOn V}

/-- The bracket of the Hamiltonian fields of the coordinates `ξᵢ` and `ξⱼ` for a diagonal family.
The coefficients are the structure constants of the scaled cross product. -/
theorem lieBracket_hamiltonianField_diagonal (i j : Fin 3) (s : V) (y : Coord 3) :
    lieBracket ℝ (hamiltonianField (Matrix.diagonal b) fun z ↦ z.2 i)
        (hamiltonianField (Matrix.diagonal b) fun z ↦ z.2 j) ((s : E), y) =
      ∑ l, scaledCross (fun k ↦ (b k).1 s) (Pi.single i 1) (Pi.single j 1) l •
        hamiltonianField (Matrix.diagonal b) (fun z ↦ z.2 l) ((s : E), y) := by
  have entry (p q : Fin 3) : (Matrix.diagonal b p q).1 s = if p = q then (b p).1 s else 0 := by
    rw [Matrix.diagonal_apply]
    split_ifs <;> rfl
  simp only [hamiltonianField_coordinate,
    lieBracket_quadraticField (Matrix.isSymm_diagonal b), entry, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [scaledCross, cross_apply, quadraticField, Prod.ext_iff] <;> module

/-- **The cotangent Lie algebra at the origin of a fibre.** The differential of `{g, h}` at the
point `(s, 0)` is the scaled cross product of the vertical gradients of `g` and `h`. It does not
depend on the derivatives in the parameter directions, and it vanishes in these directions: the
covectors of the parameter space are a central summand. -/
theorem fderiv_poissonBracket_diagonal {s : V} {g h : E × Coord 3 → ℝ}
    (hg : SmoothNear g ((s : E), 0)) (hh : SmoothNear h ((s : E), 0)) (v : E × Coord 3) :
    fderiv ℝ (poissonBracket (Matrix.diagonal b) g h) ((s : E), 0) v =
      v.2 ⬝ᵥ scaledCross (fun i ↦ (b i).1 s) (verticalGradient g ((s : E), 0))
        (verticalGradient h ((s : E), 0)) := by
  -- near the point the bracket is `∑ ξᵢ qᵢ` with differentiable functions `qᵢ`
  let q (i : Fin 3) (x : E × Coord 3) : ℝ :=
    value (C (b i)) x * crossProduct (verticalGradient g x) (verticalGradient h x) i
  have dq (i : Fin 3) : DifferentiableAt ℝ (q i) ((s : E), 0) :=
    ((smoothNear_value (C (b i)) s 0).mul
      (poisson_smoothNear_cross hg hh i)).contDiffAt.differentiableAt (by simp)
  have near : poissonBracket (Matrix.diagonal b) g h =ᶠ[𝓝 ((s : E), 0)]
      fun x ↦ ∑ i, x.2 i * q i x := by
    filter_upwards [(isOpen_tube V 3).mem_nhds s.2] with x hx
    rw [poissonBracket, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have eq := value_gradient_diagonal (b := b) i ⟨x.1, hx⟩ x.2
    simp only [gradientVector, eq, q, value_C _ hx]
    ring
  let L (i : Fin 3) : E × Coord 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Coord 3))
  have dL (i : Fin 3) : HasFDerivAt (fun x : E × Coord 3 ↦ x.2 i) (L i) ((s : E), 0) :=
    (L i).hasFDerivAt
  rw [near.fderiv_eq, (HasFDerivAt.fun_sum fun i _ ↦ (dL i).fun_mul (dq i).hasFDerivAt).fderiv]
  simp [q, L, scaledCross, dotProduct, value_C, mul_comm]

/-- **The isotropy of a diagonal family.** Let `f = (b₀ ξ₀, b₁ ξ₁, b₂ ξ₂)` vanish at the point
`(s, y)`, and let every smooth solution `c` of `c × f = 0` near this point vanish at the point. Then
the isotropy of the module at this point is `ℝ³` with the bracket `[u, v]ᵢ = bᵢ(s) (u × v)ᵢ`. -/
theorem hasIsotropy_diagonal (b : Fin 3 → smoothOn V) {s : V} {y : Coord 3}
    (zero : ∀ i, (b i).1 s * y i = 0)
    (indep : ∀ c : Fin 3 → E × Coord 3 → ℝ, (∀ i, SmoothNear (c i) ((s : E), y)) →
      (∀ᶠ x in 𝓝 ((s : E), y),
        crossProduct (fun i ↦ c i x) (gradientVector (Matrix.diagonal b) x) = 0) →
      ∀ i, c i ((s : E), y) = 0) :
    HasIsotropy (quadraticModule (Matrix.diagonal b)) ((s : E), y)
      (ScaledCross fun i ↦ (b i).1 s) := by
  refine hasIsotropy_of_frame (U := fun i ↦ hamiltonianField (Matrix.diagonal b) fun z ↦ z.2 i)
    (γ := fun i j l x ↦ value (C (b l)) x * crossProduct (Pi.single i 1) (Pi.single j 1) l)
    (β := ScaledCross.basis _) (fun i ↦ ?_)
    (quadraticModule_eq_generated_hamiltonianField _ _) (fun i ↦ ?_) (fun c hc h ↦ ?_)
    (fun i j l ↦ (smoothNear_value _ s y).mul (.const _)) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [hamiltonianField_coordinate]
    exact smoothNear_quadraticField _ _ s y
  · have : gradientVector (Matrix.diagonal b) ((s : E), y) = 0 :=
      _root_.funext fun i ↦ (value_gradient_diagonal i s y).trans (zero i)
    simp [hamiltonianField, this]
  · refine indep c hc (h.mono fun x hx ↦ ?_)
    rw [poisson_sum_smul_hamiltonianField _ fun i ↦ c i x] at hx
    rw [← cross_anticomm, neg_eq_zero]
    exact congrArg Prod.snd hx
  · filter_upwards [(isOpen_tube V 3).mem_nhds s.2] with x hx
    refine (lieBracket_hamiltonianField_diagonal i j ⟨x.1, hx⟩ x.2).trans ?_
    simp only [value_C _ hx, scaledCross]
  · refine ((ScaledCross.basis _).sum_repr _).symm.trans
      (Finset.sum_congr rfl fun l _ ↦ congrArg (· • _) ?_)
    have single (k : Fin 3) : ScaledCross.basis (fun i ↦ (b i).1 s) k = Pi.single k 1 :=
      Pi.basisFun_apply ℝ (Fin 3) k
    rw [value_C _ s.2, single, single]
    exact Pi.basisFun_repr ℝ (Fin 3) _ l

end Resolution
