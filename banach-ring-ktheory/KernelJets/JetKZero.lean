module

public import KernelJets.JetQuotient
public import KernelJets.ScalarRelative

/-!
# The group `K_{ℂ,0}` of the algebra of jets

Let `Y` be a finite set of `m` points of a circle. This file proves Proposition A.6 of the paper
*Negative algebraic K-theory of smooth kernel algebras*, label
`prop:jet-constant-coefficient-kzero`: the evaluation `ev₀ : 𝓓_Y → 𝓑ᵐ` at the points of `Y` induces
an isomorphism `K_{ℂ,0}(𝓓_Y) → K_{ℂ,0}(𝓑ᵐ)` (`scalarRelMap_evalZero_bijective`).

By Proposition A.5 the evaluation has a section. So by the results in `KernelJets.ScalarRelative` it
suffices that `1 + x` is invertible for every square matrix `x` over the kernel of the evaluation.
At every point of `Y` the Taylor series of `x` is a power series `∑ x_n y ^ n` whose coefficients
are matrices of kernels, with `x_0 = 0`. The series `z = ∑ z_n y ^ n` with `(1 + x) (1 + z) = 1`,
that is, `x + z + x z = 0`, has the coefficients `z_n = - x_n - ∑_{i < n} x_{n - i} z_i`
(`quasiInverse`). If the coefficients of `x` vanish outside a square, then so do those of `z`. So
`z` is again a matrix over the algebra of power series with common support
(`exists_quasiInverse_matrix`). Since `z_0 = 0`, the matrix `1 + z` has a right inverse for the same
reason. So `1 + x` is invertible (`isUnit_one_add`).
-/

@[expose] public section

open BanachK EndpointMatrices Finset SmoothKernels

namespace KernelJets

section QuasiInverse

variable {A : Type*} [NonUnitalRing A]

/-- The sequence `z_n = - x_n - ∑_{i < n} x_{n - i} z_i`. If `x_0 = 0`, then these are the
coefficients of the power series `z` with `x + z + x z = 0`, where `x` is the series with the
coefficients `x_n`. -/
noncomputable def quasiInverse (x : ℕ → A) (n : ℕ) : A :=
  -x n - ∑ i : Fin n, x (n - i) * quasiInverse x i
termination_by n
decreasing_by exact i.2

/-- The equation `x + z + x z = 0` for the coefficients. -/
theorem add_quasiInverse_add_sum {x : ℕ → A} (hx : x 0 = 0) (n : ℕ) :
    x n + quasiInverse x n + ∑ q ∈ antidiagonal n, x q.1 * quasiInverse x q.2 = 0 := by
  have h : ∑ q ∈ antidiagonal n, x q.1 * quasiInverse x q.2 =
      ∑ i : Fin n, x (n - i) * quasiInverse x i := by
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, Finset.sum_range]
    simp only [Prod.swap_prod_mk, Nat.sub_self, hx, zero_mul, add_zero]
  rw [h, quasiInverse]
  abel

/-- If all `x_n` belong to a subring, possibly without unit, then so do all `z_n`. -/
theorem quasiInverse_mem {S : NonUnitalSubring A} {x : ℕ → A} (hx : ∀ n, x n ∈ S) (n : ℕ) :
    quasiInverse x n ∈ S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [quasiInverse]
    exact sub_mem (neg_mem (hx n)) (sum_mem fun i _ ↦ mul_mem (hx _) (ih i i.2))

end QuasiInverse

/-- Let `X` be a square matrix over the product of copies of `𝓣` whose entries have the constant
coefficient `0`. There is a matrix `Y` of the same kind with `X + Y + X Y = 0`. -/
theorem exists_quasiInverse_matrix {ι : Type*} {n : ℕ}
    {X : Matrix (Fin n) (Fin n) (ι → formalKernels)} (hX : ∀ a b i, (X a b i).1 0 = 0) :
    ∃ Y : Matrix (Fin n) (Fin n) (ι → formalKernels), (∀ a b i, (Y a b i).1 0 = 0) ∧
      X + Y + X * Y = 0 := by
  -- the coefficients of the series at the point `i` are matrices of kernels
  let x (i : ι) (k : ℕ) : Matrix (Fin n) (Fin n) lineKernels := .of fun a b ↦ (X a b i).1 k
  have hx₀ (i : ι) : x i 0 = 0 := Matrix.ext fun a b ↦ hX a b i
  have hR (i : ι) : ∃ R : ℝ, ∀ k a b u v, R < |u| ∨ R < |v| → (x i k a b).1 (u, v) = 0 := by
    choose R hR using fun q : Fin n × Fin n ↦ (X q.1 q.2 i).2
    obtain ⟨S, hS⟩ := Finite.exists_le R
    exact ⟨S, fun k a b u v h ↦ hR (a, b) k u v
      (h.imp (hS (a, b)).trans_lt (hS (a, b)).trans_lt)⟩
  choose R hR using hR
  -- the matrices of kernels which vanish outside the square with the bound `R i`
  let S (i : ι) : NonUnitalSubring (Matrix (Fin n) (Fin n) lineKernels) :=
    { carrier := {M | ∀ a b u v, R i < |u| ∨ R i < |v| → (M a b).1 (u, v) = 0}
      add_mem' := fun hM hN a b u v h ↦
        (congrArg₂ (· + ·) (hM a b u v h) (hN a b u v h)).trans (add_zero _)
      zero_mem' := fun _ _ _ _ _ ↦ rfl
      neg_mem' := fun hM a b u v h ↦ (congrArg (- ·) (hM a b u v h)).trans neg_zero
      mul_mem' := fun {M N} hM hN a b u v h ↦ by
        rw [Matrix.mul_apply, lineKernels.sum_apply]
        exact sum_eq_zero fun c _ ↦ lineKernels.mul_apply_eq_zero
          (h.imp (fun h w ↦ hM a c u w (.inl h)) fun h w ↦ hN c b w v (.inr h)) }
  have hy (i : ι) (k : ℕ) : quasiInverse (x i) k ∈ S i := quasiInverse_mem (fun k ↦ hR i k) k
  let Y : Matrix (Fin n) (Fin n) (ι → formalKernels) := .of fun a b i ↦
    ⟨fun k ↦ quasiInverse (x i) k a b, R i, fun k ↦ hy i k a b⟩
  have hXY (a b : Fin n) (i : ι) (k : ℕ) :
      (X a b i).1 k + (Y a b i).1 k + ((X * Y) a b i).1 k = 0 := by
    let π : (ι → formalKernels) →+ lineKernels :=
      { toFun := fun z ↦ (z i).1 k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have h₁ : ((X * Y) a b i).1 k =
        (∑ q ∈ antidiagonal k, x i q.1 * quasiInverse (x i) q.2) a b := by
      have h₂ : ((X * Y) a b i).1 k = ∑ c, π (X a c * Y c b) := by
        rw [← map_sum, ← Matrix.mul_apply]
        rfl
      rw [h₂, Matrix.sum_apply]
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      rfl
    rw [h₁]
    exact congrFun (congrFun (add_quasiInverse_add_sum (hx₀ i) k) a) b
  refine ⟨Y, fun a b i ↦ ?_, Matrix.ext fun a b ↦ funext fun i ↦ Subtype.ext (funext (hXY a b i))⟩
  have h := congrFun (congrFun (add_quasiInverse_add_sum (hx₀ i) 0) a) b
  rw [Finset.Nat.antidiagonal_zero, sum_singleton, hx₀, zero_mul, zero_add, add_zero] at h
  exact h

section Unit

variable {D E : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [NonUnitalRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] {n : ℕ}

/-- Let `f : D → E` be a homomorphism of complex algebras. Suppose that for every `n × n` matrix `x`
over the kernel of `f` there is a matrix `y` over this kernel with `x + y + x y = 0`. Then `1 + M`
is invertible for every `n × n` matrix `M` over the kernel of `ℂ ⊕ D → ℂ ⊕ E`. -/
theorem isUnit_one_add {f : D →ₙₐ[ℂ] E} (h : ∀ x : Matrix (Fin n) (Fin n) D, x.map f = 0 →
      ∃ y : Matrix (Fin n) (Fin n) D, y.map f = 0 ∧ x + y + x * y = 0)
    {M : Matrix (Fin n) (Fin n) (Unitization ℂ D)} (hM : M.map (unitizationMap f) = 0) :
    IsUnit (1 + M) := by
  let j (x : Matrix (Fin n) (Fin n) D) : Matrix (Fin n) (Fin n) (Unitization ℂ D) :=
    x.map (Unitization.inrNonUnitalAlgHom ℂ D)
  have hj {x y : Matrix (Fin n) (Fin n) D} (hxy : x + y + x * y = 0) :
      (1 + j x) * (1 + j y) = 1 := by
    have h₁ : j x + j y + j x * j y = j (x + y + x * y) := by
      refine Matrix.ext fun a b ↦ ?_
      simp only [j, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul]
    have h₂ : (1 + j x) * (1 + j y) = 1 + (j x + j y + j x * j y) := by noncomm_ring
    rw [h₂, h₁, hxy]
    have h₃ : j 0 = 0 := Matrix.map_zero _ (map_zero _)
    rw [h₃, add_zero]
  have hM' (a b : Fin n) : (M a b).fst = 0 ∧ f (M a b).snd = 0 := by
    have h₁ : unitizationMap f (M a b) = 0 := congrFun (congrFun hM a) b
    rw [← fst_unitizationMap f, ← snd_unitizationMap f, h₁]
    exact ⟨rfl, rfl⟩
  have hMj : M = j (M.map fun x ↦ x.snd) := Matrix.ext fun a b ↦
    Unitization.ext (hM' a b).1 rfl
  obtain ⟨y, hy, hxy⟩ := h (M.map fun x ↦ x.snd) (Matrix.ext fun a b ↦ (hM' a b).2)
  obtain ⟨z, -, hyz⟩ := h y hy
  rw [hMj]
  refine ⟨⟨_, 1 + j y, hj hxy, ?_⟩, rfl⟩
  rw [left_inv_eq_right_inv (hj hxy) (hj hyz)]
  exact hj hyz

/-- Let `f : D → E` and `s : E → D` be homomorphisms of complex algebras with `f (s x) = x`. Suppose
that for every square matrix `x` over the kernel of `f` there is a matrix `y` over this kernel with
`x + y + x y = 0`. Then the maps on `K_{ℂ,0}` which are induced by `f` and `s` are inverse to each
other. -/
theorem scalarRelMap_inverse {f : D →ₙₐ[ℂ] E} {s : E →ₙₐ[ℂ] D} (hfs : ∀ x, f (s x) = x)
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) D), x.map f = 0 →
      ∃ y : Matrix (Fin n) (Fin n) D, y.map f = 0 ∧ x + y + x * y = 0) :
    Function.LeftInverse (scalarRelMap s) (scalarRelMap f) ∧
      Function.RightInverse (scalarRelMap s) (scalarRelMap f) := by
  have hs (x : Unitization ℂ E) : unitizationMap f (unitizationMap s x) = x :=
    Unitization.ext (by rw [fst_unitizationMap, fst_unitizationMap])
      (by rw [snd_unitizationMap, snd_unitizationMap, hfs])
  exact ⟨fun x ↦ Subtype.ext (kZero_map_map_eq_self hs (fun n M hM ↦ isUnit_one_add (h n) hM) x.1),
    fun y ↦ Subtype.ext ((KZero.map_map_of_eq (k := RingHom.id _) hs y.1).trans (KZero.map_id _))⟩

end Unit

section Circle

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} [Finite ι] {p : ι → AddCircle T}

/-- For every square matrix `x` over the kernel of `ev₀ : 𝓓_Y → 𝓑ᵐ` there is a matrix `y` over this
kernel with `x + y + x y = 0`. -/
theorem exists_quasiInverse_jetKernels (hp : Function.Injective p)
    (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) {n : ℕ}
    (x : Matrix (Fin n) (Fin n) (jetKernels p)) (hx : x.map (evalZero p) = 0) :
    ∃ y : Matrix (Fin n) (Fin n) (jetKernels p), y.map (evalZero p) = 0 ∧ x + y + x * y = 0 := by
  obtain ⟨Y, hY₀, hY⟩ := exists_quasiInverse_matrix (X := x.map (quotientJets ψ)) fun a b i ↦
    (quotientJets_apply_zero ψ (x a b) i).trans (congrFun (congrFun (congrFun hx a) b) i)
  choose y hy using fun a b ↦ (quotientJets_bijective hp ψ).2 (Y a b)
  refine ⟨Matrix.of y, Matrix.ext fun a b ↦ funext fun i ↦ ?_, Matrix.ext fun a b ↦
    quotientJets_injective ψ ?_⟩
  · refine (quotientJets_apply_zero ψ (y a b) i).symm.trans ?_
    rw [hy]
    exact hY₀ a b i
  · have h₁ : quotientJets ψ ((x + Matrix.of y + x * Matrix.of y) a b) =
        (x.map (quotientJets ψ) + Y + x.map (quotientJets ψ) * Y) a b := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_add,
        map_sum, map_mul, hy]
    rw [h₁, hY]
    exact (map_zero (quotientJets ψ)).symm

/-- **Proposition A.6**. For finitely many different points `p i` of a circle, the evaluation
`ev₀ : 𝓓_Y → 𝓑ᵐ` at these points induces an isomorphism `K_{ℂ,0}(𝓓_Y) → K_{ℂ,0}(𝓑ᵐ)`. -/
theorem scalarRelMap_evalZero_bijective (hp : Function.Injective p) :
    Function.Bijective (scalarRelMap (evalZero p)) := by
  have hψ (i : ι) : Nonempty (LocalParam (AddSubgroup.zmultiples T) (p i)) := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (p i)
    exact ⟨hb ▸ LocalParam.translation _ b⟩
  obtain ⟨s, hs, -⟩ := exists_section hp fun i ↦ (hψ i).some
  obtain ⟨h₁, h₂⟩ := scalarRelMap_inverse hs fun n x hx ↦
    exists_quasiInverse_jetKernels hp (fun i ↦ (hψ i).some) x hx
  exact ⟨h₁.injective, h₂.surjective⟩

end Circle

end KernelJets
