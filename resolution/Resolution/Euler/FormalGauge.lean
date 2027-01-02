module

public import Resolution.Analysis.Taylor
public import Resolution.Euler.Basic
public import Resolution.Euler.Homological
public import Resolution.Higher.Frame
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Weight
import Submersion.Formal.Monomials

/-!
# Formal gauge transformations of the Euler equation

Let `C` be a formal power series in the normal variables whose coefficients are square matrices of
smooth functions of the parameters, and let `E` be the Euler field. It multiplies the coefficient of
`y ^ k` by the degree of `k`. The equation `E(G) + G C = M G` for formal power series `G` and `M`
with the constant terms `1` and `D = C(0)` is solved degree by degree. In degree `d` it is
`d G_d - D G_d + G_d D - M_d = F_d`, where the right side is given by `C` and by the terms of
smaller degree. The left side is the homological operator of degree `d`. So there is a solution such
that `M_d` vanishes outside of the retained blocks and `G_d` vanishes in these blocks
(`exists_formal_gauge`).

The blocks of a residue as in `exists_residue_blocks` are numbered by `Option ℤ`. The retained
blocks in degree `d` are the blocks `(some l, some n)` with `d = l - n` and the block `(none, none)`
(`IsRetained`). The other blocks satisfy the condition on the eigenvalues
(`add_notMem_blockSpectrum`), and this gives the formal normal form (`exists_formal_normal_form`) in
the proof of Lemma 3.3 of the paper.

The last section computes the Taylor series in the normal variables of the derivative of a smooth
function along the Euler field (`coeff_taylor_eulerOn`).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The formal gauge transformation -/

section Formal

/-- Recursion over a degree. If for every index `k` and every function `f` there is a value `x` with
`P k f x`, and if `P k f x` depends only on the values of `f` at the indices of smaller degree, then
there is a function `f` with `P k f (f k)` for all `k`. -/
private theorem exists_recursive {I X : Type} [Zero X] (deg : I → ℕ)
    (P : I → (I → X) → X → Prop) (ex : ∀ k f, ∃ x, P k f x)
    (dep : ∀ k f g x, (∀ l, deg l < deg k → f l = g l) → P k f x → P k g x) :
    ∃ f : I → X, ∀ k, P k f (f k) := by
  classical
  choose next spec using ex
  let F (k : I) (rec : ∀ l, deg l < deg k → X) : X :=
    next k fun l ↦ if h : deg l < deg k then rec l h else 0
  have wf : WellFounded fun l k : I ↦ deg l < deg k := (measure deg).wf
  refine ⟨wf.fix F, fun k ↦ ?_⟩
  have e : wf.fix F k = next k fun l ↦ if deg l < deg k then wf.fix F l else 0 := by
    rw [wf.fix_eq]
    rfl
  rw [e]
  exact dep k _ _ _ (fun l h ↦ ite_eq_left h) (spec k _)

variable {ι κ σ R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq σ] [CommRing R]

/-- In a sum over the decompositions `k = p + q` the decompositions `k = 0 + k` and `k = k + 0` are
written separately. -/
private theorem sum_antidiagonal_eq {X : Type} [AddCommMonoid X] {k : σ →₀ ℕ} (hk : k ≠ 0)
    (φ : (σ →₀ ℕ) × (σ →₀ ℕ) → X) :
    ∑ x ∈ Finset.antidiagonal k, φ x =
      φ (0, k) + φ (k, 0) + ∑ x ∈ Finset.antidiagonal k with x.1 ≠ 0 ∧ x.2 ≠ 0, φ x := by
  rw [← Finset.sum_filter_not_add_sum_filter _ fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ x.1 ≠ 0 ∧ x.2 ≠ 0]
  congr 1
  have e : ({x ∈ Finset.antidiagonal k | ¬(x.1 ≠ 0 ∧ x.2 ≠ 0)} : Finset _) = {(0, k), (k, 0)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      by_cases hp : p = 0
      · exact .inl ⟨hp, by rw [hp, zero_add]⟩
      · have hq : q = 0 := not_not.mp fun hq ↦ h ⟨hp, hq⟩
        exact .inr ⟨by rw [hq, add_zero], hq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [e, Finset.sum_pair]
  exact fun h ↦ hk (Prod.ext_iff.mp h).1.symm

/-- The formal gauge transformation. Let `C` be a formal power series whose coefficients are square
matrices, and let `D` be its constant term. In every degree `d ≠ 0` let `K d` be the relation of
the retained blocks, and suppose that the homological operator of degree `d` is surjective.
Then there are formal power series `G` and `M` with the constant terms `1` and `D` and with
`E(G) + G C = M G`. In every degree `d ≠ 0` the coefficients of `M` vanish in the blocks that are
not retained, and the coefficients of `G` vanish in the retained blocks. The series are written as
functions on the exponents. -/
theorem exists_formal_gauge {D : Matrix ι ι R} {block : ι → κ} {K : ℕ → κ → κ → Prop}
    (surjective : ∀ d : ℕ, d ≠ 0 → Function.Surjective (homological D (d : R) block (K d)))
    {C : (σ →₀ ℕ) → Matrix ι ι R} (residue : C 0 = D) :
    ∃ G M : (σ →₀ ℕ) → Matrix ι ι R, G 0 = 1 ∧ M 0 = D ∧
      (∀ k ≠ 0, ∀ i j, K k.degree (block i) (block j) → G k i j = 0) ∧
      (∀ k ≠ 0, ∀ i j, ¬K k.degree (block i) (block j) → M k i j = 0) ∧
      ∀ k, (k.degree : R) • G k + ∑ x ∈ Finset.antidiagonal k, G x.1 * C x.2 =
        ∑ x ∈ Finset.antidiagonal k, M x.1 * G x.2 := by
  classical
  let m (k : σ →₀ ℕ) : Matrix ι ι R →ₗ[R] Matrix ι ι R := keepBlocks block (K k.degree)
  let rhs (k : σ →₀ ℕ) (Z : (σ →₀ ℕ) → Matrix ι ι R) : Matrix ι ι R :=
    ∑ x ∈ Finset.antidiagonal k with x.1 ≠ 0 ∧ x.2 ≠ 0,
      (m x.1 (Z x.1) * (Z x.2 - m x.2 (Z x.2)) - (Z x.1 - m x.1 (Z x.1)) * C x.2) - C k
  obtain ⟨Z, hZ⟩ := exists_recursive (fun k : σ →₀ ℕ ↦ k.degree)
    (fun k Z x ↦ k ≠ 0 → homological D (k.degree : R) block (K k.degree) x = rhs k Z)
    (fun k Z ↦ by
      by_cases hk : k = 0
      · exact ⟨0, fun h ↦ (h hk).elim⟩
      · obtain ⟨x, hx⟩ := surjective k.degree
          (fun h ↦ hk ((Finsupp.degree_eq_zero_iff k).mp h)) (rhs k Z)
        exact ⟨x, fun _ ↦ hx⟩)
    fun k Y Z x h hx hk ↦ (hx hk).trans <| congrArg (· - C k) <| Finset.sum_congr rfl fun x hx ↦ by
      obtain ⟨mem, ne₁, ne₂⟩ := Finset.mem_filter.mp hx
      have deg : x.1.degree + x.2.degree = k.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp mem]
      have pos₁ := Nat.pos_of_ne_zero fun h ↦ ne₁ ((Finsupp.degree_eq_zero_iff _).mp h)
      have pos₂ := Nat.pos_of_ne_zero fun h ↦ ne₂ ((Finsupp.degree_eq_zero_iff _).mp h)
      rw [h x.1 (by omega), h x.2 (by omega)]
  let G (k : σ →₀ ℕ) : Matrix ι ι R := if k = 0 then 1 else Z k - m k (Z k)
  let M (k : σ →₀ ℕ) : Matrix ι ι R := if k = 0 then D else m k (Z k)
  have hG {k : σ →₀ ℕ} (hk : k ≠ 0) : G k = Z k - m k (Z k) := ite_eq_right hk
  have hM {k : σ →₀ ℕ} (hk : k ≠ 0) : M k = m k (Z k) := ite_eq_right hk
  have hG₀ : G 0 = 1 := ite_eq_left rfl
  have hM₀ : M 0 = D := ite_eq_left rfl
  refine ⟨G, M, hG₀, hM₀, fun k hk i j h ↦ ?_, fun k hk i j h ↦ ?_, fun k ↦ ?_⟩
  · rw [hG hk, Matrix.sub_apply, keepBlocks_of_pos _ h, sub_self]
  · rw [hM hk, keepBlocks_of_neg _ h]
  · by_cases hk : k = 0
    · subst hk
      simp [hG₀, hM₀, residue]
    · rw [sum_antidiagonal_eq hk, sum_antidiagonal_eq hk, hG₀, hM₀, residue, Matrix.one_mul,
        Matrix.mul_one]
      have eq := hZ k hk
      have sum : ∑ x ∈ Finset.antidiagonal k with x.1 ≠ 0 ∧ x.2 ≠ 0, M x.1 * G x.2 -
          ∑ x ∈ Finset.antidiagonal k with x.1 ≠ 0 ∧ x.2 ≠ 0, G x.1 * C x.2 - C k = rhs k Z := by
        rw [← Finset.sum_sub_distrib]
        refine congrArg (· - C k) (Finset.sum_congr rfl fun x hx ↦ ?_)
        have ne := (Finset.mem_filter.mp hx).2
        rw [hM ne.1, hG ne.1, hG ne.2]
      rw [homological_apply, ← sum] at eq
      rw [hG hk, hM hk]
      rw [← sub_eq_zero] at eq ⊢
      rw [← eq]
      abel

end Formal

/-! ### The retained blocks -/

section Retained

/-- The retained blocks in degree `d`, if the blocks are numbered by `Option ℤ`. The block
`(some l, some n)` is retained if `d = l - n`, and the block `(none, none)` is always retained. The
blocks `(some l, none)` and `(none, some n)` are not retained. -/
def IsRetained (d : ℕ) : Option ℤ → Option ℤ → Prop
  | none, none => True
  | some l, some n => (d : ℤ) = l - n
  | some _, none => False
  | none, some _ => False

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Let the eigenvalues of the block `some n` of `D` lie in the disc of radius `δ` around `n`, and
let the distance of the eigenvalues of the block `none` from every integer be greater than `3 δ`,
where `δ < 1 / 4`. If the block `(p, q)` is not retained in degree `d`, then `z + d` is not an
eigenvalue of the block `p` for the eigenvalues `z` of the block `q`. -/
theorem add_notMem_blockSpectrum {D : Matrix ι ι ℝ} {block : ι → Option ℤ} {δ : ℝ}
    (lt : δ < 1 / 4) (good : ∀ n : ℤ, ∀ z ∈ blockSpectrum D block (some n), ‖z - n‖ < δ)
    (bad : ∀ n : ℤ, ∀ z ∈ blockSpectrum D block none, 3 * δ < ‖z - n‖) {d : ℕ} {p q : Option ℤ}
    (h : ¬IsRetained d p q) {z : ℂ} (hz : z ∈ blockSpectrum D block q) :
    z + (d : ℝ) ∉ blockSpectrum D block p := by
  intro hz'
  rcases p with _ | l <;> rcases q with _ | n
  · exact h trivial
  · have h₁ := good n z hz
    have h₂ := bad (n + d) _ hz'
    have e : z + ((d : ℝ) : ℂ) - ((n + d : ℤ) : ℂ) = z - n := by
      push_cast
      ring
    rw [e] at h₂
    linarith [norm_nonneg (z - n)]
  · have h₁ := bad (l - d) z hz
    have h₂ := good l _ hz'
    have e : z + ((d : ℝ) : ℂ) - (l : ℂ) = z - ((l - d : ℤ) : ℂ) := by
      push_cast
      ring
    rw [e] at h₂
    linarith [norm_nonneg (z - ((l - d : ℤ) : ℂ))]
  · have h₁ := good n z hz
    have h₂ := good l _ hz'
    have e : ((d - (l - n) : ℤ) : ℂ) = (z + ((d : ℝ) : ℂ) - l) - (z - n) := by
      push_cast
      ring
    have small : ‖((d - (l - n) : ℤ) : ℂ)‖ < 1 := by
      rw [e]
      linarith [norm_sub_le (z + ((d : ℝ) : ℂ) - l) (z - n)]
    rw [Complex.norm_intCast] at small
    have zero : (d : ℤ) - (l - n) = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast small)
    exact h (sub_eq_zero.mp zero)

/-- The formal normal form. Let `C` be a formal power series whose coefficients are matrices of
smooth functions on `V`. Suppose that its constant term `D` is block diagonal and that the
eigenvalues of the blocks satisfy the conditions of `add_notMem_blockSpectrum` at every parameter.
Then there are formal power series `G` and `M` with the constant terms `1` and `D` such that
`E(G) + G C = M G` and such that in every degree `d ≠ 0` the coefficients of `M` vanish in the
blocks that are not retained. -/
theorem exists_formal_normal_form {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq σ] {V : Opens E} {D : Matrix ι ι (smoothOn V)} {block : ι → Option ℤ} {δ : ℝ}
    (lt : δ < 1 / 4) (diag : ∀ i j, block i ≠ block j → D i j = 0)
    (good : ∀ s : V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (D.map (evalAt s)) block (some n), ‖z - n‖ < δ)
    (bad : ∀ s : V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (D.map (evalAt s)) block none, 3 * δ < ‖z - n‖)
    {C : (σ →₀ ℕ) → Matrix ι ι (smoothOn V)} (residue : C 0 = D) :
    ∃ G M : (σ →₀ ℕ) → Matrix ι ι (smoothOn V), G 0 = 1 ∧ M 0 = D ∧
      (∀ k ≠ 0, ∀ i j, ¬IsRetained k.degree (block i) (block j) → M k i j = 0) ∧
      ∀ k, (k.degree : smoothOn V) • G k + ∑ x ∈ Finset.antidiagonal k, G x.1 * C x.2 =
        ∑ x ∈ Finset.antidiagonal k, M x.1 * G x.2 := by
  obtain ⟨G, M, hG, hM, -, zero, eq⟩ := exists_formal_gauge (K := IsRetained) (block := block)
    (fun d _ ↦ by
      rw [← map_natCast (algebraMap ℝ (smoothOn V)) d]
      refine homological_surjective fun s ↦ homological_injective (fun i j h ↦ ?_)
        fun p q h z hz ↦ add_notMem_blockSpectrum lt (good s) (bad s) h hz
      rw [Matrix.map_apply, diag i j h, map_zero]) residue
  exact ⟨G, M, hG, hM, zero, eq⟩

end Retained

/-! ### The Taylor series of the derivative along the Euler field -/

section TaylorSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}

/-- The operator `yᵢ ∂/∂yᵢ` multiplies the coefficient of `y ^ k` by `k i`. -/
private theorem coeff_X_mul_pderiv (i : Fin c) (f : MvPowerSeries (Fin c) ℝ) (k : Fin c →₀ ℕ) :
    MvPowerSeries.coeff k (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      k i * MvPowerSeries.coeff k f := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  by_cases h : k i = 0
  · have not : ¬Finsupp.single i 1 ≤ k := by
      rw [Finsupp.single_le_iff]
      omega
    rw [ite_eq_right not, h, Nat.cast_zero, zero_mul]
  · have le : Finsupp.single i 1 ≤ k := by
      rw [Finsupp.single_le_iff]
      omega
    obtain ⟨l, rfl⟩ := exists_add_of_le le
    rw [ite_eq_left le, one_mul, add_tsub_cancel_left, MvPowerSeries.coeff_pderiv, mul_comm,
      add_comm l]
    simp [add_comm]

/-- The coefficient of `y ^ k` in the Taylor series of the radial derivative `y ↦ f'(y) y` is the
coefficient in the Taylor series of `f`, multiplied by the degree of `y ^ k`. -/
theorem coeff_taylorSeries_radial {f : Coord c → ℝ} (hf : SmoothNear f 0) (k : Fin c →₀ ℕ) :
    MvPowerSeries.coeff k (taylorSeries fun y ↦ fderiv ℝ f y y) =
      k.degree * MvPowerSeries.coeff k (taylorSeries f) := by
  obtain ⟨F, sF, eF⟩ := hf.exists_contDiff
  let F' : Submersion.Smooth (Coord c) := ⟨F, sF⟩
  have radial : (fun y ↦ fderiv ℝ f y y) =ᶠ[𝓝 0] (∑ i, Submersion.Formal.coordinate i *
      Submersion.Formal.D (Submersion.Formal.axis i) F').val := by
    filter_upwards [eF.fderiv (𝕜 := ℝ)] with y hy
    have value : (∑ i, Submersion.Formal.coordinate i *
        Submersion.Formal.D (Submersion.Formal.axis i) F').val y =
        ∑ i, y i * fderiv ℝ F y (Submersion.Formal.axis i) :=
      (congrFun (map_sum (Submersion.smoothRing (Coord c)).subtype _ _) y).trans
        (Finset.sum_apply _ _ _)
    have basis : ∑ i, y i • Submersion.Formal.axis i = y := (Pi.basisFun ℝ (Fin c)).sum_repr y
    rw [value, ← hy]
    refine (congrArg (fderiv ℝ F y) basis.symm).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [taylorSeries_congr radial, taylorSeries_val, map_sum, map_sum, ← taylorSeries_congr eF]
  change _ = _ * MvPowerSeries.coeff k (taylorSeries F'.val)
  rw [taylorSeries_val, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Submersion.Formal.coordinate_taylor, ← coeff_X_mul_pderiv]
  congr 2
  exact (Submersion.Formal.expand_D _ _ _ _).symm

variable {V : Opens E} {O : Opens (E × Coord c)}

/-- The derivative along the radial Euler field, as a derivation of the smooth functions on an open
subset of the tube. -/
def eulerOn (O : Opens (E × Coord c)) : Derivation ℝ (smoothOn O) (smoothOn O) :=
  alongFieldOn (Y := euler) contDiff_euler.contDiffOn

/-- The Taylor series in the normal variables of the derivative of `f` along the Euler field: the
coefficient of `y ^ k` is the coefficient in the Taylor series of `f`, multiplied by the degree of
`y ^ k`. -/
theorem coeff_taylor_eulerOn [FiniteDimensional ℝ E] (hO : ∀ s ∈ V, (s, (0 : Coord c)) ∈ O)
    (f : smoothOn O) (k : Fin c →₀ ℕ) :
    MvPowerSeries.coeff k (taylor hO (eulerOn O f)) =
      (k.degree : smoothOn V) * MvPowerSeries.coeff k (taylor hO f) := by
  refine Subtype.ext (funext fun s ↦ ?_)
  have smooth : SmoothNear (fun y : Coord c ↦ extend f.1 ((s : E), y)) 0 :=
    (smoothNear_extend f ⟨_, hO s s.2⟩).comp (q := fun y ↦ ((s : E), y))
      (.of_contDiff (contDiff_const.prodMk contDiff_id))
  have radial : (fun y : Coord c ↦ extend (eulerOn O f).1 ((s : E), y)) =ᶠ[𝓝 0]
      fun y ↦ fderiv ℝ (fun y : Coord c ↦ extend f.1 ((s : E), y)) y y := by
    have line : Tendsto (fun y : Coord c ↦ ((s : E), y)) (𝓝 0) (𝓝 ((s : E), 0)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [line (O.isOpen.mem_nhds (hO s s.2))] with y hy
    have diff : DifferentiableAt ℝ (extend f.1) ((s : E), y) :=
      ((contDiffOn_extend f).contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [extend_of_mem _ hy, eulerOn, alongFieldOn_apply _ (extend_coe f.1)]
    exact (congrArg (· y)
      (diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (s : E) y)).fderiv).symm
  have h := coeff_taylorSeries_radial smooth k
  rw [← taylorSeries_congr radial] at h
  have value : evalAt s ((k.degree : smoothOn V) * MvPowerSeries.coeff k (taylor hO f)) =
      k.degree * evalAt s (MvPowerSeries.coeff k (taylor hO f)) := by
    rw [map_mul, map_natCast]
  exact h.trans value.symm

end TaylorSeries

end Resolution
