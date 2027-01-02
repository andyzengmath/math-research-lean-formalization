module

public import Resolution.Monics.Manifold
public import Resolution.Monics.Operators
public import Resolution.Monics.Separated
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Division by smooth monic families

Let `B` be a smooth manifold and let `p_b(t) = t ^ d + ∑ p_j(b) t ^ j` be a monic polynomial in `t`
whose lower coefficients are smooth functions on `B`.

Every smooth function `F` on `B × ℝ` can be divided by this family: `F = p 𝒬 F + ℛ F`, where the
quotient `𝒬 F` is a smooth function on `B × ℝ` and the remainder `ℛ F` is a polynomial in `t` of
degree less than `d` whose coefficients are smooth functions on `B`. The operators `𝒬`
(`quotientOperator`) and `ℛ` (`remainderOperator`) are linear over the smooth functions on `B`
(`exists_division_operators`). They are obtained at every point `b` from the universal division of
smooth functions on the line by the monic polynomial with the lower coefficients `p_j(b)`. It is not
proved that they are continuous.

Let `z` be additional variables on which the coefficients of the family do not depend. If `F` is for
fixed `b` and `t` a polynomial in `z` of degree at most `N`, then the same is true for the quotient
and for the coefficients of the remainder, because the division at a point is linear
(`exists_division_operators_of_passive`). The same argument works for every finite-dimensional space
of functions of `z` (`monicQuotient_mem`, `monicRemainder_mem`).

The second subject is the division by two monic families `P` and `Q` in separate variables `x` and
`y` with the same parameter. If a function `T` is a polynomial of degree less than `d` in `x` and
less than `e` in `y`, and if it is a smooth multiple of `P` and a smooth multiple of `Q`, then it is
a smooth multiple of `P Q`. This is stated for parameters in an open subset of a finite-dimensional
vector space (`exists_quotient_mul_of_bidegree_lt`) and for parameters in a manifold
(`exists_contMDiffMap_mul_of_bidegree_lt`). It is a special case of the theorem on separated smooth
monics: the hypothesis on the degrees of `T` is not needed.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold

namespace Resolution

/-! ### The operators of a family over a manifold -/

section Operators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {d : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A smooth function on the product of a manifold and a vector space in a chart of the manifold. -/
private theorem contDiffOn_chart {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : B × G → ℝ} (hF : ContMDiff (I.prod 𝓘(ℝ, G)) 𝓘(ℝ) ∞ F) (b₀ : B) :
    ContDiffOn ℝ ∞ (fun q : E × G ↦ F ((extChartAt I b₀).symm q.1, q.2))
      ((extChartAt I b₀).target ×ˢ univ) := by
  rw [← contMDiffOn_iff_contDiffOn]
  have first : ContMDiffOn 𝓘(ℝ, E × G) I ∞ (fun q : E × G ↦ (extChartAt I b₀).symm q.1)
      ((extChartAt I b₀).target ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm b₀).comp contDiff_fst.contMDiff.contMDiffOn fun q hq ↦ hq.1
  exact hF.comp_contMDiffOn (first.prodMk contDiff_snd.contMDiff.contMDiffOn)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A smooth function on a manifold in a chart. -/
private theorem contDiffOn_chart_symm (f : C^∞⟮I, B; ℝ⟯) (b₀ : B) :
    ContDiffOn ℝ ∞ (fun x : E ↦ f ((extChartAt I b₀).symm x)) (extChartAt I b₀).target :=
  contMDiffOn_iff_contDiffOn.mp
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm b₀))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B] in
/-- A function on the product of a manifold and a vector space is smooth at a point if it is smooth
in the chart of the manifold at this point. -/
private theorem contMDiffAt_prod_of_chart {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : B × G → ℝ} {b₀ : B} {g : E × G → ℝ}
    (hg : ContDiffOn ℝ ∞ g ((extChartAt I b₀).target ×ˢ univ))
    (eq : ∀ b ∈ (extChartAt I b₀).source, ∀ y, f (b, y) = g (extChartAt I b₀ b, y)) (y₀ : G) :
    ContMDiffAt (I.prod 𝓘(ℝ, G)) 𝓘(ℝ) ∞ f (b₀, y₀) := by
  have op := (isOpen_extChartAt_target (I := I) b₀).prod (isOpen_univ (X := G))
  have inside : (extChartAt I b₀ b₀, y₀) ∈ (extChartAt I b₀).target ×ˢ (univ : Set G) :=
    ⟨mem_extChartAt_target b₀, mem_univ _⟩
  have chart : ContMDiffAt (I.prod 𝓘(ℝ, G)) 𝓘(ℝ, E × G) ∞
      (fun q : B × G ↦ (extChartAt I b₀ q.1, q.2)) (b₀, y₀) :=
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := b₀)).comp (b₀, y₀)
      contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine (((hg.contDiffAt (op.mem_nhds inside)).contMDiffAt).comp (b₀, y₀)
    chart).congr_of_eventuallyEq ?_
  have near : ∀ᶠ q : B × G in 𝓝 (b₀, y₀), q.1 ∈ (extChartAt I b₀).source :=
    (continuous_fst.tendsto (b₀, y₀)).eventually (extChartAt_source_mem_nhds b₀)
  filter_upwards [near] with q hq
  exact eq q.1 hq q.2

/-- The quotients of a smooth function on `B × ℝ` by the members of a smooth monic family form a
smooth function on `B × ℝ`. -/
theorem contMDiff_monicQuotient (p : Fin d → C^∞⟮I, B; ℝ⟯) {F : B × ℝ → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun q : B × ℝ ↦
      monicQuotient (fun j ↦ p j q.1) (fun s ↦ F (q.1, s)) q.2 := by
  rintro ⟨b₀, t₀⟩
  refine contMDiffAt_prod_of_chart (contDiffOn_monicQuotient (isOpen_extChartAt_target (I := I) b₀)
    (contDiffOn_pi.mpr fun j ↦ contDiffOn_chart_symm (p j) b₀) (contDiffOn_chart hF b₀))
    (fun b hb t ↦ ?_) t₀
  simp only [(extChartAt I b₀).left_inv hb]

/-- The coefficients of the remainders of a smooth function on `B × ℝ` with respect to the members
of a smooth monic family are smooth functions on `B`. -/
theorem contMDiff_monicRemainder (p : Fin d → C^∞⟮I, B; ℝ⟯) {F : B × ℝ → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F) (j : Fin d) :
    ContMDiff I 𝓘(ℝ) ∞ fun b : B ↦ monicRemainder (fun j ↦ p j b) (fun s ↦ F (b, s)) j := by
  intro b₀
  have op := isOpen_extChartAt_target (I := I) b₀
  have smooth := contDiffOn_monicRemainder op
    (contDiffOn_pi.mpr fun j ↦ contDiffOn_chart_symm (p j) b₀) (contDiffOn_chart hF b₀) j
  refine (((smooth.contDiffAt (op.mem_nhds (mem_extChartAt_target b₀))).contMDiffAt).comp
    b₀ (contMDiffAt_extChartAt (I := I) (n := ∞) (x := b₀))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) b₀] with b hb
  simp only [Function.comp_apply, (extChartAt I b₀).left_inv hb]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
/-- A smooth function on `B × ℝ` is smooth on every line `{b} × ℝ`. -/
private theorem contDiff_line {F : B × ℝ → ℝ} (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F) (b : B) :
    ContDiff ℝ ∞ fun s ↦ F (b, s) :=
  (hF.comp (contMDiff_const.prodMk contMDiff_id)).contDiff

/-- **The quotient operator of a smooth monic family.** At every point `b` of the manifold the
function `s ↦ F (b, s)` is divided by the monic polynomial with the lower coefficients `p j b`; the
value of the operator at `(b, t)` is the value of the quotient at `t`. -/
def quotientOperator (p : Fin d → C^∞⟮I, B; ℝ⟯) :
    C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯ →ₗ[ℝ] C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯ where
  toFun F := ⟨fun q ↦ monicQuotient (fun j ↦ p j q.1) (fun s ↦ F (q.1, s)) q.2,
    contMDiff_monicQuotient p F.contMDiff⟩
  map_add' F G := by
    ext q
    exact monicQuotient_add _ (contDiff_line F.contMDiff q.1) (contDiff_line G.contMDiff q.1) q.2
  map_smul' c F := by
    ext q
    exact monicQuotient_mul (fun j ↦ p j q.1) c (fun s ↦ F (q.1, s)) q.2

/-- **The remainder operator of a smooth monic family.** At every point `b` of the manifold the
function `s ↦ F (b, s)` is divided by the monic polynomial with the lower coefficients `p j b`; the
values of the operator at `b` are the `d` coefficients of the remainder. -/
def remainderOperator (p : Fin d → C^∞⟮I, B; ℝ⟯) :
    C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯ →ₗ[ℝ] Fin d → C^∞⟮I, B; ℝ⟯ where
  toFun F j := ⟨fun b ↦ monicRemainder (fun j ↦ p j b) (fun s ↦ F (b, s)) j,
    contMDiff_monicRemainder p F.contMDiff j⟩
  map_add' F G := by
    ext j b
    exact monicRemainder_add _ (contDiff_line F.contMDiff b) (contDiff_line G.contMDiff b) j
  map_smul' c F := by
    ext j b
    exact monicRemainder_mul (fun j ↦ p j b) c (fun s ↦ F (b, s)) j

/-- The division identity `F = p 𝒬 F + ℛ F`. -/
theorem eq_mul_quotientOperator_add (p : Fin d → C^∞⟮I, B; ℝ⟯) (F : C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯)
    (b : B) (t : ℝ) : F (b, t) = monicFamily (fun j ↦ p j) b t * quotientOperator p F (b, t) +
      ∑ j, remainderOperator p F j b * t ^ (j : ℕ) :=
  eq_mul_monicQuotient_add (fun j ↦ p j b) (contDiff_line F.contMDiff b) t

/-- The quotient operator is linear over the smooth functions on the manifold. -/
theorem quotientOperator_mul (p : Fin d → C^∞⟮I, B; ℝ⟯) (h : C^∞⟮I, B; ℝ⟯)
    (F : C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯) : quotientOperator p (h.comp ContMDiffMap.fst * F) =
      h.comp ContMDiffMap.fst * quotientOperator p F := by
  ext q
  exact monicQuotient_mul (fun j ↦ p j q.1) (h q.1) (fun s ↦ F (q.1, s)) q.2

/-- The remainder operator is linear over the smooth functions on the manifold. -/
theorem remainderOperator_mul (p : Fin d → C^∞⟮I, B; ℝ⟯) (h : C^∞⟮I, B; ℝ⟯)
    (F : C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯) (j : Fin d) :
    remainderOperator p (h.comp ContMDiffMap.fst * F) j = h * remainderOperator p F j := by
  ext b
  exact monicRemainder_mul (fun j ↦ p j b) (h b) (fun s ↦ F (b, s)) j

/-- **Lemma A.2 of the paper.** Let `B` be a smooth manifold without boundary which is modelled on a
finite-dimensional vector space, and let `p_b(t) = t ^ d + ∑ p_j(b) t ^ j` be a monic polynomial
whose lower coefficients are smooth functions on `B`. There are operators `𝒬`, from the space of the
smooth functions on `B × ℝ` to itself, and `ℛ`, from this space to the `d`-tuples of smooth
functions on `B`, such that `F(b, t) = p_b(t) (𝒬 F)(b, t) + ∑ j < d, (ℛ F)_j(b) t ^ j` for every
smooth function `F` on `B × ℝ`. Both operators are linear over the smooth functions on `B`. -/
theorem exists_division_operators (p : Fin d → C^∞⟮I, B; ℝ⟯) :
    ∃ (𝒬 : C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯ →ₗ[ℝ] C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯)
      (ℛ : C^∞⟮I.prod 𝓘(ℝ), B × ℝ; ℝ⟯ →ₗ[ℝ] Fin d → C^∞⟮I, B; ℝ⟯),
      (∀ F b t, F (b, t) = monicFamily (fun j ↦ p j) b t * 𝒬 F (b, t) +
        ∑ j, ℛ F j b * t ^ (j : ℕ)) ∧
      (∀ (h : C^∞⟮I, B; ℝ⟯) F,
        𝒬 (h.comp ContMDiffMap.fst * F) = h.comp ContMDiffMap.fst * 𝒬 F) ∧
      ∀ (h : C^∞⟮I, B; ℝ⟯) F j, ℛ (h.comp ContMDiffMap.fst * F) j = h * ℛ F j :=
  ⟨quotientOperator p, remainderOperator p, eq_mul_quotientOperator_add p, quotientOperator_mul p,
    remainderOperator_mul p⟩

end Operators

/-! ### Passive variables -/

section Passive

variable {d : ℕ} {Z : Type}

/-- Let `V` be a finite-dimensional space of functions on `Z`, and let `L` be a functional that is
linear on the smooth functions on the line. If `Φ z` are smooth functions such that `z ↦ Φ z s`
belongs to `V` for every `s`, then `z ↦ L (Φ z)` belongs to `V`. A function belongs to `V` if it is
annihilated by all finite linear combinations of evaluations which annihilate `V`. -/
private theorem mem_of_linear (V : Submodule ℝ (Z → ℝ)) [FiniteDimensional ℝ V] (L : (ℝ → ℝ) → ℝ)
    (add : ∀ {φ ψ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → L (fun s ↦ φ s + ψ s) = L φ + L ψ)
    (mul : ∀ (c : ℝ) (φ : ℝ → ℝ), L (fun s ↦ c * φ s) = c * L φ) {Φ : Z → ℝ → ℝ}
    (hΦ : ∀ z, ContDiff ℝ ∞ (Φ z)) (mem : ∀ s, (fun z ↦ Φ z s) ∈ V) : (fun z ↦ L (Φ z)) ∈ V := by
  classical
  have zero : L (fun _ ↦ 0) = 0 := by simpa using mul 0 fun _ ↦ 0
  have sum (c : Z → ℝ) (t : Finset Z) :
      L (fun s ↦ ∑ z ∈ t, c z * Φ z s) = ∑ z ∈ t, c z * L (Φ z) := by
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | insert z t hz ih =>
      simp only [Finset.sum_insert hz]
      rw [add (contDiff_const.mul (hΦ z)) (ContDiff.sum fun i _ ↦ contDiff_const.mul (hΦ i)), mul,
        ih]
  -- the functions on `Z` are the linear forms on the finite linear combinations of evaluations
  let e : (Z → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Z →₀ ℝ) := Finsupp.llift ℝ ℝ ℝ Z
  have pairing (f : Z → ℝ) (c : Z →₀ ℝ) : e f c = ∑ z ∈ c.support, c z * f z := by
    simp [e, Finsupp.sum]
  have key : e (fun z ↦ L (Φ z)) ∈ V.map e.toLinearMap := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V.map e.toLinearMap),
      Submodule.mem_dualAnnihilator]
    intro c hc
    rw [Submodule.mem_dualCoannihilator] at hc
    have relation : (fun s ↦ ∑ z ∈ c.support, c z * Φ z s) = fun _ ↦ 0 := funext fun s ↦
      (pairing _ c).symm.trans (hc _ (Submodule.mem_map_of_mem (mem s)))
    rw [pairing, ← sum, relation, zero]
  simpa using (Submodule.mem_map_equiv V).mp key

/-- **Passive variables in the quotient.** Let `Φ z` be smooth functions on the line which depend on
an additional variable `z`, such that `z ↦ Φ z s` is for every `s` an element of a
finite-dimensional space `V` of functions. Then the values at `t` of the quotients of the functions
`Φ z` by a fixed monic polynomial form an element of `V` as well. -/
theorem monicQuotient_mem (V : Submodule ℝ (Z → ℝ)) [FiniteDimensional ℝ V] (l : Fin d → ℝ)
    {Φ : Z → ℝ → ℝ} (hΦ : ∀ z, ContDiff ℝ ∞ (Φ z)) (mem : ∀ s, (fun z ↦ Φ z s) ∈ V) (t : ℝ) :
    (fun z ↦ monicQuotient l (Φ z) t) ∈ V :=
  mem_of_linear V (fun φ ↦ monicQuotient l φ t) (fun hφ hψ ↦ monicQuotient_add l hφ hψ t)
    (fun c φ ↦ monicQuotient_mul l c φ t) hΦ mem

/-- **Passive variables in the remainder.** Let `Φ z` be smooth functions on the line which depend
on an additional variable `z`, such that `z ↦ Φ z s` is for every `s` an element of a
finite-dimensional space `V` of functions. Then the coefficients of the remainders of the functions
`Φ z` with respect to a fixed monic polynomial are elements of `V` as well. -/
theorem monicRemainder_mem (V : Submodule ℝ (Z → ℝ)) [FiniteDimensional ℝ V] (l : Fin d → ℝ)
    {Φ : Z → ℝ → ℝ} (hΦ : ∀ z, ContDiff ℝ ∞ (Φ z)) (mem : ∀ s, (fun z ↦ Φ z s) ∈ V) (j : Fin d) :
    (fun z ↦ monicRemainder l (Φ z) j) ∈ V :=
  mem_of_linear V (fun φ ↦ monicRemainder l φ j) (fun hφ hψ ↦ monicRemainder_add l hφ hψ j)
    (fun c φ ↦ monicRemainder_mul l c φ j) hΦ mem

/-- The space of the functions on `ℝ ^ k` which are polynomials of total degree at most `N`. -/
def polynomialSpace (k N : ℕ) : Submodule ℝ ((Fin k → ℝ) → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin k) ℝ N).map
    (LinearMap.pi fun z ↦ (MvPolynomial.aeval z).toLinearMap)

/-- A function belongs to the space `polynomialSpace k N` if and only if it is given by a polynomial
of total degree at most `N`. -/
theorem mem_polynomialSpace {k N : ℕ} {f : (Fin k → ℝ) → ℝ} : f ∈ polynomialSpace k N ↔
    ∃ P : MvPolynomial (Fin k) ℝ, P.totalDegree ≤ N ∧ ∀ z, f z = MvPolynomial.eval z P := by
  rw [polynomialSpace, Submodule.mem_map]
  refine exists_congr fun P ↦ and_congr (MvPolynomial.mem_restrictTotalDegree _ _ _) ?_
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [eq_comm]
  simp [MvPolynomial.aeval_eq_eval]

/-- The space of the polynomials of bounded degree is finite-dimensional. -/
instance (k N : ℕ) : FiniteDimensional ℝ (polynomialSpace k N) := by
  unfold polynomialSpace
  infer_instance

end Passive

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {d e : ℕ}

/-- **Passive variables in the quotient operator.** Let the coefficients of a smooth monic family on
`B × ℝ ^ k` not depend on `z ∈ ℝ ^ k`. If `F` is for fixed `b` and `t` a polynomial in `z` of degree
at most `N`, then the same is true for the quotient. -/
theorem quotientOperator_mem_polynomialSpace (p : Fin d → C^∞⟮I, B; ℝ⟯) {k N : ℕ}
    {F : C^∞⟮(I.prod 𝓘(ℝ, Fin k → ℝ)).prod 𝓘(ℝ), (B × (Fin k → ℝ)) × ℝ; ℝ⟯}
    (mem : ∀ b t, (fun z ↦ F ((b, z), t)) ∈ polynomialSpace k N) (b : B) (t : ℝ) :
    (fun z ↦ quotientOperator (fun j ↦ (p j).comp ContMDiffMap.fst) F ((b, z), t)) ∈
      polynomialSpace k N :=
  monicQuotient_mem _ (fun j ↦ p j b) (Φ := fun z s ↦ F ((b, z), s))
    (fun z ↦ contDiff_line F.contMDiff (b, z)) (mem b) t

/-- **Passive variables in the remainder operator.** Let the coefficients of a smooth monic family
on `B × ℝ ^ k` not depend on `z ∈ ℝ ^ k`. If `F` is for fixed `b` and `t` a polynomial in `z` of
degree at most `N`, then the coefficients of the remainder are for fixed `b` polynomials in `z` of
degree at most `N`. -/
theorem remainderOperator_mem_polynomialSpace (p : Fin d → C^∞⟮I, B; ℝ⟯) {k N : ℕ}
    {F : C^∞⟮(I.prod 𝓘(ℝ, Fin k → ℝ)).prod 𝓘(ℝ), (B × (Fin k → ℝ)) × ℝ; ℝ⟯}
    (mem : ∀ b t, (fun z ↦ F ((b, z), t)) ∈ polynomialSpace k N) (j : Fin d) (b : B) :
    (fun z ↦ remainderOperator (fun j ↦ (p j).comp ContMDiffMap.fst) F j (b, z)) ∈
      polynomialSpace k N :=
  monicRemainder_mem _ (fun j ↦ p j b) (Φ := fun z s ↦ F ((b, z), s))
    (fun z ↦ contDiff_line F.contMDiff (b, z)) (mem b) j

/-- **Lemma A.2 of the paper with passive variables.** Let `B` be a smooth manifold without boundary
which is modelled on a finite-dimensional vector space, and let `p_b(t) = t ^ d + ∑ p_j(b) t ^ j` be
a monic polynomial whose lower coefficients are smooth functions on `B`. Let `z ∈ ℝ ^ k` be further
variables. There are operators `𝒬`, from the space of the smooth functions on `B × ℝ ^ k × ℝ` to
itself, and `ℛ`, from this space to the `d`-tuples of smooth functions on `B × ℝ ^ k`, such that
`F(b, z, t) = p_b(t) (𝒬 F)(b, z, t) + ∑ j < d, (ℛ F)_j(b, z) t ^ j`. Both operators are linear over
the smooth functions on `B × ℝ ^ k`. If `F` is for fixed `b` and `t` a polynomial in `z` of degree
at most `N`, then `𝒬 F` is for fixed `b` and `t` a polynomial in `z` of degree at most `N`, and the
coefficients of `ℛ F` are for fixed `b` polynomials in `z` of degree at most `N`. The operators
`quotientOperator` and `remainderOperator` of the family on `B × ℝ ^ k` have these properties. -/
theorem exists_division_operators_of_passive (p : Fin d → C^∞⟮I, B; ℝ⟯) (k : ℕ) :
    ∃ (𝒬 : C^∞⟮(I.prod 𝓘(ℝ, Fin k → ℝ)).prod 𝓘(ℝ), (B × (Fin k → ℝ)) × ℝ; ℝ⟯ →ₗ[ℝ]
        C^∞⟮(I.prod 𝓘(ℝ, Fin k → ℝ)).prod 𝓘(ℝ), (B × (Fin k → ℝ)) × ℝ; ℝ⟯)
      (ℛ : C^∞⟮(I.prod 𝓘(ℝ, Fin k → ℝ)).prod 𝓘(ℝ), (B × (Fin k → ℝ)) × ℝ; ℝ⟯ →ₗ[ℝ]
        Fin d → C^∞⟮I.prod 𝓘(ℝ, Fin k → ℝ), B × (Fin k → ℝ); ℝ⟯),
      (∀ F b z t, F ((b, z), t) = monicFamily (fun j ↦ p j) b t * 𝒬 F ((b, z), t) +
        ∑ j, ℛ F j (b, z) * t ^ (j : ℕ)) ∧
      (∀ (h : C^∞⟮I.prod 𝓘(ℝ, Fin k → ℝ), B × (Fin k → ℝ); ℝ⟯) F,
        𝒬 (h.comp ContMDiffMap.fst * F) = h.comp ContMDiffMap.fst * 𝒬 F) ∧
      (∀ (h : C^∞⟮I.prod 𝓘(ℝ, Fin k → ℝ), B × (Fin k → ℝ); ℝ⟯) F j,
        ℛ (h.comp ContMDiffMap.fst * F) j = h * ℛ F j) ∧
      ∀ N F, (∀ b t, (fun z ↦ F ((b, z), t)) ∈ polynomialSpace k N) →
        (∀ b t, (fun z ↦ 𝒬 F ((b, z), t)) ∈ polynomialSpace k N) ∧
          ∀ j b, (fun z ↦ ℛ F j (b, z)) ∈ polynomialSpace k N := by
  let p' : Fin d → C^∞⟮I.prod 𝓘(ℝ, Fin k → ℝ), B × (Fin k → ℝ); ℝ⟯ :=
    fun j ↦ (p j).comp ContMDiffMap.fst
  exact ⟨quotientOperator p', remainderOperator p', fun F b z t ↦
    eq_mul_quotientOperator_add p' F (b, z) t, quotientOperator_mul p', remainderOperator_mul p',
    fun _ _ mem ↦ ⟨quotientOperator_mem_polynomialSpace p mem,
      remainderOperator_mem_polynomialSpace p mem⟩⟩

/-! ### Products of two families in separate variables -/

/-- **Lemma A.3 of the paper**, for parameters in an open subset of a finite-dimensional vector
space. Let `P` and `Q` be monic polynomials of degrees `d` and `e` in two separate variables whose
coefficients are smooth functions of a common parameter in the open set `B`. Let `T` be a polynomial
in these variables of degree less than `d` in the first and less than `e` in the second variable,
with coefficients that depend on the parameter. If `T = P U` and `T = Q V` for smooth functions `U`
and `V` on `B × ℝ × ℝ`, then `T = P Q W` for a smooth function `W` on `B × ℝ × ℝ`. -/
theorem exists_quotient_mul_of_bidegree_lt {B : Set E} (opB : IsOpen B) {p : Fin d → E → ℝ}
    {q : Fin e → E → ℝ} (hp : ∀ j, ContDiffOn ℝ ∞ (p j) B) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) B)
    {t : Fin d → Fin e → E → ℝ} {U V : E × ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U (B ×ˢ univ))
    (hV : ContDiffOn ℝ ∞ V (B ×ˢ univ))
    (eqU : ∀ b ∈ B, ∀ x y : ℝ, ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
      monicFamily p b x * U (b, x, y))
    (eqV : ∀ b ∈ B, ∀ x y : ℝ, ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
      monicFamily q b y * V (b, x, y)) :
    ∃ W : E × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ W (B ×ˢ univ) ∧ ∀ b ∈ B, ∀ x y : ℝ,
      ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
        monicFamily p b x * monicFamily q b y * W (b, x, y) := by
  obtain ⟨W, sW, hW⟩ := exists_quotient_mul_of_monicFamily opB hp hq (opB.prod isOpen_univ)
    (fun x hx ↦ hx.1) hU hV fun x hx ↦
      (eqU x.1 hx.1 x.2.1 x.2.2).symm.trans (eqV x.1 hx.1 x.2.1 x.2.2)
  exact ⟨W, sW, fun b hb x y ↦ (eqU b hb x y).trans (hW (b, x, y) ⟨hb, mem_univ _⟩)⟩

/-- **Lemma A.3 of the paper.** Let `B` be a smooth manifold without boundary which is modelled on a
finite-dimensional vector space, and let `P` and `Q` be monic polynomials of degrees `d` and `e` in
two separate variables whose lower coefficients are smooth functions on `B`. Let `T` be a polynomial
in these variables of degree less than `d` in the first and less than `e` in the second variable,
with coefficients that depend on the point of `B`. If `T = P U` and `T = Q V` for smooth functions
`U` and `V` on `B × ℝ × ℝ`, then `T = P Q W` for a smooth function `W` on `B × ℝ × ℝ`. -/
theorem exists_contMDiffMap_mul_of_bidegree_lt (p : Fin d → C^∞⟮I, B; ℝ⟯)
    (q : Fin e → C^∞⟮I, B; ℝ⟯) {t : Fin d → Fin e → B → ℝ}
    {U V : C^∞⟮I.prod 𝓘(ℝ, ℝ × ℝ), B × ℝ × ℝ; ℝ⟯}
    (eqU : ∀ b x y, ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
      monicFamily (fun j ↦ p j) b x * U (b, x, y))
    (eqV : ∀ b x y, ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
      monicFamily (fun j ↦ q j) b y * V (b, x, y)) :
    ∃ W : C^∞⟮I.prod 𝓘(ℝ, ℝ × ℝ), B × ℝ × ℝ; ℝ⟯, ∀ b x y,
      ∑ i, ∑ j, t i j b * x ^ (i : ℕ) * y ^ (j : ℕ) =
        monicFamily (fun j ↦ p j) b x * monicFamily (fun j ↦ q j) b y * W (b, x, y) := by
  have common : monicFst p * U = monicSnd q * V :=
    ContMDiffMap.ext fun x ↦ (eqU x.1 x.2.1 x.2.2).symm.trans (eqV x.1 x.2.1 x.2.2)
  obtain ⟨w, hw⟩ := ((separated_smooth_monics p q).2.1 (-U, V)).mp (by
    change monicFst p * -U + monicSnd q * V = 0
    rw [mul_neg, common, neg_add_cancel])
  have hU : U = monicSnd q * w := (neg_injective (congrArg Prod.fst hw)).symm
  exact ⟨w, fun b x y ↦ (eqU b x y).trans
    ((congrArg _ (DFunLike.congr_fun hU (b, x, y))).trans (mul_assoc _ _ _).symm)⟩

end Manifold

end Resolution
