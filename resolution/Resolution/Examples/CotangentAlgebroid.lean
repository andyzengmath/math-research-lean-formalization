module

public import Resolution.Analysis.PoissonGerms
public import Resolution.Examples.HeisenbergIsotropy
public import Resolution.Examples.LiePoisson
public import Resolution.Quadratic.Geometric
public import Mathlib.Algebra.Lie.Prod

/-!
# The cotangent Lie algebroid of a quadratic-orbit family

Let `B` be a smooth family of symmetric forms on `ℝ³` with the parameters in an open set `V` of `E`,
and let `f = B ξ`. The bivector `π (α, β) = f · (α × β)`, where the covectors `α` and `β` are
restricted to the fibres, is a Poisson bivector on the tube `V × ℝ³` (`quadraticBivector`). At every
point, the stalk of the quadratic-orbit module of `B` is the image of the anchor of its cotangent
Lie algebroid (`mem_quadraticModule_iff_exists_form`).

The bivector vanishes on the zero section. If `B` is diagonal with the entries `b`, then the
isotropy of the cotangent Lie algebroid at the point `(s, 0)` is the product of the abelian Lie
algebra on the dual space of `E`, the cotangent space of the parameter space at `s`, and of `ℝ³`
with the bracket `[u, v]ᵢ = bᵢ(s) (u × v)ᵢ` (`exists_cotangentIsotropy_diagonal`). The second factor
alone is the isotropy of the cotangent Lie algebroid of the fibre over the fixed parameter `s`, with
the restriction of the Poisson bracket (`poissonBracket_fibreForm`), at the origin of this fibre
(`exists_cotangentIsotropy_fibreForm`).

* For the forms `x² + y² + a(s) z²`, the bivector is `a(s) z ∂_x ∧ ∂_y + x ∂_y ∧ ∂_z + y ∂_z ∧ ∂_x`
  (`quadraticBivector_liePoissonForm`). The second factor is the isotropy of the foliation at
  `(s, 0)` (`hasIsotropy_liePoisson`), so the cotangent Lie algebroid has in addition the central
  summand `T_s^*S`
  (`liePoisson_cotangentIsotropy`, Example 9.4 of the paper). If `E` has finite dimension, the same
  Lie algebra is the quotient `𝔪 / 𝔪 ^ 2` for the ideal `𝔪` of the germs that vanish at `(s, 0)`,
  with the bracket that is induced by the Poisson bracket (`liePoisson_cotangentIsotropy_germs`).
* For the forms `x² + a(s) y²`, the second factor is `e(2)` if `a(s) > 0` and the Heisenberg algebra
  if `a(s) = 0` (`degenerateForm_cotangentIsotropy` and `degenerateForm_fibre_cotangentIsotropy`,
  remarks after Proposition 9.6 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Matrix MvPolynomial Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}
  {B : Matrix (Fin 3) (Fin 3) (smoothOn V)}

/-! ### The bivector -/

/-- The restriction of a covector of `E × ℝ³` to the fibre `ℝ³`, as a vector. -/
def verticalPart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × Coord 3 →L[ℝ] ℝ) →L[ℝ] Coord 3 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : E), Pi.single i 1)

theorem verticalPart_apply (α : E × Coord 3 →L[ℝ] ℝ) (i : Fin 3) :
    verticalPart E α i = α (0, Pi.single i 1) := rfl

/-- The value of a covector on a vertical vector. -/
theorem apply_vertical (α : E × Coord 3 →L[ℝ] ℝ) (w : Coord 3) :
    α (0, w) = w ⬝ᵥ verticalPart E α := by
  rw [vertical_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

/-- The gradient of a function in the fibre directions is the restriction of its differential. -/
theorem verticalPart_fderiv (g : E × Coord 3 → ℝ) (x : E × Coord 3) :
    verticalPart E (fderiv ℝ g x) = verticalGradient g x := rfl

/-- The cross product as a continuous bilinear map. -/
private abbrev crossMap : Coord 3 →L[ℝ] Coord 3 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Coord 3 →ₗ[ℝ] Coord 3) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      crossProduct)

/-- The map `π♯ α = f × α` for the covector `f = B ξ`, where `α` is restricted to the fibre. -/
def quadraticSharp (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (x : E × Coord 3) :
    (E × Coord 3 →L[ℝ] ℝ) →L[ℝ] E × Coord 3 :=
  (ContinuousLinearMap.inr ℝ E (Coord 3)).comp
    ((LinearMap.toContinuousLinearMap (crossProduct (gradientVector B x))).comp (verticalPart E))

theorem quadraticSharp_apply (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (x : E × Coord 3)
    (α : E × Coord 3 →L[ℝ] ℝ) :
    quadraticSharp B x α = (0, crossProduct (gradientVector B x) (verticalPart E α)) := rfl

/-- The Hamiltonian field of `g` is `π♯ dg`. -/
theorem quadraticSharp_fderiv (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (g : E × Coord 3 → ℝ)
    (x : E × Coord 3) : quadraticSharp B x (fderiv ℝ g x) = hamiltonianField B g x := rfl

/-- The bracket of functions for the bivector is `{g, h} = f · (∇g × ∇h)`. -/
theorem bivectorBracket_quadraticSharp (B : Matrix (Fin 3) (Fin 3) (smoothOn V))
    (g h : E × Coord 3 → ℝ) : bivectorBracket (quadraticSharp B) g h = poissonBracket B g h :=
  funext fun x ↦ fderiv_hamiltonianField g h x

private theorem contDiffOn_quadraticSharp (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) :
    ContDiffOn ℝ ∞ (quadraticSharp B) (tube V 3) := by
  have grad : ContDiffOn ℝ ∞ (gradientVector B) (tube V 3) :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_value (gradient B i)
  have cross : ContDiffOn ℝ ∞ (fun x ↦ crossMap (gradientVector B x)) (tube V 3) :=
    crossMap.contDiff.comp_contDiffOn grad
  exact contDiffOn_const.clm_comp (cross.clm_comp contDiffOn_const)

/-- **The Poisson bivector of a quadratic-orbit family** on the tube `V × ℝ³`. Its value on two
covectors `α`, `β` is `β (π♯ α) = f · (α × β)` with `f = B ξ`. -/
def quadraticBivector (sym : B.IsSymm) : PoissonBivector (tube V 3) where
  sharp := quadraticSharp B
  contDiffOn_sharp := by exact contDiffOn_quadraticSharp B
  apply_self x _ α := by
    rw [quadraticSharp_apply, apply_vertical, dotProduct_comm, dot_cross_self]
  jacobi := by
    rintro ⟨s, y⟩ hs f g h hf hg hh
    simp only [bivectorBracket_quadraticSharp]
    exact poissonBracket_jacobi sym (s := ⟨s, hs⟩) hf hg hh

/-- The value of the bivector on two covectors. -/
theorem quadraticBivector_apply (sym : B.IsSymm) (x : E × Coord 3)
    (α β : E × Coord 3 →L[ℝ] ℝ) :
    β ((quadraticBivector sym).sharp x α) =
      gradientVector B x ⬝ᵥ crossProduct (verticalPart E α) (verticalPart E β) := by
  exact (apply_vertical β _).trans ((dotProduct_comm _ _).trans (triple_product_permutation
    (verticalPart E β) (gradientVector B x) (verticalPart E α)))

/-- **The bivector of Example 9.4.** For the forms `x² + y² + a(s) z²`, the bivector is
`a(s) z ∂_x ∧ ∂_y + x ∂_y ∧ ∂_z + y ∂_z ∧ ∂_x`. -/
theorem quadraticBivector_liePoissonForm (a : smoothOn V) (s : V) (y : Coord 3)
    (α β : E × Coord 3 →L[ℝ] ℝ) :
    let α' := verticalPart E α
    let β' := verticalPart E β
    β ((quadraticBivector (isSymm_liePoissonForm a)).sharp ((s : E), y) α) =
      a.1 s * y 2 * (α' 0 * β' 1 - α' 1 * β' 0) + y 0 * (α' 1 * β' 2 - α' 2 * β' 1) +
        y 1 * (α' 2 * β' 0 - α' 0 * β' 2) := by
  rw [quadraticBivector_apply]
  have entry (i : Fin 3) : gradientVector (liePoissonForm a) ((s : E), y) i =
      ((![1, 1, a] : Fin 3 → smoothOn V) i).1 s * y i := value_gradient_diagonal i s y
  have one : ((1 : smoothOn V)).1 s = 1 := rfl
  simp [dotProduct, Fin.sum_univ_three, cross_apply, entry, one]
  ring

/-- The bivector of the degenerate family. For the forms `x² + a(s) y²`, the bivector is
`x ∂_y ∧ ∂_z + a(s) y ∂_z ∧ ∂_x` (remarks after Proposition 9.6). -/
theorem quadraticBivector_degenerateForm (a : smoothOn V) (s : V) (y : Coord 3)
    (α β : E × Coord 3 →L[ℝ] ℝ) :
    let α' := verticalPart E α
    let β' := verticalPart E β
    β ((quadraticBivector (isSymm_degenerateForm a)).sharp ((s : E), y) α) =
      y 0 * (α' 1 * β' 2 - α' 2 * β' 1) + a.1 s * y 1 * (α' 2 * β' 0 - α' 0 * β' 2) := by
  rw [quadraticBivector_apply]
  have entry (i : Fin 3) : gradientVector (degenerateForm a) ((s : E), y) i =
      ((![1, a, 0] : Fin 3 → smoothOn V) i).1 s * y i := value_gradient_diagonal i s y
  have one : ((1 : smoothOn V)).1 s = 1 := rfl
  have zero : ((0 : smoothOn V)).1 s = 0 := rfl
  simp [dotProduct, Fin.sum_univ_three, cross_apply, entry, one, zero]

/-! ### The anchor -/

/-- **The foliation of the cotangent Lie algebroid.** At every point `p`, the stalk of the
quadratic-orbit module consists of the germs of the fields `π♯ α` for the `1`-forms `α` that are
smooth near `p`: it is the image of the anchor. -/
theorem mem_quadraticModule_iff_exists_form (sym : B.IsSymm) (p : E × Coord 3)
    (Y : Germ (𝓝 p) (E × Coord 3)) :
    Y ∈ quadraticModule B p ↔ ∃ α : E × Coord 3 → E × Coord 3 →L[ℝ] ℝ, SmoothNear α p ∧
      Y = ((fun x ↦ (quadraticBivector sym).sharp x (α x) : E × Coord 3 → E × Coord 3) :
        Germ (𝓝 p) (E × Coord 3)) := by
  -- the field `π♯ α` is a combination of the Hamiltonian fields of the coordinates
  have combination (x : E × Coord 3) (α : E × Coord 3 →L[ℝ] ℝ) :
      (quadraticBivector sym).sharp x α =
        ∑ i, verticalPart E α i • hamiltonianField B (fun z ↦ z.2 i) x := by
    have h := hamiltonianField_eq_sum (B := B) α x
    rwa [← verticalPart_fderiv, ← quadraticSharp_fderiv, α.fderiv] at h
  rw [quadraticModule_eq_generated_hamiltonianField]
  constructor
  · intro h
    induction Y using Germ.inductionOn with | _ Y
    obtain ⟨c, hc, eq⟩ := mem_generated_iff.mp h
    let l (i : Fin 3) : E × Coord 3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Coord 3))
    refine ⟨fun x ↦ ∑ i, c i x • l i, .sum fun i _ ↦ (hc i).smul (.const _),
      Germ.coe_eq.mpr (eq.trans (.of_forall fun x ↦ ?_))⟩
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_) (combination x _).symm
    simp [verticalPart_apply, l, Pi.single_apply]
  · rintro ⟨α, hα, rfl⟩
    exact mem_generated_iff.mpr ⟨fun i x ↦ verticalPart E (α x) i, fun i ↦
      hα.clm_apply (.const _), .of_forall fun x ↦ combination x (α x)⟩

/-! ### The isotropy on the zero section -/

/-- The bivector vanishes at the points of the zero section. -/
theorem quadraticBivector_sharp_zero (sym : B.IsSymm) (s : V) :
    (quadraticBivector sym).sharp ((s : E), 0) = 0 := by
  have zero : gradientVector B ((s : E), 0) = 0 := funext fun i ↦ by
    simp [gradientVector, value_gradient B i (x := ((s : E), 0)) s.2]
  refine ContinuousLinearMap.ext fun α ↦ ?_
  change quadraticSharp B _ α = 0
  rw [quadraticSharp_apply, zero, map_zero]
  rfl

/-- A covector of `E × ℝ³` is zero if its restrictions to the two factors are zero. -/
private theorem covector_eq_zero {l : E × Coord 3 →L[ℝ] ℝ}
    (h : l.comp (.inl ℝ E (Coord 3)) = 0) (h' : verticalPart E l = 0) : l = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have first : l (v.1, 0) = 0 := DFunLike.congr_fun h v.1
  have second : l (0, v.2) = 0 := by rw [apply_vertical, h', dotProduct_zero]
  have split : v = (v.1, 0) + (0, v.2) := by simp
  rw [split, map_add, first, second, add_zero, _root_.zero_apply]

/-- The restrictions of a covector of `E × ℝ³` to the two factors are arbitrary. -/
private theorem exists_covector (l : E →L[ℝ] ℝ) (w : Coord 3) :
    ∃ k : E × Coord 3 →L[ℝ] ℝ, k.comp (.inl ℝ E (Coord 3)) = l ∧ verticalPart E k = w :=
  ⟨l.coprod (LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ w)),
    ContinuousLinearMap.ext fun v ↦ by simp,
    funext fun i ↦ by
      simp [verticalPart_apply, Fintype.linearCombination_apply, Pi.single_apply]⟩

/-- **The isotropy of the cotangent Lie algebroid on the zero section.** For a diagonal family with
the entries `b`, the isotropy of the cotangent Lie algebroid at `(s, 0)` is the whole cotangent
space. It is the product of the abelian Lie algebra on the dual space of `E`, the cotangent space
`T_s^*S` of the parameter space, and of `ℝ³` with the bracket `[u, v]ᵢ = bᵢ(s) (u × v)ᵢ`. The two
components of a covector are its restrictions to the two factors of `E × ℝ³`. -/
theorem exists_cotangentIsotropy_diagonal (b : Fin 3 → smoothOn V) (s : V) :
    ∃ e : (quadraticBivector (Matrix.isSymm_diagonal b)).Isotropy ⟨((s : E), 0), s.2⟩ ≃ₗ⁅ℝ⁆
        AbelianLie (E →L[ℝ] ℝ) × ScaledCross fun i ↦ (b i).1 s,
      ∀ u, e u = (u.covector.comp (.inl ℝ E (Coord 3)), verticalPart E u.covector) := by
  let P := quadraticBivector (Matrix.isSymm_diagonal b)
  let p : tube V 3 := ⟨((s : E), 0), s.2⟩
  let f : P.Isotropy p →ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × ScaledCross fun i ↦ (b i).1 s :=
    { toFun := fun u ↦ (u.covector.comp (.inl ℝ E (Coord 3)), verticalPart E u.covector)
      map_add' := fun u v ↦ rfl
      map_smul' := fun r u ↦ rfl
      map_lie' := by
        intro u v
        have smooth (u : P.Isotropy p) : SmoothNear u.covector ((s : E), (0 : Coord 3)) :=
          .of_contDiff u.covector.contDiff
        have value := fderiv_poissonBracket_diagonal (b := b) (smooth u) (smooth v)
        have bracket : (⁅u, v⁆ : P.Isotropy p).covector =
            fderiv ℝ (poissonBracket (Matrix.diagonal b) u.covector v.covector) ((s : E), 0) := by
          rw [← bivectorBracket_quadraticSharp]
          exact PoissonBivector.Isotropy.lie_covector_eq_fderiv (smooth u) (smooth v)
            u.covector.fderiv v.covector.fderiv
        have grad (u : P.Isotropy p) :
            verticalGradient u.covector ((s : E), 0) = verticalPart E u.covector := by
          rw [← verticalPart_fderiv, u.covector.fderiv]
        rw [grad, grad] at value
        refine Prod.ext (ContinuousLinearMap.ext fun w ↦ ?_) (funext fun i ↦ ?_)
        · change (⁅u, v⁆ : P.Isotropy p).covector (w, 0) = 0
          rw [bracket, value, zero_dotProduct]
        · change (⁅u, v⁆ : P.Isotropy p).covector (0, Pi.single i 1) = _
          rw [bracket, value, single_one_dotProduct]
          rfl }
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr fun u hu ↦ ?_, fun w ↦ ?_⟩,
    fun u ↦ rfl⟩
  · obtain ⟨h, h'⟩ := Prod.ext_iff.mp hu
    exact PoissonBivector.Isotropy.ext (covector_eq_zero h h')
  · obtain ⟨k, k₁, k₂⟩ := exists_covector (E := E) w.1 w.2
    refine ⟨⟨k, ?_⟩, Prod.ext k₁ k₂⟩
    change P.sharp ((s : E), 0) k = 0
    rw [quadraticBivector_sharp_zero, _root_.zero_apply]

/-- In the product of two Lie algebras, the second factor can be replaced by an isomorphic one. -/
private theorem nonempty_lieEquiv_prod_congr {A L L' M : Type} [LieRing A] [LieAlgebra ℝ A]
    [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] [LieRing M] [LieAlgebra ℝ M]
    (e : M ≃ₗ⁅ℝ⁆ A × L) (h : Nonempty (L ≃ₗ⁅ℝ⁆ L')) : Nonempty (M ≃ₗ⁅ℝ⁆ A × L') := by
  obtain ⟨f⟩ := h
  exact ⟨e.trans (.ofBijective (LieHom.prodMap LieHom.id f.toLieHom)
    (Function.bijective_id.prodMap f.bijective))⟩

/-- **The full cotangent Lie algebroid of Example 9.4.** For the forms `x² + y² + a(s) z²` with an
arbitrary smooth function `a`, the isotropy of the cotangent Lie algebroid at the point `(s, 0)` is
the product of the abelian Lie algebra `T_s^*S` and of the Lie algebra with the basis `u₁`, `u₂`,
`u₃` and the brackets `[u₁, u₂] = a(s) u₃`, `[u₂, u₃] = u₁`, `[u₃, u₁] = u₂`. The second factor is
the isotropy of the foliation at this point by `hasIsotropy_liePoisson`, so the cotangent Lie
algebroid has in addition the central summand `T_s^*S`. -/
theorem liePoisson_cotangentIsotropy (a : smoothOn V) (s : V) :
    ∃ e : (quadraticBivector (isSymm_liePoissonForm a)).Isotropy ⟨((s : E), 0), s.2⟩ ≃ₗ⁅ℝ⁆
        AbelianLie (E →L[ℝ] ℝ) × ScaledCross ![1, 1, a.1 s],
      ∀ u, e u = (u.covector.comp (.inl ℝ E (Coord 3)), verticalPart E u.covector) := by
  have entries : (fun i ↦ ((![1, 1, a] : Fin 3 → smoothOn V) i).1 s) = ![1, 1, a.1 s] := by
    funext i
    fin_cases i <;> rfl
  rw [← entries]
  exact exists_cotangentIsotropy_diagonal ![1, 1, a] s

/-- The three-dimensional factor in Example 9.4 is `so(3)` for `a(s) > 0`, `so(2,1)` for `a(s) < 0`
and `e(2)` for `a(s) = 0`. -/
theorem liePoisson_cotangentIsotropy_cases (a : smoothOn V) (s : V) :
    let L := (quadraticBivector (isSymm_liePoissonForm a)).Isotropy ⟨((s : E), 0), s.2⟩
    (0 < a.1 s →
      Nonempty (L ≃ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × LieAlgebra.Orthogonal.so (Fin 3) ℝ)) ∧
    (a.1 s < 0 →
      Nonempty (L ≃ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ)) ∧
    (a.1 s = 0 → Nonempty (L ≃ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × planeMotions)) := by
  obtain ⟨e, -⟩ := liePoisson_cotangentIsotropy a s
  refine ⟨fun h ↦ nonempty_lieEquiv_prod_congr e (ScaledCross.nonempty_lieEquiv_so_three h),
    fun h ↦ nonempty_lieEquiv_prod_congr e (ScaledCross.nonempty_lieEquiv_so_two_one h),
    fun h ↦ nonempty_lieEquiv_prod_congr e ?_⟩
  rw [h]
  exact ScaledCross.nonempty_lieEquiv_planeMotions

/-- For the forms `x² + a(s) y²`, the isotropy of the cotangent Lie algebroid at `(s, 0)` is the
product of the abelian Lie algebra `T_s^*S` and of `e(2)` if `a(s) > 0`, or of the Heisenberg
algebra if `a(s) = 0`. -/
theorem degenerateForm_cotangentIsotropy (a : smoothOn V) (s : V) :
    let L := (quadraticBivector (isSymm_degenerateForm a)).Isotropy ⟨((s : E), 0), s.2⟩
    (0 < a.1 s → Nonempty (L ≃ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × planeMotions)) ∧
      (a.1 s = 0 → Nonempty (L ≃ₗ⁅ℝ⁆ AbelianLie (E →L[ℝ] ℝ) × heisenberg)) := by
  have entries : (fun i ↦ ((![1, a, 0] : Fin 3 → smoothOn V) i).1 s) = ![1, a.1 s, 0] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨e, -⟩ := exists_cotangentIsotropy_diagonal ![1, a, 0] s
  rw [entries] at e
  exact ⟨fun h ↦ nonempty_lieEquiv_prod_congr e ((degenerateForm_cotangent a s).1 h),
    fun h ↦ nonempty_lieEquiv_prod_congr e ((degenerateForm_cotangent a s).2 h)⟩

/-! ### The isotropy in terms of functions -/

/-- **Example 9.4 in terms of functions.** Let `E` have finite dimension, and let `𝔪` be the ideal
of the smooth germs that vanish at the point `(s, 0)`. For the forms `x² + y² + a(s) z²`, the
brackets of all germs belong to `𝔪`. So the isotropy of the cotangent Lie algebroid at this point is
the quotient `𝔪 / 𝔪 ^ 2` with the bracket that is induced by the Poisson bracket
(`PoissonStructure.exists_linearEquiv_cotangent`). It is the product of the abelian Lie algebra
`T_s^*S` and of the Lie algebra with the brackets `[u₁, u₂] = a(s) u₃`, `[u₂, u₃] = u₁`,
`[u₃, u₁] = u₂`. The class of a function corresponds to its derivative in the parameter directions
and its gradient in the fibre directions. In particular, the classes of the coordinates `x`, `y`,
`z` are the basis `u₁`, `u₂`, `u₃`. -/
theorem liePoisson_cotangentIsotropy_germs [FiniteDimensional ℝ E] (a : smoothOn V) (s : V) :
    let P := (quadraticBivector (isSymm_liePoissonForm a)).germPoisson ⟨((s : E), 0), s.2⟩
    ∃ (mem : ∀ g h, P.bracket g h ∈ vanishingIdeal ((s : E), (0 : Coord 3)))
      (e : P.CotangentIsotropy (vanishingIdeal ((s : E), 0)) ≃ₗ⁅ℝ⁆
        AbelianLie (E →L[ℝ] ℝ) × ScaledCross ![1, 1, a.1 s]),
      ∀ (g : E × Coord 3 → ℝ) (hg : SmoothNear g ((s : E), 0)) (zero : g ((s : E), 0) = 0),
        e (P.isotropyClass _ ⟨germAt hg, zero, mem _⟩) =
          ((fderiv ℝ g ((s : E), 0)).comp (.inl ℝ E (Coord 3)),
            verticalGradient g ((s : E), 0)) := by
  let Q := quadraticBivector (isSymm_liePoissonForm a)
  let p : tube V 3 := ⟨((s : E), 0), s.2⟩
  obtain ⟨e, he⟩ := Q.exists_cotangentIsotropy_lieEquiv p
  obtain ⟨e', he'⟩ := liePoisson_cotangentIsotropy a s
  have mem := (Q.germPoisson_bracket_mem_iff p).mpr (quadraticBivector_sharp_zero _ s)
  refine ⟨mem, e.trans e', fun g hg zero ↦ (he' _).trans ?_⟩
  have h := he ⟨germAt hg, zero, mem _⟩
  exact Prod.ext (congrArg (fun l : E × Coord 3 →L[ℝ] ℝ ↦ l.comp (.inl ℝ E (Coord 3))) h)
    (congrArg (fun l ↦ verticalPart E l) h)

/-! ### The fixed fibres -/

/-- The form at the parameter `s`, as a family over the space with one point. Its tube is the fibre
over `s`. -/
def fibreForm (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V) :
    Matrix (Fin 3) (Fin 3) (smoothOn (⊤ : Opens (Coord 0))) :=
  B.map fun b ↦ algebraMap ℝ (smoothOn (⊤ : Opens (Coord 0))) (b.1 s)

theorem isSymm_fibreForm (sym : B.IsSymm) (s : V) : (fibreForm B s).IsSymm := sym.map _

/-- The Poisson structure on the fibre over `s`: the restriction of the bracket of two functions to
the fibre is the bracket of their restrictions for the form at `s`. -/
theorem poissonBracket_fibreForm (B : Matrix (Fin 3) (Fin 3) (smoothOn V)) (s : V)
    {g h : E × Coord 3 → ℝ} {y : Coord 3} (hg : DifferentiableAt ℝ g ((s : E), y))
    (hh : DifferentiableAt ℝ h ((s : E), y)) :
    poissonBracket (fibreForm B s) (fun z ↦ g ((s : E), z.2)) (fun z ↦ h ((s : E), z.2))
      ((0 : Coord 0), y) = poissonBracket B g h ((s : E), y) := by
  have grad : gradientVector (fibreForm B s) ((0 : Coord 0), y) =
      gradientVector B ((s : E), y) := by
    funext i
    rw [gradientVector, gradientVector, value_gradient _ i (x := ((0 : Coord 0), y)) trivial,
      value_gradient B i (x := ((s : E), y)) s.2]
    rfl
  have vertical {k : E × Coord 3 → ℝ} (hk : DifferentiableAt ℝ k ((s : E), y)) :
      verticalGradient (fun z : Coord 0 × Coord 3 ↦ k ((s : E), z.2)) (0, y) =
        verticalGradient k ((s : E), y) := by
    funext i
    have inner : HasFDerivAt (fun z : Coord 0 × Coord 3 ↦ ((s : E), z.2))
        ((0 : Coord 0 × Coord 3 →L[ℝ] E).prod (.snd ℝ (Coord 0) (Coord 3))) (0, y) :=
      (hasFDerivAt_const (s : E) _).prodMk hasFDerivAt_snd
    exact DFunLike.congr_fun (hk.hasFDerivAt.comp ((0 : Coord 0), y) inner).fderiv
      (0, Pi.single i 1)
  rw [poissonBracket, poissonBracket, grad, vertical hg, vertical hh]

/-- **The fixed fibres.** For a diagonal family with the entries `b`, the isotropy of the cotangent
Lie algebroid of the fibre over `s` at its origin is `ℝ³` with the bracket
`[u, v]ᵢ = bᵢ(s) (u × v)ᵢ`. The isomorphism maps a covector of the fibre to its components. -/
theorem exists_cotangentIsotropy_fibreForm (b : Fin 3 → smoothOn V) (s : V) :
    ∃ e : (quadraticBivector (isSymm_fibreForm (Matrix.isSymm_diagonal b) s)).Isotropy
        ⟨((0 : Coord 0), 0), trivial⟩ ≃ₗ⁅ℝ⁆ ScaledCross fun i ↦ (b i).1 s,
      ∀ u, e u = verticalPart (Coord 0) u.covector := by
  have general {B : Matrix (Fin 3) (Fin 3) (smoothOn (⊤ : Opens (Coord 0)))} (sym : B.IsSymm)
      {c : Fin 3 → smoothOn (⊤ : Opens (Coord 0))} (h : B = Matrix.diagonal c) :
      ∃ e : (quadraticBivector sym).Isotropy ⟨((0 : Coord 0), 0), trivial⟩ ≃ₗ⁅ℝ⁆
          AbelianLie (Coord 0 →L[ℝ] ℝ) × ScaledCross fun i ↦ (c i).1 ⟨0, trivial⟩,
        ∀ u, e u = (u.covector.comp (.inl ℝ (Coord 0) (Coord 3)),
          verticalPart (Coord 0) u.covector) := by
    subst h
    exact exists_cotangentIsotropy_diagonal c ⟨0, trivial⟩
  obtain ⟨e, he⟩ := general (isSymm_fibreForm (Matrix.isSymm_diagonal b) s) (Matrix.diagonal_map
    (f := fun b : smoothOn V ↦ algebraMap ℝ (smoothOn (⊤ : Opens (Coord 0))) (b.1 s))
      (map_zero (algebraMap ℝ _)))
  -- the dual space of the parameter space is zero
  have zero (l l' : Coord 0 →L[ℝ] ℝ) : l = l' :=
    ContinuousLinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]
  let π := LieHom.snd ℝ (AbelianLie (Coord 0 →L[ℝ] ℝ)) (ScaledCross fun i ↦ (b i).1 s)
  exact ⟨e.trans (.ofBijective π ⟨fun u v h ↦ Prod.ext (zero u.1 v.1) h, fun u ↦ ⟨(0, u), rfl⟩⟩),
    fun u ↦ congrArg Prod.snd (he u)⟩

/-- **The fibrewise linear Poisson algebra of Example 9.4.** For the forms `x² + y² + a(s) z²`, the
isotropy of the cotangent Lie algebroid of the fibre over `s` at its origin is the Lie algebra with
the brackets `[u₁, u₂] = a(s) u₃`, `[u₂, u₃] = u₁`, `[u₃, u₁] = u₂`, where `u₁`, `u₂`, `u₃` are the
differentials of the coordinates. By `hasIsotropy_liePoisson` it is also the isotropy of the
foliation at `(s, 0)`. -/
theorem liePoisson_fibre_cotangentIsotropy (a : smoothOn V) (s : V) :
    ∃ e : (quadraticBivector (isSymm_fibreForm (isSymm_liePoissonForm a) s)).Isotropy
        ⟨((0 : Coord 0), 0), trivial⟩ ≃ₗ⁅ℝ⁆ ScaledCross ![1, 1, a.1 s],
      ∀ u, e u = verticalPart (Coord 0) u.covector := by
  have entries : (fun i ↦ ((![1, 1, a] : Fin 3 → smoothOn V) i).1 s) = ![1, 1, a.1 s] := by
    funext i
    fin_cases i <;> rfl
  rw [← entries]
  exact exists_cotangentIsotropy_fibreForm ![1, 1, a] s

/-- **The fixed-fibre isotropy of the degenerate family** (remarks after Proposition 9.6). For the
forms `x² + a(s) y²`, the isotropy of the cotangent Lie algebroid of the fibre over `s` at its
origin is `e(2)` if `a(s) > 0` and the Heisenberg algebra if `a(s) = 0`. -/
theorem degenerateForm_fibre_cotangentIsotropy (a : smoothOn V) (s : V) :
    let L := (quadraticBivector (isSymm_fibreForm (isSymm_degenerateForm a) s)).Isotropy
      ⟨((0 : Coord 0), 0), trivial⟩
    (0 < a.1 s → Nonempty (L ≃ₗ⁅ℝ⁆ planeMotions)) ∧
      (a.1 s = 0 → Nonempty (L ≃ₗ⁅ℝ⁆ heisenberg)) := by
  have entries : (fun i ↦ ((![1, a, 0] : Fin 3 → smoothOn V) i).1 s) = ![1, a.1 s, 0] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨e, -⟩ := exists_cotangentIsotropy_fibreForm ![1, a, 0] s
  rw [entries] at e
  exact ⟨fun h ↦ ((degenerateForm_cotangent a s).1 h).map e.trans,
    fun h ↦ ((degenerateForm_cotangent a s).2 h).map e.trans⟩

end Resolution
