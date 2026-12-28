module

public import Resolution.Euler.Basic
public import Resolution.Euler.Singular
public import Resolution.Euler.Taylor
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Homogeneous components of Euler-invariant generators

Let the fields `G₁, …, Gₘ` be tangent to the zero section and satisfy `[E, G] = C G` with a smooth
matrix `C`. Along the rays, the rescaled fields `Γ(x, t) = (t Gᵗᵃⁿ(s, t y), Gⁿᵒʳ(s, t y))` solve
`t ∂ₜ Γ = (1 + C(s, t y)) Γ`. The Taylor coefficients of `Γ` at `t = 0` are homogeneous fields, and
the remainder of a high order is a combination of these coefficients.
-/

@[expose] public section

noncomputable section

open Filter Topology VectorField
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c m : ℕ}

/-- The field `G` rescaled along the rays: its value at `(s, t y)`, with the tangential components
multiplied by `t`. -/
private def rescaled (G : E × Coord c → E × Coord c) (z : (E × Coord c) × ℝ) : E × Coord c :=
  (z.2 • (G (z.1.1, z.2 • z.1.2)).1, (G (z.1.1, z.2 • z.1.2)).2)

/-- The rescaled field is smooth in the point and the scale. -/
private theorem contDiff_rescaled {G : E × Coord c → E × Coord c} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (rescaled G) := by
  have ray : ContDiff ℝ ∞ fun z : (E × Coord c) × ℝ ↦ G (z.1.1, z.2 • z.1.2) :=
    hG.comp (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd))
  exact (contDiff_snd.smul ray.fst).prodMk ray.snd

/-- A relation `[E, G a] = ∑ b, A b • G b` at the point `(s, t y)` becomes the equation
`t ∂ₜ Γ a = Γ a + ∑ b, A b • Γ b` of the rescaled fields `Γ a`. -/
private theorem smul_deriv_rescaled {G : Fin m → E × Coord c → E × Coord c} {A : Fin m → ℝ}
    {a : Fin m} {x : E × Coord c} {t : ℝ} (hG : DifferentiableAt ℝ (G a) (x.1, t • x.2))
    (h : lieBracket ℝ euler (G a) (x.1, t • x.2) = ∑ b, A b • G b (x.1, t • x.2)) :
    t • deriv (fun r ↦ rescaled (G a) (x, r)) t =
      rescaled (G a) (x, t) + ∑ b, A b • rescaled (G b) (x, t) := by
  obtain ⟨D, along, radial⟩ : ∃ D, HasDerivAt (fun r : ℝ ↦ G a (x.1, r • x.2)) D t ∧
      t • D = (0, (G a (x.1, t • x.2)).2) + ∑ b, A b • G b (x.1, t • x.2) := by
    have line : HasDerivAt (fun r : ℝ ↦ (x.1, r • x.2)) ((0 : E), x.2) t :=
      (hasDerivAt_const t x.1).prodMk (by simpa using (hasDerivAt_id t).smul_const x.2)
    refine ⟨_, hG.hasFDerivAt.comp_hasDerivAt t line, ?_⟩
    have ray : t • ((0 : E), x.2) = euler (x.1, t • x.2) := Prod.ext (smul_zero t) rfl
    rw [← h, lieBracket_euler, add_sub_cancel, ← map_smul, ray]
  have first : HasDerivAt (fun r : ℝ ↦ (G a (x.1, r • x.2)).1) D.1 t :=
    (ContinuousLinearMap.fst ℝ E (Coord c)).hasFDerivAt.comp_hasDerivAt t along
  have second : HasDerivAt (fun r : ℝ ↦ (G a (x.1, r • x.2)).2) D.2 t :=
    (ContinuousLinearMap.snd ℝ E (Coord c)).hasFDerivAt.comp_hasDerivAt t along
  have der : HasDerivAt (fun r ↦ rescaled (G a) (x, r))
      (t • D.1 + (1 : ℝ) • (G a (x.1, t • x.2)).1, D.2) t :=
    ((hasDerivAt_id t).smul first).prodMk second
  have r₁ : t • D.1 = ∑ b, A b • (G b (x.1, t • x.2)).1 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst radial
  have r₂ : t • D.2 = (G a (x.1, t • x.2)).2 + ∑ b, A b • (G b (x.1, t • x.2)).2 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd radial
  rw [der.deriv]
  refine Prod.ext ?_ ?_
  · simp only [rescaled, Prod.smul_fst, Prod.fst_add, Prod.fst_sum]
    rw [r₁, one_smul, smul_add, add_comm, Finset.smul_sum]
    simp only [smul_comm t]
  · simp only [rescaled, Prod.smul_snd, Prod.snd_add, Prod.snd_sum]
    exact r₂

/-- The Taylor coefficients at `t = 0` of a rescaled field are homogeneous. -/
private theorem homogeneousField_coefficient {G : E × Coord c → E × Coord c}
    {R : ℕ → (E × Coord c) × ℝ → E × Coord c} (hR : ∀ j, Continuous (R j))
    (zero : R 0 = rescaled G) (taylor : ∀ x, IsTaylor fun j t ↦ R j (x, t)) (j : ℕ) :
    HomogeneousField j fun x ↦ R (j + 1) (x, 0) := by
  have scale (r : ℝ) (s : E) (y : Coord c) (j : ℕ) :
      (r • (R j ((s, r • y), 0)).1, (R j ((s, r • y), 0)).2) = r ^ j • R j ((s, y), 0) := by
    have left : IsTaylor fun j t ↦ (r • (R j ((s, r • y), t)).1, (R j ((s, r • y), t)).2) := by
      intro j t
      have := taylor (s, r • y) j t
      simp only at this ⊢
      rw [this]
      refine Prod.ext ?_ ?_
      · simp [smul_comm r t]
      · simp
    have right : IsTaylor fun j t ↦ r ^ j • R j ((s, y), r * t) := by
      intro j t
      have := taylor (s, y) j (r * t)
      simp only at this ⊢
      rw [this, mul_zero, smul_add, smul_smul, smul_smul]
      congr 2
      ring
    have same := left.unique right (fun j ↦ by fun_prop) (fun j ↦ by fun_prop) (by
      funext t
      simp only [zero, rescaled, pow_zero, one_smul, smul_smul, mul_comm r t]) j
    simpa using congrFun same 0
  intro s y r
  have first : (fun r : ℝ ↦ (R (j + 1) ((s, r • y), 0)).1) =
      fun r ↦ r ^ j • (R (j + 1) ((s, y), 0)).1 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop) (by fun_prop) ?_
    intro r hr
    refine smul_right_injective E (Set.mem_compl_singleton_iff.mp hr) ?_
    simpa [pow_succ', mul_smul] using congrArg Prod.fst (scale r s y (j + 1))
  have second : (R (j + 1) ((s, r • y), 0)).2 = r ^ (j + 1) • (R (j + 1) ((s, y), 0)).2 :=
    congrArg Prod.snd (scale r s y (j + 1))
  exact Prod.ext (congrFun first r) second

/-- The higher Taylor quotients of a constant function vanish. -/
private theorem IsTaylor.eq_zero_of_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℕ → ℝ → F} (h : IsTaylor R) (cR : ∀ j, Continuous (R j)) (const : ∀ t, R 0 t = R 0 0)
    (j : ℕ) (t : ℝ) : R (j + 1) t = 0 := by
  have model : IsTaylor fun j (_ : ℝ) ↦ if j = 0 then R 0 0 else 0 := fun j t ↦ by simp
  have same := h.unique model cR (fun j ↦ continuous_const) (funext fun t ↦ by simp [const t])
    (j + 1)
  simpa using congrFun same t

/-- The singular equation of the Taylor quotients for functions with values in a normed space,
tested by a continuous linear functional. -/
private theorem remainder_equation_dual {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Fin m → ℕ → ℝ → F} {S : ℕ → ℝ → Matrix (Fin m) (Fin m) ℝ} (hR : ∀ a, IsTaylor (R a))
    (hS : IsTaylor S) (sR : ∀ a j, ContDiff ℝ 1 (R a j))
    (cS : ∀ j a b, Continuous fun t ↦ S j t a b)
    (eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a, t • deriv (R a 0) t = ∑ b, S 0 t a b • R b 0 t)
    (φ : F →L[ℝ] ℝ) (n : ℕ) : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • deriv (fun t a ↦ φ (R a n t)) t + (n : ℝ) • (fun a ↦ φ (R a n t)) =
        S 0 t *ᵥ (fun a ↦ φ (R a n t)) + ∑ j : Fin n, S (n - j) t *ᵥ fun a ↦ φ (R a j 0) := by
  refine IsTaylor.remainder_equation (R := fun j t a ↦ φ (R a j t)) ?_ hS ?_ cS ?_ n
  · intro j t
    funext a
    simpa using congrArg φ (hR a j t)
  · exact fun j ↦ contDiff_pi.mpr fun a ↦ φ.contDiff.comp (sR a j)
  · intro t ht
    have der (a : Fin m) : HasDerivAt (fun t ↦ φ (R a 0 t)) (φ (deriv (R a 0) t)) t :=
      φ.hasFDerivAt.comp_hasDerivAt t ((sR a 0).differentiable one_ne_zero t).hasDerivAt
    rw [(hasDerivAt_pi.mpr der).deriv]
    funext a
    simpa [Matrix.mulVec, dotProduct] using congrArg φ (eq t ht a)

/-- A matrix with smooth entries has Taylor quotients with smooth entries. The higher quotients
vanish at the points where the matrix does not depend on the last variable. -/
private theorem exists_matrix_quotients {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X × ℝ → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ a b, ContDiff ℝ ∞ fun z ↦ M z a b) :
    ∃ S : ℕ → X × ℝ → Matrix (Fin m) (Fin m) ℝ, (∀ j a b, ContDiff ℝ ∞ fun z ↦ S j z a b) ∧
      S 0 = M ∧ (∀ x, IsTaylor fun j t ↦ S j (x, t)) ∧
        ∀ x, (∀ t, M (x, t) = M (x, 0)) → ∀ j t, S (j + 1) (x, t) = 0 := by
  choose S sS zS tS using fun a b ↦ exists_taylor_quotients (hM a b)
  refine ⟨fun j z ↦ Matrix.of fun a b ↦ S a b j z, fun j a b ↦ sS a b j, ?_, fun x j t ↦ ?_,
    fun x const j t ↦ ?_⟩
  · funext z
    ext a b
    exact congrFun (zS a b) z
  · ext a b
    exact tS a b x j t
  · ext a b
    refine (tS a b x).eq_zero_of_const (fun j ↦ ?_) (fun t ↦ ?_) j t
    · exact (sS a b j).continuous.comp (Continuous.prodMk_right x)
    · simp only [zS, const t]

omit [NormedSpace ℝ E] in
/-- A property that holds near a point of the zero section also holds along the segments that join
the points near this point to the zero section. -/
private theorem eventually_forall_segment {p : E × Coord c → Prop} {s₀ : E}
    (h : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), p x) :
    ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ t ∈ Set.Icc (0 : ℝ) 1, p (x.1, t • x.2) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
  have cont : Continuous fun z : (E × Coord c) × ℝ ↦ (z.1.1, z.2 • z.1.2) := by fun_prop
  have shrink := cont.tendsto ((s₀, 0), t)
  simp only [smul_zero] at shrink
  exact shrink.eventually h

/-- Fields that are tangent to the zero section and invariant under the Euler field are, near the
zero section, combinations of finitely many homogeneous fields, namely of their own homogeneous
components `Y j a`; the coefficients are those of a sum of components, up to matrices that vanish
at the given point. -/
theorem exists_homogeneous_components [CompleteSpace E] {G : Fin m → E × Coord c → E × Coord c}
    {C : E × Coord c → Matrix (Fin m) (Fin m) ℝ} {s₀ : E} (hG : ∀ a, ContDiff ℝ ∞ (G a))
    (hC : ∀ a b, ContDiff ℝ ∞ fun x ↦ C x a b)
    (bracket : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ a,
      lieBracket ℝ euler (G a) x = ∑ b, C x a b • G b x)
    (tangent : ∀ᶠ s in 𝓝 s₀, ∀ a, (G a (s, 0)).2 = 0) :
    ∃ (n : ℕ) (Y : Fin n → Fin m → E × Coord c → E × Coord c)
      (q : Fin n → E × Coord c → Matrix (Fin m) (Fin m) ℝ),
      (∀ j a, ContDiff ℝ ∞ (Y j a)) ∧ (∀ (j : Fin n) a, HomogeneousField j (Y j a)) ∧
        (∀ j, SmoothMatrix (q j) (s₀, 0)) ∧ (∀ j, q j (s₀, 0) = 0) ∧
          ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ a,
            G a x = ∑ j, (Y j a x + ∑ b, q j x a b • Y j b x) := by
  choose R sR zR tR using fun a ↦ exists_taylor_quotients (contDiff_rescaled (hG a))
  -- the matrix of the singular equation of the rescaled fields
  let M : (E × Coord c) × ℝ → Matrix (Fin m) (Fin m) ℝ := fun z ↦ 1 + C (z.1.1, z.2 • z.1.2)
  have sM (a b : Fin m) : ContDiff ℝ ∞ fun z ↦ M z a b :=
    contDiff_const.add ((hC a b).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)))
  obtain ⟨S, sS, zS, tS, vanish⟩ := exists_matrix_quotients sM
  obtain ⟨n₀, large⟩ := exists_singular_value sM (s₀, (0 : Coord c))
  obtain ⟨q, sq, zq, spec⟩ := large (n₀ + 1) (Nat.le_succ n₀) (n₀ + 1)
    (fun l ↦ S (n₀ + 1 - l)) fun l ↦ sS _
  refine ⟨n₀, fun j a x ↦ R a (j + 1) (x, 0), fun j ↦ q j.succ,
    fun j a ↦ (sR a _).comp (contDiff_prodMk_left 0),
    fun j a ↦ homogeneousField_coefficient (fun i ↦ (sR a i).continuous) (zR a) (tR a) j,
    fun j ↦ sq j.succ, fun j ↦ zq j.succ fun t ↦ ?_, ?_⟩
  · have index : n₀ + 1 - (j.succ : ℕ) = n₀ - (j.succ : ℕ) + 1 := by omega
    rw [index]
    exact vanish _ (fun t ↦ by simp [M]) _ t
  have base : ∀ᶠ x in 𝓝 (s₀, (0 : Coord c)), ∀ a, (G a (x.1, 0)).2 = 0 :=
    (continuous_fst.tendsto (s₀, (0 : Coord c))).eventually tangent
  filter_upwards [eventually_forall_segment bracket, base, spec] with x ray zero solve a
  have equation : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a, t • deriv (fun t ↦ R a 0 (x, t)) t =
      ∑ b, S 0 (x, t) a b • R b 0 (x, t) := by
    intro t ht a
    simp only [zR, zS]
    rw [smul_deriv_rescaled ((hG a).differentiable (by simp) _) (ray t ht a)]
    simp [M, Matrix.one_apply, add_smul, Finset.sum_add_distrib]
  have smooth (a : Fin m) (j : ℕ) : ContDiff ℝ 1 fun t ↦ R a j (x, t) :=
    ((sR a j).comp (contDiff_prodMk_right x)).of_le (by simp)
  -- the remainder is a combination of the Taylor coefficients
  have last : R a (n₀ + 1) (x, 1) = ∑ l : Fin (n₀ + 1), ∑ b, q l x a b • R b l (x, 0) := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ ↦ ?_
    have value := solve (fun t a ↦ φ (R a (n₀ + 1) (x, t))) (fun l a ↦ φ (R a l (x, 0)))
      (contDiff_pi.mpr fun a ↦ φ.contDiff.comp (smooth a _)) fun t ht ↦ by
        rw [← zS]
        exact remainder_equation_dual (fun a ↦ tR a x) (tS x) smooth
          (fun j a b ↦ (sS j a b).continuous.comp (Continuous.prodMk_right x)) equation φ _ t ht
    simpa [Matrix.mulVec, dotProduct] using congrFun value a
  have first (b : Fin m) : R b 0 (x, 0) = 0 := by
    rw [zR]
    simp [rescaled, zero b]
  have expand : G a x = ∑ j ∈ Finset.range (n₀ + 1), R a j (x, 0) + R a (n₀ + 1) (x, 1) := by
    simpa [zR, rescaled] using (tR a x).eq_sum (n₀ + 1) 1
  rw [expand, last, Finset.sum_range, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [first, Finset.sum_add_distrib]

end Resolution
