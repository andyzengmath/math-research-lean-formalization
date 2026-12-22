module

public import Submersion.Factorization.Gram
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.FieldSimp

/-!
# Signed factorization from a positive completion

In a pointwise polar form F y = ⟪m,y⟫ n with n unit, the upper diagonal
block is γ times the orthogonal projection onto n, and the lower one is
γ⁻¹ times the outer product of m with itself. This form needs no common
choice of polar vectors on different components of the puncture.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ContDiff

namespace Submersion.Factorization

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The four blocks of the completion, in pointwise polar coordinates. -/
def Blocks (A : WithLp 2 (K × H) →L[ℝ] WithLp 2 (K × H)) (γ : ℝ) (n : K) (m : H) : Prop :=
  ∀ z, (A z).fst = (γ * ⟪n, z.fst⟫_ℝ + ⟪m, z.snd⟫_ℝ) • n ∧
    (A z).snd = (⟪n, z.fst⟫_ℝ + γ⁻¹ * ⟪m, z.snd⟫_ℝ) • m

omit [CompleteSpace K] [CompleteSpace H] in
theorem Blocks.gram {A : WithLp 2 (K × H) →L[ℝ] WithLp 2 (K × H)}
    {γ : ℝ} {n : K} {m : H} (h : Blocks A γ n m) (p : 0 < γ) :
    ∀ z, A z = ⟪WithLp.toLp 2 (√γ • n, (√γ)⁻¹ • m), z⟫_ℝ •
      WithLp.toLp 2 (√γ • n, (√γ)⁻¹ • m) := by
  intro z
  have pos := Real.sqrt_pos.mpr p
  rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, real_inner_smul_left, real_inner_smul_left]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_smul, WithLp.ofLp_toLp]
  apply Prod.ext
  · change (A z).fst = (_ + _) • (√γ • n)
    rw [(h z).1, smul_smul]
    congr 1
    change γ * ⟪n, z.fst⟫_ℝ + ⟪m, z.snd⟫_ℝ =
      (√γ * ⟪n, z.fst⟫_ℝ + (√γ)⁻¹ * ⟪m, z.snd⟫_ℝ) * √γ
    rw [add_mul, mul_right_comm _ _ (√γ), ← sq, Real.sq_sqrt p.le,
      mul_right_comm _ _ (√γ), inv_mul_cancel₀ pos.ne', one_mul]
  · change (A z).snd = (_ + _) • ((√γ)⁻¹ • m)
    rw [(h z).2, smul_smul]
    congr 1
    change ⟪n, z.fst⟫_ℝ + γ⁻¹ * ⟪m, z.snd⟫_ℝ =
      (√γ * ⟪n, z.fst⟫_ℝ + (√γ)⁻¹ * ⟪m, z.snd⟫_ℝ) * (√γ)⁻¹
    rw [add_mul, mul_right_comm _ _ (√γ)⁻¹, mul_inv_cancel₀ pos.ne', one_mul,
      mul_right_comm _ _ (√γ)⁻¹, ← sq, inv_pow, Real.sq_sqrt p.le]

/-- Hypotheses at the end of §5. Only the value at zero of F is needed in
addition to the punctured block identities and the estimates for G. -/
structure Completion (I : Set ℝ) (F : ℝ → H →L[ℝ] K) (γ : ℝ → ℝ)
    (G : ℝ → WithLp 2 (K × H) →L[ℝ] WithLp 2 (K × H)) : Prop where
  interval : OrdConnected I
  op : IsOpen I
  mem : 0 ∈ I
  zero : F 0 = 0
  regular : ContDiffOn ℝ 6 G I
  smooth : ContDiffOn ℝ ∞ G (I \ {0})
  rapid : Rapid G
  polar : ∀ t ∈ I \ {0}, 0 < γ t ∧ ∃ n : K, ∃ m : H, ‖n‖ = 1 ∧ m ≠ 0 ∧
    (∀ y, F t y = ⟪m, y⟫_ℝ • n) ∧ Blocks (G t) (γ t) n m

def SignedColumns (I : Set ℝ) (F : ℝ → H →L[ℝ] K) : Prop :=
  ∃ a b : ℝ → K, ∃ c d : ℝ → H,
    SecondJet I a ∧ SecondJet I b ∧ SecondJet I c ∧ SecondJet I d ∧
    (∀ t ∈ I, ∀ y, F t y = ⟪c t, y⟫_ℝ • a t + ⟪d t, y⟫_ℝ • b t) ∧
    ∀ t ∈ I, a t ∈ range (F t) ∧ b t ∈ range (F t) ∧
      c t ∈ range (adjoint (F t)) ∧ d t ∈ range (adjoint (F t))

variable {I : Set ℝ} {F : ℝ → H →L[ℝ] K} {γ : ℝ → ℝ}
  {G : ℝ → WithLp 2 (K × H) →L[ℝ] WithLp 2 (K × H)}

omit [CompleteSpace K] [CompleteSpace H] in
theorem Completion.positive (h : Completion I F γ G) : PositiveCurve I G := by
  refine ⟨h.interval, h.op, h.mem, h.regular, h.smooth, h.rapid, ?_⟩
  intro t ht
  obtain ⟨p, n, m, _, hm, _, e⟩ := h.polar t ht
  refine ⟨_, ?_, e.gram p⟩
  intro hz
  have eq := congrArg (fun z : WithLp 2 (K × H) ↦ z.ofLp.2) hz
  simp [hm, (Real.sqrt_pos.mpr p).ne'] at eq

omit [CompleteSpace K] [CompleteSpace H] in
private theorem outer_range {A : H →L[ℝ] K} {n : K} {m : H} (hm : m ≠ 0)
    (eq : ∀ y, A y = ⟪m, y⟫_ℝ • n) (c : ℝ) : c • n ∈ range A := by
  refine ⟨(c / ‖m‖ ^ 2) • m, ?_⟩
  rw [eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm))]

private theorem outer_adjoint {A : H →L[ℝ] K} {n : K} {m : H}
    (eq : ∀ y, A y = ⟪m, y⟫_ℝ • n) (x : K) : adjoint A x = ⟪n, x⟫_ℝ • m := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, eq, real_inner_smul_left, real_inner_smul_right, real_inner_comm n x,
    mul_comm]

private theorem Completion.ranges (h : Completion I F γ G)
    {a b : ℝ → WithLp 2 (K × H)} (eq : Gram I G a b) (t : ℝ) (ht : t ∈ I) :
    (a t).fst ∈ range (F t) ∧ (a t).snd ∈ range (adjoint (F t)) := by
  by_cases z : t = 0
  · subst t
    rw [(eq.rapid h.op h.mem h.rapid).zero]
    exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
  obtain ⟨p, n, m, hn, hm, f, e⟩ := h.polar t ⟨ht, z⟩
  have nz : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨c, hc⟩ := eq.in_line ht (e.gram p)
  rw [← hc, WithLp.smul_fst, WithLp.smul_snd]
  change c • (√(γ t) • n) ∈ range (F t) ∧ c • ((√(γ t))⁻¹ • m) ∈ range (adjoint (F t))
  rw [smul_smul, smul_smul]
  exact ⟨outer_range hm f _, outer_range nz (outer_adjoint f) _⟩

theorem signed_of_gram (h : Completion I F γ G) (cols : GramColumns I G) :
    SignedColumns I F := by
  obtain ⟨a, b, ha, hb, eq⟩ := cols
  let P := WithLp.fstL 2 ℝ K H
  let Q := WithLp.sndL 2 ℝ K H
  refine ⟨P ∘ a, P ∘ b, Q ∘ a, Q ∘ b, ha.map P h.op h.mem, hb.map P h.op h.mem,
    ha.map Q h.op h.mem, hb.map Q h.op h.mem, ?_, ?_⟩
  · intro t ht y
    let z := WithLp.toLp 2 ((0 : K), y)
    have cross : F t y = P (G t z) := by
      by_cases hz : t = 0
      · simp [hz, h.zero, h.rapid.zero]
      obtain ⟨_, n, m, _, _, f, e⟩ := h.polar t ⟨ht, hz⟩
      change F t y = (G t z).fst
      rw [f, (e z).1]
      simp [z, WithLp.fst, WithLp.snd]
    rw [cross, eq t ht z, map_add, map_smul, map_smul]
    simp only [WithLp.prod_inner_apply, z, inner_zero_right, zero_add]
    rfl
  · intro t ht
    exact ⟨(h.ranges eq t ht).1, (h.ranges eq.swap t ht).1, (h.ranges eq t ht).2,
      (h.ranges eq.swap t ht).2⟩

/-- The conditional corollary in §5, given Theorem III for the Hilbert sum. -/
theorem signed_of_positive (split : PositiveSplitting (WithLp 2 (K × H)))
    (h : Completion I F γ G) : SignedColumns I F :=
  signed_of_gram h (split I G h.positive)

end Submersion.Factorization
