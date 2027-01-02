module

public import Resolution.Analysis.Local
public import Resolution.Quadratic.Calculus
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The cotangent space and the differentials of smooth germs

Let `𝔪` be the ideal of the smooth germs at a point `p` of a finite-dimensional space `X` that
vanish at `p`. By Hadamard's lemma, such a germ belongs to `𝔪 ^ 2` if and only if its differential
at `p` vanishes (`mem_vanishingIdeal_sq_iff`). So the differential identifies `𝔪 / 𝔪 ^ 2` with the
dual space of `X` (`exists_cotangent_linearEquiv_dual`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}

/-- The differential at `p` of a smooth germ. -/
def germDifferential (p : X) : SmoothGerm p →ₗ[ℝ] (X →L[ℝ] ℝ) where
  toFun g := g.1.liftOn (fun f ↦ fderiv ℝ f p) fun _ _ h ↦ Filter.EventuallyEq.fderiv_eq h
  map_add' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    exact fderiv_fun_add hf.differentiableAt
      hk.differentiableAt
  map_smul' t g := by
    obtain ⟨_, f, hf, rfl⟩ := g
    exact fderiv_const_mul hf.differentiableAt t

theorem germDifferential_germAt {f : X → ℝ} (hf : SmoothNear f p) :
    germDifferential p (germAt hf) = fderiv ℝ f p := rfl

/-- The Leibniz rule for the differential at a point. -/
theorem germDifferential_mul (g h : SmoothGerm p) :
    germDifferential p (g * h) =
      germEval p g • germDifferential p h + germEval p h • germDifferential p g := by
  obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
  exact fderiv_fun_mul hf.differentiableAt
    hk.differentiableAt

/-- Hadamard's lemma at a point: a smooth function that vanishes at `p` is the sum of the products
of the coordinates of `x - p` with smooth functions, whose values at `p` are the partial
derivatives. -/
private theorem cotangent_hadamard [FiniteDimensional ℝ X] {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (zero : f p = 0) {n : ℕ} (e : Module.Basis (Fin n) ℝ X) :
    ∃ M : Fin n → X → ℝ, (∀ i, ContDiff ℝ ∞ (M i)) ∧ (∀ i, M i p = fderiv ℝ f p (e i)) ∧
      ∀ x, f x = ∑ i, e.repr (x - p) i * M i x := by
  let c (i : Fin n) : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  obtain ⟨M, sM, sum⟩ := exists_smooth_sum (Y := Coord 0)
    (N := fun z ↦ f (p + ∑ i, z.1 i • e i)) (hf.comp (by fun_prop))
  have eq (x : X) : f x = ∑ i, c i (x - p) * M i (fun j ↦ c j (x - p), 0) := by
    have point : p + ∑ i, c i (x - p) • e i = x := by
      rw [show ∑ i, c i (x - p) • e i = x - p from e.sum_repr (x - p), add_sub_cancel]
    have h := sum (fun j ↦ c j (x - p)) 0
    simpa only [point, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero,
      zero_add] using h
  have smooth (i : Fin n) : ContDiff ℝ ∞ fun x ↦ M i (fun j ↦ c j (x - p), 0) :=
    (sM i).comp (by fun_prop)
  refine ⟨_, smooth, fun i ↦ ?_, eq⟩
  -- the values at `p` are found by differentiation of the sum
  have coordinate (j : Fin n) : HasFDerivAt (fun x ↦ c j (x - p)) (c j) p :=
    ((c j).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).congr_fderiv (c j).comp_id
  have der := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (coordinate j).fun_mul
    ((smooth j).differentiable (by simp) p).hasFDerivAt
  rw [(funext eq : f = _), der.fderiv]
  simp [c, Finsupp.single_apply]

/-- A smooth germ that vanishes at the point belongs to the square of the ideal of these germs if
and only if its differential vanishes. -/
theorem mem_vanishingIdeal_sq_iff [FiniteDimensional ℝ X] {g : SmoothGerm p}
    (hg : g ∈ vanishingIdeal p) : g ∈ vanishingIdeal p ^ 2 ↔ germDifferential p g = 0 := by
  constructor
  · intro h
    rw [pow_two] at h
    induction h using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [germDifferential_mul, show germEval p a = 0 from ha, show germEval p b = 0 from hb,
        zero_smul, zero_smul, add_zero]
    | add a ha b hb iha ihb =>
      rw [map_add, iha (Ideal.mul_le_left ha), ihb (Ideal.mul_le_left hb), add_zero]
  · intro zero
    obtain ⟨f, hf, rfl⟩ := exists_germAt g
    obtain ⟨k, sk, eq⟩ := hf.exists_contDiff
    have same : germAt hf = germAt (.of_contDiff sk) := germAt_eq_iff.mpr eq.symm
    rw [same] at hg zero ⊢
    let e := Module.finBasis ℝ X
    obtain ⟨M, sM, value, sum⟩ := cotangent_hadamard sk (p := p) hg e
    have coordinate (i) : ContDiff ℝ ∞ fun x ↦ e.repr (x - p) i :=
      (LinearMap.toContinuousLinearMap (e.coord i)).contDiff.comp (contDiff_id.sub contDiff_const)
    have : germAt (.of_contDiff sk) = ∑ i, germAt (p := p) (.of_contDiff (coordinate i)) *
        germAt (p := p) (.of_contDiff (sM i)) := by
      refine Eq.trans ?_ (sum_germAt (fun i ↦ (SmoothNear.of_contDiff (coordinate i)).mul
        (.of_contDiff (sM i))) Finset.univ).symm
      exact germAt_eq_iff.mpr (.of_forall sum)
    rw [this, pow_two]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul ?_ ?_
    · simp [germAt_mem_vanishingIdeal]
    · rw [germAt_mem_vanishingIdeal, value, ← germDifferential_germAt (.of_contDiff sk), zero]
      rfl

/-- Every covector is the differential of a smooth germ that vanishes at the point. -/
theorem exists_germDifferential_eq (p : X) (l : X →L[ℝ] ℝ) :
    ∃ g ∈ vanishingIdeal p, germDifferential p g = l := by
  refine ⟨germAt (f := fun x ↦ l (x - p))
    (.of_contDiff (l.contDiff.comp (contDiff_id.sub contDiff_const))), ?_, ?_⟩
  · simp [germAt_mem_vanishingIdeal]
  · rw [germDifferential_germAt]
    exact (l.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).fderiv.trans
      (ContinuousLinearMap.comp_id l)

/-- **The cotangent space.** The quotient `𝔪 / 𝔪 ^ 2` for the ideal `𝔪` of the smooth germs that
vanish at `p` is the dual space, by the differential at `p`. -/
theorem exists_cotangent_linearEquiv_dual [FiniteDimensional ℝ X] (p : X) :
    ∃ e : (vanishingIdeal p).Cotangent ≃ₗ[ℝ] (X →L[ℝ] ℝ),
      ∀ (f : X → ℝ) (hf : SmoothNear f p) (zero : f p = 0),
        e ((vanishingIdeal p).toCotangent ⟨germAt hf, zero⟩) = fderiv ℝ f p := by
  let f : vanishingIdeal p →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    (germDifferential p).comp ((vanishingIdeal p).subtype.restrictScalars ℝ)
  have kernel (g : vanishingIdeal p) :
      g ∈ (vanishingIdeal p • ⊤ : Submodule (SmoothGerm p) (vanishingIdeal p)) ↔ f g = 0 :=
    ((Submodule.Quotient.mk_eq_zero _).symm.trans ((vanishingIdeal p).toCotangent_eq_zero g)).trans
      (mem_vanishingIdeal_sq_iff g.2)
  let F : (vanishingIdeal p).Cotangent →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    (Submodule.liftQ ((vanishingIdeal p • ⊤ : Submodule (SmoothGerm p)
      (vanishingIdeal p)).restrictScalars ℝ) f fun g hg ↦ (kernel g).mp hg).comp
        (Submodule.Quotient.restrictScalarsEquiv ℝ
          (vanishingIdeal p • ⊤ : Submodule (SmoothGerm p) (vanishingIdeal p))).symm.toLinearMap
  refine ⟨.ofBijective F ⟨(injective_iff_map_eq_zero F).mpr fun x hx ↦ ?_, fun l ↦ ?_⟩,
    fun f hf zero ↦ rfl⟩
  · obtain ⟨g, rfl⟩ := (vanishingIdeal p).toCotangent_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((kernel g).mpr hx)
  · obtain ⟨g, hg, rfl⟩ := exists_germDifferential_eq p l
    exact ⟨(vanishingIdeal p).toCotangent ⟨g, hg⟩, rfl⟩

end Resolution
