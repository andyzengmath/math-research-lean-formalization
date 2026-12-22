module

public import GlobalResolutions.SmoothDivision
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# The ordinary-body anchor

In a positive free chart the monomials of weight one are precisely the
individual coordinates of weight one. We compute the action on smooth
functions of any real derivation into this part of the algebra. The
coefficients are recovered by applying it to the base coordinates.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Smooth

variable {I J : Type*}

/-- This support computation precedes the graded commutativity relations. -/
theorem weight_one_iff (d : J → ℕ) (hd : ∀ j, 0 < d j) (w : List J) :
    (w.map d).sum = 1 ↔ ∃ j, w = [j] ∧ d j = 1 := by
  match w with
  | [] => simp
  | [j] => simp
  | j :: k :: w =>
    simp only [List.map_cons, List.sum_cons, List.cons.injEq, reduceCtorEq, false_and,
      and_false, exists_false, iff_false]
    have := hd j
    have := hd k
    omega

variable [Fintype I] [DecidableEq I]

private theorem linear_expansion (L : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have h : ∑ i, v i • (Pi.single i 1 : I → ℝ) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  calc
    L v = L (∑ i, v i • (Pi.single i 1 : I → ℝ)) := congrArg L h.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- Global Hadamard expansion. The coefficients at the center are the
partial derivatives there, even when the displacement is zero. -/
theorem hadamard {f : (I → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (a : I → ℝ) :
    ∃ g : I → (I → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i, g i a = fderiv ℝ f a (Pi.single i 1)) ∧
      ∀ x, f x - f a = ∑ i, (x i - a i) * g i x := by
  let D := fun i p => fderiv ℝ f p (Pi.single i 1)
  refine ⟨fun i x => mean (D i) a (x - a), fun i =>
    smooth_mean (smooth_direction hf _) contDiff_const (contDiff_id.sub contDiff_const),
    fun i => by simp [D], ?_⟩
  intro x
  let v := x - a
  have h := sub_eq_mean hf a v
  rw [show a + v = x by exact add_sub_cancel _ _] at h
  rw [h]
  have hi (i : I) : Continuous (fun t : ℝ => v i * D i (a + t • v)) :=
    continuous_const.mul ((smooth_direction hf _).continuous.comp (by fun_prop))
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ i, v i * D i (a + t • v) :=
      intervalIntegral.integral_congr fun _ _ => linear_expansion _ v
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable 0 1)]
      simp only [intervalIntegral.integral_const_mul, v, Pi.sub_apply, mean]

/-- Functions on an open chart. An extension represents only its restriction. -/
def chart (U : Set (I → ℝ)) : Subalgebra ℝ (U → ℝ) where
  carrier := {f | ∃ g : (I → ℝ) → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ p : U, g p = f p}
  algebraMap_mem' c := ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨fun x => f x + g x, hf.add hg, fun p => congrArg₂ (· + ·) (ha p) (hb p)⟩
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨fun x => f x * g x, hf.mul hg, fun p => congrArg₂ (· * ·) (ha p) (hb p)⟩

variable {U : Set (I → ℝ)}

def onChart (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) : chart U :=
  ⟨fun p => f p, f, hf, fun _ => rfl⟩

def coord (U : Set (I → ℝ)) (i : I) : chart U :=
  onChart (fun p => p i) (by fun_prop)

private def atPoint (p : U) : chart U →+* ℝ where
  toFun f := f.1 p
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem global_formula (Q : Derivation ℝ (chart U) (J → chart U))
    {f : (I → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (p : U) (j : J) :
    atPoint p (Q (onChart f hf.contDiffOn) j) =
      ∑ i, atPoint p (Q (coord U i) j) * fderiv ℝ f p.1 (Pi.single i 1) := by
  obtain ⟨g, hg, center, formula⟩ := hadamard hf p.1
  let c := algebraMap ℝ (chart U)
  have h : onChart f hf.contDiffOn - c (f p) =
      ∑ i, (coord U i - c (p.1 i)) * onChart (g i) (hg i).contDiffOn := by
    apply Subtype.ext
    funext x
    change atPoint x (_ - _) = atPoint x (∑ _, _)
    rw [map_sum]
    exact formula x
  have e := congrArg (fun v : J → chart U => atPoint p (v j)) (congrArg Q h)
  dsimp only [c] at e
  simp only [map_sub, Derivation.map_algebraMap, sub_zero, map_sum, Finset.sum_apply,
    Derivation.leibniz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  change (p.1 i - p.1 i) * _ + g i p * _ = _
  rw [sub_self, zero_mul, zero_add, center, mul_comm]

/-- In base coordinates, the coefficient of each degree-one generator is
the vector field whose components are the corresponding coefficients of
the derivatives of the coordinate functions. No continuity of Q is used. -/
theorem body_anchor (hU : IsOpen U) (Q : Derivation ℝ (chart U) (J → chart U))
    (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (p : U) (j : J) :
    (Q (onChart f hf) j).1 p =
      ∑ i, (Q (coord U i) j).1 p * fderiv ℝ f p.1 (Pi.single i 1) := by
  -- Multiplication by a cutoff gives a global test function with the same
  -- differential at p. Subtracting f(p) eliminates the derivative of the cutoff.
  obtain ⟨b, hbU, _, hb, _, hb1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds p.property)
  let F := fun x => b x * (f x - f p)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds hx)).sub contDiffAt_const)
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hbU x) hx)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      exact mul_eq_zero_of_left hy _
  have hd : fderiv ℝ F p = fderiv ℝ f p := by
    have hfp := hf.contDiffAt (hU.mem_nhds p.property)
    rw [show F = fun x => b x * (f x - f p) from rfl,
      fderiv_fun_mul (hb.differentiable (by simp) _)
        ((hfp.sub contDiffAt_const).differentiableAt (by simp)),
      hb1, one_smul, sub_self, zero_smul, add_zero, fderiv_sub_const]
  have eq : onChart F hF.contDiffOn =
      onChart b hb.contDiffOn * (onChart f hf - algebraMap ℝ (chart U) (f p)) := rfl
  have h := global_formula Q hF p j
  rw [hd, eq, Derivation.leibniz, map_sub, Derivation.map_algebraMap, sub_zero,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul, map_sub] at h
  change b p * _ + (f p - f p) * _ = _ at h
  rw [hb1, one_mul, sub_self, zero_mul, add_zero] at h
  exact h

/-- A basis element of the weight-one part, represented before quotienting
by Koszul signs. Length-one words have no nonidentity permutations. -/
def degreeOneEquiv (d : J → ℕ) (hd : ∀ j, 0 < d j) :
    {j // d j = 1} ≃ {w : List J // (w.map d).sum = 1} :=
  Equiv.ofBijective (fun j => ⟨[j.1], (weight_one_iff d hd _).mpr ⟨_, rfl, j.property⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1
    · rintro ⟨w, hw⟩
      obtain ⟨j, rfl, hj⟩ := (weight_one_iff d hd w).mp hw
      exact ⟨⟨j, hj⟩, rfl⟩)

variable [Fintype J]

def pairing (s : J → chart U) : (J → chart U) →ₗ[chart U] chart U where
  toFun v := ∑ j, s j * v j
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm c]

/-- Contracting the coefficients of Q with sections gives a module-linear
anchor valued in the real derivations of the chart algebra. -/
def sectionAnchor (Q : Derivation ℝ (chart U) (J → chart U)) :
    (J → chart U) →ₗ[chart U] Derivation ℝ (chart U) (chart U) where
  toFun s := (pairing s).compDer Q
  map_add' s t := by
    apply Derivation.ext
    intro f
    change ∑ j, (s j + t j) * Q f j = (∑ j, s j * Q f j) + ∑ j, t j * Q f j
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    apply Derivation.ext
    intro f
    change ∑ j, (c * s j) * Q f j = c * ∑ j, s j * Q f j
    simp only [mul_assoc, Finset.mul_sum]

theorem sectionAnchor_apply (hU : IsOpen U) (Q : Derivation ℝ (chart U) (J → chart U))
    (s : J → chart U) (f : (I → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (p : U) :
    (sectionAnchor Q s (onChart f hf)).1 p =
      ∑ j, (s j).1 p * ∑ i, (Q (coord U i) j).1 p * fderiv ℝ f p.1 (Pi.single i 1) := by
  change atPoint p (∑ j, s j * Q (onChart f hf) j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, ← body_anchor hU Q f hf p j]
  rfl

end GlobalResolutions.Smooth
