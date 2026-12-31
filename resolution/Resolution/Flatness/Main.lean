module

public import Resolution.Analysis.Sphere
public import Resolution.Flatness.Borel
public import Resolution.Flatness.Ideals
public import Resolution.Flatness.Relations
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Smooth functions are flat over real polynomials

The ring of smooth functions on `E × ℝᶜ` is flat over the ring of real polynomials in the
coordinates of `ℝᶜ`. This is the polynomial case of Malgrange's theorem that smooth functions are
flat over analytic functions. As a consequence, an exact sequence of real polynomial matrices is
exact on smooth germs at every point.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial
open scoped ContDiff Matrix
open Submersion (Smooth smoothRing)

namespace Resolution

/-! ### Relations and flat modules -/

section Algebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a b e : ℕ}

variable (M) in
/-- Over a Noetherian ring the combinations of relations, with coefficients in a module, are the
combinations of the columns of one matrix. -/
private theorem exists_matrix_relationSpan [IsNoetherianRing R] {ι : Type*} [Fintype ι]
    (f : ι → R) : ∃ (k : ℕ) (B : Matrix ι (Fin k) R), ∀ x : ι → M,
      x ∈ relationSpan M f ↔ ∃ u : Fin k → M, ∀ i, x i = ∑ j, B i j • u j := by
  obtain ⟨k, B, hB, gen⟩ := exists_relation_matrix f
  refine ⟨k, B, fun x ↦ ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ mem_relationSpan.mpr ⟨k, B, u, hu, hB⟩⟩⟩
  obtain ⟨n, a, y, hx, ha⟩ := mem_relationSpan.mp h
  choose b hb using fun t ↦ gen (a · t) (ha t)
  refine ⟨fun j ↦ ∑ t, b t j • y t, fun i ↦ ?_⟩
  have entry (t : Fin n) : a i t = ∑ j, B i j * b t j := congrFun (hb t) i
  simp only [hx, entry, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- Let `B` and `A` be an exact pair of matrices. The solutions of the linear system `A x = 0` in a
flat module are the combinations of the columns of `B`. -/
theorem exists_sum_smul_of_exact [Module.Flat R M] {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin e) R} (ex : Function.Exact B.mulVec A.mulVec) {x : Fin b → M}
    (h : ∀ i, ∑ j, A i j • x j = 0) : ∃ w : Fin e → M, ∀ i, x i = ∑ j, B i j • w j := by
  let Φ (n : ℕ) := TensorProduct.piScalarRight R R M (Fin n)
  have comm {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) (t : TensorProduct R M (Fin n → R))
      (i : Fin m) : Φ m (C.mulVecLin.lTensor M t) i = ∑ j, C i j • Φ n t j := by
    induction t with
    | tmul y v => simp [Φ, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
    | add s t hs ht => simp [hs, ht, Finset.sum_add_distrib]
  have ex' : Function.Exact B.mulVecLin A.mulVecLin := ex
  obtain ⟨s, hs⟩ := (Module.Flat.lTensor_exact M ex' ((Φ b).symm x)).mp <|
    (Φ a).injective <| funext fun i ↦ by simp [comm, h, -TensorProduct.piScalarRight_apply]
  exact ⟨Φ e s, fun i ↦ by rw [← comm, hs, LinearEquiv.apply_symm_apply]⟩

end Algebra

/-! ### Flatness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c e : ℕ}

theorem contDiff_eval (P : MvPolynomial (Fin c) ℝ) :
    ContDiff ℝ ∞ fun x : E × Coord c ↦ eval x.2 P :=
  (AnalyticOnNhd.eval_mvPolynomial P).contDiff.comp contDiff_snd

variable (E c) in
/-- Real polynomials as smooth functions of the second variable. -/
def polynomialFunction : MvPolynomial (Fin c) ℝ →+* Smooth (E × Coord c) :=
  (RingHom.pi fun x : E × Coord c ↦ eval x.2).codRestrict (smoothRing (E × Coord c)) contDiff_eval

variable (E c) in
/-- Smooth functions on `E × ℝᶜ` as an algebra over the real polynomials. -/
abbrev smoothAlgebra : Algebra (MvPolynomial (Fin c) ℝ) (Smooth (E × Coord c)) :=
  (polynomialFunction E c).toAlgebra

attribute [local instance] smoothAlgebra

/-- The values of a combination of smooth functions with polynomial coefficients. -/
private theorem sum_smul_val {ι : Type*} [Fintype ι] (P : ι → MvPolynomial (Fin c) ℝ)
    (u : ι → Smooth (E × Coord c)) (x : E × Coord c) :
    (∑ i, P i • u i).1 x = ∑ i, eval x.2 (P i) * (u i).1 x :=
  map_sum (Submersion.eval x) _ _

/-- A vector of smooth functions is a combination of relations between the polynomials `g i` if it
agrees with such a combination near each point. -/
private theorem mem_relationSpan_of_local [FiniteDimensional ℝ E] {l : ℕ}
    {g : Fin l → MvPolynomial (Fin c) ℝ} {z : Fin l → Smooth (E × Coord c)}
    (loc : ∀ p, ∃ y ∈ relationSpan (Smooth (E × Coord c)) g,
      ∀ᶠ x in 𝓝 p, ∀ i, (y i).1 x = (z i).1 x) :
    z ∈ relationSpan (Smooth (E × Coord c)) g := by
  obtain ⟨m, B, mem⟩ := exists_matrix_relationSpan (Smooth (E × Coord c)) g
  obtain ⟨w, sw, hw⟩ := exists_contDiff_solution (N := fun x : E × Coord c ↦ B.map (eval x.2))
    (g := fun x i ↦ (z i).1 x) isClosed_univ fun p _ ↦ by
      obtain ⟨y, hy, eq⟩ := loc p
      obtain ⟨w, hw⟩ := (mem y).mp hy
      refine ⟨fun x j ↦ (w j).1 x, .of_contDiff (contDiff_pi.mpr fun j ↦ (w j).2),
        eq.mono fun x hx ↦ funext fun i ↦ (sum_smul_val (B i) w x).symm.trans ?_⟩
      rw [← hw, hx]
  let w' (j : Fin m) : Smooth (E × Coord c) := ⟨fun x ↦ w x j, contDiff_pi.mp sw j⟩
  exact (mem z).mpr ⟨w', fun i ↦ Subtype.ext <| funext fun x ↦
    (congrFun (hw x trivial) i).symm.trans (sum_smul_val (B i) w' x).symm⟩

/-- Let `z k = f • z (k + 1) + v k` for all `k`, where the `v k` are combinations of relations
between the `g i`. Near each point `z 0` is the sum of such a combination `y` and of a vector of
functions that are divisible by all powers of `f`. -/
private theorem exists_flatFor_of_chain [FiniteDimensional ℝ E] {l : ℕ}
    {f : MvPolynomial (Fin c) ℝ} {g : Fin l → MvPolynomial (Fin c) ℝ}
    {z v : ℕ → Fin l → Smooth (E × Coord c)}
    (hv : ∀ k, v k ∈ relationSpan (Smooth (E × Coord c)) g)
    (chain : ∀ k, z k = f • z (k + 1) + v k) (p : E × Coord c) :
    ∃ y ∈ relationSpan (Smooth (E × Coord c)) g, ∃ χ : Smooth (E × Coord c),
      (∀ᶠ x in 𝓝 p, χ.1 x = 1) ∧ ∀ i, FlatFor (fun x ↦ eval x.2 f) (χ * (z 0 i - y i)).1 := by
  obtain ⟨m, B, mem⟩ := exists_matrix_relationSpan (Smooth (E × Coord c)) g
  choose u hu using fun k ↦ (mem _).mp (hv k)
  choose w hw eq using fun j ↦ exists_division_chain (contDiff_eval f) (fun k ↦ (u k j).2) p
  let W (k : ℕ) (j : Fin m) : Smooth (E × Coord c) := ⟨w j k, hw j k⟩
  let r (k : ℕ) (i : Fin l) : Smooth (E × Coord c) := z k i - ∑ j, B i j • W k j
  -- near `p` the remainders `r k` form a chain without the terms `v k`
  have step : ∀ᶠ x in 𝓝 p, ∀ k i, (r k i).1 x = eval x.2 f * (r (k + 1) i).1 x := by
    filter_upwards [eventually_all.mpr eq] with x hx k i
    have value (k : ℕ) : (r k i).1 x = (z k i).1 x - ∑ j, eval x.2 (B i j) * w j k x :=
      congrArg ((z k i).1 x - ·) (sum_smul_val (B i) (W k) x)
    have entry : (z k i).1 x =
        eval x.2 f * (z (k + 1) i).1 x + ∑ j, eval x.2 (B i j) * (u k j).1 x := by
      rw [← sum_smul_val, ← hu, chain k]
      rfl
    simp only [value, entry, hx _ k, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ (eval x.2 f), ← Finset.mul_sum]
    ring
  obtain ⟨ε, pos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp step
  let χ : ContDiffBump p := ⟨ε / 2, ε, half_pos pos, half_lt_self pos⟩
  refine ⟨_, (mem _).mpr ⟨W 0, fun _ ↦ rfl⟩, ⟨χ, χ.contDiff⟩, χ.eventuallyEq_one, fun i ↦
    .of_chain (r := fun k x ↦ χ x * (r k i).1 x) χ.hasCompactSupport.mul_right
      (fun k ↦ χ.contDiff.mul (r k i).2) fun k x ↦ ?_⟩
  by_cases hx : x ∈ tsupport χ
  · simp only [sub (χ.tsupport_eq ▸ hx) k i, smul_eq_mul, mul_left_comm]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Smooth functions are flat over real polynomials.** -/
theorem flat_smooth [FiniteDimensional ℝ E] :
    letI := smoothAlgebra E c
    Module.Flat (MvPolynomial (Fin c) ℝ) (Smooth (E × Coord c)) := by
  refine flat_of_prime_chains fun P _ l g hg ↦ ?_
  obtain ⟨f, hf, flat⟩ := exists_flat_relations (E := E) P g hg
  refine ⟨f, hf, fun z v rel hv chain ↦ mem_relationSpan_of_local fun p ↦ ?_⟩
  obtain ⟨y, hy, χ, one, hχ⟩ := exists_flatFor_of_chain hv chain p
  let r (i : Fin l) : Smooth (E × Coord c) := χ * (z 0 i - y i)
  have hr : ∑ i, g i • r i = 0 := by
    have := Module.sum_smul_eq_zero_of_isTrivialRelation (mem_relationSpan.mp hy)
    simp [r, ← mul_smul_comm, ← Finset.mul_sum, smul_sub, Finset.sum_sub_distrib, rel, this]
  obtain ⟨κ, _, a, v, ha, sv, eq⟩ := flat (fun i ↦ (r i).1) hχ fun x ↦
    (sum_smul_val g r x).symm.trans (congrArg (·.1 x) hr)
  let v' (k : κ) : Smooth (E × Coord c) := ⟨v k, sv k⟩
  have split : r = ∑ k, fun i ↦ a k i • v' k := funext fun i ↦ Subtype.ext <| funext fun x ↦
    (eq i x).trans <| (sum_smul_val (a · i) v' x).symm.trans (by rw [Finset.sum_apply])
  refine ⟨y + r, add_mem hy ?_, one.mono fun x hx i ↦ ?_⟩
  · rw [split]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨a k, _, ha k, rfl⟩
  · change (y i).1 x + χ.1 x * ((z 0 i).1 x - (y i).1 x) = (z 0 i).1 x
    rw [hx, one_mul, add_sub_cancel]

/-- An exact sequence of real polynomial matrices is exact on smooth germs at every point. -/
theorem exactNear_of_exact [FiniteDimensional ℝ E]
    {A : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    {B : Matrix (Fin b) (Fin e) (MvPolynomial (Fin c) ℝ)}
    (ex : Function.Exact B.mulVec A.mulVec) (p : E × Coord c) :
    ExactNear (fun x : E × Coord c ↦ A.map (eval x.2)) (fun x ↦ B.map (eval x.2)) p := by
  have := flat_smooth (E := E) (c := c)
  intro z hz cycle
  -- a cutoff extends `z` to a global solution of the system
  obtain ⟨O, sub, op, mem⟩ := mem_nhds_iff.mp (hz.and cycle)
  obtain ⟨χ, sχ, one, supp⟩ := exists_cutoff (op.mem_nhds mem)
  have smooth : ContDiff ℝ ∞ fun x ↦ χ x • z x :=
    contDiff_cutoff_smul op sχ supp fun x hx ↦ (sub hx).1.contDiffWithinAt
  let ζ (j : Fin b) : Smooth (E × Coord c) := ⟨fun x ↦ (χ x • z x) j, contDiff_pi.mp smooth j⟩
  have zero (x : E × Coord c) : A.map (eval x.2) *ᵥ (χ x • z x) = 0 := by
    by_cases hx : x ∈ tsupport χ
    · rw [Matrix.mulVec_smul, (sub (supp hx)).2, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, Matrix.mulVec_zero]
  obtain ⟨w, hw⟩ := exists_sum_smul_of_exact ex (x := ζ) fun i ↦ Subtype.ext <| funext fun x ↦
    (sum_smul_val (A i) ζ x).trans (congrFun (zero x) i)
  refine ⟨fun x j ↦ (w j).1 x, .of_contDiff (contDiff_pi.mpr fun j ↦ (w j).2),
    one.mono fun x hx ↦ funext fun i ↦ (sum_smul_val (B i) w x).symm.trans ?_⟩
  simp [← hw, ζ, hx]

end Resolution
