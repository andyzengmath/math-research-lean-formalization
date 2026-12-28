module

public import Resolution.Analysis.Hadamard
public import Resolution.Analysis.Polar
public import Resolution.Germs
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Primitives of flat cycles

A cycle that is flat along the zero section is divided by a flat radial function, solved near the
unit normal sphere, and carried back to the tube in polar coordinates.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace Set
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

omit [FiniteDimensional ℝ E] in
/-- The radial dilation law of a homogeneous matrix. -/
theorem valueMatrix_dilate {A : Matrix (Fin a) (Fin b) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    (t : ℝ) (s : E) (y : Coord c) (i : Fin a) (j : Fin b) :
    valueMatrix A (s, t • y) i j = t ^ (w₁ j - w₀ i) * valueMatrix A (s, y) i j := by
  change value (A i j) (s, t • y) = _ * value (A i j) (s, y)
  by_cases hs : s ∈ V
  · rw [value_of_mem _ (x := (s, t • y)) hs, value_of_mem _ (x := (s, y)) hs, eval_eq', eval_eq',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have ne : (A i j).coeff k ≠ 0 := by
      rintro h
      simp [h] at hk
    rw [← hA i j k ne, zpow_natCast, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    ring
  · simp [value, hs]

/-- A function flat along `S`, composed with a smooth map that sends `T` to `S`, is flat along
`T`. -/
private theorem flatAlong_comp {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set Y} {T : Set X} {f : Y → F} {q : X → Y} (flat : FlatAlong S f) (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) (maps : MapsTo q T S) : FlatAlong T (f ∘ q) := by
  intro x hx n
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i q x‖
  have one : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have bound := norm_iteratedFDeriv_comp_le hf hq (n := n) (by simp) x (C := 0) (D := D)
    (fun i _ ↦ by rw [flat _ (maps hx) i, norm_zero]) fun i pos le ↦ by
      refine le_trans ?_ (le_self_pow₀ one (by lia))
      exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun i ↦ ‖iteratedFDeriv ℝ i q x‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (by lia)))
  simpa using bound

/-- A linear system that has smooth solutions near every point of a closed set `T` has a globally
smooth function that solves it at every point of `T`. -/
private theorem exists_contDiff_solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {b e : ℕ} {N : X → Matrix (Fin b) (Fin e) ℝ} {g : X → Fin b → ℝ}
    {T : Set X} (closed : IsClosed T)
    (loc : ∀ x ∈ T, ∃ w : X → Fin e → ℝ, SmoothNear w x ∧ ∀ᶠ y in 𝓝 x, N y *ᵥ w y = g y) :
    ∃ w : X → Fin e → ℝ, ContDiff ℝ ∞ w ∧ ∀ x ∈ T, N x *ᵥ w x = g x := by
  let S (x : X) : Set (Fin e → ℝ) := {u | x ∈ T → N x *ᵥ u = g x}
  have convex (x : X) : Convex ℝ (S x) := by
    intro u hu v hv α β _ _ sum hx
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu hx, hv hx, ← add_smul, sum,
      one_smul]
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    (modelWithCornersSelf ℝ X) convex fun x ↦ by
      by_cases hx : x ∈ T
      · obtain ⟨w, smooth, eq⟩ := loc x hx
        refine ⟨_, smooth.and eq, w, contMDiffOn_iff_contDiffOn.mpr fun y hy ↦
          hy.1.contDiffWithinAt, fun y hy _ ↦ hy.2⟩
      · exact ⟨Tᶜ, closed.isOpen_compl.mem_nhds hx, fun _ ↦ 0, contMDiffOn_const,
          fun y hy h ↦ absurd h hy⟩
  exact ⟨w, contMDiff_iff_contDiff.mp w.contMDiff, fun x hx ↦ hw x hx⟩

/-- Two finite families of integers become natural numbers after a common shift. -/
private theorem exists_shift {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    ∃ (K : ℤ) (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, (p i : ℤ) = u i + K) ∧ ∀ i, (q i : ℤ) = v i + K := by
  refine ⟨∑ i, |u i| + ∑ i, |v i|, fun i ↦ (u i + (∑ i, |u i| + ∑ i, |v i|)).toNat,
    fun i ↦ (v i + (∑ i, |u i| + ∑ i, |v i|)).toNat, fun i ↦ Int.toNat_of_nonneg ?_,
    fun i ↦ Int.toNat_of_nonneg ?_⟩
  · have le := Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    have nn : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [neg_abs_le (u i)]
  · have le := Finset.single_le_sum (f := fun i ↦ |v i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    have nn : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [neg_abs_le (v i)]

/-- A flat cycle `z` is, in polar coordinates, the product of a flat radial function `r` and powers
of the radius with a smooth cycle `g`, also across radius zero. -/
private theorem exists_polar_division {M : Matrix (Fin a) (Fin b) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) {K : ℤ} {p : Fin b → ℕ} (hp : ∀ j, (p j : ℤ) = w₁ j + K)
    {z : E × Coord c → Fin b → ℝ} (hz : ContDiff ℝ ∞ z) (flat : FlatAlong {x | x.2 = 0} z)
    (cycle : ∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z x = 0) :
    ∃ (r : ℝ → ℝ) (g : (E × Coord c) × ℝ → Fin b → ℝ), ContDiff ℝ ∞ r ∧ FlatAlong {0} r ∧
      ContDiff ℝ ∞ g ∧ (∀ x, x.1.1 ∈ V → valueMatrix M x.1 *ᵥ g x = 0) ∧
      ∀ s y t j, t ^ p j * z (s, t • y) j = r t * g ((s, y), t) j := by
  let φ (q : ℝ × (E × Coord c)) : E × Coord c := (q.2.1, q.1 • q.2.2)
  have sφ : ContDiff ℝ ∞ φ := by fun_prop
  have flat' : FlatAlong (Submersion.Division.over (E × Coord c) {0}) (z ∘ φ) :=
    flatAlong_comp flat hz sφ fun q hq ↦ by
      have zero : q.1 = 0 := hq
      simp [φ, zero]
  obtain ⟨r, g, sr, -, zero, fr, sg, -, div⟩ :=
    Submersion.Division.parameterized isClosed_singleton (hz.comp sφ) flat'
  have div' (s : E) (y : Coord c) (t : ℝ) (j : Fin b) :
      z (s, t • y) j = r t * g (t, (s, y)) j := congrFun (div t (s, y)) j
  have sg' : ContDiff ℝ ∞ fun (x : (E × Coord c) × ℝ) (j : Fin b) ↦ x.2 ^ p j * g (x.2, x.1) j :=
    contDiff_pi.mpr fun j ↦ (contDiff_snd.pow (p j)).mul
      (contDiff_pi.mp (sg.comp (contDiff_snd.prodMk contDiff_fst)) j)
  refine ⟨r, fun x j ↦ x.2 ^ p j * g (x.2, x.1) j, sr, fr, sg', ?_, fun s y t j ↦ by
    rw [div']; ring⟩
  rintro ⟨⟨s, y⟩, t⟩ hs
  have line : (fun t : ℝ ↦ valueMatrix M (s, y) *ᵥ fun j ↦ t ^ p j * g (t, (s, y)) j) =
      fun _ ↦ 0 := by
    refine Continuous.ext_on (dense_compl_singleton 0) ?_ continuous_const fun t ht ↦ ?_
    · exact Continuous.matrix_mulVec continuous_const
        (sg'.continuous.comp (Continuous.prodMk_right (s, y)))
    have ht : t ≠ 0 := ht
    ext i
    refine (mul_eq_zero.mp ?_).resolve_left fun h ↦ ht ((zero t).mp h)
    calc r t * ∑ j, valueMatrix M (s, y) i j * (t ^ p j * g (t, (s, y)) j)
        = t ^ (w₀ i + K) * ∑ j, valueMatrix M (s, t • y) i j * z (s, t • y) j := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [valueMatrix_dilate hM t, div', ← zpow_natCast, hp,
            show w₁ j + K = (w₀ i + K) + (w₁ j - w₀ i) by ring, zpow_add₀ ht]
          ring
      _ = 0 := mul_eq_zero_of_right _ (congrFun (cycle (s, t • y) hs) i)
  exact congrFun line t

/-- Exactness on germs at the points of the unit normal sphere over `s₀`, with one passive
parameter, solves a smooth cycle on the unit normal sphere by one smooth function, for all base
points near `s₀` and all small values of the parameter. -/
private theorem exists_solution_near_sphere {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (s₀ : V)
    (off : ∀ y : Coord c, y ≠ 0 →
      ExactNear (fun x : (E × Coord c) × ℝ ↦ valueMatrix M x.1) (fun x ↦ valueMatrix N x.1)
        (((s₀ : E), y), 0))
    {g : (E × Coord c) × ℝ → Fin b → ℝ} (hg : ContDiff ℝ ∞ g)
    (cycle : ∀ x, x.1.1 ∈ V → valueMatrix M x.1 *ᵥ g x = 0) :
    ∃ w : (E × Coord c) × ℝ → Fin e → ℝ, ContDiff ℝ ∞ w ∧
      ∀ᶠ q : E × ℝ in 𝓝 ((s₀ : E), 0), ∀ y : Coord c, radius y = 1 →
        valueMatrix N (q.1, y) *ᵥ w ((q.1, y), q.2) = g ((q.1, y), q.2) := by
  have near : ∀ᶠ q : E × ℝ in 𝓝 ((s₀ : E), 0), ∀ y ∈ {y : Coord c | radius y = 1},
      ∃ w : (E × Coord c) × ℝ → Fin e → ℝ, SmoothNear w ((q.1, y), q.2) ∧
        ∀ᶠ x in 𝓝 ((q.1, y), q.2), valueMatrix N x.1 *ᵥ w x = g x := by
    refine isCompact_sphere.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have ne : y ≠ 0 := by
      rintro rfl
      exact zero_ne_one ((radius_eq_zero.mpr rfl).symm.trans hy)
    have tube : ∀ᶠ x : (E × Coord c) × ℝ in 𝓝 (((s₀ : E), y), 0), x.1.1 ∈ V :=
      (V.isOpen.preimage (continuous_fst.comp continuous_fst)).mem_nhds s₀.2
    obtain ⟨w, smooth, eq⟩ := off y ne g (.of_contDiff hg) (tube.mono cycle)
    have swap : Tendsto (fun q : (E × ℝ) × Coord c ↦ ((q.1.1, q.2), q.1.2))
        (𝓝 (((s₀ : E), 0), y)) (𝓝 (((s₀ : E), y), 0)) :=
      Continuous.tendsto (by fun_prop) (((s₀ : E), (0 : ℝ)), y)
    filter_upwards [swap.eventually smooth.eventually,
      swap.eventually (eventually_eventually_nhds.mpr eq)] with q h₁ h₂ using ⟨w, h₁, h₂⟩
  obtain ⟨A, hA, closed, sub⟩ := exists_mem_nhds_isClosed_subset near
  obtain ⟨w, smooth, eq⟩ := exists_contDiff_solution (g := g)
    (N := fun x : (E × Coord c) × ℝ ↦ valueMatrix N x.1)
    (T := {x | (x.1.1, x.2) ∈ A ∧ radius x.1.2 = 1})
    ((closed.preimage (by fun_prop)).inter
      (isClosed_singleton.preimage (continuous_radius.comp (by fun_prop))))
    fun x hx ↦ sub hx.1 x.1.2 hx.2
  exact ⟨w, smooth, mem_of_superset hA fun q hq y hy ↦ eq ((q.1, y), q.2) ⟨hq, hy⟩⟩

/-- A flat cycle has a smooth primitive if the pair is exact on germs away from the zero
section, with one passive parameter. -/
theorem exists_flat_primitive {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (s₀ : V)
    (off : ∀ y : Coord c, y ≠ 0 →
      ExactNear (fun x : (E × Coord c) × ℝ ↦ valueMatrix M x.1) (fun x ↦ valueMatrix N x.1)
        (((s₀ : E), y), 0))
    {z : E × Coord c → Fin b → ℝ} (hz : ContDiff ℝ ∞ z) (flat : FlatAlong {x | x.2 = 0} z)
    (cycle : ∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z x = 0) :
    ∃ w : E × Coord c → Fin e → ℝ, SmoothNear w ((s₀ : E), 0) ∧
      ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix N x *ᵥ w x = z x := by
  obtain ⟨K, p, q, hp, hq⟩ := exists_shift w₁ w₂
  obtain ⟨r, g, sr, fr, sg, cycle', div⟩ := exists_polar_division hM hp hz flat cycle
  obtain ⟨u, su, eq⟩ := exists_solution_near_sphere s₀ off sg cycle'
  refine ⟨fun x l ↦ (radius x.2)⁻¹ ^ q l * r (radius x.2) *
    u ((x.1, (radius x.2)⁻¹ • x.2), radius x.2) l, .of_contDiff <| contDiff_pi.mpr fun l ↦
      contDiff_polar (h := fun x ↦ u (x.2, x.1) l) sr fr
        (contDiff_pi.mp (su.comp (contDiff_snd.prodMk contDiff_fst)) l) (q l), ?_⟩
  have polar : Tendsto (fun x : E × Coord c ↦ (x.1, radius x.2)) (𝓝 ((s₀ : E), 0))
      (𝓝 ((s₀ : E), 0)) := by
    have cont : Continuous fun x : E × Coord c ↦ (x.1, radius x.2) :=
      continuous_fst.prodMk (continuous_radius.comp continuous_snd)
    simpa [radius_eq_zero.mpr] using cont.tendsto ((s₀ : E), (0 : Coord c))
  filter_upwards [polar.eventually eq] with ⟨s, y⟩ hs
  ext j
  by_cases hy : y = 0
  · subst hy
    have r0 : r 0 = 0 := fr.zero rfl
    have z0 : z (s, 0) = 0 := flat.zero rfl
    simp [Matrix.mulVec, dotProduct, radius_eq_zero.mpr, r0, z0]
  have ne : radius y ≠ 0 := fun h ↦ hy (radius_eq_zero.mp h)
  have pos : 0 ≤ radius y := Real.sqrt_nonneg _
  have unit : radius ((radius y)⁻¹ • y) = 1 := by
    rw [radius_smul (inv_nonneg.mpr pos), inv_mul_cancel₀ ne]
  have back : radius y • (radius y)⁻¹ • y = y := smul_inv_smul₀ ne y
  have sol := congrFun (hs _ unit) j
  have split := div s ((radius y)⁻¹ • y) (radius y) j
  rw [back] at split
  refine mul_left_cancel₀ (pow_ne_zero (p j) ne) ?_
  rw [split, ← sol]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have weight : radius y ^ p j * radius y ^ (w₂ l - w₁ j) = radius y ^ q l := by
    rw [← zpow_natCast, ← zpow_natCast, hp, hq, ← zpow_add₀ ne]
    congr 1
    ring
  have law : valueMatrix N (s, y) j l =
      radius y ^ (w₂ l - w₁ j) * valueMatrix N (s, (radius y)⁻¹ • y) j l := by
    rw [← valueMatrix_dilate hN, back]
  rw [law]
  calc _ = (radius y ^ p j * radius y ^ (w₂ l - w₁ j)) * (radius y)⁻¹ ^ q l *
        (r (radius y) * (valueMatrix N (s, (radius y)⁻¹ • y) j l *
          u ((s, (radius y)⁻¹ • y), radius y) l)) := by ring
    _ = _ := by rw [weight, ← mul_pow, mul_inv_cancel₀ ne, one_pow, one_mul]

end Resolution
