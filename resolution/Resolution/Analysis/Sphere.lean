module

public import Resolution.Analysis.Dilation
public import Resolution.Analysis.Polar
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flat primitives from exactness on the unit normal sphere

Let two homogeneous matrices be exact on germs at the points of the unit normal sphere over a
parameter. Then a cycle that is flat along the zero section has a primitive near this parameter that
is flat along the zero section as well.

In polar coordinates a flat cycle is a flat function of the radius times a smooth cycle that depends
on the radius as on an additional parameter. Homogeneity removes this parameter: it is absorbed into
the distance to the unit sphere.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace Set
open scoped ContDiff Matrix
open Submersion.Division (FlatAlong)

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a b c e : ℕ}
  {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-! ### Flat cycles in polar coordinates -/

/-- A function flat along `S`, composed with a smooth map that sends `T` to `S`, is flat along
`T`. -/
theorem flatAlong_comp {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
theorem exists_contDiff_solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
theorem exists_common_shift {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    ∃ (K : ℤ) (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, (p i : ℤ) = u i + K) ∧ ∀ i, (q i : ℤ) = v i + K := by
  obtain ⟨K, hK⟩ := Finite.exists_ge (Sum.elim u v)
  exact ⟨-K, fun i ↦ (u i - K).toNat, fun i ↦ (v i - K).toNat,
    fun i ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hK (.inl i))),
    fun i ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hK (.inr i)))⟩

/-- Let `z` be a cycle that is flat along the zero section, and let the exponents `p j` be the
weights `w₁ j` shifted by a constant. Then `t ^ p j * z (s, t • y) j = r t * g ((s, y), t) j`, where
`r` is smooth and flat at zero, `g` is smooth, and the matrix at `(s, y)` annihilates
`g ((s, y), t)` for `s ∈ V` and all `t`, also for `t = 0`. -/
theorem exists_polar_division [FiniteDimensional ℝ E] {M : Matrix (Fin a) (Fin b) (Poly V c)}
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

/-! ### Flat primitives -/

/-- The radius is smooth away from the zero section. -/
theorem smoothNear_radius {x : E × Coord c} (hx : x.2 ≠ 0) :
    SmoothNear (fun x : E × Coord c ↦ radius x.2) x := by
  have smooth : ContDiff ℝ ∞ fun x : E × Coord c ↦ ∑ i, x.2 i ^ 2 :=
    ContDiff.sum fun i _ ↦ (contDiff_pi.mp contDiff_snd i).pow 2
  filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with z hz
  refine smooth.contDiffAt.sqrt fun h ↦ hz (radius_eq_zero.mp ?_)
  rw [radius, h, Real.sqrt_zero]

/-- Integral powers of a smooth function without zeros are smooth. -/
private theorem SmoothNear.zpow {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {p : X} (hf : SmoothNear f p) (ne : f p ≠ 0) (n : ℤ) :
    SmoothNear (fun x ↦ f x ^ n) p := by
  filter_upwards [hf, hf.contDiffAt.continuousAt.eventually_ne ne] with x hx hne
  exact (analyticAt_id.zpow (n := n) hne).contDiffAt.comp x hx

/-- Let `φ` vanish at `x`. The derivatives of order less than `m` of a multiple of `φ ^ m` vanish at
`x`. -/
private theorem sphere_iteratedFDeriv_pow_smul {D F : Type} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {g : D → F} (hg : ContDiff ℝ ∞ g) {x : D} (zero : φ x = 0) (m : ℕ) {j : ℕ} (hj : j < m) :
    iteratedFDeriv ℝ j (fun x ↦ φ x ^ m • g x) x = 0 := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    have eq : (fun x ↦ φ x ^ (m + 1) • g x) = fun x ↦ φ x • φ x ^ m • g x :=
      funext fun x ↦ by rw [pow_succ', mul_smul]
    have smooth : ContDiff ℝ ∞ fun x ↦ φ x ^ m • g x := (hφ.pow m).smul hg
    rw [eq, ← norm_le_zero_iff]
    refine (norm_iteratedFDeriv_smul_le hφ smooth x (n := j) (by simp)).trans_eq
      (Finset.sum_eq_zero fun i hi ↦ ?_)
    have le := Finset.mem_range.mp hi
    rcases i.eq_zero_or_pos with rfl | pos
    · rw [norm_iteratedFDeriv_zero, zero, norm_zero, mul_zero, zero_mul]
    · rw [ih (by omega), norm_zero, mul_zero]

/-- Let `φ` vanish on `S`. A function that is divisible by all powers of `φ` is flat along `S`. -/
theorem flatAlong_of_forall_pow_smul {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set D} {φ : D → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (zero : ∀ x ∈ S, φ x = 0) {f : D → F}
    (h : ∀ m : ℕ, ∃ g : D → F, ContDiff ℝ ∞ g ∧ ∀ x, f x = φ x ^ m • g x) : FlatAlong S f := by
  intro x hx j
  obtain ⟨g, hg, eq⟩ := h (j + 1)
  rw [funext eq]
  exact sphere_iteratedFDeriv_pow_smul hφ hg (zero x hx) (j + 1) j.lt_succ_self

/-- Let two homogeneous matrices be exact on germs at one point of the unit normal sphere. A smooth
cycle that depends on an additional parameter `t` has a primitive for the points of the unit sphere
near this point and small `t`. Exactness is only assumed without the parameter. -/
theorem exists_sphere_germ_solution {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    {s₀ : V} {y₀ : Coord c} (one : radius y₀ = 1)
    (ex : ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), y₀))
    {g : (E × Coord c) × ℝ → Fin b → ℝ} (hg : ContDiff ℝ ∞ g)
    (cycle : ∀ x, x.1.1 ∈ V → valueMatrix M x.1 *ᵥ g x = 0) :
    ∃ w : (E × Coord c) × ℝ → Fin e → ℝ, SmoothNear w (((s₀ : E), y₀), 0) ∧
      ∀ᶠ x in 𝓝 (((s₀ : E), y₀), (0 : ℝ)),
        radius x.1.2 = 1 → valueMatrix N x.1 *ᵥ w x = g x := by
  have ne₀ : radius y₀ ≠ 0 := by rw [one]; exact one_ne_zero
  have sr : SmoothNear (fun x : E × Coord c ↦ radius x.2) ((s₀ : E), y₀) :=
    smoothNear_radius fun h ↦ ne₀ (radius_eq_zero.mpr h)
  -- the distance to the unit sphere takes the place of the parameter
  let θ (x : E × Coord c) : (E × Coord c) × ℝ := ((x.1, (radius x.2)⁻¹ • x.2), radius x.2 - 1)
  have sθ : SmoothNear θ ((s₀ : E), y₀) :=
    ((SmoothNear.of_contDiff contDiff_fst).prodMk
      ((sr.inv ne₀).smul (.of_contDiff contDiff_snd))).prodMk (sr.sub (.const 1))
  let h (x : E × Coord c) (j : Fin b) : ℝ := radius x.2 ^ (-w₁ j) * g (θ x) j
  have sh : SmoothNear h ((s₀ : E), y₀) := SmoothNear.pi_iff.mpr fun j ↦
    (sr.zpow ne₀ (-w₁ j)).mul
      (SmoothNear.pi_iff.mp (SmoothNear.comp (.of_contDiff hg) sθ) j)
  obtain ⟨W, sW, hW⟩ := ex h sh <| by
    filter_upwards [(isOpen_tube V c).mem_nhds s₀.2,
      sr.contDiffAt.continuousAt.eventually_ne ne₀] with x hx ne
    have zero : valueMatrix M (x.1, (radius x.2)⁻¹ • x.2) *ᵥ g (θ x) = 0 := cycle (θ x) hx
    have law := valueMatrix_smul_mulVec hM ne x.1 ((radius x.2)⁻¹ • x.2) (g (θ x))
    rw [smul_inv_smul₀ ne, zero] at law
    exact law.trans (funext fun i ↦ mul_zero _)
  -- go back from the points near the unit sphere to the unit sphere with a parameter
  let σ (x : (E × Coord c) × ℝ) : E × Coord c := (x.1.1, (1 + x.2) • x.1.2)
  have sσ : ContDiff ℝ ∞ σ :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_const.add contDiff_snd).smul (contDiff_snd.comp contDiff_fst))
  have σ₀ : σ (((s₀ : E), y₀), 0) = ((s₀ : E), y₀) := by simp [σ]
  have s₁ : SmoothNear (fun x : (E × Coord c) × ℝ ↦ 1 + x.2) (((s₀ : E), y₀), 0) :=
    .of_contDiff (contDiff_const.add contDiff_snd)
  refine ⟨fun x l ↦ (1 + x.2) ^ w₂ l * W (σ x) l, SmoothNear.pi_iff.mpr fun l ↦
    (s₁.zpow (by simp) (w₂ l)).mul (SmoothNear.pi_iff.mp
      (SmoothNear.comp (q := σ) (by rwa [σ₀]) (.of_contDiff sσ)) l), ?_⟩
  have tends : Tendsto σ (𝓝 (((s₀ : E), y₀), 0)) (𝓝 ((s₀ : E), y₀)) :=
    sσ.continuous.tendsto' _ _ σ₀
  have pos : ∀ᶠ x : (E × Coord c) × ℝ in 𝓝 (((s₀ : E), y₀), 0), 0 < 1 + x.2 :=
    s₁.contDiffAt.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [tends.eventually hW, pos] with x hx pos unit
  have rad : radius (σ x).2 = 1 + x.2 := by
    change radius ((1 + x.2) • x.1.2) = _
    rw [radius_smul pos.le, unit, mul_one]
  have back : θ (σ x) = x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change (radius (σ x).2)⁻¹ • (1 + x.2) • x.1.2 = x.1.2
      rw [rad, inv_smul_smul₀ pos.ne']
    · change radius (σ x).2 - 1 = x.2
      rw [rad, add_sub_cancel_left]
  have law := valueMatrix_smul_mulVec hN pos.ne' x.1.1 x.1.2 fun l ↦ (1 + x.2) ^ w₂ l * W (σ x) l
  simp only [← mul_assoc, ← zpow_add₀ pos.ne', neg_add_cancel, zpow_zero, one_mul] at law
  have hx' : valueMatrix N (x.1.1, (1 + x.2) • x.1.2) *ᵥ (fun l ↦ W (σ x) l) = h (σ x) := hx
  rw [hx'] at law
  ext j
  have entry := congrFun law j
  have value : h (σ x) j = (1 + x.2) ^ (-w₁ j) * g x j := by
    change radius (σ x).2 ^ (-w₁ j) * g (θ (σ x)) j = _
    rw [rad, back]
  rw [value] at entry
  exact (mul_left_cancel₀ (zpow_ne_zero _ pos.ne') entry).symm

/-- Exactness on germs at the points of the unit normal sphere over `s₀` solves a smooth cycle with
an additional parameter on the unit sphere by one smooth function, for all base points near `s₀` and
all small values of the parameter. -/
private theorem exists_sphere_solution [FiniteDimensional ℝ E]
    {M : Matrix (Fin a) (Fin b) (Poly V c)} {N : Matrix (Fin b) (Fin e) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N) (s₀ : V)
    (sphere : ∀ y : Coord c, radius y = 1 →
      ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), y))
    {g : (E × Coord c) × ℝ → Fin b → ℝ} (hg : ContDiff ℝ ∞ g)
    (cycle : ∀ x, x.1.1 ∈ V → valueMatrix M x.1 *ᵥ g x = 0) :
    ∃ w : (E × Coord c) × ℝ → Fin e → ℝ, ContDiff ℝ ∞ w ∧
      ∀ᶠ q : E × ℝ in 𝓝 ((s₀ : E), 0), ∀ y : Coord c, radius y = 1 →
        valueMatrix N (q.1, y) *ᵥ w ((q.1, y), q.2) = g ((q.1, y), q.2) := by
  -- away from the unit sphere the equation is replaced by a trivial one
  let N' (x : (E × Coord c) × ℝ) : Matrix (Fin b) (Fin e) ℝ :=
    if radius x.1.2 = 1 then valueMatrix N x.1 else 0
  let g' (x : (E × Coord c) × ℝ) : Fin b → ℝ := if radius x.1.2 = 1 then g x else 0
  have near : ∀ᶠ q : E × ℝ in 𝓝 ((s₀ : E), 0), ∀ y ∈ {y : Coord c | radius y = 1},
      ∃ w : (E × Coord c) × ℝ → Fin e → ℝ, SmoothNear w ((q.1, y), q.2) ∧
        ∀ᶠ x in 𝓝 ((q.1, y), q.2), N' x *ᵥ w x = g' x := by
    refine isCompact_sphere.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    obtain ⟨w, smooth, eq⟩ := exists_sphere_germ_solution hM hN hy (sphere y hy) hg cycle
    have eq' : ∀ᶠ x in 𝓝 (((s₀ : E), y), (0 : ℝ)), N' x *ᵥ w x = g' x := by
      filter_upwards [eq] with x hx
      by_cases unit : radius x.1.2 = 1
      · simpa [N', g', unit] using hx unit
      · simp [N', g', unit]
    have swap : Tendsto (fun q : (E × ℝ) × Coord c ↦ ((q.1.1, q.2), q.1.2))
        (𝓝 (((s₀ : E), 0), y)) (𝓝 (((s₀ : E), y), 0)) :=
      Continuous.tendsto (by fun_prop) (((s₀ : E), (0 : ℝ)), y)
    filter_upwards [swap.eventually smooth.eventually,
      swap.eventually (eventually_eventually_nhds.mpr eq')] with q h₁ h₂ using ⟨w, h₁, h₂⟩
  obtain ⟨A, hA, closed, sub⟩ := exists_mem_nhds_isClosed_subset near
  obtain ⟨w, smooth, eq⟩ := exists_contDiff_solution (g := g') (N := N')
    (T := {x | (x.1.1, x.2) ∈ A ∧ radius x.1.2 = 1})
    ((closed.preimage (by fun_prop)).inter
      (isClosed_singleton.preimage (continuous_radius.comp (by fun_prop))))
    fun x hx ↦ sub hx.1 x.1.2 hx.2
  refine ⟨w, smooth, mem_of_superset hA fun q hq y hy ↦ ?_⟩
  simpa [N', g', hy] using eq ((q.1, y), q.2) ⟨hq, hy⟩

/-- Let two homogeneous matrices be exact on germs at the points of the unit normal sphere over
`s₀`. A cycle that is flat along the zero section has near `s₀` a primitive that is flat along the
zero section. -/
theorem exists_flatAlong_primitive [FiniteDimensional ℝ E]
    {M : Matrix (Fin a) (Fin b) (Poly V c)} {N : Matrix (Fin b) (Fin e) (Poly V c)}
    (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N) (s₀ : V)
    (sphere : ∀ y : Coord c, radius y = 1 →
      ExactNear (valueMatrix M) (valueMatrix N) ((s₀ : E), y))
    {z : E × Coord c → Fin b → ℝ} (hz : ContDiff ℝ ∞ z) (flat : FlatAlong {x | x.2 = 0} z)
    (cycle : ∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z x = 0) :
    ∃ w : E × Coord c → Fin e → ℝ, ContDiff ℝ ∞ w ∧ FlatAlong {x | x.2 = 0} w ∧
      ∀ᶠ x in 𝓝 ((s₀ : E), (0 : Coord c)), valueMatrix N x *ᵥ w x = z x := by
  obtain ⟨K, p, q, hp, hq⟩ := exists_common_shift w₁ w₂
  obtain ⟨r, g, sr, fr, sg, cycle', div⟩ := exists_polar_division hM hp hz flat cycle
  obtain ⟨u, su, eq⟩ := exists_sphere_solution hM hN s₀ sphere sg cycle'
  have r0 : r 0 = 0 := fr.zero rfl
  -- the primitive with arbitrary negative powers of the radius
  let W (k : Fin e → ℕ) (x : E × Coord c) (l : Fin e) : ℝ :=
    (radius x.2)⁻¹ ^ k l * r (radius x.2) * u ((x.1, (radius x.2)⁻¹ • x.2), radius x.2) l
  have sW (k : Fin e → ℕ) : ContDiff ℝ ∞ (W k) := contDiff_pi.mpr fun l ↦
    contDiff_polar (h := fun x ↦ u (x.2, x.1) l) sr fr
      (contDiff_pi.mp (su.comp (contDiff_snd.prodMk contDiff_fst)) l) (k l)
  have sφ : ContDiff ℝ ∞ fun x : E × Coord c ↦ ∑ i, x.2 i ^ 2 :=
    ContDiff.sum fun i _ ↦ (contDiff_pi.mp contDiff_snd i).pow 2
  have fW : FlatAlong {x | x.2 = 0} (W q) := by
    refine flatAlong_of_forall_pow_smul sφ (fun x hx ↦ ?_) fun m ↦
      ⟨W fun l ↦ q l + 2 * m, sW _, fun x ↦ funext fun l ↦ ?_⟩
    · simp [show x.2 = 0 from hx]
    change (radius x.2)⁻¹ ^ q l * r (radius x.2) * u _ l = (∑ i, x.2 i ^ 2) ^ m *
      ((radius x.2)⁻¹ ^ (q l + 2 * m) * r (radius x.2) * u _ l)
    rcases eq_or_ne (radius x.2) 0 with h | h
    · simp [h, r0]
    have sq : ∑ i, x.2 i ^ 2 = radius x.2 ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have one : (radius x.2 ^ 2) ^ m * (radius x.2)⁻¹ ^ (2 * m) = 1 := by
      rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow]
    calc _ = ((radius x.2 ^ 2) ^ m * (radius x.2)⁻¹ ^ (2 * m)) *
          ((radius x.2)⁻¹ ^ q l * r (radius x.2) *
            u ((x.1, (radius x.2)⁻¹ • x.2), radius x.2) l) := by rw [one, one_mul]
      _ = _ := by rw [sq, pow_add]; ring
  refine ⟨W q, sW q, fW, ?_⟩
  have polar : Tendsto (fun x : E × Coord c ↦ (x.1, radius x.2)) (𝓝 ((s₀ : E), 0))
      (𝓝 ((s₀ : E), 0)) := by
    have cont : Continuous fun x : E × Coord c ↦ (x.1, radius x.2) :=
      continuous_fst.prodMk (continuous_radius.comp continuous_snd)
    simpa [radius_eq_zero.mpr] using cont.tendsto ((s₀ : E), (0 : Coord c))
  filter_upwards [polar.eventually eq] with ⟨s, y⟩ hs
  ext j
  by_cases hy : y = 0
  · subst hy
    have z0 : z (s, 0) = 0 := flat.zero rfl
    simp [W, Matrix.mulVec, dotProduct, radius_eq_zero.mpr, r0, z0]
  have ne : radius y ≠ 0 := fun h ↦ hy (radius_eq_zero.mp h)
  have back : radius y • (radius y)⁻¹ • y = y := smul_inv_smul₀ ne y
  have sol := congrFun (hs _ (radius_inv_smul hy)) j
  have split := div s ((radius y)⁻¹ • y) (radius y) j
  rw [back] at split
  refine mul_left_cancel₀ (pow_ne_zero (p j) ne) ?_
  rw [split, ← sol]
  simp only [W, Matrix.mulVec, dotProduct, Finset.mul_sum]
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
