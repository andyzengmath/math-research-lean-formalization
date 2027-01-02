module

public import Resolution.Euler.Derivative
public import Resolution.Euler.FlatSolutions
import Mathlib.Analysis.Matrix.Normed

/-!
# Flat gauge transformations

Let `E` be the Euler field in the normal variables, and let `M` and `R` be smooth square matrices on
a tube, where `R` is normally flat: all its derivatives in the normal directions, including the
values, vanish on the zero section. If the space of the parameters has finite dimension, then the
derivatives in the directions of the parameters vanish there as well
(`NormallyFlatNear.exists_flatAlong`), so this is the flatness of the paper. Then there is a smooth
invertible matrix `H = 1 + K` with a normally flat matrix `K` such that `E(H) + H (M + R) = M H`.
This is Lemma 3.2 of the paper: a gauge transformation that is the identity to infinite order on the
zero section removes the flat part `R` of a coefficient matrix. In the code `E` is the space of the
parameters, and `eulerDerivative` is the derivative of a matrix along the Euler field.

The matrix `H` exists and is invertible on the whole tube `V × B_ε` on which `M` and `R` are smooth
(`exists_flat_gauge_tube`); in contrast to the proof in the paper, no smaller tube is needed. Here
`B_ε` is a ball for the maximum norm; the balls can be replaced by star-shaped sets, for example by
the balls for other norms (`exists_flat_gauge_of_starConvex`). If `M` and `R` are smooth near the
points `(s, 0)` for the parameters `s` in a compact set, then `H` exists on a tube over a
neighborhood of this set (`exists_flat_gauge_of_isCompact`). If the compact set is a point, this is
the local statement of the paper (`exists_flat_gauge`).

The equation for `K` is `E(K) = M K - K (M + R) - R`. This is a regular-singular equation with a
flat right side, and `exists_flat_solution` gives a flat solution. In the same way there is a
solution `H' = 1 + K'` of `E(H') + H' M = (M + R) H'`. The matrix `D = H H' - 1` satisfies
`E(D) = M D - D M` and vanishes to infinite order on the zero section. So `D = 0` by uniqueness, and
in the same way `H' H = 1`.

The last part of Lemma 3.2 is the uniqueness of flat solutions. A normally flat smooth solution of
`E(u) = L u` on a tube vanishes (`eq_zero_of_fderiv_euler_eq_mulVec_tube`, and for star-shaped sets
`eq_zero_of_fderiv_euler_eq_mulVec`), and a smooth solution of `t u'(t) = L(t) u(t)` on `[0, 1]`
that is flat at `0` vanishes (`eq_zero_of_smul_derivWithin_eq_mulVec`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c m : ℕ} {O : Set (E × Coord c)}

/-! ### Linear images of flat functions -/

section Linear

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : E × Coord c → F} {p : E × Coord c}

/-- The derivatives of the function `y ↦ ℓ (f(s, y))` at `0` for a linear map `ℓ` are the images of
those of `y ↦ f(s, y)`. -/
private theorem iteratedFDeriv_clm_comp (ℓ : F →L[ℝ] G) {x : E × Coord c} (hf : ContDiffAt ℝ ∞ f x)
    (zero : x.2 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y : Coord c ↦ ℓ (f (x.1, y))) 0 =
      ℓ.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fun y : Coord c ↦ f (x.1, y)) 0) := by
  have outer : ContDiffAt ℝ ∞ f (x.1, (0 : Coord c)) := by rwa [← zero]
  have line : ContDiffAt ℝ ∞ (fun y : Coord c ↦ (x.1, y)) 0 := by fun_prop
  exact ℓ.iteratedFDeriv_comp_left (outer.comp (0 : Coord c) line) (by simp)

/-- The image of a smooth normally flat function under a continuous linear map is normally flat. -/
private theorem normallyFlatNear_clm_comp (flat : NormallyFlatNear f p) (hf : SmoothNear f p)
    (ℓ : F →L[ℝ] G) : NormallyFlatNear (fun x ↦ ℓ (f x)) p := by
  filter_upwards [flat, hf] with x hx smooth zero n
  rw [iteratedFDeriv_clm_comp ℓ smooth zero, hx zero n]
  ext v
  simp

/-- A smooth function is normally flat if its images under finitely many continuous linear maps with
the common kernel zero are normally flat. -/
private theorem normallyFlatNear_of_forall_clm {ι : Type} [Finite ι] {ℓ : ι → F →L[ℝ] G}
    (ker : ∀ v, (∀ i, ℓ i v = 0) → v = 0) (hf : SmoothNear f p)
    (flat : ∀ i, NormallyFlatNear (fun x ↦ ℓ i (f x)) p) : NormallyFlatNear f p := by
  filter_upwards [eventually_all.mpr flat, hf] with x hx smooth zero n
  ext v
  refine ker _ fun i ↦ ?_
  have h := hx i zero n
  rw [iteratedFDeriv_clm_comp (ℓ i) smooth zero] at h
  exact DFunLike.congr_fun h v

end Linear

/-! ### Gauge transformations in Banach algebras -/

section Algebra

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] {A B K K' M R : E × Coord c → 𝔄}

/-- The linear map `X ↦ A X - X B` of an algebra. -/
private def sylvester (A B : 𝔄) : 𝔄 →L[ℝ] 𝔄 :=
  ContinuousLinearMap.mul ℝ 𝔄 A - (ContinuousLinearMap.mul ℝ 𝔄).flip B

private theorem sylvester_apply (A B X : 𝔄) : sylvester A B X = A * X - X * B := rfl

/-- The linear map `X ↦ A X - X B` depends smoothly on `A` and `B`. -/
private theorem contDiffOn_sylvester (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (fun x ↦ sylvester (A x) (B x)) O :=
  ((ContinuousLinearMap.contDiff (F := 𝔄 →L[ℝ] 𝔄) (ContinuousLinearMap.mul ℝ 𝔄)).comp_contDiffOn
    hA).sub ((ContinuousLinearMap.contDiff (F := 𝔄 →L[ℝ] 𝔄)
      (ContinuousLinearMap.mul ℝ 𝔄).flip).comp_contDiffOn hB)

/-- If `A - B` is normally flat, then the equation `E(H) = A H - H B` has a solution `H = 1 + K`
with a normally flat function `K`. -/
private theorem exists_flat_intertwiner [CompleteSpace 𝔄] (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) (hA : ContDiffOn ℝ ∞ A O)
    (hB : ContDiffOn ℝ ∞ B O)
    (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear (fun x ↦ A x - B x) (s, (0 : Coord c))) :
    ∃ K : E × Coord c → 𝔄, ContDiffOn ℝ ∞ K O ∧
      (∀ s, (s, 0) ∈ O → NormallyFlatNear K (s, (0 : Coord c))) ∧
        ∀ x ∈ O, fderiv ℝ K x (euler x) = A x * (1 + K x) - (1 + K x) * B x := by
  obtain ⟨K, sK, fK, eq⟩ := exists_flat_solution op star (contDiffOn_sylvester hA hB) (hA.sub hB)
    flat
  refine ⟨K, sK, fK, fun x hx ↦ ?_⟩
  rw [eq x hx, sylvester_apply]
  noncomm_ring

/-- Let `H = 1 + K` and `H' = 1 + K'` with normally flat functions `K` and `K'` be solutions of
`E(H) = A H - H B` and `E(H') = B H' - H' A`. Then `H H' = 1`, because `D = H H' - 1` is a solution
of `E(D) = A D - D A` that vanishes to infinite order on the zero section. -/
private theorem mul_eq_one_of_intertwiner (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) (hA : ContDiffOn ℝ ∞ A O)
    (sK : ContDiffOn ℝ ∞ K O) (sK' : ContDiffOn ℝ ∞ K' O)
    (fK : ∀ s, (s, 0) ∈ O → NormallyFlatNear K (s, (0 : Coord c)))
    (fK' : ∀ s, (s, 0) ∈ O → NormallyFlatNear K' (s, (0 : Coord c)))
    (eq : ∀ x ∈ O, fderiv ℝ K x (euler x) = A x * (1 + K x) - (1 + K x) * B x)
    (eq' : ∀ x ∈ O, fderiv ℝ K' x (euler x) = B x * (1 + K' x) - (1 + K' x) * A x) :
    ∀ x ∈ O, (1 + K x) * (1 + K' x) = 1 := by
  have diff {f : E × Coord c → 𝔄} (hf : ContDiffOn ℝ ∞ f O) {x : E × Coord c} (hx : x ∈ O) :
      DifferentiableAt ℝ f x := (hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have zero := eq_zero_of_norm_ray_le (u := fun x ↦ K x + K' x + K x * K' x) star
    (contDiffOn_sylvester hA hA).continuousOn
    (fun x hx ↦ ((diff sK hx).add (diff sK' hx)).add ((diff sK hx).mul (diff sK' hx)))
    (fun x hx n ↦ ?_) (fun x hx ↦ ?_)
  · intro x hx
    have h := zero x hx
    calc (1 + K x) * (1 + K' x) = 1 + (K x + K' x + K x * K' x) := by noncomm_ring
      _ = 1 := by rw [h, add_zero]
  · obtain ⟨B₁, h₁⟩ := exists_norm_ray_le op star sK fK hx n
    obtain ⟨B₂, h₂⟩ := exists_norm_ray_le op star sK' fK' hx n
    refine ⟨B₁ + B₂ + B₁ * B₂, fun t ht ↦ ?_⟩
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have pos₁ : 0 ≤ B₁ := by simpa using (norm_nonneg _).trans (h₁ 1 one)
    have pos₂ : 0 ≤ B₂ := by simpa using (norm_nonneg _).trans (h₂ 1 one)
    have small : ‖K' (x.1, t • x.2)‖ ≤ B₂ :=
      (h₂ t ht).trans (mul_le_of_le_one_right pos₂ (pow_le_one₀ ht.1 ht.2))
    have product : ‖K (x.1, t • x.2) * K' (x.1, t • x.2)‖ ≤ B₁ * t ^ (n + 1) * B₂ :=
      (norm_mul_le _ _).trans (mul_le_mul (h₁ t ht) small (norm_nonneg _)
        (mul_nonneg pos₁ (pow_nonneg ht.1 _)))
    refine (norm_add₃_le.trans (add_le_add (add_le_add (h₁ t ht) (h₂ t ht)) product)).trans_eq ?_
    ring
  · have d := (diff sK hx).hasFDerivAt
    have d' := (diff sK' hx).hasFDerivAt
    have total := ((d.add d').add (d.mul' d')).fderiv
    refine (DFunLike.congr_fun total (euler x)).trans ?_
    change fderiv ℝ K x (euler x) + fderiv ℝ K' x (euler x) +
      (K x * fderiv ℝ K' x (euler x) + fderiv ℝ K x (euler x) * K' x) = _
    rw [eq x hx, eq' x hx, sylvester_apply]
    noncomm_ring

/-- The flat gauge transformation for functions with values in a Banach algebra. -/
private theorem exists_flat_gauge_algebra [CompleteSpace 𝔄] (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) (hM : ContDiffOn ℝ ∞ M O)
    (hR : ContDiffOn ℝ ∞ R O) (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear R (s, (0 : Coord c))) :
    ∃ K : E × Coord c → 𝔄, ContDiffOn ℝ ∞ K O ∧
      (∀ s, (s, 0) ∈ O → NormallyFlatNear K (s, (0 : Coord c))) ∧
        ∀ x ∈ O, IsUnit (1 + K x) ∧
          fderiv ℝ K x (euler x) + (1 + K x) * (M x + R x) = M x * (1 + K x) := by
  obtain ⟨K, sK, fK, eq⟩ := exists_flat_intertwiner op star hM (hM.add hR) fun s hs ↦ by
    simpa using normallyFlatNear_clm_comp (flat s hs) (.of_contDiffOn hR op hs)
      (-ContinuousLinearMap.id ℝ 𝔄)
  obtain ⟨K', sK', fK', eq'⟩ := exists_flat_intertwiner op star (hM.add hR) hM fun s hs ↦ by
    simpa using flat s hs
  refine ⟨K, sK, fK, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact ⟨⟨1 + K x, 1 + K' x,
      mul_eq_one_of_intertwiner op star hM sK sK' fK fK' eq eq' x hx,
      mul_eq_one_of_intertwiner op star (hM.add hR) sK' sK fK' fK eq' eq x hx⟩, rfl⟩
  · rw [eq x hx, sub_add_cancel]

end Algebra

/-! ### Gauge transformations by matrices -/

variable {ι : Type} [Fintype ι]

/-- The fibres of a tube over the parameters are star-shaped with respect to `0`. -/
theorem starConvex_tube {X : Type} (V : Set X) (ε : ℝ) (s : X) :
    StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ V ×ˢ Metric.ball 0 ε} := by
  refine starConvex_zero_iff.mpr fun y hy t pos le ↦ ⟨hy.1, mem_ball_zero_iff.mpr ?_⟩
  rw [norm_smul_of_nonneg pos]
  exact (mul_le_of_le_one_left (norm_nonneg y) le).trans_lt (mem_ball_zero_iff.mp hy.2)

/-- **Lemma 3.2 of the paper for star-shaped domains.** Let `O` be an open set of points `(s, y)`
whose fibres over the parameters `s` are star-shaped with respect to `0`, for example the product of
an open set of parameters and a ball for an arbitrary norm. Let `M` and `R` be matrices of smooth
functions on `O`, where `R` is normally flat. Then there is a matrix `H = 1 + K` of smooth functions
on `O` such that `K` is normally flat, `H` is invertible at every point, and
`E(H) + H (M + R) = M H`. The rows and columns of the matrices are indexed by an arbitrary finite
set `ι`. -/
theorem exists_flat_gauge_of_starConvex [DecidableEq ι] (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {M R : E × Coord c → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) O)
    (hR : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ R x i j) O)
    (flat : ∀ s, (s, 0) ∈ O → ∀ i j, NormallyFlatNear (fun x ↦ R x i j) (s, (0 : Coord c))) :
    ∃ K : E × Coord c → Matrix ι ι ℝ, (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) O) ∧
      (∀ s, (s, 0) ∈ O → ∀ i j, NormallyFlatNear (fun x ↦ K x i j) (s, (0 : Coord c))) ∧
        ∀ x ∈ O, IsUnit (1 + K x) ∧
          eulerDerivative (fun z ↦ 1 + K z) x + (1 + K x) * (M x + R x) = M x * (1 + K x) := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _
  let matrix : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let entry (i : ι × ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i.1 i.2).toContinuousLinearMap
  have smooth {N : E × Coord c → Matrix ι ι ℝ} (hN : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ N x i j) O) :
      ContDiffOn ℝ ∞ N O :=
    (ContinuousLinearMap.contDiff (E := ι → ι → ℝ) matrix).comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hN i j)
  obtain ⟨K, sK, fK, gauge⟩ := exists_flat_gauge_algebra op star (smooth hM) (smooth hR)
    fun s hs ↦ normallyFlatNear_of_forall_clm (ℓ := entry)
      (fun v h ↦ Matrix.ext fun i j ↦ h (i, j)) (.of_contDiffOn (smooth hR) op hs)
      fun i ↦ flat s hs i.1 i.2
  refine ⟨K, fun i j ↦ (ContinuousLinearMap.contDiff (entry (i, j))).comp_contDiffOn sK,
    fun s hs i j ↦ normallyFlatNear_clm_comp (fK s hs) (.of_contDiffOn sK op hs) (entry (i, j)),
    fun x hx ↦ ⟨(gauge x hx).1, ?_⟩⟩
  have derivative : eulerDerivative (fun z ↦ 1 + K z) x = fderiv ℝ K x (euler x) := by
    ext i j
    have d := ((sK.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h := ((entry (i, j)).hasFDerivAt.comp x d).const_add ((1 : Matrix ι ι ℝ) i j)
    exact DFunLike.congr_fun h.fderiv (euler x)
  exact (congrArg (· + (1 + K x) * (M x + R x)) derivative).trans (gauge x hx).2

/-- **Lemma 3.2 of the paper on a tube.** Let `M` and `R` be matrices of smooth functions on the
tube `V × B_ε`, where `R` is normally flat. Then there is a matrix `H = 1 + K` of smooth functions
on the same tube such that `K` is normally flat, `H` is invertible at every point, and
`E(H) + H (M + R) = M H`. -/
theorem exists_flat_gauge_tube {V : Opens E} {ε : ℝ} (pos : 0 < ε)
    {M R : E × Coord c → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (hR : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ R x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (flat : ∀ s ∈ V, ∀ i j, NormallyFlatNear (fun x ↦ R x i j) (s, (0 : Coord c))) :
    ∃ K : E × Coord c → Matrix (Fin m) (Fin m) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ s ∈ V, ∀ i j, NormallyFlatNear (fun x ↦ K x i j) (s, (0 : Coord c))) ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, IsUnit (1 + K x) ∧
        eulerDerivative (fun z ↦ 1 + K z) x + (1 + K x) * (M x + R x) = M x * (1 + K x) := by
  obtain ⟨K, sK, fK, gauge⟩ := exists_flat_gauge_of_starConvex (V.isOpen.prod Metric.isOpen_ball)
    (starConvex_tube (V : Set E) ε) hM hR fun s hs ↦ flat s hs.1
  exact ⟨K, sK, fun s hs ↦ fK s ⟨hs, Metric.mem_ball_self pos⟩, gauge⟩

/-- **Lemma 3.2 of the paper near a compact set of parameters.** Let `C` be a compact set of
parameters, for example the closure of a relatively compact open set. Let `M` and `R` be matrices of
functions that are smooth near the points `(s, 0)` with `s ∈ C`, where `R` is normally flat near
these points. Then there are an open set `V ⊇ C`, a radius `ε > 0` and a matrix `H = 1 + K` of
smooth functions on the tube `V × B_ε` such that `K` is normally flat, `H` is invertible at every
point, and `E(H) + H (M + R) = M H`. -/
theorem exists_flat_gauge_of_isCompact {C : Set E} (hC : IsCompact C)
    {M R : E × Coord c → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ s ∈ C, SmoothMatrix M (s, 0))
    (hR : ∀ s ∈ C, SmoothMatrix R (s, 0))
    (flat : ∀ s ∈ C, ∀ i j, NormallyFlatNear (fun x ↦ R x i j) (s, (0 : Coord c))) :
    ∃ (V : Opens E) (ε : ℝ) (K : E × Coord c → Matrix (Fin m) (Fin m) ℝ), C ⊆ V ∧ 0 < ε ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ s ∈ V, ∀ i j, NormallyFlatNear (fun x ↦ K x i j) (s, (0 : Coord c))) ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, IsUnit (1 + K x) ∧
        eulerDerivative (fun z ↦ 1 + K z) x + (1 + K x) * (M x + R x) = M x * (1 + K x) := by
  let good : Set (E × Coord c) := {x | ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ M x i j) x ∧
    ContDiffAt ℝ ∞ (fun x ↦ R x i j) x ∧ NormallyFlatNear (fun x ↦ R x i j) x}
  have near : C ×ˢ {(0 : Coord c)} ⊆ interior good := by
    rintro ⟨s, y⟩ ⟨hs, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (hM s hs i j).and ((hR s hs i j).and (flat s hs i j).eventually_nhds))
  obtain ⟨V, W, oV, oW, sV, sW, sub⟩ :=
    generalized_tube_lemma hC isCompact_singleton isOpen_interior near
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp oW 0 (sW rfl)
  have tube : V ×ˢ Metric.ball 0 ε ⊆ good :=
    (prod_mono_right ball).trans (sub.trans interior_subset)
  obtain ⟨K, h⟩ := exists_flat_gauge_tube (V := ⟨V, oV⟩) pos
    (fun i j x hx ↦ (tube hx i j).1.contDiffWithinAt)
    (fun i j x hx ↦ (tube hx i j).2.1.contDiffWithinAt)
    fun s hs i j ↦ (tube ⟨hs, Metric.mem_ball_self pos⟩ i j).2.2
  exact ⟨⟨V, oV⟩, ε, K, sV, pos, h⟩

/-- **Lemma 3.2 of the paper, first part.** Let `M` and `R` be matrices of functions that are smooth
near the point `(s₀, 0)` of the zero section, where `R` is normally flat near this point. Then on a
product neighborhood `V × B_ε` of `(s₀, 0)` there is a smooth invertible matrix `H = 1 + K` with a
normally flat matrix `K` such that `E(H) + H (M + R) = M H`. -/
theorem exists_flat_gauge {M R : E × Coord c → Matrix (Fin m) (Fin m) ℝ} {s₀ : E}
    (hM : SmoothMatrix M (s₀, 0)) (hR : SmoothMatrix R (s₀, 0))
    (flat : ∀ i j, NormallyFlatNear (fun x ↦ R x i j) (s₀, (0 : Coord c))) :
    ∃ (V : Opens E) (ε : ℝ) (K : E × Coord c → Matrix (Fin m) (Fin m) ℝ), s₀ ∈ V ∧ 0 < ε ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ K x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ s ∈ V, ∀ i j, NormallyFlatNear (fun x ↦ K x i j) (s, (0 : Coord c))) ∧
      ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, IsUnit (1 + K x) ∧
        eulerDerivative (fun z ↦ 1 + K z) x + (1 + K x) * (M x + R x) = M x * (1 + K x) := by
  obtain ⟨V, ε, K, mem, h⟩ := exists_flat_gauge_of_isCompact (isCompact_singleton (x := s₀))
    (forall_mem_singleton.mpr hM) (forall_mem_singleton.mpr hR) (forall_mem_singleton.mpr flat)
  exact ⟨V, ε, K, mem rfl, h⟩

/-! ### Uniqueness of flat solutions -/

/-- A matrix of continuous functions is a continuous family of linear maps. -/
private theorem continuousOn_mulVecLin {X : Type} [TopologicalSpace X] {S : Set X}
    {L : X → Matrix ι ι ℝ} (hL : ∀ i j, ContinuousOn (fun x ↦ L x i j) S) :
    ContinuousOn (fun x ↦ (L x).mulVecLin.toContinuousLinearMap) S :=
  continuousOn_clm_apply.mpr fun _ ↦ continuousOn_pi.mpr fun i ↦
    continuousOn_finsetSum _ fun j _ ↦ (hL i j).mul continuousOn_const

/-- **Lemma 3.2 of the paper, uniqueness for star-shaped domains.** Let `O` be an open set of points
`(s, y)` whose fibres over the parameters `s` are star-shaped with respect to `0`, for example the
product of an open set of parameters and a ball for an arbitrary norm. Let `L` be a matrix of
continuous functions on `O`. Then a normally flat smooth solution `u` of `E(u) = L u` on `O`
vanishes. -/
theorem eq_zero_of_fderiv_euler_eq_mulVec (op : IsOpen O)
    (star : ∀ s, StarConvex ℝ (0 : Coord c) {y | (s, y) ∈ O}) {L : E × Coord c → Matrix ι ι ℝ}
    {u : E × Coord c → ι → ℝ} (hL : ∀ i j, ContinuousOn (fun x ↦ L x i j) O)
    (hu : ContDiffOn ℝ ∞ u O) (flat : ∀ s, (s, 0) ∈ O → NormallyFlatNear u (s, (0 : Coord c)))
    (eq : ∀ x ∈ O, fderiv ℝ u x (euler x) = L x *ᵥ u x) : ∀ x ∈ O, u x = 0 :=
  eq_zero_of_fderiv_euler_eq op star (continuousOn_mulVecLin hL) hu flat eq

/-- **Lemma 3.2 of the paper, uniqueness on a tube.** Let `L` be a matrix of continuous functions on
the tube `V × B_ε`. Then a normally flat smooth solution `u` of `E(u) = L u` on this tube vanishes.
If the values of a solution are matrices, this can be applied to its columns. -/
theorem eq_zero_of_fderiv_euler_eq_mulVec_tube {V : Opens E} {ε : ℝ}
    {L : E × Coord c → Matrix ι ι ℝ} {u : E × Coord c → ι → ℝ}
    (hL : ∀ i j, ContinuousOn (fun x ↦ L x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (hu : ContDiffOn ℝ ∞ u ((V : Set E) ×ˢ Metric.ball 0 ε))
    (flat : ∀ s ∈ V, NormallyFlatNear u (s, (0 : Coord c)))
    (eq : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, fderiv ℝ u x (euler x) = L x *ᵥ u x) :
    ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, u x = 0 :=
  eq_zero_of_fderiv_euler_eq_mulVec (V.isOpen.prod Metric.isOpen_ball)
    (starConvex_tube (V : Set E) ε) hL hu (fun s hs ↦ flat s hs.1) eq

/-- **Lemma 3.2 of the paper, uniqueness in one variable.** Let `L` be a matrix of continuous
functions on `[0, 1]`. Then a smooth solution `u` of `t u'(t) = L(t) u(t)` on `[0, 1]` whose
derivatives at `0` vanish, including the value, is zero. -/
theorem eq_zero_of_smul_derivWithin_eq_mulVec {L : ℝ → Matrix ι ι ℝ} {u : ℝ → ι → ℝ}
    (hL : ∀ i j, ContinuousOn (fun t ↦ L t i j) (Icc 0 1)) (hu : ContDiffOn ℝ ∞ u (Icc 0 1))
    (flat : ∀ n, iteratedDerivWithin n u (Icc 0 1) 0 = 0)
    (eq : ∀ t ∈ Icc (0 : ℝ) 1, t • derivWithin u (Icc 0 1) t = L t *ᵥ u t) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 :=
  eq_zero_of_smul_derivWithin_eq (continuousOn_mulVecLin hL) hu flat eq

end Resolution
