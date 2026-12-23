import Hopf.LimitAscoli
import Hopf.LimitBounds

/-!
# Compactness of almost homotheties on the sphere product
-/

open Filter Set
open scoped Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Two-sided distance comparison up to a positive scale and a multiplicative error. -/
def Approx (G H : E → Form) (K : ℝ) : Prop :=
  ∃ (f g : E → E) (k : ℝ), 0 < k ∧ MapPair f g ∧
    ∀ x y, unitSphereProduct x → unitSphereProduct y →
      distance H (f x) (f y) ≤ K * (k * distance G x y) ∧
      k * distance G x y ≤ K * distance H (f x) (f y)

private theorem chord_estimates {a b c d : ℝ} {G H : E → Form}
    (hG : Bounds G a b) (hH : Bounds H c d) {f g : ℕ → E → E} {k : ℕ → ℝ}
    (hk : ∀ i, 0 < k i) (hp : ∀ i, MapPair (f i) (g i))
    (he : ∀ i x y, unitSphereProduct x → unitSphereProduct y →
      distance H (f i x) (f i y) ≤ 2 * (k i * distance G x y) ∧
      k i * distance G x y ≤ 2 * distance H (f i x) (f i y)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (∀ i, Controlled (k i * A) (f i)) ∧
      ∀ i x y, unitSphereProduct x → unitSphereProduct y →
        k i * dist (g i x) (g i y) ≤ B * dist x y := by
  obtain ⟨U, hU, u⟩ := hG.distance_le
  obtain ⟨V, hV, v⟩ := hH.distance_le
  refine ⟨2 * U / c, 2 * V / a, div_pos (by positivity) hH.low,
    div_pos (by positivity) hG.low, ?_, ?_⟩
  · intro i x y hx hy
    have h : c * dist (f i x) (f i y) ≤ 2 * (k i * (U * dist x y)) := calc
      _ ≤ distance H (f i x) (f i y) := hH.dist_le (hp i x hx).1 (hp i y hy).1
      _ ≤ 2 * (k i * distance G x y) := (he i x y hx hy).1
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (u x y hx hy) (hk i).le) (by norm_num)
    exact ((le_div_iff₀' hH.low).mpr h).trans_eq (by ring)
  · intro i x y hx hy
    have hx' := (hp i x hx).2.1
    have hy' := (hp i y hy).2.1
    have e := (he i (g i x) (g i y) hx' hy').2
    rw [(hp i x hx).2.2.2, (hp i y hy).2.2.2] at e
    have h : a * (k i * dist (g i x) (g i y)) ≤ 2 * (V * dist x y) := calc
      _ = k i * (a * dist (g i x) (g i y)) := by ring
      _ ≤ k i * distance G (g i x) (g i y) :=
        mul_le_mul_of_nonneg_left (hG.dist_le hx' hy') (hk i).le
      _ ≤ 2 * distance H x y := e
      _ ≤ _ := by gcongr; exact v x y hx hy
    exact ((le_div_iff₀' hG.low).mpr h).trans_eq (by ring)

private theorem normalize_scales {A B : ℝ} {f g : ℕ → E → E} {k : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hk : ∀ i, 0 < k i) (hp : ∀ i, MapPair (f i) (g i))
    (hf : ∀ i, Controlled (k i * A) (f i))
    (hg : ∀ i x y, unitSphereProduct x → unitSphereProduct y →
      k i * dist (g i x) (g i y) ≤ B * dist x y) :
    ∃ lo hi L : ℝ, 0 < lo ∧ 0 < L ∧ (∀ i, k i ∈ Icc lo hi) ∧
      (∀ i, Controlled L (f i)) ∧ ∀ i, Controlled L (g i) := by
  obtain ⟨D, hD, bound⟩ := (Metric.isBounded_iff_exists_ge 1).mp compact_product.isBounded
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let p : E := ((1, 0, 0), (1, 0, 0))
  let q : E := ((-1, 0, 0), (1, 0, 0))
  have hp' : unitSphereProduct p := by norm_num [p, unitSphereProduct, dot]
  have hq' : unitSphereProduct q := by norm_num [q, unitSphereProduct, dot]
  have hdist : 0 < dist p q := dist_pos.mpr (by norm_num [p, q])
  let lo := dist p q / (A * D)
  let hi := B * D / dist p q
  have hlo : 0 < lo := div_pos hdist (mul_pos hA hD')
  have hhi : 0 < hi := div_pos (mul_pos hB hD') hdist
  have lower (i : ℕ) : lo ≤ k i := by
    apply (div_le_iff₀ (mul_pos hA hD')).mpr
    have e := hf i (g i p) (g i q) (hp i p hp').2.1 (hp i q hq').2.1
    rw [(hp i p hp').2.2.2, (hp i q hq').2.2.2] at e
    calc
      _ ≤ _ := e
      _ ≤ (k i * A) * D := mul_le_mul_of_nonneg_left
        (bound (hp i p hp').2.1 (hp i q hq').2.1) (mul_pos (hk i) hA).le
      _ = _ := mul_assoc _ _ _
  have upper (i : ℕ) : k i ≤ hi := by
    apply (le_div_iff₀ hdist).mpr
    have e := hg i (f i p) (f i q) (hp i p hp').1 (hp i q hq').1
    rw [(hp i p hp').2.2.1, (hp i q hq').2.2.1] at e
    exact e.trans (mul_le_mul_of_nonneg_left (bound (hp i p hp').1 (hp i q hq').1) hB.le)
  refine ⟨lo, hi, max (hi * A) (B / lo), hlo,
    (mul_pos hhi hA).trans_le (le_max_left _ _), fun i ↦ ⟨lower i, upper i⟩, ?_, ?_⟩
  · intro i x y hx hy
    exact (hf i x y hx hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (upper i) hA.le).trans (le_max_left _ _)) dist_nonneg)
  · intro i x y hx hy
    have h : lo * dist (g i x) (g i y) ≤ B * dist x y :=
      (mul_le_mul_of_nonneg_right (lower i) dist_nonneg).trans (hg i x y hx hy)
    calc
      dist (g i x) (g i y) ≤ (B * dist x y) / lo := (le_div_iff₀' hlo).mpr h
      _ = (B / lo) * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Intrinsic distances converge when both endpoints converge on the sphere product. -/
theorem Bounds.tendsto_distance {a b : ℝ} {G : E → Form} (h : Bounds G a b)
    {u v : ℕ → E} {x y : E} (hu : ∀ i, unitSphereProduct (u i))
    (hv : ∀ i, unitSphereProduct (v i)) (hx : unitSphereProduct x) (hy : unitSphereProduct y)
    (cu : Tendsto u atTop (𝓝 x)) (cv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i ↦ distance G (u i) (v i)) atTop (𝓝 (distance G x y)) := by
  obtain ⟨C, _, bound⟩ := h.distance_le
  have shift {p q s t : E} (hp : unitSphereProduct p) (hq : unitSphereProduct q)
      (hs : unitSphereProduct s) (ht : unitSphereProduct t) :
      distance G p q ≤ distance G s t + C * (dist p s + dist q t) := by
    have e := h.joined.triangle hp hs hq
    have e' := h.joined.triangle hs ht hq
    have w := bound t q ht hq
    rw [dist_comm t q] at w
    linarith [bound p s hp hs]
  let δ (i : ℕ) := C * (dist (u i) x + dist (v i) y)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := C)).mul
      ((cu.dist (tendsto_const_nhds (x := x))).add (cv.dist (tendsto_const_nhds (x := y))))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun i ↦ distance G x y - δ i) atTop _ by
      simpa using (tendsto_const_nhds (x := distance G x y)).sub hδ)
    (show Tendsto (fun i ↦ distance G x y + δ i) atTop _ by
      simpa using (tendsto_const_nhds (x := distance G x y)).add hδ)
  · intro i
    apply sub_le_iff_le_add.mpr
    simpa only [δ, dist_comm x (u i), dist_comm y (v i)] using shift hx hy (hu i) (hv i)
  · exact fun i ↦ shift (hu i) (hv i) hx hy

/-- Arbitrarily accurate comparisons give a single exact, bi-Lipschitz homothety of distances. -/
theorem compact_comparison {a b c d : ℝ} {G H : E → Form}
    (hG : Bounds G a b) (hH : Bounds H c d) (ha : ∀ K : ℝ, 1 < K → Approx G H K) :
    ∃ (f g : E → E) (k L : ℝ), 0 < k ∧ 0 < L ∧ MapPair f g ∧
      Controlled L f ∧ Controlled L g ∧
      ∀ x y, unitSphereProduct x → unitSphereProduct y →
        distance H (f x) (f y) = k * distance G x y := by
  let K (i : ℕ) : ℝ := 1 + 1 / ((i : ℝ) + 1)
  have h₁ (i : ℕ) : 1 < K i := lt_add_of_pos_right _ (by positivity)
  have h₂ (i : ℕ) : K i ≤ 2 := by
    have e : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    dsimp [K]
    linarith
  have hK : Tendsto K atTop (𝓝 1) := by
    simpa [K] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose f g k hk hp he using fun i ↦ ha (K i) (h₁ i)
  obtain ⟨A, B, hA, hB, hf, hg⟩ := chord_estimates hG hH hk hp (fun i x y hx hy ↦
    ⟨(he i x y hx hy).1.trans (mul_le_mul_of_nonneg_right (h₂ i)
      (mul_nonneg (hk i).le (distance_nonneg _ _ _))),
      (he i x y hx hy).2.trans (mul_le_mul_of_nonneg_right (h₂ i) (distance_nonneg _ _ _))⟩)
  obtain ⟨lo, hi, L, hlo, hL, hmem, lf, lg⟩ := normalize_scales hA hB hk hp hf hg
  obtain ⟨s, hs, φ, hφ, cs⟩ := isCompact_Icc.tendsto_subseq hmem
  obtain ⟨ψ, F, J, hψ, pair, lF, lJ, cF, _⟩ :=
    ascoli hL (f ∘ φ) (g ∘ φ) (fun i ↦ hp (φ i)) (fun i ↦ lf (φ i)) (fun i ↦ lg (φ i))
  refine ⟨F, J, s, L, hlo.trans_le hs.1, hL, pair, lF, lJ, ?_⟩
  intro x y hx hy
  let j := φ ∘ ψ
  have ck : Tendsto (fun i ↦ k (j i)) atTop (𝓝 s) := cs.comp hψ.tendsto_atTop
  have cK : Tendsto (fun i ↦ K (j i)) atTop (𝓝 1) := hK.comp (hφ.comp hψ).tendsto_atTop
  have cd : Tendsto (fun i ↦ distance H (f (j i) x) (f (j i) y)) atTop
      (𝓝 (distance H (F x) (F y))) :=
    hH.tendsto_distance (fun i ↦ (hp (j i) x hx).1) (fun i ↦ (hp (j i) y hy).1)
      (pair x hx).1 (pair y hy).1 (cF x hx) (cF y hy)
  have cm := ck.mul (tendsto_const_nhds (x := distance G x y))
  apply le_antisymm
  · simpa only [one_mul] using
      le_of_tendsto_of_tendsto' cd (cK.mul cm) (fun i ↦ (he (j i) x y hx hy).1)
  · simpa only [one_mul] using
      le_of_tendsto_of_tendsto' cm (cK.mul cd) (fun i ↦ (he (j i) x y hx hy).2)

end Hopf.Ambient.Cheeger.Parametric.Comparison
