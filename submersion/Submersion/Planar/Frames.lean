module

public import Submersion.Planar.Model
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# No finite frame on a common neighborhood

We use openness of linear independence instead of closedness of determinantal loci.
A separating functional on stratum q adjoins a new independent column to the tail.
One step down the strata preserves independence of the tail by continuity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Planar

variable {N : ℕ}

theorem Layers.width (L : Layers) (m : ℕ) {W : Set ℝ} (hw : IsOpen W) (h0 : 0 ∈ W)
    (v : ℕ → ℝ → Fin N → ℝ) (hv : ∀ k, Continuous (v k))
    (sep : ∀ q < m, ∀ z ∈ W, z ∈ L.stratum q →
      ∃ f : (Fin N → ℝ) →ₗ[ℝ] ℝ, f (v q z) ≠ 0 ∧ ∀ k > q, k < m → f (v k z) = 0) :
    m ≤ N := by
  have many (d q : ℕ) (hd : q + d = m) : ∃ z ∈ W, z ∈ L.stratum q ∧ ∃ idx : Fin d → ℕ,
      (∀ i, q ≤ idx i ∧ idx i < m) ∧ LinearIndependent ℝ (fun i ↦ v (idx i) z) := by
    induction d generalizing q with
    | zero =>
      obtain ⟨z, hz, hq⟩ := mem_closure_iff_nhds.mp (L.origin q) W (hw.mem_nhds h0)
      exact ⟨z, hz, hq, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
    | succ d ih =>
      obtain ⟨z, hz, hq, idx, large, ind⟩ := ih (q + 1) (by omega)
      have ht : Continuous (fun t i ↦ v (idx i) t) := continuous_pi fun i ↦ hv (idx i)
      have open_ind := (ht.tendsto z).eventually ind.eventually
      obtain ⟨x, ⟨hx, tail⟩, layer⟩ := mem_closure_iff_nhds.mp (L.step q hq) _
        (inter_mem (hw.mem_nhds hz) open_ind)
      have hqm : q < m := by omega
      obtain ⟨f, first, rest⟩ := sep q hqm x hx layer
      have sub : Submodule.span ℝ (range fun i ↦ v (idx i) x) ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact rest _ (large i).1 (large i).2
      have outside : v q x ∉ Submodule.span ℝ (range fun i ↦ v (idx i) x) :=
        fun h ↦ first (sub h)
      refine ⟨x, hx, layer, Fin.cons q idx, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [hqm]
        | succ i =>
          simpa using And.intro (le_trans (Nat.le_succ q) (large i).1) (large i).2
      · have eq : (fun i ↦ v ((Fin.cons q idx : Fin (d + 1) → ℕ) i) x) =
            (Fin.cons (v q x) (fun i ↦ v (idx i) x) : Fin (d + 1) → Fin N → ℝ) := by
          funext i
          cases i using Fin.cases <;> simp
        rw [eq]
        exact LinearIndependent.finCons tail outside
  obtain ⟨_, _, _, _, _, h⟩ := many m 0 (Nat.zero_add _)
  simpa [Module.finrank_pi] using h.fintype_card_le_finrank

/-- Normal derivative along the first coordinate of the plane. -/
def jet (v : Plane → ℝ) (k : ℕ) (z : ℝ) : ℝ := iteratedDeriv k (fun t ↦ v (t, z)) 0

theorem continuous_jet {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    Continuous (jet v k) := by
  have smooth (i : ℕ) :
      ContDiff ℝ ∞ (fun p : Plane ↦ iteratedDeriv i (fun t ↦ v (t, p.2)) p.1) := by
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      let g (p : Plane) := iteratedDeriv i (fun t ↦ v (t, p.2)) p.1
      have eq (p : Plane) : iteratedDeriv (i + 1) (fun t ↦ v (t, p.2)) p.1 =
          fderiv ℝ g p (1, 0) := by
        rw [iteratedDeriv_succ]
        have h : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
          HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
        exact (((ih.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1 h).deriv
      simp_rw [eq]
      exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
  exact (smooth k).continuous.comp (continuous_const.prodMk continuous_id)

/-- Only one summand of the Leibniz rule survives in the leading normal derivative. -/
private theorem leading {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {k : ℕ} (zero : ∀ i < k, iteratedDeriv i f 0 = 0) :
    iteratedDeriv k (fun t ↦ f t * g t) 0 = iteratedDeriv k f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)),
    Finset.sum_eq_single_of_mem k (by simp)]
  · simp
  · intro i hi hne
    rw [zero i (lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne)]
    simp

private theorem forced_jet {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {i k : ℕ} (hi : i < k) {d : ℝ} (hd : d ≠ 0)
    (eq : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ k * f t = d * g t) :
    iteratedDeriv i g 0 = 0 := by
  have vanish (j : ℕ) (hj : j ≤ i) : iteratedDeriv j (· ^ k) (0 : ℝ) = 0 := by
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (lt_of_le_of_lt hj hi).ne, Nat.cast_zero]
  have e := EventuallyEq.iteratedDeriv_eq i
    (show (fun t ↦ t ^ k * f t) =ᶠ[𝓝 0] (fun t ↦ d * g t) from eq)
  have smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k) := contDiff_id.pow k
  rw [leading smooth hf (fun j hj ↦ vanish j hj.le), vanish i le_rfl,
    zero_mul, iteratedDeriv_const_mul_field] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hd

/-- Every fiber neighborhood contains a sample of every order, all with a common base
neighborhood on which their second components are exact monomials. -/
theorem Model.samples (M : Model) {Y : ℝ → Prop} (hY : ∀ᶠ y in 𝓝 0, Y y) :
    ∃ y : ℕ → ℝ, (∀ k, Y (y k)) ∧ (∀ k, y k ∈ M.test k) ∧
      ∀ᶠ p in 𝓝 (0 : Plane), ∀ k, (M.col (p, y k)).2 = p.1 ^ k * M.coeff k (y k) p.2 := by
  have sample := M.sample
  rw [show (0 : Space) = (0, 0) from rfl, nhds_prod_eq] at sample
  obtain ⟨P, hP, V, hV, both⟩ := eventually_prod_iff.mp sample
  have pick (q : ℕ) : ∃ y, (Y y ∧ V y) ∧ y ∈ M.test q := by
    have cl : (0 : ℝ) ∈ closure (M.test q) :=
      closure_minimal (M.contact q) isClosed_closure (M.origin q)
    exact mem_closure_iff_nhds.mp cl _ (hY.and hV)
  choose y hy htest using pick
  exact ⟨y, fun k ↦ (hy k).1, htest,
    hP.mono fun _ hp k ↦ both hp (hy k).2 k (htest k)⟩

/-- Local lower bound of the planar paper, §2. The first `m` samples require at least
`m` columns, even when only the second coordinates are prescribed. -/
theorem Model.lower_bound (M : Model) (m : ℕ) (y : ℕ → ℝ) (htest : ∀ k, y k ∈ M.test k)
    (sample : ∀ᶠ p in 𝓝 (0 : Plane), ∀ k, (M.col (p, y k)).2 = p.1 ^ k * M.coeff k (y k) p.2)
    (u v : Fin N → Plane → ℝ) (h : Fin N → ℕ → Plane → ℝ)
    (su : ∀ j, ContDiff ℝ ∞ (u j)) (sv : ∀ j, ContDiff ℝ ∞ (v j))
    (sh : ∀ j k, ContDiff ℝ ∞ (h j k))
    (rel : ∀ᶠ p in 𝓝 (0 : Plane), ∀ j, (M.row p).1 * u j p = (M.row p).2 * v j p)
    (span : ∀ᶠ p in 𝓝 (0 : Plane), ∀ k < m, (M.col (p, y k)).2 = ∑ j, v j p * h j k p) :
    m ≤ N := by
  have base := (span.and sample).and (rel.and M.force)
  rw [show (0 : Plane) = (0, 0) from rfl, nhds_prod_eq] at base
  obtain ⟨T, hT, Z, hZ, data⟩ := eventually_prod_iff.mp base
  let W := interior {z | Z z}
  have hw : IsOpen W := isOpen_interior
  have h0 : 0 ∈ W := mem_interior_iff_mem_nhds.mpr hZ
  have vanish (q : ℕ) (z : ℝ) (hz : z ∈ W) (layer : z ∈ M.stratum q)
      (j : Fin N) (i : ℕ) (hi : i < q) : jet (v j) i z = 0 := by
    have freq := (mem_closure_iff_frequently.mp (M.contact q layer)).and_eventually
      (hw.mem_nhds hz)
    apply (isClosed_eq (continuous_jet (sv j) i) continuous_const).mem_of_frequently_of_tendsto
      _ tendsto_id
    apply freq.mono
    rintro z' ⟨ht, hw'⟩
    exact forced_jet (f := fun t ↦ u j (t, z')) (g := fun t ↦ v j (t, z'))
      ((su j).comp (contDiff_id.prodMk contDiff_const)) hi (M.δ_ne q z' ht)
      (hT.mono fun _ hp ↦ (data hp (interior_subset hw')).2.2 q ht _ _
        ((data hp (interior_subset hw')).2.1 j))
  let L (k : ℕ) (z : ℝ) (j : Fin N) := h j k (0, z)
  have cont (k : ℕ) : Continuous (L k) := by
    exact continuous_pi fun j ↦ (sh j k).continuous.comp (continuous_const.prodMk continuous_id)
  apply M.toLayers.width m hw h0 L cont
  intro q hq z hz layer
  let f : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ j, jet (v j) q z • LinearMap.proj j
  have eval (k : ℕ) (hk : k < m) : f (L k z) =
      ((if q = k then k.factorial else 0 : ℕ) : ℝ) * M.coeff k (y k) z := by
    let w (j : Fin N) (t : ℝ) := v j (t, z)
    let b (j : Fin N) (t : ℝ) := h j k (t, z)
    have sw (j) : ContDiff ℝ ∞ (w j) := (sv j).comp (contDiff_id.prodMk contDiff_const)
    have sb (j) : ContDiff ℝ ∞ (b j) := (sh j k).comp (contDiff_id.prodMk contDiff_const)
    have eq : (fun t ↦ ∑ j, w j t * b j t) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ t ^ k * M.coeff k (y k) z) := by
      filter_upwards [hT] with t ht
      obtain ⟨a, c⟩ := (data ht (interior_subset hz)).1
      exact (a k hk).symm.trans (c k)
    have e := eq.iteratedDeriv_eq q
    rw [iteratedDeriv_fun_sum (f := fun j t ↦ w j t * b j t)
      (fun j _ ↦ ((sw j).mul (sb j)).contDiffAt.of_le (by simp)),
      iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero] at e
    rw [← e]
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦
      (leading (sw j) (sb j) (vanish q z hz layer j)).symm
  refine ⟨f, ?_, fun k hk hkm ↦ ?_⟩
  · rw [eval q hq, ite_eq_left rfl]
    exact mul_ne_zero (by positivity) (M.coeff_ne q _ _ (htest q) layer)
  · rw [eval k hkm, ite_eq_right hk.ne, Nat.cast_zero, zero_mul]

/-- Choose one product neighborhood before choosing any of the fiber samples. -/
theorem Model.no_frame (M : Model) (u v : Fin N → Plane → ℝ) (h : Fin N → Space → ℝ)
    (su : ∀ j, ContDiff ℝ ∞ (u j)) (sv : ∀ j, ContDiff ℝ ∞ (v j))
    (sh : ∀ j, ContDiff ℝ ∞ (h j))
    (rel : ∀ᶠ p in 𝓝 (0 : Plane), ∀ j, (M.row p).1 * u j p = (M.row p).2 * v j p)
    (span : ∀ᶠ x in 𝓝 (0 : Space), (M.col x).2 = ∑ j, v j x.1 * h j x) : False := by
  rw [show (0 : Space) = (0, 0) from rfl, nhds_prod_eq] at span
  obtain ⟨P, hP, Y, hY, both⟩ := eventually_prod_iff.mp span
  obtain ⟨y, hy, ht, hs⟩ := M.samples hY
  exact Nat.not_succ_le_self N (M.lower_bound (N + 1) y ht hs u v
    (fun j k p ↦ h j (p, y k)) su sv
    (fun j _ ↦ (sh j).comp (contDiff_id.prodMk contDiff_const)) rel
    (hP.mono fun _ hp k _ ↦ both hp (hy k)))

end Submersion.Planar
