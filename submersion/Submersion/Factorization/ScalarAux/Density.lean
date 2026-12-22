module

public import Submersion.Factorization.ScalarAux.Collar

/-!
# Exact norm density through finite-order zeros

The complex plane represents the two real components. The common
bound for the derivative errors also controls the sum of their
suprema. All orders, including zero, are allowed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {m : ℕ} {v : ℝ → ℂ} {K U : Set ℝ} {ε : ℝ} {f : ℝ → ℝ}

theorem compact_density (k : IsCompact K) (sv : ContDiff ℝ m v)
    (s : ContDiff ℝ ∞ (mass v)) (c : HasCompactSupport (mass v))
    (off : ∀ z ∈ K, ¬ FlatAt (mass v) z) (p : 0 < ε) :
    ∃ w, (∀ x, ‖w x‖ = ‖v x‖) ∧ (∀ z ∈ K, ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ w x) ∧
      ∀ z ∈ K, Close m ε v w z := by
  obtain ⟨u, cu, good⟩ := surgery sv s c (isolated_zeros s c k off)
    (fun z hz ↦ off _ hz.1) (half_pos p)
  have eq : mass u = mass v := funext fun t ↦ congrArg (· ^ 2) (cu t).size
  have su : ContDiff ℝ m u := contDiff_iff_contDiffAt.mpr (fun x ↦ (cu x).reg)
  have fixed (z) (hz : z ∈ K) (h : mass u z = 0) := good _ ⟨hz, eq ▸ h⟩
  obtain ⟨w, size, sm, cw⟩ := smooth_parameter k su (by rwa [eq]) fixed (half_pos p)
  exact ⟨w, fun t ↦ (size t).trans (cu t).size, sm, fun z hz ↦ (cu z).trans (cw z hz)⟩

theorem localize (k : IsCompact K) (op : IsOpen U) (inc : K ⊆ U)
    (s : ContDiffOn ℝ ∞ f U) (sv : ContDiffOn ℝ m v U)
    (eq : ∀ x ∈ U, ‖v x‖^2 = f x) :
    ∃ u : ℝ → ℂ, ContDiff ℝ m u ∧ ContDiff ℝ ∞ (mass u) ∧ HasCompactSupport (mass u) ∧
      ∀ z ∈ K, u =ᶠ[𝓝 z] v ∧ mass u =ᶠ[𝓝 z] f := by
  obtain ⟨φ, a⟩ := cutoff k op inc
  have reg : ContDiff ℝ m (φ • v) :=
    a.mul (by simp) fun _ hx ↦ sv.contDiffAt (op.mem_nhds hx)
  have e : mass (φ • v) = φ • (φ • f) := by
    funext x
    by_cases h : x ∈ U
    · change ‖φ x • v x‖^2 = φ x * (φ x * f x)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, eq _ h, sq, mul_assoc]
    · have z : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (fun hx ↦ h (a.inside hx))).eq_of_nhds
      simp [mass, z]
  have sf := a.mul (u := f) le_rfl fun _ hx ↦ s.contDiffAt (op.mem_nhds hx)
  refine ⟨φ • v, reg, e.symm ▸ a.smooth.smul sf, ?_, ?_⟩
  · rw [e]
    exact a.compact.mul_right
  intro z hz
  rw [e]
  exact ⟨a.same v hz, (a.same _ hz).trans (a.same f hz)⟩

/-- The finite-zero density lemma on any compact subset of the data domain.
Only the zeros on the compact set itself need to have finite order. -/
theorem finite_zero_density (k : IsCompact K) (op : IsOpen U) (inc : K ⊆ U)
    (s : ContDiffOn ℝ ∞ f U) (sv : ContDiffOn ℝ m v U)
    (eq : ∀ x ∈ U, ‖v x‖^2 = f x) (off : ∀ z ∈ K, ¬ FlatAt f z) (p : 0 < ε) :
    ∃ (W : Set ℝ) (w : ℝ → ℂ) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ w W ∧ (∀ x ∈ W, ‖w x‖^2 = f x) ∧ 0 < δ ∧ (m+1 : ℝ)*δ < ε ∧
      ∀ z ∈ K, ∀ j ≤ m, ‖iteratedDeriv j w z - iteratedDeriv j v z‖ ≤ δ := by
  obtain ⟨u, su, d, c, eu⟩ := localize k op inc s sv eq
  have nz (z) (hz : z ∈ K) : ¬ FlatAt (mass u) z :=
    fun h ↦ off _ hz fun j ↦ ((eu _ hz).2.iteratedDeriv_eq j).symm.trans (h j)
  let δ := ε / 2 / (m+1 : ℝ)
  have small : (m+1 : ℝ)*δ < ε := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : (m+1 : ℝ) ≠ 0)]
    exact half_lt_self p
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨w, size, smooth, b⟩ := compact_density k su d c nz pos
  let W := interior {t | t ∈ U ∧ ContDiffAt ℝ ∞ w t ∧ mass u t = f t}
  have inside (x) (hx : x ∈ W) : x ∈ U ∧ ContDiffAt ℝ ∞ w x ∧ mass u x = f x :=
    interior_subset hx
  refine ⟨W, w, δ, isOpen_interior, ?_, fun x hx ↦ (inside x hx).1,
    fun x hx ↦ (inside x hx).2.1.contDiffWithinAt, ?_, pos, small, ?_⟩
  · intro z hz
    exact mem_interior_iff_mem_nhds.mpr ((op.eventually_mem (inc hz)).and
      ((smooth z hz).and (eu z hz).2))
  · intro x hx
    rw [size]
    exact (inside x hx).2.2
  · intro z hz j hj
    rw [← (eu z hz).1.iteratedDeriv_eq]
    exact ((b z hz).error j hj).le

end Submersion.Factorization.ScalarAux
