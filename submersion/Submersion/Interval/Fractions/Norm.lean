module

public import Submersion.Interval.Fractions.Clearing

/-!
# The maximum Frobenius norm of the finite jet

All derivative orders use ordinary real derivatives. Nonnegative upper
bounds include the order-zero term and the empty matrix.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a A : ℝ} {m b q D : ℕ} {M : ℝ → Mat b q}

def fullNorm (a : ℝ) (m : ℕ) (M : ℝ → Mat b q) :=
  sInf {B | JetBound frobenius M (window a) m B}

theorem fullNorm_le (h : JetBound frobenius M (window a) m A) : fullNorm a m M ≤ A :=
  csInf_le (s := {B | JetBound frobenius M (window a) m B})
    ⟨0, fun _ h ↦ h.1⟩ h

theorem jet_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ} {f : ℝ → V} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv n f) x := by
  induction n generalizing f with
  | zero => simpa using h
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (h.derivWithin (by simp))

theorem continuous_frob : Continuous (frobenius (d := b) (n := q)) := by
  unfold frobenius
  fun_prop

theorem fullNorm_peak (ha : 0 < a) (h : Entries a D M) (m : ℕ) :
    JetBound frobenius M (window a) m (fullNorm a m M) ∧
      ∃ x ∈ window a, ∃ j ≤ m, fullNorm a m M = frobenius (iteratedDeriv j M x) := by
  obtain ⟨i, x, hx, top⟩ := peak ha
    (f := fun j : Fin (m+1) ↦ fun t ↦ frobenius (iteratedDeriv j.val M t))
    (fun j y hy ↦ (continuous_frob.continuousAt.comp
      (jet_smooth (h.smooth y hy) _).continuousAt).continuousWithinAt)
  let B := frobenius (iteratedDeriv i.val M x)
  have good : JetBound frobenius M (window a) m B :=
    ⟨Real.sqrt_nonneg _, fun y hy j hj ↦ top ⟨j, by omega⟩ y hy⟩
  have least : IsLeast {A | JetBound frobenius M (window a) m A} B :=
    ⟨good, fun _ w ↦ w.2 x hx i.val (by omega)⟩
  have eq : fullNorm a m M = B := least.csInf_eq
  exact ⟨eq.symm ▸ good, x, hx, i.val, by omega, eq⟩

theorem fullNorm_bound (ha : 0 < a) (h : Entries a D M) (m : ℕ) :
    Bound (window a) m M (fullNorm a m M) := by
  have b := (fullNorm_peak ha h m).1
  exact ⟨h.smooth, b.1, fun x hx j hj ↦ (norm_le_frob _).trans (b.2 x hx j hj)⟩

theorem bound_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : Bound (window a) m f A) {c : ℝ} (hc : 0 ≤ c) :
    Bound (window a) m (fun t ↦ c • f t) (c*A) := by
  refine ⟨fun x hx ↦ (h.smooth x hx).const_smul c, mul_nonneg hc h.jets.1, ?_⟩
  intro x hx j hj
  change ‖iteratedDeriv j (c • f) x‖ ≤ c * A
  rw [iteratedDeriv_const_smul ((h.smooth x hx).of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h.jets.2 x hx j hj) hc

end Submersion.Interval.Fractions
