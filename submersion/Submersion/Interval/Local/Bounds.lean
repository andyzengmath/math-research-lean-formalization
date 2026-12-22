module

public import Submersion.Interval.Assembly

/-!
# Finite jet estimates in fixed coordinates

The product norm allows row, entry and evaluation estimates with
constant one. The dimensions enter only when returning to Hilbert–Schmidt
and Frobenius norms.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

open Assembly

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {I J : Set ℝ} {n m : ℕ}
  {f g : ℝ → V} {A B : ℝ}

structure Bound (I : Set ℝ) (n : ℕ) (f : ℝ → V) (B : ℝ) : Prop where
  smooth : ∀ x ∈ I, ContDiffAt ℝ ∞ f x
  jets : JetBound norm f I n B

theorem Bound.on (b : Bound I n f B) : ContDiffOn ℝ ∞ f I :=
  fun x hx ↦ (b.smooth x hx).contDiffWithinAt

theorem Bound.restrict (b : Bound I n f B) (s : J ⊆ I) : Bound J n f B :=
  ⟨fun x hx ↦ b.smooth x (s hx), b.jets.1, fun x hx ↦ b.jets.2 x (s hx)⟩

theorem Bound.lower (b : Bound I n f B) (le : m ≤ n) : Bound I m f B :=
  ⟨b.smooth, b.jets.1, fun x hx j hj ↦ b.jets.2 x hx j (hj.trans le)⟩

theorem Bound.weaken (b : Bound I n f A) (le : A ≤ B) : Bound I n f B :=
  ⟨b.smooth, b.jets.1.trans le, fun x hx j hj ↦ (b.jets.2 x hx j hj).trans le⟩

theorem Bound.zero (p : 0 ≤ B) : Bound I n (fun _ ↦ (0 : V)) B :=
  ⟨fun _ _ ↦ contDiffAt_const, p, fun _ _ _ _ ↦ by simpa using p⟩

theorem Bound.deriv_bound (b : Bound I (n+1) f B) : Bound I n (deriv f) B := by
  refine ⟨fun x hx ↦ (b.smooth x hx).derivWithin (by simp), b.jets.1, ?_⟩
  intro x hx j hj
  rw [← iteratedDeriv_succ']
  exact b.jets.2 x hx _ (Nat.succ_le_succ hj)

theorem Bound.sub (a : Bound I n f A) (b : Bound I n g B) :
    Bound I n (fun x ↦ f x - g x) (A+B) := by
  refine ⟨fun x h ↦ (a.smooth x h).sub (b.smooth x h), add_nonneg a.jets.1 b.jets.1, ?_⟩
  intro x h j hj
  rw [iteratedDeriv_fun_sub ((a.smooth x h).of_le (by simp)) ((b.smooth x h).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (a.jets.2 x h j hj) (b.jets.2 x h j hj))

theorem Bound.smul {u : ℝ → ℝ} (a : Bound I n u A) (b : Bound I n f B) :
    Bound I n (fun x ↦ u x • f x) (2^n*A*B) := by
  have p := a.jets.1
  have q := b.jets.1
  refine ⟨fun x h ↦ (a.smooth x h).smul (b.smooth x h), by positivity, ?_⟩
  intro x h j hj
  have w := weighted_smul (n := j) (A := A) (B := B) zero_lt_one
    ((a.smooth x h).of_le (by simp)) ((b.smooth x h).of_le (by simp))
    (fun i l ↦ by simpa using a.jets.2 x h i (l.trans hj))
    (fun i l ↦ by simpa using b.jets.2 x h i (l.trans hj))
  rw [one_pow, mul_one] at w
  exact w.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) p) q)

theorem linear_jet (L : V →L[ℝ] W) {x : ℝ} (s : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    iteratedDeriv j (L ∘ f) x = L (iteratedDeriv j f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left s (by simp),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem Bound.linear (b : Bound I n f B) (L : V →L[ℝ] W) (c : ∀ v, ‖L v‖ ≤ ‖v‖) :
    Bound I n (L ∘ f) B := by
  refine ⟨fun x hx ↦ L.contDiff.contDiffAt.comp x (b.smooth x hx), b.jets.1, ?_⟩
  intro x hx j hj
  rw [linear_jet L (b.smooth x hx)]
  exact (c _).trans (b.jets.2 x hx j hj)

variable {ι : Type} [Fintype ι] {F : ℝ → ι → V}

theorem Bound.coord (b : Bound I n F B) (i : ι) :
    Bound I n (fun x ↦ F x i) B :=
  b.linear (ContinuousLinearMap.proj i) fun v ↦ norm_le_pi_norm v i

theorem Bound.pi (p : 0 ≤ B) (b : ∀ i, Bound I n (fun x ↦ F x i) B) : Bound I n F B := by
  have sm (x) (hx : x ∈ I) : ContDiffAt ℝ ∞ F x :=
    contDiffAt_pi.mpr (fun i ↦ (b i).smooth x hx)
  refine ⟨sm, p, fun x hx j hj ↦ (pi_norm_le_iff_of_nonneg p).mpr fun i ↦ ?_⟩
  change ‖(ContinuousLinearMap.proj (R := ℝ) i) (iteratedDeriv j F x)‖ ≤ B
  rw [← linear_jet _ (sm x hx)]
  exact (b i).jets.2 x hx j hj

variable {d r : ℕ} {X : ℝ → Rows V d} {C : ℝ → Mat d r}

theorem norm_le_hs (Y : Rows V d) : ‖Y‖ ≤ hsNorm Y := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ hsNorm Y from Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j ↦ ‖Y j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem norm_le_frob (Y : Mat d r) : ‖Y‖ ≤ frobenius Y := by
  have p : 0 ≤ frobenius Y := Real.sqrt_nonneg _
  refine (pi_norm_le_iff_of_nonneg p).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg p).mpr fun j ↦ ?_
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact (Finset.single_le_sum (f := fun k ↦ Y i k ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l ↦ ∑ k, Y l k ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem Bound.hs (b : Bound I n X B) : JetBound hsNorm X I n (√(d:ℝ)*B) :=
  ⟨mul_nonneg (Real.sqrt_nonneg _) b.jets.1,
    fun x hx j hj ↦ hs_bound b.jets.1 (b.jets.2 x hx j hj)⟩

theorem Bound.frob (b : Bound I n C B) : JetBound frobenius C I n (√((d:ℝ)*r)*B) :=
  ⟨mul_nonneg (Real.sqrt_nonneg _) b.jets.1,
    fun x hx j hj ↦ frobenius_bound b.jets.1 (b.jets.2 x hx j hj)⟩

theorem Bound.eval {u : ℝ → V →L[ℝ] ℝ} (b : Bound I n u B) {w : V} (l : ‖w‖ ≤ 1) :
    Bound I n (fun t ↦ u t w) B :=
  b.linear (ContinuousLinearMap.apply ℝ ℝ w) fun v ↦ (v.le_opNorm w).trans
    (mul_le_of_le_one_right (norm_nonneg _) l)

end Submersion.Interval.Local
