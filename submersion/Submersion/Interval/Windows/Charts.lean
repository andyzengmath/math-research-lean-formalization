module

public import Submersion.Interval.Windows.Scale

/-!
# Rescaling a finite-type solution at a fixed center

Differentiate only the affine maps for an individual chart. The
dependence of the scale on its center needs no differentiability.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set ℝ} {x A K R δ : ℝ}

theorem affine_jet {f : ℝ → V} (o : IsOpen U) (s : ContDiffOn ℝ ∞ f U)
    (g : ℝ → ℝ) (c : ℝ) (d : ∀ t, HasDerivAt g c t)
    (i : ℕ) {t} (ht : g t ∈ U) :
    iteratedDeriv i (f ∘ g) t = c^i • iteratedDeriv i f (g t) := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have eq : iteratedDeriv i (f ∘ g) =ᶠ[𝓝 t] fun u ↦ c^i • iteratedDeriv i f (g u) :=
      ((d t).continuousAt.eventually (o.eventually_mem ht)).mono fun _ h ↦ ih h
    have e := ((Factorization.smooth_jet o s i).contDiffAt
      (o.mem_nhds ht)).differentiableAt (by simp)
    rw [iteratedDeriv_succ, eq.deriv_eq, iteratedDeriv_succ]
    simpa only [Function.comp_def, Pi.smul_def, smul_smul, pow_succ] using
      ((e.hasDerivAt.scomp t (d t)).const_smul (c^i)).deriv

def zoom (x R A : ℝ) (X : ℝ → V) (t : ℝ) := A⁻¹ • X (x + R*t)

theorem zoom_jet {X : ℝ → V} (o : IsOpen U) (s : ContDiffOn ℝ ∞ X U) (A : ℝ)
    (i : ℕ) {t} (ht : x + R*t ∈ U) :
    iteratedDeriv i (zoom x R A X) t = A⁻¹ • R^i • iteratedDeriv i X (x + R*t) := by
  let g (t : ℝ) := x + R*t
  have dg (t) : HasDerivAt g R t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul R).const_add x)
  have reg : ContDiffAt ℝ i (X ∘ g) t :=
    ((s.contDiffAt (o.mem_nhds ht)).of_le (by simp)).comp t (by unfold g; fun_prop)
  change iteratedDeriv i (A⁻¹ • (X ∘ g)) t = _
  rw [iteratedDeriv_const_smul reg, affine_jet o s g R dg i ht]

theorem pair_at {f : ℝ → V} {g : ℝ → W}
    (s : ContDiffAt ℝ ∞ f x) (t : ContDiffAt ℝ ∞ g x) (i : ℕ) :
    iteratedDeriv i (fun y ↦ (f y, g y)) x =
      (iteratedDeriv i f x, iteratedDeriv i g x) :=
  Prod.ext (linear_jet (ContinuousLinearMap.fst ℝ V W) (s.prodMk t) i).symm
    (linear_jet (ContinuousLinearMap.snd ℝ V W) (s.prodMk t) i).symm

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {d r n m : ℕ} {X : ℝ → Rows H d} {F : ℝ → Pair H d n}

structure Good (X : ℝ → Rows H d) (F : ℝ → Pair H d n) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ F x
  rep : Represents (X x) (F x)

def Control (m M : ℕ) (K R : ℝ) (F : ℝ → V) (x : ℝ) : Prop :=
  ∀ i ≤ m, ‖iteratedDeriv i F x‖ ≤ K*R^(M-i)

theorem from_pair {C : ℝ → Mat d n} {L : ℝ → Rows H n} {u v : ℝ}
    (fr : ImageFrame (box δ) X C L)
    (a : JetBound frobenius C (box δ) m u) (b : JetBound hsNorm L (box δ) m v)
    (k : u+v ≤ K) : Bound (box δ) m (fun t ↦ (C t, L t)) K := by
  have s (t) (ht : t ∈ box δ) := fr.left.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have l (t) (ht : t ∈ box δ) := fr.right.contDiffAt (isOpen_Ioo.mem_nhds ht)
  refine ⟨fun t ht ↦ (s t ht).prodMk (l t ht), (add_nonneg a.1 b.1).trans k, ?_⟩
  intro t ht i hi
  rw [pair_at (s t ht) (l t ht), Prod.norm_def]
  exact max_le ((norm_le_frob _).trans ((a.2 t ht i hi).trans (by linarith [b.1])))
    ((norm_le_hs _).trans ((b.2 t ht i hi).trans (by linarith [a.1])))

def restore (x R A : ℝ) (F : ℝ → V) (t : ℝ) := √A • F ((t-x)/R)

theorem restored_jet (b : Bound (box δ) m F K) (p : 0 < R) (a : 0 < A)
    {t : ℝ} (ht : (t-x)/R ∈ box δ) (i) (hi : i ≤ m) :
    ‖iteratedDeriv i (restore x R A F) t‖ ≤ √A * (R⁻¹)^i * K := by
  let g (t : ℝ) := (t-x)/R
  have dg (t) : HasDerivAt g R⁻¹ t := by
    simpa only [one_div] using (((hasDerivAt_id' t).sub_const x).div_const R)
  have reg : ContDiffAt ℝ i (F ∘ g) t :=
    ((b.smooth _ ht).of_le (by simp)).comp t (by unfold g; fun_prop)
  change ‖iteratedDeriv i (√A • (F ∘ g)) t‖ ≤ _
  rw [iteratedDeriv_const_smul reg, affine_jet isOpen_Ioo b.on g _ dg i ht,
    norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.jets.2 _ ht _ hi) (by positivity)

theorem restored_good (a : 0 < A) (p : 0 < R)
    (b : Bound (box δ) m F K) (valid : ∀ t ∈ box δ, Represents (zoom x R A X t) (F t))
    {t} (ht : (t-x)/R ∈ box δ) : Good X (restore x R A F) t := by
  have e : zoom x R A X ((t-x)/R) = A⁻¹ • X t := by
    rw [zoom, mul_div_cancel₀ _ p.ne', add_sub_cancel]
  have rep := valid _ ht
  rw [e] at rep
  refine ⟨((b.smooth _ ht).comp t (f := fun t ↦ (t-x)/R)
    (by fun_prop)).const_smul _, ?_, ?_⟩
  · intro w i
    rw [restore, apply_scaled, ← rep.product, Real.sq_sqrt a.le]
    exact (mul_inv_cancel_left₀ a.ne' _).symm
  · intro j
    obtain ⟨w, hw⟩ := rep.image j
    refine ⟨√A • A⁻¹ • w, fun i ↦ ?_⟩
    change √A • (F ((t-x)/R)).1 i j = _
    rw [hw, map_smul, map_smul]
    rfl

theorem restore_chart (a : 0 < A) (p : 0 < R)
    {C : ℝ → Mat d n} {L : ℝ → Rows H n} {u v : ℝ}
    (fr : ImageFrame (box δ) (zoom x R A X) C L)
    (b : JetBound frobenius C (box δ) m u) (c : JetBound hsNorm L (box δ) m v)
    (k : u+v ≤ K) :
    ∃ G : ℝ → Pair H d n, ∀ y, dist y x < δ*R → Good X G y ∧
      ∀ i ≤ m, ‖iteratedDeriv i G y‖ ≤ √A * (R⁻¹)^i * K := by
  have h := from_pair fr b c k
  refine ⟨restore x R A (fun t ↦ (C t, L t)), ?_⟩
  intro y hy
  have ht : (y-x)/R ∈ box δ := by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos p, div_lt_iff₀ p, ← Real.dist_eq]
    exact hy
  exact ⟨restored_good a p h (fun _ h ↦ ⟨fr.product _ h, fr.image _ h⟩) ht,
    restored_jet h p a ht⟩

end Submersion.Interval.Windows
