module

public import Submersion.Interval.Fractions.Endpoints

/-!
# Divided-difference estimates for a closed window

The secant center is allowed to be an endpoint. Differentiate at interior
points and pass the same bound to the endpoints by continuity of each jet.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {a z x t B : ℝ} {j n : ℕ}

theorem inside (hz : z ∈ window a) (hx : x ∈ window a) (ht : t ∈ Icc 0 1) :
    (x-z)*t+z ∈ window a := by
  rw [add_comm, mul_comm]
  exact (convex_Icc (-a) a).add_smul_sub_mem hz hx ht

theorem secant_int (b : Bound (window a) n f B) (hz : z ∈ window a) (j : ℕ)
    (hx : x ∈ window a) : IntegrableOn (secant z f j x) (Ioc 0 1) := by
  have co : ContinuousOn (secant z f j x) (Icc 0 1) := by
    refine (continuousOn_id.pow j).smul ?_
    have s : ContinuousOn (iteratedDeriv (j+1) f) (window a) :=
      fun y hy ↦ (jet_smooth (b.smooth y hy) _).continuousAt.continuousWithinAt
    exact s.comp (f := fun t ↦ (x-z)*t+z) (by fun_prop) (fun _ ht ↦ inside hz hx ht)
  exact co.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem secant_le (b : Bound (window a) n f B) (hz : z ∈ window a)
    (hj : j+1 ≤ n) (hx : x ∈ window a) (ht : t ∈ Ioc 0 1) : ‖secant z f j x t‖ ≤ B := by
  rw [secant, norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
    (b.jets.2 _ (inside hz hx (Ioc_subset_Icc_self ht)) _ hj)

theorem secant_next (b : Bound (window a) n f B) (hz : z ∈ window a) (j : ℕ)
    (hx : x ∈ window a) (ht : t ∈ Ioc 0 1) :
    HasDerivAt (fun y ↦ secant z f j y t) (secant z f (j+1) x t) x := by
  have sm := jet_smooth (b.smooth _ (inside hz hx (Ioc_subset_Icc_self ht))) (j+1)
  have dh := (((hasDerivAt_id' x).sub_const z).mul_const t).add_const z
  simpa only [secant, Function.comp_def, Pi.smul_def, one_mul, smul_smul,
    ← pow_succ, ← iteratedDeriv_succ] using
    (((sm.differentiableAt (by simp)).hasDerivAt.scomp x dh).const_smul (t^j))

theorem interior_jet (b : Bound (window a) n f B) (hz : z ∈ window a)
    (hj : j+1 ≤ n) (hx : x ∈ box a) :
    iteratedDeriv j (divided z f) x = ∫ t in Ioc (0:ℝ) 1, secant z f j x t := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    have eq : iteratedDeriv j (divided z f) =ᶠ[𝓝 x]
        fun y ↦ ∫ t in Ioc (0:ℝ) 1, secant z f j y t :=
      (isOpen_Ioo.eventually_mem hx).mono fun _ h ↦ ih (by omega) h
    rw [iteratedDeriv_succ, eq.deriv_eq]
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      (F := secant z f j) (F' := secant z f (j+1)) (isOpen_Ioo.mem_nhds hx)
      ((isOpen_Ioo.eventually_mem hx).mono fun _ h ↦
        (secant_int b hz j (Ioo_subset_Icc_self h)).aestronglyMeasurable)
      (secant_int b hz j (Ioo_subset_Icc_self hx))
      (secant_int b hz (j+1) (Ioo_subset_Icc_self hx)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht _ hy ↦
        secant_le b hz hj (Ioo_subset_Icc_self hy) ht)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht _ hy ↦
        secant_next b hz j (Ioo_subset_Icc_self hy) ht)).2.deriv

theorem divided_bound (ha : 0 < a) (hz : z ∈ window a) (b : Bound (window a) (n+1) f B) :
    Bound (window a) n (divided z f) B := by
  have sm {y} := closed_division_smooth ha hz b.smooth (x := y)
  refine ⟨fun _ hy ↦ sm hy, b.jets.1, ?_⟩
  intro y hy j hj
  have cl : y ∈ closure (box a) := by rwa [box, closure_Ioo (by linarith)]
  have := mem_closure_iff_nhdsWithin_neBot.mp cl
  apply le_of_tendsto ((jet_smooth (sm hy) j).continuousAt.norm.continuousWithinAt
    (s := box a))
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [interior_jet b hz (Nat.succ_le_succ hj) hx]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (fun _ ht ↦ secant_le b hz (Nat.succ_le_succ hj) (Ioo_subset_Icc_self hx) ht)).trans_eq ?_
  rw [Real.volume_real_Ioc]
  norm_num

theorem identity [CompleteSpace V] (ha : 0 < a) (hz : z ∈ window a)
    (b : Bound (window a) n f B) (hx : x ∈ window a) :
    f x - f z = (x-z) • divided z f x :=
  (closed_identity ha hz b.smooth hx).self_of_nhds

theorem value (b : Bound (window a) n f B) (hx : x ∈ window a) : ‖f x‖ ≤ B := by
  simpa using b.jets.2 x hx 0 (Nat.zero_le _)

end Submersion.Interval.Fractions
