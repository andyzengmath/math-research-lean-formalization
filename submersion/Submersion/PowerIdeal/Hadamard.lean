module

public import Submersion.PowerIdeal.Jets

/-!
# Division into three coordinate powers

A word of length 3N−2 uses some coordinate at least N times. Apply
radial division successively until its coefficients are multiplied by
such words. At a flat zero all final coefficients remain flat.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal

def displacement (p : Space) (i : Fin 3) : Ring := ⟨coord p i, coord_smooth p i⟩

def partialAverage (p : Space) (f : Ring) (i : Fin 3) : Ring :=
  ⟨average p 0 (diff i f.val), average_smooth p (diff_smooth (reg f) i) 0⟩

theorem hadamard_ring {p : Space} {f : Ring} (h : f.val p = 0) :
    f = ∑ i, displacement p i * partialAverage p f i := by
  apply Subtype.ext
  funext x
  rw [eval_sum]
  exact (sub_zero _).symm.trans (h ▸ hadamard p (reg f) x)

theorem repeated (w : List (Fin 3)) (N : ℕ) (h : 3*N-2 ≤ w.length) :
    ∃ i, N ≤ w.count i := by
  have total : w.count 0 + w.count 1 + w.count 2 = w.length := by
    clear h
    induction w with
    | nil => rfl
    | cons j w ih =>
      fin_cases j <;> simp <;> omega
  by_contra! bad
  have a := bad 0
  have b := bad 1
  have c := bad 2
  omega

theorem power_dvd (p : Space) (i : Fin 3) (w : List (Fin 3)) :
    displacement p i ^ w.count i ∣ (w.map (displacement p)).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases e : j = i
    · subst j
      rw [List.count_cons_self, pow_succ']
      exact mul_dvd_mul (dvd_refl _) ih
    · rw [List.count_cons_of_ne e]
      exact dvd_mul_of_dvd_right ih _

variable {N k : ℕ} {p : Space} {f : Ring}

private theorem divide_words (zero : Vanish p k f) (g : Ring)
    (hit : ∀ w : List (Fin 3), w.length = k →
      ∃ i, displacement p i ^ N ∣ g * (w.map (displacement p)).prod) :
    ∃ u : Fin 3 → Ring, g * f = (∑ i, displacement p i ^ N * u i) ∧
      (Flat p f → ∀ i, Flat p (u i)) := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨i, h⟩ := hit [] rfl
    rw [List.map_nil, List.prod_nil, mul_one] at h
    obtain ⟨v, rfl⟩ := h
    refine ⟨fun j ↦ if j = i then f*v else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [ite_true]
        ring
      · intro j _ ne
        simp [ne]
    · intro hf j
      change Flat p (if j = i then f * v else 0)
      split
      · exact hf.mul v
      · exact flat_zero p
  | succ k ih =>
    have step (i : Fin 3) : Vanish p k (partialAverage p f i) :=
      fun w hw ↦ drop_jet p (reg f) i w
        (zero (i :: w) (by rw [List.length_cons]; omega))
    have rem (i : Fin 3) (w : List (Fin 3)) (hw : w.length = k) :
        ∃ j, displacement p j ^ N ∣ g * displacement p i * (w.map (displacement p)).prod := by
      rw [mul_assoc]
      exact hit (i :: w) (by rw [List.length_cons, hw])
    choose u eq flat using fun i ↦ ih (step i) (g * displacement p i) (rem i)
    refine ⟨fun j ↦ ∑ i, u i j, ?_, ?_⟩
    · have h0 : f.val p = 0 := zero [] (by simp)
      rw [hadamard_ring h0, Finset.mul_sum]
      simp_rw [← mul_assoc g, eq, Finset.mul_sum]
      exact Finset.sum_comm
    · intro hf j
      exact Flat.sum_three fun i ↦ flat i (fun w ↦ drop_jet p (reg f) i w (hf _)) j

theorem divide_powers (h : Vanish p (3*N-2) f) :
    ∃ u : Fin 3 → Ring, f = (∑ i, displacement p i ^ N * u i) ∧
      (Flat p f → ∀ i, Flat p (u i)) := by
  have hit (w : List (Fin 3)) (hw : w.length = 3*N-2) :
      ∃ i, displacement p i ^ N ∣ (1:Ring) * (w.map (displacement p)).prod := by
    obtain ⟨i, hi⟩ := repeated w N hw.ge
    rw [one_mul]
    exact ⟨i, (pow_dvd_pow (displacement p i) hi).trans (power_dvd p i w)⟩
  simpa only [one_mul] using divide_words h 1 hit

theorem flat_division (hp : Flat p f) (N : ℕ) :
    ∃ u : Fin 3 → Ring, f = (∑ i, displacement p i ^ N * u i) ∧ ∀ i, Flat p (u i) := by
  obtain ⟨u, eq, h⟩ := divide_powers (N := N) (f := f) (p := p) (fun w _ ↦ hp w)
  exact ⟨u, eq, h hp⟩

theorem jet_kernel_mem {n : ℕ} (zero : Vanish (center n) (3 * order n - 2) f) :
    germ (𝓝 (center n)) f ∈ localIdeal n := by
  obtain ⟨u, eq, _⟩ := divide_powers zero
  rw [eq, map_sum]
  refine (localIdeal n).sum_mem fun i _ ↦ ?_
  have step : displacement (center n) i ^ order n = model n i.castSucc := by
    apply Subtype.ext
    funext x
    change coord _ _ x ^ _ = form n x i.castSucc ^ _
    rw [form_coord]
  rw [map_mul, step]
  exact (localIdeal n).mul_mem_right _ (generator _ i.castSucc).property

theorem flat_mem (h : ∀ n, Flat (center n) f) : f ∈ ideal :=
  local_characterization.mpr fun n ↦ jet_kernel_mem fun w _ ↦ h n w

end Submersion.PowerIdeal
