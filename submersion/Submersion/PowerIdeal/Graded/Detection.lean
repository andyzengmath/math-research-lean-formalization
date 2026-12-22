module

public import Submersion.PowerIdeal.Graded.Syzygies

/-!
# The first possible jet of a fourth component

Every lower term must vanish by the low-degree injectivity result.
Consequently smooth coefficients act on the detected term just by
their values at the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

theorem counts_degree (w : List (Fin 3)) : (counts w).degree = w.length := by
  have h := (perm_letters w).length_eq
  simpa only [letters, List.length_append, List.length_replicate, Exponent.degree] using h.symm

theorem letters_length (t : Exponent) : (letters t).length = t.degree := by
  simp only [letters, List.length_append, List.length_replicate, Exponent.degree]

theorem jet_product (p : Space) (w : List (Fin 3)) (f g : Ring)
    (zero : Vanish p w.length f) : jet w (f*g).val p = g.val p * jet w f.val p := by
  induction w generalizing f g with
  | nil => exact mul_comm _ _
  | cons i w ih =>
    have a : Vanish p w.length f := fun u h ↦ zero u (by simp only [List.length_cons]; omega)
    have b : Vanish p w.length (D i f) := fun u h ↦ zero (i :: u)
      (by simp only [List.length_cons]; omega)
    change jet w (D i (f*g)).val p = _
    rw [D_mul, jet_add, ih f _ a, zero w (by simp), mul_zero, zero_add, mul_comm g,
      ih _ _ b]
    rfl

theorem taylor_product {p : Space} {d : ℕ} {f : Ring} (h : Vanish p d f) (g : Ring)
    (t : Exponent) (e : t.degree = d) :
    taylor p (f*g) t = g.val p * taylor p f t := by
  rw [taylor, taylor, jet_product _ _ _ _ (by rwa [letters_length, e]), mul_div_assoc]

def liftAt (n : ℕ) (f : Fin 4 → Ring) : Prop :=
  ∑ i, localRow n i * germ (𝓝 (center n)) (f i) = 0

theorem killed (n : ℕ) (f : Fin 4 → Ring) (h : liftAt n f) :
    ∀ t, Inside (order n) t →
      times (order n) (taylor (center n) (f (Fin.last 3))) t = 0 := by
  have e : germ (𝓝 (center n)) (∑ i, model n i * f i) = germ _ 0 := by
    rw [map_sum, map_zero]
    simp_rw [map_mul]
    exact h
  have eq := taylor_germ e
  rw [Fin.sum_univ_castSucc, taylor_zero, taylor_add, model_last, total_times, taylor_sum] at eq
  intro t ht
  have val := congrFun eq t
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, zero_add] at val
  · exact val
  · intro i _
    rw [model_coord]
    exact pure_power _ _ _ _ _ ht

theorem no_lower_jets (n : ℕ) (f : Fin 4 → Ring) (h : liftAt n f) :
    Vanish (center n) (order n - 1) (f (Fin.last 3)) := by
  intro w hw
  let N := order n
  let t := counts w
  have deg : t.degree = w.length := counts_degree _
  have le : w.length < N - 1 := hw
  have mem : Inside N t := by
    unfold Inside
    unfold Exponent.degree at deg
    omega
  apply jet_of_zero
  have small : 2 * w.length + N ≤ 3 * (N-1) := by omega
  have z : Zero N (w.length + N) (times N (taylor (center n) (f (Fin.last 3)))) :=
    fun u hu _ ↦ killed n f h u hu
  exact injective_degree N _ N _ small z t mem deg

def detect (n : ℕ) (f : Ring) : Piece (order n) (order n - 1) :=
  readPiece _ _ (taylor (center n) f)

theorem detect_kernel (n : ℕ) (f : Fin 4 → Ring) (h : liftAt n f) :
    lefschetz (order n) (order n - 1) (order n) (detect n (f (Fin.last 3))) = 0 := by
  rw [detect, lefschetz_read]
  exact funext fun m ↦ killed n f h m.t m.inside

theorem detect_polynomial (n : ℕ) (v : Piece (order n) (order n-1)) :
    detect n (polynomial (center n) v) = v := by
  rw [detect, polynomial_coeff, read_extend]

theorem detect_product (n : ℕ) (f : Fin 4 → Ring) (h : liftAt n f) (g : Ring) :
    detect n (f (Fin.last 3) * g) = g.val (center n) • detect n (f (Fin.last 3)) :=
  funext fun m ↦ taylor_product (no_lower_jets n f h) g m.t m.deg

theorem detect_sum {ι : Type} [Fintype ι] (n : ℕ) (f : ι → Ring) :
    detect n (∑ i, f i) = ∑ i, detect n (f i) := by
  funext m
  simp only [detect, readPiece, taylor_sum, Finset.sum_apply]

end Submersion.PowerIdeal.Graded
