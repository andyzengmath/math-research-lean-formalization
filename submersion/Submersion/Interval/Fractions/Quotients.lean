module

public import Submersion.Interval.Fractions.Splitting

/-!
# Products, pivot equations and image recovery on the closed interval

For a nonvanishing pivot only the two quotient bounds are analytic
obligations. At a root, a complementary projection onto the right image
recovers the missing columns using the value of the target.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {a K B : ℝ} {D E F b q r s m : ℕ}
  {Z U : ℝ → Mat b r} {Y R : ℝ → Mat r q} {W : ℝ → Mat b q}
  {L T : ℝ → Mat r r} {f : ℝ → ℝ}

theorem Entries.mix_of (z : Entries a D Z) (y : Entries a E Y) :
    Entries a (r*(D+E)) (fun t ↦ mix (Z t) (Y t)) := by
  intro i j
  simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Regular.sum Finset.univ (fun k ↦ (z i k).mul (y k j))

theorem Entries.multiply (p : Regular a E f) (z : Entries a D Z) :
    Entries a (E+D) (fun t ↦ f t • Z t) :=
  fun i j ↦ p.mul (z i j)

theorem cancel_pivot {u : ℝ} (nu : u ≠ 0) {A V : Mat b r} {D E : Mat r r}
    {B S : Mat r q} {X : Mat b q} (de : mix D E = u • eye r)
    (left : mix A D = u • V) (right : mix E B = u • S) (eq : u • X = mix A B) :
    mix V E = A ∧ mix D S = B ∧ X = mix V S := by
  have l : mix V E = A := by
    apply (smul_right_inj nu).mp
    rw [← smul_mix, ← left, mix_assoc, de, mix_smul, mix_eye]
  have h : mix D S = B := by
    apply (smul_right_inj nu).mp
    rw [← mix_smul, ← right, ← mix_assoc, de, smul_mix, eye_mix]
  refine ⟨l, h, (smul_right_inj nu).mp ?_⟩
  rw [eq, ← l, mix_assoc, right, mix_smul]

theorem frame_pivot (ha : 0 < a) (nf : Near a f)
    (z : Entries a D Z) (y : Entries a D Y) (bw : Bound (window a) s W B)
    (l : Entries a E L) (t : Entries a E T) (u : Entries a F U) (reg : Entries a F R)
    (bu : Bound (window a) m U K) (br : Bound (window a) m R K)
    (de : ∀ x ∈ window a, mix (L x) (T x) = f x • eye r)
    (left : ∀ x ∈ window a, mix (Z x) (L x) = f x • U x)
    (right : ∀ x ∈ window a, mix (T x) (Y x) = f x • R x)
    (eq : ∀ x ∈ window a, f x • W x = mix (Z x) (Y x))
    (root : ∀ x ∈ window a, f x = 0 → L x + T x = eye r ∧
      ∀ v : Fin r → ℝ, ∃ w : Fin q → ℝ, mix (L x) v = mix (Y x) w) :
    Frame a m F K Z W := by
  have off (x) (hx : x ∈ window a) (n : x ∉ {x | f x = 0}) :=
    cancel_pivot (show f x ≠ 0 from n) (de x hx) (left x hx) (right x hx) (eq x hx)
  refine ⟨U, R, u, reg, bu, br, fun x hx ↦ ?_⟩
  have e : W x = mix (U x) (R x) :=
    extend_eq ha nf.zeros (fun t ht n ↦ (off t ht n).2.2) hx
      (bw.smooth x hx).continuousAt ((u.mix_of reg).smooth x hx).continuousAt
  refine ⟨e, fun v ↦ ?_⟩
  by_cases n : f x = 0
  · have el : mix (U x) (T x) = Z x :=
      extend_eq ha nf.zeros (fun t ht n ↦ (off t ht n).1) hx
        ((u.mix_of t).smooth x hx).continuousAt (z.smooth x hx).continuousAt
    have er : mix (L x) (R x) = Y x :=
      extend_eq ha nf.zeros (fun t ht n ↦ (off t ht n).2.1) hx
        ((l.mix_of reg).smooth x hx).continuousAt (y.smooth x hx).continuousAt
    obtain ⟨sum, span⟩ := root x hx n
    obtain ⟨w, hw⟩ := span v
    let d := v - mix (R x) w
    have zero : mix (L x) d = 0 := by
      rw [show d = v - mix (R x) w from rfl, mix_sub, ← mix_assoc, er, hw, sub_self]
    have k := congrArg (fun C ↦ mix C d) sum
    simp only [add_mix, zero, zero_add, eye_mix] at k
    refine ⟨d, w, ?_⟩
    rw [← el, e, mix_assoc, mix_assoc, k, ← mix_add, sub_add_cancel]
  exact ⟨(f x)⁻¹ • mix (L x) v, 0, by
    rw [mix_zero, add_zero, mix_smul, ← mix_assoc, left x hx, smul_mix, inv_smul_smul₀ n]⟩

def quotient {n p : ℕ} (f : ℝ → ℝ) (A : ℝ → Mat n p) (x : ℝ) := (f x)⁻¹ • A x

def degreeCost (r D : ℕ) := 2 + r * (D+2)

theorem frame_off (ha : 0 < a) (nf : Near a f) (nz : ∀ x ∈ window a, f x ≠ 0)
    (z : Entries a D Z) (y : Entries a D Y) (bw : Bound (window a) s W B)
    (l : Entries a 2 L) (t : Entries a 2 T)
    (de : ∀ x ∈ window a, mix (L x) (T x) = f x • eye r)
    (eq : ∀ x ∈ window a, f x • W x = mix (Z x) (Y x))
    (left : Bound (window a) m (quotient f (fun x ↦ mix (Z x) (L x))) K)
    (right : Bound (window a) m (quotient f (fun x ↦ mix (T x) (Y x))) K) :
    Frame a m (degreeCost r D) K Z W := by
  have inv : Regular a 2 (fun t ↦ (f t)⁻¹) := by
    obtain ⟨P, d, rfl⟩ := nf.polynomial
    exact regular_inverse d nz
  have rightReg := Entries.multiply inv (t.mix_of y)
  rw [add_comm 2 D] at rightReg
  exact frame_pivot ha nf z y bw l t (Entries.multiply inv (z.mix_of l)) rightReg
    left right de (fun x hx ↦ (smul_inv_smul₀ (nz x hx) _).symm)
    (fun x hx ↦ (smul_inv_smul₀ (nz x hx) _).symm) eq
    (fun x hx n ↦ (nz x hx n).elim)

end Submersion.Interval.Fractions
