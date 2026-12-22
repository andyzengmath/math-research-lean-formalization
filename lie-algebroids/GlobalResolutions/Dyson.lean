module

public import GlobalResolutions.Cylinder
public import GlobalResolutions.Transport
public import GlobalResolutions.TwistedPrism
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

/-!
# Finite time-ordered transport

For a continuous coefficient in the first level of a finite filtration by
closed real submodules, the Dyson series terminates. Its equation follows by
differentiating the nested interval integrals one term at a time. This gives
the positive-degree part of the smooth cohesive cylinder argument in Section 6.
A supplied degree-zero transport then produces the full transport.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Cohesive

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a b t : ℝ} {N K K₀ U U₀ D : ℝ → A}

/-- Time-ordered product with the latest time on the left. -/
def orderedIntegral (N : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | i + 1 => primitive 0 fun z => N z * orderedIntegral N i z

theorem orderedIntegral_succ (N : ℝ → A) (i : ℕ) (t : ℝ) :
    orderedIntegral N (i + 1) t = ∫ z in (0 : ℝ)..t, N z * orderedIntegral N i z := rfl

/-- The signed summand of order `i`. -/
def dysonTerm (N : ℝ → A) (i : ℕ) (t : ℝ) : A := (-1 : ℝ) ^ i • orderedIntegral N i t

/-- Truncate the time-ordered series at the given width, including the identity. -/
def dyson (N : ℝ → A) (width : ℕ) (t : ℝ) : A :=
  ∑ i ∈ Finset.range (width + 1), dysonTerm N i t

@[simp] theorem dysonTerm_zero (N : ℝ → A) (t : ℝ) : dysonTerm N 0 t = 1 := by
  simp [dysonTerm, orderedIntegral]

@[simp] theorem dyson_initial (N : ℝ → A) (width : ℕ) : dyson N width 0 = 1 := by
  rw [dyson, Finset.sum_range_succ']
  simp [dysonTerm, orderedIntegral]

/-- For a smooth coefficient, any invertible transport solving the equation is
smooth in the interval variable. -/
theorem TransportOn.smooth (hU : TransportOn (Icc a b) K U) (hab : a < b)
    (hK : ContDiffOn ℝ ∞ K (Icc a b)) : ContDiffOn ℝ ∞ U (Icc a b) := by
  rw [contDiffOn_infty] at hK ⊢
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hU.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun z hz => (hU.equation z hz).differentiableWithinAt, by simp, ?_⟩
    exact ((hK n).mul ih).neg.congr fun z hz =>
      (hU.equation z hz).derivWithin (uniqueDiffOn_Icc hab z hz)

section Integrals

variable [CompleteSpace A]

theorem orderedIntegral_continuous (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ContinuousOn N (Icc a b)) (i : ℕ) :
    ContinuousOn (orderedIntegral N i) (Icc a b) := by
  induction i with
  | zero => exact continuousOn_const
  | succ i ih =>
    exact fun _ ht => (primitive_hasDerivWithinAt (hN.mul ih) h0 ht).continuousWithinAt

theorem orderedIntegral_smooth (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ContDiffOn ℝ ∞ N (Icc a b)) (i : ℕ) :
    ContDiffOn ℝ ∞ (orderedIntegral N i) (Icc a b) := by
  induction i with
  | zero => exact contDiffOn_const
  | succ i ih => exact primitive_smooth hab (hN.mul ih) h0

theorem dyson_smooth (hab : a < b) (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ContDiffOn ℝ ∞ N (Icc a b)) (width : ℕ) :
    ContDiffOn ℝ ∞ (dyson N width) (Icc a b) := by
  unfold dyson dysonTerm
  apply ContDiffOn.sum
  intro i _
  have hs : ContDiffOn ℝ ∞ (fun _ : ℝ => (-1 : ℝ) ^ i) (Icc a b) := contDiffOn_const
  exact hs.smul (orderedIntegral_smooth hab h0 hN i)

/-- Removing the outermost integral produces one left factor `-N t`. -/
theorem dysonTerm_deriv (h0 : (0 : ℝ) ∈ Icc a b) (hN : ContinuousOn N (Icc a b)) (i : ℕ)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (dysonTerm N (i + 1)) (-(N t * dysonTerm N i t)) (Icc a b) t := by
  have hd : HasDerivWithinAt (orderedIntegral N (i + 1))
      (N t * orderedIntegral N i t) (Icc a b) t :=
    primitive_hasDerivWithinAt (hN.mul (orderedIntegral_continuous h0 hN i)) h0 ht
  have he : -(N t * dysonTerm N i t) = (-1 : ℝ) ^ (i + 1) • (N t * orderedIntegral N i t) := by
    rw [dysonTerm, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
  rw [he]
  exact hd.const_smul ((-1 : ℝ) ^ (i + 1))

/-- At consecutive truncation orders the integral recursion gives the derivative
without any filtration hypothesis. -/
theorem dyson_succ_deriv (h0 : (0 : ℝ) ∈ Icc a b) (hN : ContinuousOn N (Icc a b))
    (width : ℕ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (dyson N (width + 1)) (-(N t * dyson N width t)) (Icc a b) t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.range (width + 1))
    (A := fun i => dysonTerm N (i + 1)) (A' := fun i => -(N t * dysonTerm N i t))
    (fun i _ => dysonTerm_deriv h0 hN i ht)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hd
  have he : dyson N (width + 1) =
      fun z => (∑ i ∈ Finset.range (width + 1), dysonTerm N (i + 1) z) + 1 := by
    funext z
    rw [dyson, Finset.sum_range_succ', dysonTerm_zero]
  rw [he]
  exact hd.add_const 1

end Integrals

/-- A bounded decreasing multiplicative filtration by closed real submodules.
The degree-zero level is the whole algebra. -/
structure ClosedFiltration (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  width : ℕ
  level : ℕ → Submodule ℝ A
  closed : ∀ i, IsClosed (level i : Set A)
  full : level 0 = ⊤
  descending : Antitone level
  mul_mem : ∀ {i j : ℕ} {x y : A}, x ∈ level i → y ∈ level j → x * y ∈ level (i + j)
  cutoff : ∀ {x : A}, x ∈ level (width + 1) → x = 0

namespace ClosedFiltration

variable (F : ClosedFiltration A)

theorem mem_zero (x : A) : x ∈ F.level 0 := by simp [F.full]

/-- Forget the topological structure to use the finite power bound. -/
def toFiltration : TwistedPrism.Filtration A where
  width := F.width
  level i := (F.level i).toAddSubgroup
  descending := fun _ _ hij => F.descending hij
  one_mem := F.mem_zero _
  mul_mem := fun hx hy => F.mul_mem hx hy
  cutoff := fun hx => F.cutoff hx

theorem reduced_mem (h : K t - K₀ t ∈ F.level 1) :
    reduced K K₀ U₀ t ∈ F.level 1 :=
  F.mul_mem (F.mul_mem (F.mem_zero _) h) (F.mem_zero _)

variable [CompleteSpace A]

/-- Each iterated integral lies at least as deep as its number of factors. -/
theorem orderedIntegral_mem (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ∀ z ∈ Icc a b, N z ∈ F.level 1) (i : ℕ) (ht : t ∈ Icc a b) :
    orderedIntegral N i t ∈ F.level i := by
  induction i generalizing t with
  | zero => exact F.mem_zero _
  | succ i ih =>
    change primitive 0 (fun z => N z * orderedIntegral N i z) t ∈ F.level (i + 1)
    apply primitive_mem _ (F.closed _) _ h0 ht
    intro z hz
    simpa only [Nat.add_comm 1 i] using F.mul_mem (hN z hz) (ih hz)

theorem orderedIntegral_vanish (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ∀ z ∈ Icc a b, N z ∈ F.level 1) {i : ℕ} (hi : F.width < i) (ht : t ∈ Icc a b) :
    orderedIntegral N i t = 0 :=
  F.cutoff (F.descending (show F.width + 1 ≤ i from hi) (F.orderedIntegral_mem h0 hN i ht))

theorem dyson_sub_one_mem (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ∀ z ∈ Icc a b, N z ∈ F.level 1) (width : ℕ) (ht : t ∈ Icc a b) :
    dyson N width t - 1 ∈ F.level 1 := by
  rw [dyson, Finset.sum_range_succ', dysonTerm_zero, add_sub_cancel_right]
  apply (F.level 1).sum_mem
  intro i _
  exact (F.level 1).smul_mem _ (F.descending (Nat.succ_le_succ (Nat.zero_le i))
    (F.orderedIntegral_mem h0 hN (i + 1) ht))

theorem dyson_isUnit (h0 : (0 : ℝ) ∈ Icc a b)
    (hN : ∀ z ∈ Icc a b, N z ∈ F.level 1) (width : ℕ) (ht : t ∈ Icc a b) :
    IsUnit (dyson N width t) := by
  have hn : IsNilpotent (dyson N width t - 1) :=
    ⟨F.width + 1, F.toFiltration.pow_vanish (F.dyson_sub_one_mem h0 hN width ht)
      (Nat.lt_succ_self F.width)⟩
  simpa only [sub_add_cancel] using hn.isUnit_add_one

theorem truncation (h0 : (0 : ℝ) ∈ Icc a b) (hN : ∀ z ∈ Icc a b, N z ∈ F.level 1) :
    EqOn (dyson N F.width) (dyson N (F.width + 1)) (Icc a b) := by
  intro t ht
  have hz : dysonTerm N (F.width + 1) t = 0 := by
    rw [dysonTerm, F.orderedIntegral_vanish h0 hN (Nat.lt_succ_self _) ht, smul_zero]
  change dyson N F.width t = ∑ i ∈ Finset.range (F.width + 1 + 1), dysonTerm N i t
  rw [Finset.sum_range_succ, hz, add_zero]
  rfl

/-- The equation of the finite Dyson sum, including one-sided endpoint derivatives. -/
theorem dyson_deriv (h0 : (0 : ℝ) ∈ Icc a b) (hN : ContinuousOn N (Icc a b))
    (hpos : ∀ z ∈ Icc a b, N z ∈ F.level 1) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (dyson N F.width) (-(N t * dyson N F.width t)) (Icc a b) t :=
  (dyson_succ_deriv h0 hN F.width ht).congr (fun _ hz => F.truncation h0 hpos hz)
    (F.truncation h0 hpos ht)

theorem dyson_transport (h0 : (0 : ℝ) ∈ Icc a b) (hN : ContinuousOn N (Icc a b))
    (hpos : ∀ z ∈ Icc a b, N z ∈ F.level 1) :
    TransportOn (Icc a b) N (dyson N F.width) where
  initial := dyson_initial _ _
  invertible _ ht := F.dyson_isUnit h0 hpos _ ht
  equation _ ht := F.dyson_deriv h0 hN hpos ht

/-- Reconstruct `U = U₀ V` from the supplied degree-zero solution. -/
def transport (K K₀ U₀ : ℝ → A) (t : ℝ) : A :=
  U₀ t * dyson (reduced K K₀ U₀) F.width t

theorem transportOn (h0 : (0 : ℝ) ∈ Icc a b) (hU₀ : TransportOn (Icc a b) K₀ U₀)
    (hK : ContinuousOn K (Icc a b)) (hK₀ : ContinuousOn K₀ (Icc a b))
    (hpos : ∀ z ∈ Icc a b, K z - K₀ z ∈ F.level 1) :
    TransportOn (Icc a b) K (F.transport K K₀ U₀) :=
  hU₀.mul (F.dyson_transport h0 (hU₀.reduced_continuousOn hK hK₀)
    fun z hz => F.reduced_mem (hpos z hz))

theorem transport_intertwine (h0 : (0 : ℝ) ∈ Icc a b) (hU₀ : TransportOn (Icc a b) K₀ U₀)
    (hK : ContinuousOn K (Icc a b)) (hK₀ : ContinuousOn K₀ (Icc a b))
    (hpos : ∀ z ∈ Icc a b, K z - K₀ z ∈ F.level 1)
    (hD : ∀ z ∈ Icc a b, HasDerivWithinAt D (D z * K z - K z * D z) (Icc a b) z) :
    ∀ z ∈ Icc a b, D z * F.transport K K₀ U₀ z = F.transport K K₀ U₀ z * D 0 :=
  (F.transportOn h0 hU₀ hK hK₀ hpos).intertwine (convex_Icc _ _) h0 hD

end ClosedFiltration

end GlobalResolutions.Cohesive
