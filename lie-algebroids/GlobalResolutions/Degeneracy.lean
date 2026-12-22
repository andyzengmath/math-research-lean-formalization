module

public import GlobalResolutions.CochainFaces
public import GlobalResolutions.Convolution

@[expose] public section

/-!
# Degenerate simplices and normalized cochains

The boundary terms of the inner differential on a degeneracy, and their
cancellation with the strict units in the twisted differential of Section 7.
-/

open CategoryTheory
open scoped Simplicial

universe u

namespace GlobalResolutions.Prism

variable {X : SSet.{u}} {A B C : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Normalization in arbitrary simplicial degree, including degree zero. -/
def IsNormalized : {p : ℕ} → (X _⦋p⦌ → A) → Prop
  | 0, _ => True
  | _ + 1, α => Normalized α

@[simp] theorem isNormalized_zero (α : X _⦋0⦌ → A) : IsNormalized α := trivial

@[simp] theorem isNormalized_succ {p : ℕ} (α : X _⦋p + 1⦌ → A) :
    IsNormalized α ↔ Normalized α := Iff.rfl

-- Projecting the constant cylinder reduces its prism simplices to degeneracies.
private noncomputable def constantCylinder (X : SSet.{u}) : SSet.Homotopy (𝟙 X) (𝟙 X) :=
  SSet.RelativeMorphism.Homotopy.refl _

/-- A block ending at or before the first copy of the repeated vertex. -/
lemma slice_before_degeneracy {n k m : ℕ}
    (i : Fin (n + 1)) (hi : k + m ≤ i.val) (x : X _⦋n⦌) :
    slice k m (by omega) (X.σ i x) = slice k m (by omega) x :=
  slice_prism_before (constantCylinder X) i hi x

/-- A block starting at or after the second copy of the repeated vertex. -/
lemma slice_after_degeneracy {n k m : ℕ}
    (i : Fin (n + 1)) (hi : i.val ≤ k) (h : k + m ≤ n) (x : X _⦋n⦌) :
    slice (k + 1) m (by omega) (X.σ i x) = slice k m h x :=
  slice_prism_after (constantCylinder X) i hi h x

/-- A block containing both copies of the repeated vertex is degenerate. -/
lemma slice_crossing_degeneracy {n k m : ℕ}
    (i : Fin (n + 1)) (j : Fin (m + 1)) (hi : i.val = k + j.val)
    (h : k + m ≤ n) (x : X _⦋n⦌) :
    slice k (m + 1) (by omega) (X.σ i x) = X.σ j (slice k m h x) :=
  slice_prism_crossing (constantCylinder X) i j hi h x

/-- The repeated pair lies entirely in the front block. -/
theorem cochainProduct_degenerate_front {p r n : ℕ} (q : ℤ) (μ : A →+ B →+ C)
    (α : X _⦋p + 1⦌ → A) (β : X _⦋r⦌ → B) (h : p + 1 + r = n + 1)
    (i : Fin (n + 1)) (hi : i.val < p + 1) (x : X _⦋n⦌) :
    cochainProduct q μ α β h (X.σ i x) =
      koszul (q * r) • μ (α (X.σ (i.castLT hi) (slice 0 p (by omega) x)))
        (β (slice p r (by omega) x)) := by
  rw [cochainProduct, slice_crossing_degeneracy (k := 0) i (i.castLT hi) (by simp) (by omega),
    slice_after_degeneracy (k := p) (m := r) i (by omega) (by omega)]

/-- The repeated pair lies entirely in the back block. -/
theorem cochainProduct_degenerate_back {p r n : ℕ} (q : ℤ) (μ : A →+ B →+ C)
    (α : X _⦋p⦌ → A) (β : X _⦋r + 1⦌ → B) (h : p + (r + 1) = n + 1)
    (i : Fin (n + 1)) (hi : p ≤ i.val) (x : X _⦋n⦌) :
    cochainProduct q μ α β h (X.σ i x) =
      koszul (q * ((r + 1 : ℕ) : ℤ)) • μ (α (slice 0 p (by omega) x))
        (β (X.σ ⟨i.val - p, by omega⟩ (slice p r (by omega) x))) := by
  rw [cochainProduct, slice_before_degeneracy (k := 0) (m := p) i (by omega),
    slice_crossing_degeneracy (k := p) i (m := r) ⟨i.val - p, by omega⟩
      (by dsimp; omega) (by omega)]

/-- The signed product preserves positive-degree normalization at every cut. -/
theorem cochainProduct_normalized {p r n : ℕ} (q : ℤ) (μ : A →+ B →+ C)
    (α : X _⦋p⦌ → A) (β : X _⦋r⦌ → B) (h : p + r = n)
    (hα : IsNormalized α) (hβ : IsNormalized β) :
    IsNormalized (cochainProduct q μ α β h) := by
  cases n with
  | zero => trivial
  | succ n =>
    change Normalized _
    intro i x
    rcases lt_or_ge i.val p with hi | hi
    · cases p with
      | zero => omega
      | succ p =>
        change Normalized α at hα
        rw [cochainProduct_degenerate_front q μ α β h i hi, hα]
        simp
    · cases r with
      | zero => omega
      | succ r =>
        change Normalized β at hβ
        rw [cochainProduct_degenerate_back q μ α β h i hi, hβ]
        simp

/-- Each of the two faces deleting a copy of the repeated vertex recovers the
input simplex. Every other face is degenerate. -/
private theorem face_of_degenerate {n : ℕ} (α : X _⦋n⦌ → A) (hα : IsNormalized α)
    (i : Fin (n + 1)) (x : X _⦋n⦌) (j : Fin (n + 2)) :
    α (X.δ j (X.σ i x)) =
      (if j = i.castSucc then α x else 0) + (if j = i.succ then α x else 0) := by
  by_cases h : j = i.castSucc
  · subst j
    simp only [ite_true, ite_eq_right i.castSucc_lt_succ.ne, add_zero]
    rw [← types_comp_apply, X.δ_comp_σ_self]
    rfl
  by_cases h' : j = i.succ
  · subst j
    simp only [ite_true, ite_eq_right h, zero_add]
    rw [← types_comp_apply, X.δ_comp_σ_succ]
    rfl
  simp only [ite_eq_right h, ite_eq_right h', zero_add]
  cases n with
  | zero =>
    have h₁ := i.val_castSucc
    have h₂ := i.val_succ
    omega
  | succ n =>
    change Normalized α at hα
    rcases lt_or_ge j i.castSucc with hj | hj
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hj)
      have ha := Fin.castSucc_lt_castSucc_iff.mp hj
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt ha)
      rw [← types_comp_apply, X.δ_comp_σ_of_le (Fin.le_castSucc_iff.mpr ha),
        types_comp_apply, hα]
    · have hgt : i.succ < j :=
        lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp (lt_of_le_of_ne hj (Ne.symm h))) (Ne.symm h')
      rw [← types_comp_apply, X.δ_comp_σ_of_gt' hgt, types_comp_apply, hα]

/-- On a degeneracy only the first and last unit corrections survive.
For `n = 0` the two conditions hold simultaneously. -/
theorem innerCochain_degenerate {n : ℕ} (α : X _⦋n⦌ → A) (hα : IsNormalized α)
    (i : Fin (n + 1)) (x : X _⦋n⦌) :
    innerCochain α (X.σ i x) =
      (if i = 0 then -α x else 0) + (if i = Fin.last n then (-1 : ℤ) ^ n • α x else 0) := by
  let t (j : Fin (n + 2)) := (-1 : ℤ) ^ j.val • α (X.δ j (X.σ i x))
  have full : ∑ j, t j = 0 := by
    simp only [t, face_of_degenerate α hα, smul_add, smul_ite, smul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, add_neg_cancel]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero] at full
  have hfirst : t 0 = if i = 0 then α x else 0 := by
    simp [t, face_of_degenerate α hα, eq_comm]
  have hlast : t (Fin.last (n + 1)) =
      if i = Fin.last n then (-1 : ℤ) ^ (n + 1) • α x else 0 := by
    have h : Fin.last (n + 1) = i.succ ↔ i = Fin.last n := by
      rw [← Fin.succ_last, Fin.succ_inj, eq_comm]
    simp only [t, face_of_degenerate α hα, ite_eq_right i.castSucc_lt_last.ne',
      h, zero_add, smul_ite, smul_zero, Fin.val_last]
  have hi : innerCochain α (X.σ i x) = -t 0 + -t (Fin.last (n + 1)) := by
    rw [← eq_neg_of_add_eq_zero_left full, neg_add_cancel_left]
    rfl
  rw [hi, hfirst, hlast, pow_succ, mul_neg_one, neg_zsmul]
  split_ifs <;> simp

/-- Cancellation with the unit terms in the Hom differential. The right unit
contributes a product sign `(-1)^q` and the differential contributes `-(-1)^(n+q)`. -/
theorem innerCochain_unit_cancel {n : ℕ} (q : ℤ) (α : X _⦋n⦌ → A) (hα : IsNormalized α)
    (i : Fin (n + 1)) (x : X _⦋n⦌) :
    innerCochain α (X.σ i x) + (if i = 0 then α x else 0) -
      koszul (n + q) • (if i = Fin.last n then koszul q • α x else 0) = 0 := by
  rw [innerCochain_degenerate α hα, add_right_comm]
  have hfirst : (if i = 0 then -α x else 0) + (if i = 0 then α x else 0) = 0 := by
    split <;> simp
  rw [hfirst, zero_add]
  split
  · rw [smul_smul, koszul_add, mul_assoc, koszul_sq, mul_one, koszul_natCast, sub_self]
  · simp

end GlobalResolutions.Prism

namespace GlobalResolutions.Raw.Cochain

open GlobalResolutions.Prism

variable {X : SSet.{u}} {R : Type*} [Ring R]

/-- Hom cochains vanish on every degenerate simplex of positive degree. -/
def Normalized (x : Cochain X R) : Prop :=
  ∀ n : ℕ, Prism.Normalized (x.val (n + 1))

/-- The edge part of a twisting cochain is unital, while all its higher parts
vanish on degenerate simplices. -/
def StrictUnit (r : Cochain X R) : Prop :=
  (∀ σ : X _⦋0⦌, r.val 1 (X.σ 0 σ) = 1) ∧
    ∀ n : ℕ, Prism.Normalized (r.val (n + 2))

theorem Normalized.component {x : Cochain X R} (hx : Normalized x) (n : ℕ) :
    IsNormalized (x.val n) := by
  cases n with
  | zero => trivial
  | succ n => exact hx n

private lemma splits_front_edge (n : ℕ) (a : R) :
    splits (n + 1) (fun p _ _ => if p = 1 then a else 0) = a := by
  rw [splits_succ_left]
  cases n with
  | zero => simp
  | succ n => simp [splits_succ_left]

private lemma splits_back_edge (n : ℕ) (a : R) :
    splits (n + 1) (fun _ t _ => if t = 1 then a else 0) = a := by
  rw [splits_succ_right]
  cases n with
  | zero => simp
  | succ n => simp [splits_succ_right]

variable [Coeff R] {x y r : Cochain X R}

/-- When all higher components are normalized, a repeated pair contributes
only at a cut where its entire block is an edge. -/
theorem mul_degenerate (hx : ∀ n : ℕ, Prism.Normalized (x.val (n + 2)))
    (hy : ∀ n : ℕ, Prism.Normalized (y.val (n + 2))) {n : ℕ}
    (i : Fin (n + 1)) (σ : X _⦋n⦌) :
    (x * y).val (n + 1) (X.σ i σ) =
      (if i = 0 then twist n (x.val 1 (X.σ 0 (slice 0 0 (by omega) σ))) * y.val n σ else 0) +
      (if i = Fin.last n then twist 1 (x.val n σ) * y.val 1 (X.σ 0 (slice n 0 (by omega) σ))
        else 0) := by
  let front := if i = 0 then twist n (x.val 1 (X.σ 0 (slice 0 0 (by omega) σ))) * y.val n σ
    else 0
  let back := if i = Fin.last n then
    twist 1 (x.val n σ) * y.val 1 (X.σ 0 (slice n 0 (by omega) σ)) else 0
  calc
    _ = splits (n + 1) (fun p t _ =>
        (if p = 1 then front else 0) + (if t = 1 then back else 0)) := by
      rw [mul_val]
      apply splits_congr
      intro p t h
      rcases lt_or_ge i.val p with hi | hi
      · have hb : (if t = 1 then back else 0) = 0 := by
          split
          · have : i ≠ Fin.last n :=
              Fin.lt_last_iff_ne_last.mp (show i.val < n by omega)
            simp [back, this]
          · rfl
        rw [hb, add_zero]
        cases p with
        | zero => omega
        | succ p =>
          rw [slice_crossing_degeneracy (k := 0) i (i.castLT hi) (by simp) (by omega)]
          cases p with
          | zero =>
            have hi0 : i = 0 := Fin.ext (show i.val = 0 by omega)
            have ht : t = n := by omega
            subst i t
            rw [slice_after_degeneracy (k := 0) (m := n) 0 (by simp) (by omega)]
            simp [front, Fin.eq_zero]
          | succ p =>
            rw [hx p _ _]
            simp
      · have hf : (if p = 1 then front else 0) = 0 := by
          split
          · have : i ≠ 0 := by
              intro h0
              rw [h0, Fin.val_zero] at hi
              omega
            simp [front, this]
          · rfl
        rw [hf, zero_add (if t = 1 then back else 0)]
        cases t with
        | zero => omega
        | succ t =>
          rw [slice_crossing_degeneracy (k := p) (m := t) i ⟨i.val - p, by omega⟩
            (by dsimp; omega) (by omega)]
          cases t with
          | zero =>
            have hiN : i = Fin.last n := Fin.ext (show i.val = n by omega)
            have hp : p = n := by omega
            subst i p
            rw [slice_before_degeneracy (k := 0) (m := n) (Fin.last n) (by simp)]
            simp [back, Fin.eq_zero]
          | succ t =>
            rw [hy t _ _]
            simp
    _ = _ := by
      rw [splits_add, splits_front_edge, splits_back_edge]

theorem Normalized.mul (hx : Normalized x) (hy : Normalized y) : Normalized (x * y) := by
  intro n i σ
  rw [mul_degenerate (fun k => hx (k + 1)) (fun k => hy (k + 1)), hx 0 0 _, hy 0 0 _]
  simp

theorem StrictUnit.mul_normalized (hr : StrictUnit r) (hx : Normalized x)
    {n : ℕ} (i : Fin (n + 1)) (σ : X _⦋n⦌) :
    (r * x).val (n + 1) (X.σ i σ) = if i = 0 then x.val n σ else 0 := by
  rw [mul_degenerate hr.2 (fun k => hx (k + 1)), hr.1, hx 0 0 _]
  simp

theorem Normalized.mul_strictUnit (hx : Normalized x) (hr : StrictUnit r)
    {n : ℕ} (i : Fin (n + 1)) (σ : X _⦋n⦌) :
    (x * r).val (n + 1) (X.σ i σ) = if i = Fin.last n then twist 1 (x.val n σ) else 0 := by
  rw [mul_degenerate (fun k => hx (k + 1)) hr.2, hx 0 0 _, hr.1]
  simp

end GlobalResolutions.Raw.Cochain
