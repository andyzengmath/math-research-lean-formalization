module

public import GlobalResolutions.RawCochains
public import GlobalResolutions.TwistedComplex

@[expose] public section

/-!
# Pullback and the simplicial prism on total cochains

The two identities of Lemma 8.1 give the inputs of the mixed Hom identity
in Lemma 8.2. This file derives both identities from an actual simplicial
homotopy. It includes the cuts with a zero-length front or back block.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw

open GlobalResolutions.Prism

variable {X Y : SSet} {f g : X ⟶ Y} {R : Type*} [Ring R]

/-- Sum a rule in which each positive block may lose one vertex. -/
private theorem splits_step {n : ℕ} (F : ∀ p r : ℕ, p + r = n + 1 → R)
    (L D : ∀ p r : ℕ, p + r = n → R)
    (front : F 0 (n + 1) (Nat.zero_add _) = D 0 n (Nat.zero_add _))
    (back : F (n + 1) 0 rfl = L n 0 rfl)
    (both : ∀ p r (h : p + 1 + (r + 1) = n + 1),
      F (p + 1) (r + 1) h = L p (r + 1) (by omega) + D (p + 1) r (by omega)) :
    splits (n + 1) F = splits n L + splits n D := by
  let F₁ : ∀ p r : ℕ, p + r = n + 1 → R
    | 0, _, _ => 0
    | p + 1, r, _ => L p r (by omega)
  let F₂ : ∀ p r : ℕ, p + r = n + 1 → R
    | _, 0, _ => 0
    | p, r + 1, _ => D p r (by omega)
  have e : splits (n + 1) F = splits (n + 1) (fun p r h => F₁ p r h + F₂ p r h) := by
    apply splits_congr
    intro p r h
    cases p with
    | zero =>
      obtain rfl : r = n + 1 := by omega
      simpa only [F₁, F₂, zero_add] using front
    | succ p =>
      cases r with
      | zero =>
        obtain rfl : p = n := by omega
        simpa only [F₁, F₂, add_zero] using back
      | succ r => exact both p r h
  rw [e, splits_add, splits_succ_left F₁, splits_succ_right F₂]
  simp only [F₁, F₂, zero_add, add_zero]

variable (R) [Coeff R]

/-- Contravariant evaluation along a simplicial map. -/
def pullback (f : X ⟶ Y) : Cochain Y R →+* Cochain X R where
  toFun x := ⟨fun n => pullbackCochain f (x.val n)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' x y := by
    ext n σ
    simp only [pullbackCochain, Cochain.mul_val, slice_naturality]

theorem pullback_mem {m : ℤ} {x : Cochain Y R} (f : X ⟶ Y) (hx : x ∈ grade Y R m) :
    pullback R f x ∈ grade X R m := fun n σ => hx n (f.app _ σ)

variable {R} in
/-- The pull-back along a simplicial map commutes with the inner-face differential. -/
theorem pullback_differential (f : X ⟶ Y) (x : Cochain Y R) :
    pullback R f (differential x) = differential (pullback R f x) := by
  ext n σ
  cases n with
  | zero => rfl
  | succ n =>
    change innerCochain (x.val n) (f.app _ σ) = innerCochain (pullbackCochain f (x.val n)) σ
    simp only [innerCochain, pullbackCochain, SSet.δ_naturality_apply]

/-- The pull-back along a simplicial map, as a map of the algebras of cochains. -/
def endpoint (f : X ⟶ Y) : TwistedPrism.Endpoint (algebra Y R) (algebra X R) where
  map := pullback R f
  map_mem hx := pullback_mem R f hx
  map_δ _ := pullback_differential f _

variable {R}

def prismMap (H : SSet.Homotopy f g) : Cochain Y R →+ Cochain X R where
  toFun x := ⟨fun n => prismCochain H (x.val (n + 1))⟩
  map_zero' := by
    ext n σ
    simp [prismCochain, prism]
  map_add' x y := by
    ext n σ
    simp [prismCochain, prism, smul_add, Finset.sum_add_distrib]

@[simp] theorem prismMap_val (H : SSet.Homotopy f g) (x : Cochain Y R) (n : ℕ) :
    (prismMap H x).val n = prismCochain H (x.val (n + 1)) := rfl

theorem prismMap_mem {m : ℤ} {x : Cochain Y R} (H : SSet.Homotopy f g)
    (hx : x ∈ grade Y R m) : prismMap H x ∈ grade X R (m - 1) := by
  intro n σ
  rw [prismMap_val, show m - 1 - n = m - ↑(n + 1) by omega]
  unfold prismCochain prism
  apply AddSubgroup.sum_mem
  intro i _
  exact (Coeff.grade _).zsmul_mem (hx (n + 1) _) _

theorem prismMap_anticomm (H : SSet.Homotopy f g) (x : Cochain Y R) :
    differential (prismMap H x) + prismMap H (differential x) = 0 := by
  ext n σ
  cases n with
  | zero => simp [prismCochain_inner_zero]
  | succ n => exact congrFun (inner_prismCochain H (x.val (n + 1))) σ

omit [Coeff R] in
private theorem prism_splits (H : SSet.Homotopy f g) {n : ℕ}
    (F : ∀ p r : ℕ, p + r = n + 1 → Y _⦋n + 1⦌ → R) (σ : X _⦋n⦌) :
    prismCochain H (fun t => splits (n + 1) fun p r h => F p r h t) σ =
      splits (n + 1) (fun p r h => prismCochain H (F p r h) σ) := by
  simp only [prismCochain, prism, smul_splits, sum_splits]

theorem prismMap_mul (H : SSet.Homotopy f g) {m : ℤ} {x : Cochain Y R}
    (hx : x ∈ grade Y R m) (y : Cochain Y R) :
    prismMap H (x * y) =
      prismMap H x * pullback R g y + koszul m • (pullback R f x * prismMap H y) := by
  ext n σ
  rw [prismMap_val, show (x * y).val (n + 1) = _ from
      funext (Cochain.mul_val_homogeneous hx y (n + 1)), prism_splits,
    Cochain.add_val, Cochain.smul_val, Cochain.mul_val_homogeneous (prismMap_mem H hx),
    Cochain.mul_val_homogeneous (pullback_mem R f hx), smul_splits]
  apply splits_step
  · rw [Nat.cast_zero, sub_zero, prismCochain_product_left_zero]
    rfl
  · rw [prismCochain_product_right_zero, show m - ↑(n + 1) = m - 1 - n by omega]
    rfl
  · intro p r h
    rw [prismCochain_product, Pi.add_apply, Pi.smul_apply,
      show (↑(p + 1 : ℕ) : ℤ) + (m - ↑(p + 1)) = m by omega,
      show m - ↑(p + 1) = m - 1 - p by omega]
    rfl

/-- All algebraic hypotheses of the mixed prism identity from a cylinder. -/
def cylinder (R : Type*) [Ring R] [Coeff R] (H : SSet.Homotopy f g) :
    TwistedPrism.Prism (endpoint R f) (endpoint R g) where
  P := prismMap H
  P_mem hx := prismMap_mem H hx
  anticomm _ := prismMap_anticomm H _
  P_mul hx _ := prismMap_mul H hx _

end GlobalResolutions.Raw
