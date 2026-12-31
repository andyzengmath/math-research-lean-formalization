module

public import GlobalResolutions.BarSimplexProduct
public import GlobalResolutions.RawOuterFaces
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Associativity of the signed product of relative forms

Reordering the arguments inside a consecutive block permutes the outer
alternating sum. The block factorial counts the copies of that same sum.
-/

open Equiv

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {p a b c d : ℕ}

private theorem nested_sum {n k : ℕ} (e : Perm (Fin k) → Perm (Fin n))
    (he : ∀ τ, Perm.sign (e τ) = Perm.sign τ) (s t : ℝ) (F : Perm (Fin n) → R) :
    s • (∑ σ, Perm.sign σ • (t • ∑ τ, Perm.sign τ • F (σ * e τ))) =
      (s * t * k.factorial) • ∑ σ, Perm.sign σ • F σ := by
  rw [mul_smul, mul_smul]
  simp only [smul_comm (M := ℤˣ) (N := ℝ)]
  rw [← Finset.smul_sum]
  refine congrArg (s • ·) (congrArg (t • ·) ?_)
  simp only [Finset.smul_sum (M := ℤˣ), ← mul_smul, ← he, ← map_mul]
  rw [Finset.sum_comm]
  have h (τ : Perm (Fin k)) :
      ∑ σ, Perm.sign (σ * e τ) • F (σ * e τ) = ∑ σ, Perm.sign σ • F σ :=
    Equiv.sum_comp (Equiv.mulRight (e τ)) (fun σ => Perm.sign σ • F σ)
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul ℝ]

private theorem expand_right (f : Form E R p a) (g : Form E R p b) (h : Form E R p c)
    (y : E × Times p) (v : Fin (a + (b + c)) → Times p) :
    wedge f (wedge g h) y v = ((a.factorial : ℝ) * b.factorial * c.factorial)⁻¹ •
      ∑ σ : Perm (Fin (a + (b + c))), Perm.sign σ •
        (f y (fun i => v (σ (Fin.castAdd (b + c) i))) *
          (g y (fun j => v (σ (Fin.natAdd a (Fin.castAdd c j)))) *
            h y (fun k => v (σ (Fin.natAdd a (Fin.natAdd b k)))))) := by
  let e (τ : Perm (Fin (b + c))) := finSumFinEquiv.permCongr (sumCongr (1 : Perm (Fin a)) τ)
  have he (τ) : Perm.sign (e τ) = Perm.sign τ := by
    unfold e
    rw [Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_one, one_mul]
  have hs : ((a.factorial : ℝ) * (b + c).factorial)⁻¹ *
      ((b.factorial : ℝ) * c.factorial)⁻¹ * (b + c).factorial =
      ((a.factorial : ℝ) * b.factorial * c.factorial)⁻¹ := by field_simp
  rw [wedge_apply, ← hs, ← nested_sum e he]
  apply congrArg
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [wedge_apply, mul_smul_comm, Finset.mul_sum]
  simp [e, mul_smul_comm]

private theorem expand_left (f : Form E R p a) (g : Form E R p b) (h : Form E R p c)
    (y : E × Times p) (v : Fin (a + b + c) → Times p) :
    wedge (wedge f g) h y v = ((a.factorial : ℝ) * b.factorial * c.factorial)⁻¹ •
      ∑ σ : Perm (Fin (a + b + c)), Perm.sign σ •
        (f y (fun i => v (σ (Fin.castAdd c (Fin.castAdd b i)))) *
          g y (fun j => v (σ (Fin.castAdd c (Fin.natAdd a j)))) *
            h y (fun k => v (σ (Fin.natAdd (a + b) k)))) := by
  let e (τ : Perm (Fin (a + b))) := finSumFinEquiv.permCongr (sumCongr τ (1 : Perm (Fin c)))
  have he (τ) : Perm.sign (e τ) = Perm.sign τ := by
    unfold e
    rw [Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_one, mul_one]
  have hs : (((a + b).factorial : ℝ) * c.factorial)⁻¹ *
      ((a.factorial : ℝ) * b.factorial)⁻¹ * (a + b).factorial =
      ((a.factorial : ℝ) * b.factorial * c.factorial)⁻¹ := by field_simp
  rw [wedge_apply, ← hs, ← nested_sum e he]
  apply congrArg
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [wedge_apply, smul_mul_assoc, Finset.sum_mul]
  simp [e, smul_mul_assoc]

private theorem wedge_assoc (f : Form E R p a) (g : Form E R p b) (h : Form E R p c)
    (y : E × Times p) (v : Fin (a + (b + c)) → Times p) :
    wedge f (wedge g h) y v =
      wedge (wedge f g) h y (fun i => v (Fin.cast (Nat.add_assoc a b c) i)) := by
  rw [expand_right, expand_left]
  apply congrArg
  symm
  refine Fintype.sum_equiv (finCongr (Nat.add_assoc a b c)).permCongr _ _ fun σ => ?_
  rw [Perm.sign_permCongr]
  simp only [permCongr_apply, finCongr_symm, finCongr_apply, Fin.castAdd_castAdd,
    Fin.natAdd_castAdd, Fin.natAdd_natAdd, Fin.cast_cast, Fin.cast_refl, id_eq, mul_assoc]

private theorem wedge_scale_left (s : ℝ) (f : Form E R p a) (g : Form E R p b) :
    wedge (s • f) g = s • wedge f g := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [wedge_apply, Pi.smul_apply, smul_apply, smul_mul_assoc,
    smul_comm (M := ℤˣ) (N := ℝ), ← Finset.smul_sum]
  exact smul_comm _ _ _

private theorem wedge_scale_right (s : ℝ) (f : Form E R p a) (g : Form E R p b) :
    wedge f (s • g) = s • wedge f g := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [wedge_apply, Pi.smul_apply, smul_apply, mul_smul_comm,
    smul_comm (M := ℤˣ) (N := ℝ), ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- A single graded term, indexed by the two ordinary degrees. -/
private def gradedPiece (hd : a + b = d) (m : ℤ) (f : Form E R p a) (g : Form E R p b) :
    Form E R p d :=
  hd ▸ ((-1 : ℝ) ^ ((m - a) * b) • wedge f g)

private theorem gradedPiece_apply (hd : a + b = d) (m : ℤ) (f : Form E R p a) (g : Form E R p b)
    (y : E × Times p) (v : Fin d → Times p) :
    gradedPiece hd m f g y v =
      (-1 : ℝ) ^ ((m - a) * b) • wedge f g y (fun i => v (Fin.cast hd i)) := by
  subst d
  rfl

private theorem gradedPiece_assoc (m r : ℤ) (f : Form E R p a) (g : Form E R p b)
    (h : Form E R p c) (hd : a + b + c = d) :
    gradedPiece ((Nat.add_assoc a b c).symm.trans hd) m f (gradedPiece rfl r g h) =
      gradedPiece hd (m + r) (gradedPiece rfl m f g) h := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rw [gradedPiece_apply, gradedPiece_apply]
  have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp only [gradedPiece, wedge_scale_left, wedge_scale_right, Pi.smul_apply, smul_apply,
    wedge_assoc, Fin.cast_cast, smul_smul, ← zpow_add₀ hn, Nat.cast_add]
  congr 2
  ring

private theorem gradedPiece_splits_left (hd : a + b = d) (m : ℤ)
    (F : ∀ i j : ℕ, i + j = a → Form E R p a) (g : Form E R p b) :
    gradedPiece hd m (Raw.splits a F) g =
      Raw.splits a (fun i j hi => gradedPiece hd m (F i j hi) g) := by
  refine Raw.map_splits (AddMonoidHom.mk' (fun f => gradedPiece hd m f g) ?_) F
  intro f f'
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [gradedPiece_apply, wedge_apply, Pi.add_apply, add_apply, add_mul, smul_add,
    Finset.sum_add_distrib]

private theorem gradedPiece_splits_right (hd : a + b = d) (m : ℤ)
    (f : Form E R p a) (G : ∀ i j : ℕ, i + j = b → Form E R p b) :
    gradedPiece hd m f (Raw.splits b G) =
      Raw.splits b (fun i j hi => gradedPiece hd m f (G i j hi)) := by
  refine Raw.map_splits (AddMonoidHom.mk' (fun g => gradedPiece hd m f g) ?_) G
  intro g g'
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [gradedPiece_apply, wedge_apply, Pi.add_apply, add_apply, mul_add, smul_add,
    Finset.sum_add_distrib]

private def splitEquiv (d : ℕ) : Fin (d + 1) ≃
    {s : Fin (d + 1) × Fin (d + 1) // s.1.val + s.2.val = d} where
  toFun i := ⟨(i, ⟨d - i.val, by omega⟩), by dsimp; omega⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv s := by
    have h := s.property
    exact Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp; omega)))

private theorem decompose (m : ℤ) (f g : Forms E R p) (d : ℕ) :
    formComponent (product m f g) d =
      Raw.splits d (fun i j h => gradedPiece h m (formComponent f i) (formComponent g j)) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  refine (formComponent_product_eval m f g (Fin.last d) y v).trans ?_
  rw [Raw.splits_eq_sum, Finset.sum_apply, sum_apply]
  symm
  refine Fintype.sum_equiv (splitEquiv d) _ _ fun i => ?_
  rw [gradedPiece_apply]
  rfl

/-- The signed product is associative in all simplex dimensions and all total degrees. -/
theorem product_assoc (m r : ℤ) (Y U V : Forms E R p) :
    product m Y (product r U V) = product (m + r) (product m Y U) V := by
  funext d
  rw [← formComponent_val (product m Y (product r U V)) d,
    ← formComponent_val (product (m + r) (product m Y U) V) d]
  simp only [decompose, gradedPiece_splits_left, gradedPiece_splits_right]
  let F : ∀ a b c : ℕ, a + b + c = d.val → Form E R p d.val := fun a b c h =>
    gradedPiece h (m + r) (gradedPiece rfl m (formComponent Y a) (formComponent U b))
      (formComponent V c)
  refine Eq.trans ?_ ((Raw.splits_assoc F).symm.trans ?_)
  · apply Raw.splits_congr
    intro a j hj
    apply Raw.splits_congr
    intro b c h
    subst j
    exact gradedPiece_assoc m r _ _ _ (by omega)
  · apply Raw.splits_congr
    intro i c hi
    apply Raw.splits_congr
    intro a b h
    subst i
    rfl

end GlobalResolutions.Kernel.Bar.Projected
