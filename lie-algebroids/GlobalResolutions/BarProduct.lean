module

public import GlobalResolutions.BarWedge

@[expose] public section

/-!
# The forms-first graded product

In a left input of total degree m, the coefficient of its a-form has
internal degree m - a. Moving that coefficient past the right b-form
gives the sign below. Each original pair of components remains indexed
separately, even when several pairs yield the same field.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}
    (m : ℤ) (f g : Forms E A p)

/-- The contribution of the pair of ordinary form degrees s to a merger.
The output is supported on their sum, when that degree fits the simplex. -/
def productPiece (s : Fin (p + 1) × Fin (p + 1)) : Forms E A p :=
  fun c => if h : s.1.val + s.2.val = c.val then
    h ▸ ((-1 : ℝ) ^ ((m - s.1.val) * s.2.val) • wedge (f s.1) (g s.2))
  else 0

theorem productPiece_degree (s : Fin (p + 1) × Fin (p + 1)) (h : s.1.val + s.2.val ≤ p) :
    productPiece m f g s ⟨s.1.val + s.2.val, Nat.lt_succ_of_le h⟩ =
      (-1 : ℝ) ^ ((m - s.1.val) * s.2.val) • wedge (f s.1) (g s.2) := by
  rw [productPiece, dite_eq_left rfl]

private theorem cast_form_apply {a c : ℕ} (h : a = c) (u : Form E A p a)
    (y : E × Times p) (v : Fin c → Times p) :
    (h ▸ u : Form E A p c) y v = u y (fun i => v (Fin.cast h i)) := by
  subst c
  rfl

theorem productPiece_apply (s : Fin (p + 1) × Fin (p + 1)) (c : Fin (p + 1))
    (h : s.1.val + s.2.val = c.val) (y : E × Times p) (v : Fin c.val → Times p) :
    productPiece m f g s c y v = (-1 : ℝ) ^ ((m - s.1.val) * s.2.val) •
      wedge (f s.1) (g s.2) y (fun i => v (Fin.cast h i)) := by
  rw [productPiece, dite_eq_left h, cast_form_apply, Pi.smul_apply, smul_apply]

theorem productPiece_zero_right (a : Fin (p + 1)) (y : E × Times p) (v : Fin a.val → Times p) :
    productPiece m f g (a, 0) a y v = f a y v * g 0 y 0 := by
  rw [productPiece_apply m f g (a, 0) a rfl]
  simp
  exact wedge_zero_right (f a) (g 0) y v

theorem productPiece_zero_left (b : Fin (p + 1)) (y : E × Times p) (v : Fin b.val → Times p) :
    productPiece m f g (0, b) b y v = (-1 : ℝ) ^ (m * b.val) • (f 0 y 0 * g b y v) := by
  rw [productPiece_apply m f g (0, b) b (Nat.zero_add b.val)]
  simp
  refine congrArg ((-1 : ℝ) ^ (m * b.val) • ·) ?_
  simpa only [Fin.natAdd_zero, Fin.cast_cast, Fin.cast_refl] using!
    wedge_zero_left (f 0) (g b) y (fun i => v (Fin.cast (Nat.zero_add b.val) i))

theorem productPiece_off (s : Fin (p + 1) × Fin (p + 1)) (c : Fin (p + 1))
    (h : s.1.val + s.2.val ≠ c.val) : productPiece m f g s c = 0 := by
  rw [productPiece, dite_eq_right h]

theorem productPiece_above (s : Fin (p + 1) × Fin (p + 1)) (h : p < s.1.val + s.2.val) :
    productPiece m f g s = 0 := by
  funext c
  exact productPiece_off m f g s c (by omega)

/-- The graded product with total left degree m. -/
def product : Forms E A p :=
  ∑ s, productPiece m f g s

theorem product_eq_sum : product m f g = ∑ s, productPiece m f g s :=
  rfl

theorem product_apply (c : Fin (p + 1)) :
    product m f g c = ∑ s : Fin (p + 1) × Fin (p + 1) with
      s.1.val + s.2.val = c.val, productPiece m f g s c := by
  rw [product_eq_sum, Finset.sum_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro s hs h
  exact productPiece_off m f g s c (fun e => h (Finset.mem_filter.mpr ⟨hs, e⟩))

/-- In degree c the sum runs over all splittings c = a + b. -/
theorem product_eval (c : Fin (p + 1)) (y : E × Times p) (v : Fin c.val → Times p) :
    product m f g c y v =
      ∑ s : {s : Fin (p + 1) × Fin (p + 1) // s.1.val + s.2.val = c.val},
        (-1 : ℝ) ^ ((m - s.val.1.val) * s.val.2.val) •
          wedge (f s.val.1) (g s.val.2) y (fun i => v (Fin.cast s.property i)) := by
  rw [product_apply, Finset.sum_subtype (p := fun s => s.1.val + s.2.val = c.val) _ (by simp) _,
    Finset.sum_apply, sum_apply]
  exact Finset.sum_congr rfl (fun s _ => productPiece_apply m f g s.val c s.property y v)

/-- The zero-degree output multiplies the two zero-forms in order. -/
@[simp] theorem product_zero_apply (y : E × Times p) (v : Fin 0 → Times p) :
    product m f g 0 y v = f 0 y v * g 0 y v := by
  rw [product_eq_sum, Finset.sum_apply]
  rw [Fintype.sum_eq_single (0, 0)]
  · rw [Subsingleton.elim v 0]
    exact productPiece_zero_right m f g 0 y _
  · intro s hs
    exact productPiece_off m f g s 0 (by
      intro h
      simp only [Fin.val_zero, Nat.add_eq_zero_iff] at h
      exact hs (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

private theorem smoothForm_cast {a c : ℕ} (h : a = c) {u : Form E A p a}
    (hu : SmoothForm P u) : SmoothForm P (h ▸ u : Form E A p c) := by
  subst c
  exact hu

variable {f g}

theorem SmoothForms.productPiece (hf : SmoothForms P f) (hg : SmoothForms P g)
    (m : ℤ) (s : Fin (p + 1) × Fin (p + 1)) :
    SmoothForms P (productPiece m f g s) := by
  intro c
  rw [Bar.productPiece]
  split
  · exact smoothForm_cast _ (((hf s.1).wedge (hg s.2)).smul _)
  · exact smoothForm_zero

theorem SmoothForms.product (hf : SmoothForms P f) (hg : SmoothForms P g)
    (m : ℤ) : SmoothForms P (product m f g) := by
  intro c
  rw [product_eq_sum, Finset.sum_apply]
  exact smoothForm_sum _ _ fun s _ => hf.productPiece hg m s c

end GlobalResolutions.Kernel.Bar
