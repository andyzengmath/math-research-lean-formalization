module

public import GlobalResolutions.ScalarSliceGrade
public import GlobalResolutions.ProjectedLeibniz

@[expose] public section

/-!
# The product on scalar slices

For a fixed sign parameter the bar product is bilinear on restrictions.
Assembling these maps in the left variable uses its ordinary form degree.
The internal crossing sign is then trivial on every supported term.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {i j : ℤ} {U V : Forms E ℝ p}

/-- A smooth representative. Operations below are independent of this choice. -/
def rep (z : Space x p) : Forms E ℝ p := (exists_rep z).choose

theorem smooth_rep (z : Space x p) : SmoothSliceAt (rep z) x :=
  (exists_rep z).choose_spec.choose

theorem ofForm_rep (z : Space x p) : ofForm (smooth_rep z) = z :=
  (exists_rep z).choose_spec.choose_spec

theorem rep_ofForm (hu : SmoothSliceAt U x) : Projected.EqOnSlice x (rep (ofForm hu)) U :=
  (ofForm_eq_iff _ hu).mp (ofForm_rep _)

theorem ofForm_congr {hu : SmoothSliceAt U x} {hv : SmoothSliceAt V x} (h : U = V) :
    ofForm hu = ofForm hv := by
  subst V
  rfl

def signed (m : ℤ) (a b : Space x p) : Space x p :=
  ofForm ((smooth_rep a).product (smooth_rep b) m)

theorem signed_ofForm (m : ℤ) (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    signed m (ofForm hu) (ofForm hv) = ofForm (hu.product hv m) :=
  (ofForm_eq_iff _ _).mpr ((rep_ofForm hu).product (rep_ofForm hv) m)

def signedLinear (x : E) (p : ℕ) (m : ℤ) : Space x p →ₗ[ℝ] Space x p →ₗ[ℝ] Space x p :=
  LinearMap.mk₂ ℝ (signed m)
    (by
      intro a b c
      obtain ⟨_, ha, rfl⟩ := exists_rep a
      obtain ⟨_, hb, rfl⟩ := exists_rep b
      obtain ⟨_, hc, rfl⟩ := exists_rep c
      rw [← ofForm_add, signed_ofForm, signed_ofForm, signed_ofForm, ← ofForm_add]
      exact ofForm_congr (Projected.product_add_left m _ _ _))
    (by
      intro r a b
      obtain ⟨_, ha, rfl⟩ := exists_rep a
      obtain ⟨_, hb, rfl⟩ := exists_rep b
      rw [← ofForm_smul, signed_ofForm, signed_ofForm, ← ofForm_smul]
      exact ofForm_congr (product_smul_left m _ _ _))
    (by
      intro a b c
      obtain ⟨_, ha, rfl⟩ := exists_rep a
      obtain ⟨_, hb, rfl⟩ := exists_rep b
      obtain ⟨_, hc, rfl⟩ := exists_rep c
      rw [← ofForm_add, signed_ofForm, signed_ofForm, signed_ofForm, ← ofForm_add]
      exact ofForm_congr (product_add_right m _ _ _))
    (by
      intro r a b
      obtain ⟨_, ha, rfl⟩ := exists_rep a
      obtain ⟨_, hb, rfl⟩ := exists_rep b
      rw [← ofForm_smul, signed_ofForm, signed_ofForm, ← ofForm_smul]
      exact ofForm_congr (product_smul_right m _ _ _))

def multiply (x : E) (p : ℕ) : Space x p →ₗ[ℝ] Space x p →ₗ[ℝ] Space x p :=
  (grade x p).liftPieces (signedLinear x p)

instance instMul : Mul (Space x p) := ⟨fun a b => multiply x p a b⟩

/-- Agreement with the graded product requires purity only on the left. -/
theorem mul_ofForm (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) (h : PureAt x i U) :
    ofForm hu * ofForm hv = ofForm (hu.product hv i) := by
  change (grade x p).liftPieces (signedLinear x p) (ofForm hu) (ofForm hv) = _
  rw [Balanced.Grading.liftPieces_of_mem _ _ ((ofForm_mem hu).mpr h)]
  exact signed_ofForm i hu hv

theorem pure_product (hu : PureAt x i U) (hv : PureAt x j V) :
    PureAt x (i + j) (product i U V) := by
  intro d hd t ht
  apply ContinuousAlternatingMap.ext
  intro w
  rw [product_eval]
  apply Finset.sum_eq_zero
  rintro ⟨⟨a, b⟩, he⟩ _
  change a.val + b.val = d.val at he
  by_cases ha : (a.val : ℤ) = i
  · have hb : (b.val : ℤ) ≠ j := by omega
    simp [wedge_apply, hv b hb t ht]
  · simp [wedge_apply, hu a ha t ht]

theorem mul_mem {a b : Space x p} (ha : a ∈ part x p i) (hb : b ∈ part x p j) :
    a * b ∈ part x p (i + j) := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  rw [ofForm_mem] at ha hb
  rw [mul_ofForm hu hv ha, ofForm_mem]
  exact pure_product ha hb

end GlobalResolutions.Kernel.Bar.ScalarSlice
