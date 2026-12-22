import GlobalResolutions.BarUnitValues
import GlobalResolutions.TwistEdge

set_option warningAsError true

noncomputable section

namespace UnitChecks

section

/-!
# The top degree can be correct even when the integrand vanishes

On the ordered triangle take the word (area, 1, area). The four
alternating arguments match three times and one cube coordinate.
-/

open Set MeasureTheory GlobalResolutions.Kernel
open GlobalResolutions.Kernel.Bar GlobalResolutions.Kernel.Twist

namespace UATriangleTest

def area : Times 2 [⋀^Fin 2]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : Times 2 [⋀^Fin 2]→ₗ[ℝ] ℝ) with
    cont := by
      change Continuous (fun v : Fin 2 → Times 2 => (Matrix.of v).det)
      apply Continuous.matrix_det
      exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i) }

def two : Forms ℝ ℝ 2 := fun a =>
  if h : a = 2 then by
    subst a
    exact fun _ => area
  else 0

def f : Input 3 → Forms ℝ ℝ 2 :=
  Sum.elim (fun _ => constantForm ℝ 2 0)
    (fun i => if i = 1 then constantForm ℝ 2 1 else two)

theorem smooth (i : Input 3) : SmoothForms univ (f i) := by
  cases i with
  | inl _ => exact smoothForms_constantForm _ 0
  | inr i =>
    by_cases hi : i = 1
    · subst i
      exact smoothForms_constantForm _ 1
    simp only [f, Sum.elim_inr, hi, ite_false]
    intro b y hy
    by_cases hb : b = 2
    · subst b
      exact ⟨univ, fun _ => area, isOpen_univ, mem_univ _, contDiffOn_const, fun _ _ => rfl⟩
    rw [two, dite_eq_right hb]
    exact smoothForm_zero y hy

theorem flat (x : ℝ) : FlatAt f x := by
  intro i b t _
  apply ContinuousAlternatingMap.ext
  intro v
  change curvature (constantForm ℝ 2 (0 : ℝ)) b (x, t) v = 0
  rw [curvature, differential_constantForm, zero_add, product_constantForm, mul_zero]

def a : Fin 3 → Fin 3 := ![2, 0, 2]
def j : Counts 3 := 0
def letter : Fin 3 → Input 3 := input j

theorem profile :
    (blocks j).length = 3 ∧
    letter 0 = .inr 2 ∧ letter 1 = .inr 1 ∧ letter 2 = .inr 0 ∧
    (∑ i, (a i).val) = (blocks j).length + 1 := by
  decide

theorem nonzero (i : Fin 3) (x : ℝ) (t : Times 2) :
    ∃ v, f (letter i) (a i) (x,t) v = 1 := by
  have ha : area (fun i => Pi.single i 1) = 1 := by
    change (Matrix.of (fun i : Fin 2 => Pi.single i (1 : ℝ))).det = 1
    simp [Matrix.det_fin_two]
  fin_cases i
  · exact ⟨_, ha⟩
  · exact ⟨![], rfl⟩
  · exact ⟨_, ha⟩

theorem integrable_zero (x : ℝ) :
    let top := fun t => TimeShuffle.Raw.topValue (q := fun i => (a i).val)
      (fun i => f (letter i) (a i)) 4 x t
    Integrable top (measure 3 1) ∧ ∀ᵐ t ∂measure 3 1, top t = 0 := by
  have h : ZeroFormAt (f (letter 1)) x := constantForm_zeroFormAt 1 x
  exact ⟨integrable_topValue_zeroForm (d := 1) f letter 1 h a 4,
    topValue_zeroForm_ae (d := 1) f letter 1 h a 4⟩

theorem raw_signed (m : Fin 3 → ℤ) (c : ℤ) (x : ℝ) :
    rawTerm (d := 1) f letter m c a x = 0 :=
  rawTerm_zeroForm f letter 1 (constantForm_zeroFormAt 1 x) m c a

theorem ungrouped (x : ℝ) :
    HasSum (fun z => expanded ![2, 0, 2] f z x) 0 :=
  hasSum_expanded_zeroForm _ (f := f) 1 (constantForm_zeroFormAt 1 x) (by decide)

theorem top_summand (x : ℝ) : expanded ![2, 0, 2] f ⟨j,a⟩ x = 0 :=
  expanded_zeroForm _ (f := f) 1 (constantForm_zeroFormAt 1 x) (by decide) _

end UATriangleTest

end

section

/-!
# The closed unary unit for a proper summand on an edge

The first coordinate carries the connection x dt. At x = 1 every
positive length contributes the rank-one projector divided by a factorial.
-/

open CategoryTheory Set GlobalResolutions GlobalResolutions.Kernel
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.Bar
open scoped Simplicial ContDiff Matrix.Norms.Operator

namespace UAEdgeConsumer

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def obj (i : Fin 2) : Fin 2 := i
def grade (_ : Fin 2) : ℤ := -3
def path (_ : Fin 1) : Fin 2 := 0
def m : Fin 0 → ℤ := Fin.elim0

def f : Input 0 → Forms ℝ M 1 := fun _ =>
  Fin.cases (motive := fun d : Fin 2 => Form ℝ M 1 d.val) 0
    (fun a => by
      rw [Fin.eq_zero a]
      exact fun z => z.1 • TimeShuffle.edgeOneForm (projector obj 0) ((), 0))

theorem smooth (i : Input 0) : SmoothForms univ (f i) := by
  intro a y _
  refine ⟨univ, _, isOpen_univ, mem_univ y, ?_, fun _ _ => rfl⟩
  cases a using Fin.cases with
  | zero => exact contDiffOn_const
  | succ a =>
    rw [Fin.eq_zero a]
    change ContDiffOn ℝ ∞
      (fun z : ℝ × Times 1 => z.1 • TimeShuffle.edgeOneForm (projector obj 0) ((), 0)) univ
    fun_prop

theorem framed (x : ℝ) : FramedAt obj grade path m f x := by
  intro i d z _ v r c h
  cases i with
  | inr a => exact Fin.elim0 a
  | inl a =>
    obtain rfl := Fin.eq_zero a
    cases d using Fin.cases with
    | zero => exact (h rfl).elim
    | succ b =>
      obtain rfl := Fin.eq_zero b
      change (x • (v (0 : Fin 1) 0 • projector obj 0)) r c ≠ 0 at h
      have hs := (matrixBlock obj 0 0).smul_mem x
        ((matrixBlock obj 0 0).smul_mem (v (0 : Fin 1) 0) (projector_mem_matrixBlock obj 0))
      obtain ⟨hr, hc⟩ := hs r c h
      exact ⟨hr, hc, by simp [grade, inputDegree]⟩

theorem flat (x : ℝ) : FlatAt f x := by
  intro a d z hz
  apply ContinuousAlternatingMap.ext
  intro v
  change curvature (f (.inl a)) d (x, z) v = 0
  rw [curvature, Pi.add_apply, Pi.add_apply, add_apply]
  cases d using Fin.cases with
  | zero =>
    rw [differential_zero, product_zero_apply]
    change (0 : M) + 0 * 0 = 0
    simp
  | succ b =>
    obtain rfl := Fin.eq_zero b
    change differential (f (.inl a)) 1 (x, z) v +
      product 1 (f (.inl a)) (f (.inl a)) 1 (x, z) v = 0
    have hs : (Finset.univ.filter (fun s : Fin 2 × Fin 2 =>
        s.1.val + s.2.val = (1 : Fin 2).val)) = {(0, 1), (1, 0)} := by decide
    rw [product_apply, hs, Finset.sum_pair (by decide), Pi.add_apply, add_apply,
      productPiece_zero_left, productPiece_zero_right]
    have hD : differential (f (.inl a)) 1 (x, z) v = 0 := by
      change exteriorDerivative (f (.inl a) 0) (x, z) v = 0
      rw [exteriorDerivative_zero_form _ _ hz]
      change fderivWithin ℝ (fun _ => (0 : M)) (ordered 1) z (v (0 : Fin 1)) = 0
      simp
    rw [hD]
    simp [f]

theorem positive_lengths (n : ℕ) :
    blockTerm m f (fun _ => n + 1) 1 = ((n + 1).factorial : ℝ)⁻¹ • projector obj 0 := by
  have he (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : edgeFactor f 1 s = projector obj 0 := by
    change (1 : ℝ) • ((1 : ℝ) • projector obj 0) = _
    rw [one_smul, one_smul]
  have hp : projector obj 0 ^ (n + 1) = projector obj 0 := by
    induction n with
    | zero => exact pow_one _
    | succ n ih =>
      rw [pow_succ, ih, projector_mul_of_mem_matrixBlock (projector_mem_matrixBlock obj 0)]
  have hw := fullWord_edge_const f (fun _ => n + 1) m (Nat.succ_pos _) 1 (projector obj 0) he
  rw [hp] at hw
  exact hw

theorem nonzero (n : ℕ) : blockTerm m f (fun _ => n + 1) 1 ≠ 0 := by
  rw [positive_lengths]
  refine smul_ne_zero (by positivity) ?_
  intro h
  have he := congrArg (fun A : M => A 0 0) h
  simp [projector, obj] at he

theorem words (x : ℝ) :
    FaceWordIdentities (Fin.elim0 : Fin 0 → ℤ) (fun _ => f (.inl 0)) x :=
  faceWordIdentities_of_le_one _ _ (fun _ => smooth (.inl 0)) (mem_univ x) le_rfl

theorem closed (x : ℝ) :
    letI := Raw.matrixCoeff ℝ grade
    let w := (framed x).twisting smooth uniqueDiffOn_univ (mem_univ x) (flat x) 0 (words x)
    (Raw.algebra (Δ[1] : SSet.{0}) M).D w w 0
      (faceSeries 0 (unaryConstant (f (.inl 0)) (projector obj (path 0))) x) = 0 :=
  (framed x).taylor_identity_closed smooth uniqueDiffOn_univ (mem_univ x) (flat x) 0 (words x)

end UAEdgeConsumer

end

section

/-!
# Same support, different structure forms

In a common two-coordinate frame both objects are on a single label.
One differential is zero, the other sends the second basis vector to the
first. The degree-zero identity matrix is a pure zero-form. Its Hom
differential is nonzero on both sides of the unary Taylor map.
-/

open Set CategoryTheory GlobalResolutions GlobalResolutions.Kernel
open GlobalResolutions.Kernel.Bar GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator Simplicial

namespace UAVertexTest

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev X : SSet.{0} := Δ[0]

def obj (_ : Fin 2) : Fin 1 := 0
def path (_ : Fin 2) : Fin 1 := 0
def grade (i : Fin 2) : ℤ := if i = 0 then 1 else 0

def d : M := Matrix.single 0 1 1

theorem square : d * d = 0 := by
  ext i j
  simp [d, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

theorem entry : d 0 1 = 1 := Matrix.single_apply_same _ _ _

def B (a : Fin 2) : M := if a = 0 then 0 else d

def f : Input 1 → Forms ℝ M 0 :=
  Sum.elim (fun a => constantForm ℝ 0 (B a)) (fun _ => constantForm ℝ 0 1)

theorem smooth (j : Input 1) : SmoothForms univ (f j) := by
  cases j with
  | inl a => exact smoothForms_constantForm _ (B a)
  | inr _ => exact smoothForms_constantForm _ 1

theorem flat : FlatAt f 0 := by
  intro i a z _
  rw [Fin.eq_zero a]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [curvature, Pi.add_apply, Pi.add_apply, add_apply, differential_zero, product_zero_apply]
  change (0 : M) + B i * B i = 0
  by_cases hi : i = 0 <;> simp [B, hi, square]

theorem frame : FramedAt obj grade path 0 f 0 := by
  intro i a z _ v r c h
  obtain rfl := Fin.eq_zero a
  refine ⟨rfl, rfl, ?_⟩
  cases i with
  | inl j =>
    change B j r c ≠ 0 at h
    by_cases hj : j = 0
    · simp [B, hj] at h
    · have hrc : 0 = r ∧ 1 = c := by simpa [B, hj, d, Matrix.single_apply] using h
      obtain ⟨rfl, rfl⟩ := hrc
      simp [grade, inputDegree]
  | inr j =>
    change (1 : M) r c ≠ 0 at h
    have eq : r = c := by simpa [Matrix.one_apply] using h
    simp [eq, inputDegree]

theorem slot_value : faceSeries 0 f 0 = 1 := by
  have h : ZeroFormAt (f (.inr 0)) 0 := constantForm_zeroFormAt (1 : M) 0
  rw [faceSeries_zeroForm_unary _ h]
  apply Raw.Cochain.ext
  intro p σ
  cases p <;> rfl

theorem source_test :
    homDifferential 0 (f (.inl 1)) (f (.inr 0)) (f (.inl 0)) 0 (0, 0) ![] 0 1 = 1 := by
  rw [homDifferential, zpow_zero, Pi.sub_apply, Pi.sub_apply, sub_apply,
    Pi.add_apply, Pi.add_apply, add_apply, Pi.smul_apply, Pi.smul_apply, smul_apply,
    one_smul, differential_zero, product_zero_apply, product_zero_apply]
  change ((0 : M) + d * 1 - 1 * 0) 0 1 = 1
  simpa using entry

local instance : Raw.Coeff M := Raw.matrixCoeff ℝ grade

def w (i : Fin 2) : TwistedPrism.Twisting (Raw.algebra X M) :=
  frame.twisting smooth uniqueDiffOn_univ (mem_univ 0) flat i (faceWordIdentities_vertex _ _ _)

theorem at_point (i : Fin 2) : (w i).r.val 0 (Face.top 0) = B i := by
  change (objectCochain obj path f 0 i).val 0 (Face.whole 0).simplex = _
  rw [objectCochain_vertex]
  rfl

theorem target_test :
    ((Raw.algebra X M).D (w 1) (w 0) 0 (faceSeries 0 f 0)).val 0 (Face.top 0) 0 1 = 1 := by
  rw [slot_value, TwistedPrism.Cochains.D_apply, mul_one, one_mul, koszul_zero, one_smul,
    Raw.Cochain.sub_val, Raw.Cochain.add_val, at_point, at_point]
  change ((0 : M) + d - 0) 0 1 = 1
  simpa using entry

theorem endomorphism_test (i : Fin 2) :
    (Raw.algebra X M).D (w i) (w i) 0 (faceSeries 0 f 0) = 0 := by
  rw [slot_value, TwistedPrism.Cochains.D_one]

end UAVertexTest

end

section

/-!
# Two copies of one graded summand

An identity between two separately indexed copies has its nonzero
coefficients in the corresponding mixed block. The unary images
compose to the projectors of the two copies.
-/

open CategoryTheory GlobalResolutions GlobalResolutions.Kernel
open GlobalResolutions.Kernel.Bar GlobalResolutions.Kernel.Twist
open scoped Simplicial Matrix.Norms.Operator

namespace UACopyTest

abbrev Index (l : ℕ) (n : Type*) := Fin (l + 1) × n
abbrev M (l : ℕ) (n : Type*) := Matrix (Index l n) (Index l n) ℝ

variable {l : ℕ} (n : Type*) [DecidableEq n]

def block (a b : Fin (l + 1)) : M l n :=
  Matrix.of fun r c => if r.1 = a ∧ c.1 = b ∧ r.2 = c.2 then 1 else 0

theorem diag (a : Fin (l + 1)) : block n a a = projector Prod.fst a := by
  ext r c
  rw [block, Matrix.of_apply, projector, Matrix.diagonal_apply]
  by_cases h : r = c
  · simp [h]
  rw [ite_eq_right h, ite_eq_right]
  exact fun ⟨hr, hc, hrc⟩ => h (Prod.ext (hr.trans hc.symm) hrc)

variable [Fintype n]

theorem block_mul (a b c : Fin (l + 1)) : block n a b * block n b c = block n a c := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, r.2)]
  · by_cases h : r.1 = a <;> simp [block, h]
  · intro j _ hj
    have h0 : block n a b r j = 0 := by
      rw [block, Matrix.of_apply, ite_eq_right]
      exact fun ⟨_, h₁, h₂⟩ => hj (Prod.ext h₁ h₂.symm)
    rw [h0, zero_mul]
  · simp

variable (p : ℕ)

def f (a b : Fin (l + 1)) : Input 1 → Forms Unit (M l n) p :=
  unaryConstant 0 (block n a b)

theorem frame (w : n → ℤ) (a b : Fin (l + 1)) :
    FramedAt Prod.fst (fun i => w i.2) ![b,a] 0 (f n p a b) () := by
  rintro (i | i) d z _ v r c h
  · exact (h rfl).elim
  · change constantForm Unit p (block n a b) d ((), z) v r c ≠ 0 at h
    by_cases hd : d = 0
    · subst d
      have ht : block n a b r c ≠ 0 := h
      have hx : r.1 = a ∧ c.1 = b ∧ r.2 = c.2 := by simpa [block] using ht
      rw [Fin.eq_zero i]
      exact ⟨hx.1, hx.2.1, by simp [hx.2.2, inputDegree]⟩
    · rw [constantForm_of_ne _ hd] at h
      exact (h rfl).elim

def u (a b : Fin (l + 1)) := faceSeries 0 (f n p a b) ()

theorem value (a b : Fin (l + 1)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (u n p a b).val q σ = if q = 0 then block n a b else 0 := by
  rw [u, faceSeries_zeroForm_unary _ (f := f n p a b) (constantForm_zeroFormAt _ ())]
  rfl

theorem visible (a b : Fin (l + 1)) (i : n) (σ : (Δ[p] : SSet.{0}) _⦋0⦌) :
    (u n p a b).val 0 σ (a, i) (b, i) = 1 := by
  simp [value, block]

theorem row (a b : Fin (l + 1)) (V : M l n) (i : n) (c : Index l n) :
    (block n a b * V) (a,i) c = V (b,i) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, i)]
  · simp [block]
  · intro j _ hj
    have hz : block n a b (a,i) j = 0 := by
      rw [block, Matrix.of_apply, ite_eq_right]
      exact fun ⟨_, h₁, h₂⟩ => hj (Prod.ext h₁ h₂.symm)
    rw [hz, zero_mul]
  · simp

theorem column (a b : Fin (l + 1)) (V : M l n) (r : Index l n) (i : n) :
    (V * block n a b) r (b,i) = V r (a,i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a,i)]
  · simp [block]
  · intro j _ hj
    have hz : block n a b j (b,i) = 0 := by
      rw [block, Matrix.of_apply, ite_eq_right]
      exact fun ⟨h₁, _, h₂⟩ => hj (Prod.ext h₁ h₂)
    rw [hz, mul_zero]
  · simp

theorem unchanged_sign (w : n → ℤ) (a b : Fin (l + 1)) (q : ℕ) :
    letI := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
    Raw.twist q (block n a b) = block n a b := by
  let _ := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
  have hm : block n a b ∈ Raw.Coeff.grade 0 := by
    apply (mem_matrixCoeff_iff (grade := fun i : Index l n => w i.2)).mpr
    intro i j h
    have h' : i.1 = a ∧ j.1 = b ∧ i.2 = j.2 := by simpa [block] using h
    simp [h'.2.2]
  rw [Raw.twist_apply q hm, zero_mul, koszul_zero, one_smul]

open GlobalResolutions.Raw GlobalResolutions.Prism

theorem left (w : n → ℤ) (a b : Fin (l + 1))
    (V : Cochain (Δ[p] : SSet.{0}) (M l n)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    letI := matrixCoeff ℝ (fun i : Index l n => w i.2)
    (u n p a b * V).val q σ = block n a b * V.val q σ := by
  let _ := matrixCoeff ℝ (fun i : Index l n => w i.2)
  cases q with
  | zero => simp [Cochain.mul_val, value, slice_full, twist_zero]
  | succ q =>
    rw [Cochain.mul_val, splits_succ_left]
    simp [value, slice_full, unchanged_sign n w]

theorem right (w : n → ℤ) (a b : Fin (l + 1))
    (V : Cochain (Δ[p] : SSet.{0}) (M l n)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    letI := matrixCoeff ℝ (fun i : Index l n => w i.2)
    (V * u n p a b).val q σ = V.val q σ * block n a b := by
  let _ := matrixCoeff ℝ (fun i : Index l n => w i.2)
  cases q with
  | zero => simp [Cochain.mul_val, value, slice_full, twist_zero]
  | succ q =>
    rw [Cochain.mul_val, splits_succ_right]
    simp [value, slice_full, twist_zero]

theorem row_action (w : n → ℤ) (a b : Fin (l + 1))
    (V : Cochain (Δ[p] : SSet.{0}) (M l n)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌)
    (i : n) (c : Index l n) :
    letI := matrixCoeff ℝ (fun i : Index l n => w i.2)
    (u n p a b * V).val q σ (a,i) c = V.val q σ (b,i) c := by
  let _ := matrixCoeff ℝ (fun i : Index l n => w i.2)
  rw [left n p w, row]

theorem column_action (w : n → ℤ) (a b : Fin (l + 1))
    (V : Cochain (Δ[p] : SSet.{0}) (M l n)) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌)
    (r : Index l n) (i : n) :
    letI := matrixCoeff ℝ (fun i : Index l n => w i.2)
    (V * u n p a b).val q σ r (b,i) = V.val q σ r (a,i) := by
  let _ := matrixCoeff ℝ (fun i : Index l n => w i.2)
  rw [right n p w, column]

theorem arbitrary_slot {k : ℕ} (m : Fin k → ℤ) (g : Input k → Forms Unit (M l n) p)
    (i : Fin k) (hk : 2 ≤ k) (a b : Fin (l + 1)) :
    faceSeries (Function.update m i 0)
        (Function.update g (.inr i) (constantForm Unit p (block n a b))) () = 0 := by
  refine faceSeries_zeroForm_higher _ i ?_ hk
  rw [Function.update_self]
  exact constantForm_zeroFormAt _ _

theorem compose (w : n → ℤ) (a b c : Fin (l + 1)) :
    letI := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
    u n p a b * u n p b c = u n p a c := by
  let _ := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
  apply Raw.Cochain.ext
  intro q σ
  rw [left n p w, value, value]
  split
  · exact block_mul n a b c
  · exact mul_zero _

theorem both (w : n → ℤ) (a b : Fin (l + 1)) :
    letI := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
    u n p a b * u n p b a = projectorVertex (Δ[p] : SSet.{0}) Prod.fst a ∧
    u n p b a * u n p a b = projectorVertex (Δ[p] : SSet.{0}) Prod.fst b := by
  let _ := Raw.matrixCoeff ℝ (fun i : Index l n => w i.2)
  rw [compose n p w, compose n p w, u, u, f, f, diag, diag,
    faceSeries_identity, faceSeries_identity]
  exact ⟨rfl,rfl⟩

end UACopyTest

end

end UnitChecks

#print axioms UnitChecks.UATriangleTest.smooth
#print axioms UnitChecks.UATriangleTest.flat
#print axioms UnitChecks.UATriangleTest.profile
#print axioms UnitChecks.UATriangleTest.nonzero
#print axioms UnitChecks.UATriangleTest.integrable_zero
#print axioms UnitChecks.UATriangleTest.raw_signed
#print axioms UnitChecks.UATriangleTest.ungrouped
#print axioms UnitChecks.UATriangleTest.top_summand
#print axioms UnitChecks.UAEdgeConsumer.smooth
#print axioms UnitChecks.UAEdgeConsumer.framed
#print axioms UnitChecks.UAEdgeConsumer.flat
#print axioms UnitChecks.UAEdgeConsumer.positive_lengths
#print axioms UnitChecks.UAEdgeConsumer.nonzero
#print axioms UnitChecks.UAEdgeConsumer.words
#print axioms UnitChecks.UAEdgeConsumer.closed
#print axioms UnitChecks.UAVertexTest.square
#print axioms UnitChecks.UAVertexTest.entry
#print axioms UnitChecks.UAVertexTest.smooth
#print axioms UnitChecks.UAVertexTest.flat
#print axioms UnitChecks.UAVertexTest.frame
#print axioms UnitChecks.UAVertexTest.slot_value
#print axioms UnitChecks.UAVertexTest.source_test
#print axioms UnitChecks.UAVertexTest.at_point
#print axioms UnitChecks.UAVertexTest.target_test
#print axioms UnitChecks.UAVertexTest.endomorphism_test
#print axioms UnitChecks.UACopyTest.diag
#print axioms UnitChecks.UACopyTest.block_mul
#print axioms UnitChecks.UACopyTest.frame
#print axioms UnitChecks.UACopyTest.value
#print axioms UnitChecks.UACopyTest.visible
#print axioms UnitChecks.UACopyTest.row
#print axioms UnitChecks.UACopyTest.column
#print axioms UnitChecks.UACopyTest.unchanged_sign
#print axioms UnitChecks.UACopyTest.left
#print axioms UnitChecks.UACopyTest.right
#print axioms UnitChecks.UACopyTest.row_action
#print axioms UnitChecks.UACopyTest.column_action
#print axioms UnitChecks.UACopyTest.arbitrary_slot
#print axioms UnitChecks.UACopyTest.compose
#print axioms UnitChecks.UACopyTest.both
