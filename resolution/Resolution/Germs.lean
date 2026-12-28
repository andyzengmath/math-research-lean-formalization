module

public import Resolution.Basic

/-!
# Fibres, values and germs

Comparison between polynomial matrices with smooth coefficients, their fibres, the matrix-valued
functions they define on the tube, and their germs.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c l m n : ℕ}

/-- A polynomial with smooth coefficients is determined by its fibres. -/
theorem fibre_ext {P Q : Poly V c} (h : ∀ s : V, fibre s P = fibre s Q) : P = Q := by
  refine MvPolynomial.ext _ _ fun k ↦ Subtype.ext (funext fun s ↦ ?_)
  simpa using congrArg (fun p ↦ p.coeff k) (h s)

theorem fibre_mulVec (s : V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (v : Fin n → Poly V c) :
    (fun a ↦ fibre s ((A *ᵥ v) a)) = A.map (fibre s) *ᵥ fun b ↦ fibre s (v b) :=
  funext fun a ↦ RingHom.map_mulVec (fibre s) A v a

/-- Two composable polynomial matrices with fibrewise zero product have product zero. -/
theorem mul_eq_zero_of_fibre {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ s : V, A.map (fibre s) * B.map (fibre s) = 0) : A * B = 0 := by
  ext1 a b
  refine fibre_ext fun s ↦ ?_
  have entry := congrFun (congrFun (h s) a) b
  rw [← Matrix.map_mul] at entry
  simpa using entry

/-- Fibrewise exactness gives product zero. -/
theorem mul_eq_zero_of_exact {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ s : V, Function.Exact (B.map (fibre s)).mulVec (A.map (fibre s)).mulVec) :
    A * B = 0 := by
  refine mul_eq_zero_of_fibre fun s ↦ ?_
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  exact (h s _).mpr ⟨_, rfl⟩

@[simp] theorem map_fibre_shrink (le : V' ≤ V) (s : V') (A : Matrix (Fin m) (Fin n) (Poly V c)) :
    (A.map (shrink le)).map (fibre s) = A.map (fibre (⟨s.1, le s.2⟩ : V)) := by
  ext1 a b
  simp

/-- The matrix-valued function on the tube defined by a polynomial matrix. -/
def valueMatrix (A : Matrix (Fin m) (Fin n) (Poly V c)) (x : E × Coord c) :
    Matrix (Fin m) (Fin n) ℝ :=
  A.map fun P ↦ value P x

theorem valueMatrix_of_mem (A : Matrix (Fin m) (Fin n) (Poly V c)) {x : E × Coord c}
    (h : x.1 ∈ V) : valueMatrix A x = (A.map (fibre ⟨x.1, h⟩)).map (eval x.2) := by
  ext1 a b
  exact value_of_mem _ h

theorem smoothMatrix_valueMatrix (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    SmoothMatrix (valueMatrix A) ((s : E), y) :=
  fun a b ↦ smoothNear_value (A a b) s y

theorem value_mul {P Q : Poly V c} {x : E × Coord c} (h : x.1 ∈ V) :
    value (P * Q) x = value P x * value Q x := by
  simp only [value_of_mem _ h, map_mul]

theorem valueMatrix_mul (A : Matrix (Fin l) (Fin m) (Poly V c))
    (B : Matrix (Fin m) (Fin n) (Poly V c)) {x : E × Coord c} (h : x.1 ∈ V) :
    valueMatrix (A * B) x = valueMatrix A x * valueMatrix B x := by
  simp only [valueMatrix_of_mem _ h, Matrix.map_mul]

theorem value_shrink (le : V' ≤ V) (P : Poly V c) {x : E × Coord c} (h : x.1 ∈ V') :
    value (shrink le P) x = value P x := by
  rw [value_of_mem _ h, value_of_mem _ (le h), fibre_shrink]

theorem valueMatrix_shrink (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (Poly V c))
    {x : E × Coord c} (h : x.1 ∈ V') : valueMatrix (A.map (shrink le)) x = valueMatrix A x := by
  ext1 a b
  exact value_shrink le _ h

/-- A vector of smooth germs is represented by a function smooth near the point. -/
theorem exists_representative {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    (z : Fin n → SmoothGerm p) :
    ∃ (f : X → Fin n → ℝ) (h : ∀ i, SmoothNear (fun x ↦ f x i) p), ∀ i, germAt (h i) = z i := by
  choose f h e using fun i ↦ exists_germAt (z i)
  exact ⟨fun x i ↦ f i x, h, e⟩

/-- The germ of a matrix applied to the germ of a vector function. -/
theorem toGerm_mulVec (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c)
    {f : E × Coord c → Fin n → ℝ} (h : ∀ i, SmoothNear (fun x ↦ f x i) ((s : E), y))
    {g : E × Coord c → Fin m → ℝ} (k : ∀ i, SmoothNear (fun x ↦ g x i) ((s : E), y)) :
    (A.map (toGerm s y) *ᵥ fun i ↦ germAt (h i)) = (fun i ↦ germAt (k i)) ↔
      ∀ᶠ x in 𝓝 ((s : E), y), valueMatrix A x *ᵥ f x = g x := by
  have entry (a : Fin m) : ((A.map (toGerm s y) *ᵥ fun i ↦ germAt (h i)) a : SmoothGerm _).1 =
      ((fun x ↦ (valueMatrix A x *ᵥ f x) a : E × Coord c → ℝ) : Germ (𝓝 ((s : E), y)) ℝ) := by
    have push : ∀ (t : Finset (Fin n)),
        ((∑ b ∈ t, toGerm s y (A a b) * germAt (h b) : SmoothGerm ((s : E), y))).1 =
          ((fun x ↦ ∑ b ∈ t, value (A a b) x * f x b : E × Coord c → ℝ) :
            Germ (𝓝 ((s : E), y)) ℝ) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp; rfl
      | insert b t hb ih =>
        simp only [Finset.sum_insert hb]
        rw [Subring.coe_add, ih]
        rfl
    exact push Finset.univ
  rw [funext_iff]
  simp only [funext_iff, eventually_all]
  refine forall_congr' fun a ↦ ?_
  rw [Subtype.ext_iff, entry a]
  exact Germ.coe_eq

/-- Exactness of representatives gives exactness of the modules of smooth germs. -/
theorem exact_toGerm_of_exactNear {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c} (zero : A * B = 0)
    (h : ExactNear (valueMatrix A) (valueMatrix B) ((s : E), y)) :
    Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec := by
  intro z
  constructor
  · intro hz
    obtain ⟨f, hf, rfl⟩ : ∃ (f : E × Coord c → Fin m → ℝ)
        (h : ∀ i, SmoothNear (fun x ↦ f x i) ((s : E), y)), (fun i ↦ germAt (h i)) = z := by
      obtain ⟨f, h, e⟩ := exists_representative z
      exact ⟨f, h, funext e⟩
    have near := (toGerm_mulVec A s y hf (g := fun _ _ ↦ 0) fun _ ↦ .const 0).mp hz
    obtain ⟨w, sw, ew⟩ := h f (SmoothNear.pi_iff.mpr hf) near
    exact ⟨_, (toGerm_mulVec B s y (SmoothNear.pi_iff.mp sw) hf).mpr ew⟩
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero]
    simp

end Resolution
