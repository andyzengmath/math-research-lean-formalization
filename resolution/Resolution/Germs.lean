module

public import Resolution.Algebra.Splice

/-!
# Fibres, values and germs

Matrices of germs are described by matrix-valued functions that are smooth near the point, and
exactness on germs by these functions. A polynomial matrix with smooth coefficients is compared with
its fibres, with the matrix-valued function that it defines on the tube, and with the germs of this
function.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### Matrices of germs and their representatives -/

section Representatives

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {l m n : Type}

/-- The matrix of the germs at `p` of a matrix of functions that are smooth near `p`. -/
def germMatrix {M : X → Matrix m n ℝ} (h : SmoothMatrix M p) : Matrix m n (SmoothGerm p) :=
  Matrix.of fun i j ↦ germAt (h i j)

/-- A matrix equation between germs holds if and only if it holds for representatives at all points
near `p`. -/
theorem germMatrix_mulVec [Finite m] [Fintype n] {M : X → Matrix m n ℝ}
    (h : SmoothMatrix M p) {f : X → n → ℝ} (hf : ∀ i, SmoothNear (fun x ↦ f x i) p)
    {g : X → m → ℝ} (hg : ∀ i, SmoothNear (fun x ↦ g x i) p) :
    (germMatrix h *ᵥ fun i ↦ germAt (hf i)) = (fun i ↦ germAt (hg i)) ↔
      ∀ᶠ x in 𝓝 p, M x *ᵥ f x = g x := by
  have entry (a : m) : (germMatrix h *ᵥ fun i ↦ germAt (hf i)) a =
      germAt (SmoothNear.sum fun b (_ : b ∈ Finset.univ) ↦ (h a b).mul (hf b)) :=
    sum_germAt (fun b ↦ (h a b).mul (hf b)) Finset.univ
  simp only [funext_iff, eventually_all, entry]
  exact forall_congr' fun a ↦ germAt_eq_iff

/-- A vector of smooth germs has a representative that is smooth near the point. -/
theorem exists_representative [Fintype n] (z : n → SmoothGerm p) :
    ∃ (f : X → n → ℝ) (h : SmoothNear f p),
      (fun i ↦ germAt (SmoothNear.pi_iff.mp h i)) = z := by
  choose f h e using fun i ↦ exists_germAt (z i)
  exact ⟨fun x i ↦ f i x, SmoothNear.pi_iff.mpr h, funext e⟩

/-- A vector of germs is a relation if and only if its representative is one near `p`. -/
theorem germMatrix_mulVec_eq_zero [Fintype n] [Finite m] {M : X → Matrix m n ℝ}
    (h : SmoothMatrix M p) {f : X → n → ℝ} (hf : ∀ i, SmoothNear (fun x ↦ f x i) p) :
    (germMatrix h *ᵥ fun i ↦ germAt (hf i)) = 0 ↔ ∀ᶠ x in 𝓝 p, M x *ᵥ f x = 0 :=
  germMatrix_mulVec h hf (g := fun _ _ ↦ 0) fun _ ↦ .const 0

/-- Exactness of matrices of germs, stated with representatives. -/
theorem exact_germMatrix_iff [Finite l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ}
    {N : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (hN : SmoothMatrix N p) :
    Function.Exact (germMatrix hN).mulVec (germMatrix hM).mulVec ↔
      (∀ᶠ x in 𝓝 p, M x * N x = 0) ∧
        ∀ z : X → m → ℝ, SmoothNear z p → (∀ᶠ x in 𝓝 p, M x *ᵥ z x = 0) →
          ∃ w : X → n → ℝ, SmoothNear w p ∧ ∀ᶠ x in 𝓝 p, N x *ᵥ w x = z x := by
  classical
  constructor
  · intro ex
    constructor
    · have column (j : n) : ∀ᶠ x in 𝓝 p, M x *ᵥ (N x).col j = 0 := by
        refine (germMatrix_mulVec_eq_zero hM (f := fun x i ↦ N x i j) fun i ↦ hN i j).mp ?_
        refine (ex _).mpr ⟨Pi.single j 1, ?_⟩
        rw [Matrix.mulVec_single_one]
        rfl
      filter_upwards [eventually_all.mpr column] with x hx
      ext i j
      exact congrFun (hx j) i
    · intro z hz cycle
      obtain ⟨w, hw⟩ := (ex _).mp
        ((germMatrix_mulVec_eq_zero hM (SmoothNear.pi_iff.mp hz)).mpr cycle)
      obtain ⟨w, sw, rfl⟩ := exists_representative w
      exact ⟨w, sw, (germMatrix_mulVec hN _ _).mp hw⟩
  · rintro ⟨zero, ex⟩ z
    obtain ⟨z, hz, rfl⟩ := exists_representative z
    rw [germMatrix_mulVec_eq_zero]
    constructor
    · intro cycle
      obtain ⟨w, sw, hw⟩ := ex z hz cycle
      exact ⟨_, (germMatrix_mulVec hN (SmoothNear.pi_iff.mp sw) (SmoothNear.pi_iff.mp hz)).mpr hw⟩
    · rintro ⟨w, hw⟩
      obtain ⟨w, sw, rfl⟩ := exists_representative w
      filter_upwards [zero, (germMatrix_mulVec hN _ _).mp hw] with x hx ex
      rw [← ex, Matrix.mulVec_mulVec, hx, Matrix.zero_mulVec]

end Representatives

/-! ### Polynomial matrices -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c l m n : ℕ}

/-- A polynomial with smooth coefficients is determined by its fibres. -/
theorem fibre_ext {P Q : Poly V c} (h : ∀ s : V, fibre s P = fibre s Q) : P = Q := by
  refine MvPolynomial.ext _ _ fun k ↦ Subtype.ext (funext fun s ↦ ?_)
  simpa using congrArg (fun p ↦ p.coeff k) (h s)

theorem fibre_mulVec (s : V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (v : Fin n → Poly V c) :
    (fun a ↦ fibre s ((A *ᵥ v) a)) = A.map (fibre s) *ᵥ fun b ↦ fibre s (v b) :=
  funext fun a ↦ RingHom.map_mulVec (fibre s) A v a

/-- Two polynomial matrices that form an exact pair in every fibre have product zero. -/
theorem mul_eq_zero_of_exact_fibre {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)}
    (h : ∀ s : V, Function.Exact (B.map (fibre s)).mulVec (A.map (fibre s)).mulVec) :
    A * B = 0 := by
  ext1 a b
  refine fibre_ext fun s ↦ ?_
  have entry := congrFun (congrFun (mul_eq_zero_of_exact_mulVec (h s)) a) b
  rw [← Matrix.map_mul] at entry
  simpa using entry

theorem map_fibre_shrink (le : V' ≤ V) (s : V') (A : Matrix (Fin m) (Fin n) (Poly V c)) :
    (A.map (shrink le)).map (fibre s) = A.map (fibre (⟨s.1, le s.2⟩ : V)) := by
  ext1 a b
  simp

/-- Restriction to smaller parameter sets is transitive. -/
theorem shrink_shrink {V'' : Opens E} (le : V' ≤ V) (le' : V'' ≤ V') (P : Poly V c) :
    shrink le' (shrink le P) = shrink (le'.trans le) P :=
  fibre_ext fun s ↦ by rw [fibre_shrink, fibre_shrink, fibre_shrink]

/-- Restriction to smaller parameter sets is transitive, for matrices. -/
theorem map_shrink_shrink {V'' : Opens E} (le : V' ≤ V) (le' : V'' ≤ V')
    (A : Matrix (Fin m) (Fin n) (Poly V c)) :
    (A.map (shrink le)).map (shrink le') = A.map (shrink (le'.trans le)) :=
  Matrix.ext fun a b ↦ shrink_shrink le le' (A a b)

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

/-- The value of a variable is the coordinate of the normal space. -/
theorem value_X (i : Fin c) {x : E × Coord c} (h : x.1 ∈ V) :
    value (X i : Poly V c) x = x.2 i := by
  simp [value_of_mem _ h, fibre]

theorem valueMatrix_mul (A : Matrix (Fin l) (Fin m) (Poly V c))
    (B : Matrix (Fin m) (Fin n) (Poly V c)) {x : E × Coord c} (h : x.1 ∈ V) :
    valueMatrix (A * B) x = valueMatrix A x * valueMatrix B x := by
  simp only [valueMatrix_of_mem _ h, Matrix.map_mul]

/-- If two polynomial matrices have product zero, then so have their values. -/
theorem valueMatrix_mul_eq_zero {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} (zero : A * B = 0) {x : E × Coord c} (h : x.1 ∈ V) :
    valueMatrix A x * valueMatrix B x = 0 := by
  rw [← valueMatrix_mul A B h, zero, valueMatrix_of_mem _ h]
  simp

theorem value_shrink (le : V' ≤ V) (P : Poly V c) {x : E × Coord c} (h : x.1 ∈ V') :
    value (shrink le P) x = value P x := by
  rw [value_of_mem _ h, value_of_mem _ (le h), fibre_shrink]

theorem valueMatrix_shrink (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (Poly V c))
    {x : E × Coord c} (h : x.1 ∈ V') : valueMatrix (A.map (shrink le)) x = valueMatrix A x := by
  ext1 a b
  exact value_shrink le _ h

/-- A matrix equation between germs of vector functions at a point of the tube holds if and only if
it holds for the functions at all points near this point. -/
theorem toGerm_mulVec (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c)
    {f : E × Coord c → Fin n → ℝ} (h : ∀ i, SmoothNear (fun x ↦ f x i) ((s : E), y))
    {g : E × Coord c → Fin m → ℝ} (k : ∀ i, SmoothNear (fun x ↦ g x i) ((s : E), y)) :
    (A.map (toGerm s y) *ᵥ fun i ↦ germAt (h i)) = (fun i ↦ germAt (k i)) ↔
      ∀ᶠ x in 𝓝 ((s : E), y), valueMatrix A x *ᵥ f x = g x :=
  germMatrix_mulVec (smoothMatrix_valueMatrix A s y) h k

/-- Exactness of the modules of smooth germs, stated with representatives. -/
theorem exact_toGerm_iff {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c} :
    Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec ↔
      (∀ᶠ x in 𝓝 ((s : E), y), valueMatrix A x * valueMatrix B x = 0) ∧
        ExactNear (valueMatrix A) (valueMatrix B) ((s : E), y) :=
  exact_germMatrix_iff (smoothMatrix_valueMatrix A s y) (smoothMatrix_valueMatrix B s y)

/-- Exactness of representatives gives exactness of the modules of smooth germs. -/
theorem exact_toGerm_of_exactNear {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c} (zero : A * B = 0)
    (h : ExactNear (valueMatrix A) (valueMatrix B) ((s : E), y)) :
    Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec := by
  refine exact_toGerm_iff.mpr ⟨?_, h⟩
  filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx using valueMatrix_mul_eq_zero zero hx

/-- The germs of a polynomial matrix do not change under restriction of the parameters. -/
theorem map_toGerm_shrink (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V')
    (y : Coord c) :
    (A.map (shrink le)).map (toGerm s y) = A.map (toGerm (⟨s, le s.2⟩ : V) y) := by
  ext1 i j
  refine (germAt_eq_iff (hf := smoothNear_value _ s y)
    (hg := smoothNear_value (A i j) (⟨s, le s.2⟩ : V) y)).mpr ?_
  filter_upwards [(isOpen_tube V' c).mem_nhds s.2] with x hx using value_shrink le _ hx

/-- Restriction to a smaller parameter set does not change the stalks of the smooth image. -/
theorem imageAt_shrink (le : V' ≤ V) (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V')
    (y : Coord c) : imageAt (A.map (shrink le)) s y = imageAt A ⟨s, le s.2⟩ y := by
  rw [imageAt, imageAt, map_toGerm_shrink]

end Resolution
