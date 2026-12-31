module

public import Resolution.Examples.Resonance
public import Resolution.Quadratic.Algebroid
public import Resolution.Quadratic.Calculus

/-!
# The dg Lie algebroid of the resonance example

The resolution `0 → 𝓐 ε → 𝓐³ → 𝓕 → 0` of the module of the fields `x Z₁`, `y Z₁`, `(x² + y²) Z₂` is
a strict dg Lie algebroid with `d ε = -y e₁ + x e₂`, `[e₁, e₂] = x e₁ + y e₂` and
`[eᵢ, e₃] = [eᵢ, ε] = 0` (Example 3.6 of the paper). The structure only uses that `Z₁` and `Z₂` are
commuting derivations with `Z₁ x = -y`, `Z₁ y = x`, `Z₂ x = Z₂ y = 0`, so it is first constructed
over an arbitrary commutative ring with these data. For a function `η` of the parameter, the
operator `h` with `h e₃ = -η ε` is a derivation of the bracket, and `d h + h d` is the derivation
with `e₃ ↦ η (y e₁ - x e₂)`. Its matrix is the transpose of the resonance `N` of the example.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- Two commuting derivations of a ring and two elements `x`, `y`, such that the first derivation is
the rotation of the plane with the coordinates `x`, `y`, and the second one annihilates `x`
and `y`. -/
structure ResonanceData (𝕜 R : Type) [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] where
  /-- The first coordinate. -/
  x : R
  /-- The second coordinate. -/
  y : R
  /-- The rotation of the plane of the coordinates `x` and `y`. -/
  rotation : Derivation 𝕜 R R
  /-- A derivation that annihilates `x` and `y`. -/
  transverse : Derivation 𝕜 R R
  comm : ⁅rotation, transverse⁆ = 0
  rotation_x : rotation x = -y
  rotation_y : rotation y = x
  transverse_x : transverse x = 0
  transverse_y : transverse y = 0

/-- The grading of `R³ × R`: the factor `R³` has degree zero and the factor `R` has
degree `-1`. -/
def resonancePart (R : Type) [CommRing R] : ℕ → Submodule R ((Fin 3 → R) × R)
  | 0 => LinearMap.range (LinearMap.inl R (Fin 3 → R) R)
  | 1 => LinearMap.range (LinearMap.inr R (Fin 3 → R) R)
  | _ + 2 => ⊥

/-- An element of degree zero has no component in the second factor. -/
private theorem resonanceAlgebroid_snd {R : Type} [CommRing R] {a : (Fin 3 → R) × R}
    (h : a ∈ resonancePart R 0) : a.2 = 0 := by
  obtain ⟨u, rfl⟩ := h
  rfl

/-- An element of negative degree has no component in the first factor. -/
private theorem resonanceAlgebroid_fst {R : Type} [CommRing R] {i : ℕ} {a : (Fin 3 → R) × R}
    (h : a ∈ resonancePart R (i + 1)) : a.1 = 0 := by
  match i, h with
  | 0, h =>
    obtain ⟨u, rfl⟩ := h
    rfl
  | i + 1, h => exact congrArg Prod.fst (show a = 0 from h)

theorem isInternal_resonancePart (R : Type) [CommRing R] :
    DirectSum.IsInternal (resonancePart R) := by
  have h : IsCompl (resonancePart R 0) (resonancePart R 1) := LinearMap.isCompl_range_inl_inr
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i ↦ ?_)
    (top_unique (h.sup_eq_top.ge.trans (sup_le (le_iSup _ 0) (le_iSup _ 1))))
  match i with
  | 0 =>
    refine h.disjoint.mono_right (iSup₂_le fun j hj ↦ ?_)
    match j with
    | 0 => exact absurd rfl hj
    | 1 => exact le_rfl
    | j + 2 => exact bot_le
  | 1 =>
    refine h.disjoint.symm.mono_right (iSup₂_le fun j hj ↦ ?_)
    match j with
    | 0 => exact le_rfl
    | 1 => exact absurd rfl hj
    | j + 2 => exact bot_le
  | i + 2 => exact disjoint_bot_left

namespace ResonanceData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (A : ResonanceData 𝕜 R)

/-- The anchor, given by the derivations `x Z₁`, `y Z₁` and `(x² + y²) Z₂`. -/
def anchor : (Fin 3 → R) × R →ₗ[R] Derivation 𝕜 R R :=
  Fintype.linearCombination R
    ![A.x • A.rotation, A.y • A.rotation, (A.x ^ 2 + A.y ^ 2) • A.transverse] ∘ₗ
      LinearMap.fst R (Fin 3 → R) R

/-- The differential, given by `d ε = -y e₁ + x e₂`. -/
def differential : (Fin 3 → R) × R →ₗ[R] (Fin 3 → R) × R :=
  LinearMap.inl R (Fin 3 → R) R ∘ₗ LinearMap.toSpanSingleton R (Fin 3 → R) ![-A.y, A.x, 0] ∘ₗ
    LinearMap.snd R (Fin 3 → R) R

/-- The bracket of two elements. The frame has the only nonzero bracket `[e₁, e₂] = x e₁ + y e₂`,
and the other terms are the derivatives of the coefficients along the anchor. -/
def lie (a b : (Fin 3 → R) × R) : (Fin 3 → R) × R :=
  ((a.1 0 * b.1 1 - a.1 1 * b.1 0) • ![A.x, A.y, 0] +
      ((fun i ↦ A.anchor a (b.1 i)) - fun i ↦ A.anchor b (a.1 i)),
    A.anchor a b.2 - A.anchor b a.2)

/-- The components of the bracket in the first factor. -/
private theorem resonanceAlgebroid_lie_fst (a b : (Fin 3 → R) × R) (i : Fin 3) :
    (A.lie a b).1 i = (a.1 0 * b.1 1 - a.1 1 * b.1 0) * ![A.x, A.y, 0] i +
      (A.anchor a (b.1 i) - A.anchor b (a.1 i)) := rfl

/-- The component of the bracket in the second factor. -/
private theorem resonanceAlgebroid_lie_snd (a b : (Fin 3 → R) × R) :
    (A.lie a b).2 = A.anchor a b.2 - A.anchor b a.2 := rfl

theorem lie_add (a b c : (Fin 3 → R) × R) : A.lie a (b + c) = A.lie a b + A.lie a c := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Pi.add_apply, map_add, add_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, map_add, add_apply]
    ring

theorem add_lie (a b c : (Fin 3 → R) × R) : A.lie (a + b) c = A.lie a c + A.lie b c := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Pi.add_apply, map_add, add_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, map_add, add_apply]
    ring

/-- The bracket as an additive map in each argument. -/
def bracket : (Fin 3 → R) × R →+ (Fin 3 → R) × R →+ (Fin 3 → R) × R :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (A.lie a) (A.lie_add a)) fun a b ↦
    AddMonoidHom.ext fun c ↦ A.add_lie a b c

theorem anchor_apply (a : (Fin 3 → R) × R) (g : R) :
    A.anchor a g = (a.1 0 * A.x + a.1 1 * A.y) * A.rotation g +
      a.1 2 * (A.x ^ 2 + A.y ^ 2) * A.transverse g := by
  simp only [anchor, LinearMap.comp_apply, LinearMap.fst_apply, Fintype.linearCombination_apply,
    Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, Matrix.cons_val]
  ring

theorem anchor_lie (a b : (Fin 3 → R) × R) : A.anchor (A.lie a b) = ⁅A.anchor a, A.anchor b⁆ := by
  refine Derivation.ext fun g ↦ ?_
  have comm : A.rotation (A.transverse g) = A.transverse (A.rotation g) := by
    have h := DFunLike.congr_fun A.comm g
    rwa [Derivation.commutator_apply, zero_apply, sub_eq_zero] at h
  rw [Derivation.commutator_apply]
  simp only [anchor_apply, resonanceAlgebroid_lie_fst, map_add, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, A.rotation_x, A.rotation_y, A.transverse_x,
    A.transverse_y, comm]
  simp
  ring

/-- The values of the differential. -/
private theorem resonanceAlgebroid_differential (a : (Fin 3 → R) × R) :
    A.differential a = (a.2 • ![-A.y, A.x, 0], 0) := rfl

theorem anchor_differential (a : (Fin 3 → R) × R) : A.anchor (A.differential a) = 0 := by
  refine Derivation.ext fun g ↦ ?_
  rw [anchor_apply, resonanceAlgebroid_differential]
  simp
  ring

theorem lie_smul (a : (Fin 3 → R) × R) (h : R) (b : (Fin 3 → R) × R) :
    A.lie a (h • b) = h • A.lie a b + A.anchor a h • b := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Derivation.leibniz, map_smul, smul_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Derivation.leibniz, map_smul, smul_apply]
    ring

/-- The anchor only depends on the component in the first factor. -/
private theorem resonanceAlgebroid_anchor {a : (Fin 3 → R) × R} (h : a.1 = 0) :
    A.anchor a = 0 := by
  simp [anchor, h]

/-- The bracket of two elements without components in the first factor vanishes. -/
private theorem resonanceAlgebroid_lie_eq_zero {a b : (Fin 3 → R) × R} (ha : a.1 = 0)
    (hb : b.1 = 0) : A.lie a b = 0 := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp [resonanceAlgebroid_lie_fst, ha, hb]
  · simp [resonanceAlgebroid_lie_snd, resonanceAlgebroid_anchor, ha, hb]

theorem lie_mem {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) : A.lie a b ∈ resonancePart R (i + j) := by
  match i, j with
  | 0, 0 =>
    refine ⟨(A.lie a b).1, Prod.ext rfl ?_⟩
    simp [resonanceAlgebroid_lie_snd, resonanceAlgebroid_snd ha, resonanceAlgebroid_snd hb]
  | 0, 1 =>
    refine ⟨(A.lie a b).2, Prod.ext (funext fun k ↦ ?_) rfl⟩
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, resonanceAlgebroid_fst hb]
  | 1, 0 =>
    refine ⟨(A.lie a b).2, Prod.ext (funext fun k ↦ ?_) rfl⟩
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, resonanceAlgebroid_fst ha]
  | 0, j + 2 =>
    obtain rfl : b = 0 := hb
    rw [show A.lie a 0 = 0 from map_zero (A.bracket a)]
    exact zero_mem _
  | i + 2, 0 =>
    obtain rfl : a = 0 := ha
    rw [show A.lie 0 b = 0 from DFunLike.congr_fun (map_zero A.bracket) b]
    exact zero_mem _
  | i + 1, j + 1 =>
    rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) (resonanceAlgebroid_fst hb)]
    exact zero_mem _

/-- The bracket is skew-symmetric, without signs. -/
private theorem resonanceAlgebroid_skew (a b : (Fin 3 → R) × R) : A.lie b a = -A.lie a b := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [resonanceAlgebroid_lie_fst, Prod.fst_neg, Pi.neg_apply]
    ring
  · simp only [resonanceAlgebroid_lie_snd, Prod.snd_neg]
    ring

theorem lie_skew {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) : A.lie b a = -((-1 : R) ^ (i * j) • A.lie a b) := by
  rw [resonanceAlgebroid_skew]
  match i, j with
  | 0, j => simp
  | i, 0 => simp
  | i + 1, j + 1 =>
    simp [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) (resonanceAlgebroid_fst hb)]

/-- The Jacobi identity without signs. -/
private theorem resonanceAlgebroid_jacobi (a b c : (Fin 3 → R) × R) :
    A.lie a (A.lie b c) = A.lie (A.lie a b) c + A.lie b (A.lie a c) := by
  have h (u v : (Fin 3 → R) × R) (g : R) : A.anchor (A.lie u v) g =
      A.anchor u (A.anchor v g) - A.anchor v (A.anchor u g) := by
    rw [anchor_lie, Derivation.commutator_apply]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [Prod.fst_add, Pi.add_apply, resonanceAlgebroid_lie_fst, h, map_add, map_sub,
      Derivation.leibniz, smul_eq_mul]
    simp only [anchor_apply]
    fin_cases i <;> simp [A.rotation_x, A.rotation_y, A.transverse_x, A.transverse_y] <;> ring
  · simp only [Prod.snd_add, resonanceAlgebroid_lie_snd, h, map_sub]
    ring

/-- **The graded Jacobi identity.** -/
theorem lie_jacobi {i j : ℕ} {a b : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (hb : b ∈ resonancePart R j) (c : (Fin 3 → R) × R) :
    A.lie a (A.lie b c) = A.lie (A.lie a b) c + (-1 : R) ^ (i * j) • A.lie b (A.lie a c) := by
  rw [resonanceAlgebroid_jacobi]
  match i, j with
  | 0, j => simp
  | i, 0 => simp
  | i + 1, j + 1 =>
    have h := resonanceAlgebroid_fst ha
    rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst hb), smul_zero]
    funext k
    simp [resonanceAlgebroid_lie_fst, resonanceAlgebroid_anchor, h]

theorem differential_mem {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R (i + 1)) :
    A.differential a ∈ resonancePart R i := by
  match i with
  | 0 => exact ⟨_, rfl⟩
  | i + 1 =>
    obtain rfl : a = 0 := ha
    rw [map_zero]
    exact zero_mem _

theorem differential_zero {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R 0) :
    A.differential a = 0 := by
  rw [resonanceAlgebroid_differential, resonanceAlgebroid_snd ha, zero_smul]
  rfl

theorem differential_differential (a : (Fin 3 → R) × R) :
    A.differential (A.differential a) = 0 := by
  rw [resonanceAlgebroid_differential, resonanceAlgebroid_differential, zero_smul]
  rfl

theorem anchor_zero {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R (i + 1)) :
    A.anchor a = 0 :=
  A.resonanceAlgebroid_anchor (resonanceAlgebroid_fst ha)

/-- The bracket of an element with a boundary. -/
private theorem resonanceAlgebroid_lie_differential (a b : (Fin 3 → R) × R) :
    A.lie a (A.differential b) = (A.anchor a b.2 • ![-A.y, A.x, 0], 0) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · rw [resonanceAlgebroid_lie_fst, anchor_differential]
    simp only [resonanceAlgebroid_differential, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
    simp only [anchor_apply]
    fin_cases i <;> simp [A.rotation_x, A.rotation_y, A.transverse_x, A.transverse_y] <;> ring
  · rw [resonanceAlgebroid_lie_snd, anchor_differential]
    simp [resonanceAlgebroid_differential]

/-- **The differential is a derivation of the bracket.** -/
theorem differential_lie {i : ℕ} {a : (Fin 3 → R) × R} (ha : a ∈ resonancePart R i)
    (b : (Fin 3 → R) × R) :
    A.differential (A.lie a b) =
      A.lie (A.differential a) b + (-1 : R) ^ i • A.lie a (A.differential b) := by
  have sign : (-1 : R) ^ i • A.lie a (A.differential b) = A.lie a (A.differential b) := by
    match i with
    | 0 => simp
    | i + 1 =>
      have h : A.lie a (A.differential b) = 0 := by
        rw [resonanceAlgebroid_lie_differential, A.anchor_zero ha, zero_apply, zero_smul]
        rfl
      rw [h, smul_zero]
  rw [sign, A.resonanceAlgebroid_skew b (A.differential a), resonanceAlgebroid_lie_differential,
    resonanceAlgebroid_lie_differential, resonanceAlgebroid_differential,
    resonanceAlgebroid_lie_snd, sub_smul, Prod.neg_mk, neg_zero, Prod.mk_add_mk, add_zero,
    neg_add_eq_sub]

/-- **The strict dg Lie algebroid** with the bracket `[e₁, e₂] = x e₁ + y e₂` and the differential
`d ε = -y e₁ + x e₂`. -/
def algebroid : StrictDGLieAlgebroid 𝕜 R ((Fin 3 → R) × R) where
  part := resonancePart R
  isInternal := isInternal_resonancePart R
  d := A.differential
  bracket := A.bracket
  anchor := A.anchor
  d_mem := A.differential_mem
  d_zero := A.differential_zero
  d_d := A.differential_differential
  bracket_mem := A.lie_mem
  anchor_zero := A.anchor_zero
  skew := A.lie_skew
  jacobi := A.lie_jacobi
  leibniz := A.lie_smul
  d_bracket := A.differential_lie
  anchor_bracket := A.anchor_lie
  anchor_d := A.anchor_differential

/-- The operator `h` of degree `-1` with `h e₃ = -η ε` and `h e₁ = h e₂ = 0`. -/
def homotopy (η : R) : (Fin 3 → R) × R →ₗ[R] (Fin 3 → R) × R :=
  LinearMap.inr R (Fin 3 → R) R ∘ₗ ((-η) • LinearMap.proj 2) ∘ₗ LinearMap.fst R (Fin 3 → R) R

/-- **The resonance is exact in the complex of derivations.** If `η` is annihilated by `Z₁` and
`Z₂`, then the operator `h` is a derivation of the bracket, and `d h + h d` is the derivation `Nᵀ`
with `e₃ ↦ η (y e₁ - x e₂)` that vanishes on the other members of the frame. -/
theorem homotopy_derivation {η : R} (h₁ : A.rotation η = 0) (h₂ : A.transverse η = 0) :
    (∀ {i : ℕ} {a : (Fin 3 → R) × R}, a ∈ resonancePart R i → ∀ b,
      homotopy η (A.lie a b) =
        A.lie (homotopy η a) b + (-1 : R) ^ i • A.lie a (homotopy η b)) ∧
      ∀ a, A.differential (homotopy η a) + homotopy η (A.differential a) =
        ((a.1 2 * η) • ![A.y, -A.x, 0], 0) := by
  have h (a : (Fin 3 → R) × R) : homotopy η a = (0, -η * a.1 2) := rfl
  refine ⟨fun {i a} ha b ↦ ?_, fun a ↦ ?_⟩
  · have sign : (-1 : R) ^ i • A.lie a (homotopy η b) = A.lie a (homotopy η b) := by
      match i with
      | 0 => simp
      | i + 1 => rw [A.resonanceAlgebroid_lie_eq_zero (resonanceAlgebroid_fst ha) rfl, smul_zero]
    have zero (u : (Fin 3 → R) × R) : A.anchor (homotopy η u) = 0 :=
      A.resonanceAlgebroid_anchor rfl
    have const (u : (Fin 3 → R) × R) : A.anchor u η = 0 := by rw [anchor_apply, h₁, h₂]; ring
    rw [sign]
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · rw [Prod.fst_add, Pi.add_apply, resonanceAlgebroid_lie_fst, resonanceAlgebroid_lie_fst,
        zero, zero]
      simp [h]
    · rw [Prod.snd_add, resonanceAlgebroid_lie_snd, resonanceAlgebroid_lie_snd, zero, zero]
      simp [h, resonanceAlgebroid_lie_fst, const]
      ring
  · rw [h, h, resonanceAlgebroid_differential, resonanceAlgebroid_differential]
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · fin_cases k <;> simp <;> ring
    · simp

end ResonanceData

/-! ### Smooth germs -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}

theorem smoothNear_coordinate (p : E × Coord c) (i : Fin c) :
    SmoothNear (fun x : E × Coord c ↦ x.2 i) p :=
  .of_contDiff (contDiff_pi.mp contDiff_snd i)

/-- The germ of a normal coordinate. -/
def coordinateGerm (p : E × Coord c) (i : Fin c) : SmoothGerm p :=
  germAt (smoothNear_coordinate p i)

theorem smoothNear_firstRotation (p : E × Coord 4) : SmoothNear firstRotation p :=
  .of_contDiff contDiff_firstRotation

theorem smoothNear_secondRotation (p : E × Coord 4) : SmoothNear secondRotation p :=
  .of_contDiff contDiff_secondRotation

theorem alongField_rotations_comm (p : E × Coord 4) :
    ⁅alongField (smoothNear_firstRotation p), alongField (smoothNear_secondRotation p)⁆ = 0 :=
  alongField_comm _ _ (.of_forall lieBracket_rotations)

/-- The derivative of the germ of a coordinate along a field is the germ of its component. -/
private theorem resonanceAlgebroid_alongField {p : E × Coord c} {Y : E × Coord c → E × Coord c}
    (hY : SmoothNear Y p) {i : Fin c} {f : E × Coord c → ℝ} (hf : SmoothNear f p)
    (h : ∀ x, (Y x).2 i = f x) : alongField hY (coordinateGerm p i) = germAt hf := by
  rw [coordinateGerm, alongField_germAt, germAt_eq_iff]
  refine .of_forall fun x ↦ Eq.trans ?_ (h x)
  exact fderiv_coordinate i x (Y x)

theorem alongField_firstRotation_zero (p : E × Coord 4) :
    alongField (smoothNear_firstRotation p) (coordinateGerm p 0) = -coordinateGerm p 1 :=
  resonanceAlgebroid_alongField _ (smoothNear_coordinate p 1).neg fun _ ↦ rfl

theorem alongField_firstRotation_one (p : E × Coord 4) :
    alongField (smoothNear_firstRotation p) (coordinateGerm p 1) = coordinateGerm p 0 :=
  resonanceAlgebroid_alongField _ (smoothNear_coordinate p 0) fun _ ↦ rfl

theorem alongField_secondRotation_zero (p : E × Coord 4) :
    alongField (smoothNear_secondRotation p) (coordinateGerm p 0) = 0 :=
  resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl

theorem alongField_secondRotation_one (p : E × Coord 4) :
    alongField (smoothNear_secondRotation p) (coordinateGerm p 1) = 0 :=
  resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl

/-- The ring of smooth germs with the coordinates `x`, `y` and the two rotations. -/
def resonanceData (p : E × Coord 4) : ResonanceData ℝ (SmoothGerm p) where
  x := coordinateGerm p 0
  y := coordinateGerm p 1
  rotation := alongField (smoothNear_firstRotation p)
  transverse := alongField (smoothNear_secondRotation p)
  comm := by exact alongField_rotations_comm p
  rotation_x := by exact alongField_firstRotation_zero p
  rotation_y := by exact alongField_firstRotation_one p
  transverse_x := by exact alongField_secondRotation_zero p
  transverse_y := by exact alongField_secondRotation_one p

/-- The derivation along a multiple of a field is the multiple of the derivation. -/
private theorem resonanceAlgebroid_alongField_smul {p : E × Coord c}
    {Y Z : E × Coord c → E × Coord c} {h : E × Coord c → ℝ} (hY : SmoothNear Y p)
    (hh : SmoothNear h p) (hZ : SmoothNear Z p) (e : ∀ x, Z x = h x • Y x) :
    alongField hZ = germAt hh • alongField hY := by
  refine Derivation.ext fun g ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_germAt g
  refine (germAt_eq_iff (hf := hf.fderiv_apply hZ) (hg := hh.mul (hf.fderiv_apply hY))).mpr
    (.of_forall fun x ↦ ?_)
  simp only [e, map_smul, smul_eq_mul]

/-- **The dg Lie algebroid of the example** (Example 3.6). At every point, the resolution of the
module of the fields `Y₁`, `Y₂`, `Y₃` has the structure of a strict dg Lie algebroid in which `eᵢ`
is mapped to `Yᵢ` by the anchor, `d ε = -y e₁ + x e₂`, `[e₁, e₂] = x e₁ + y e₂` and
`[eᵢ, e₃] = [eᵢ, ε] = 0`. -/
theorem exists_resonance_algebroid (p : E × Coord 4) :
    ∃ A : StrictDGLieAlgebroid ℝ (SmoothGerm p) ((Fin 3 → SmoothGerm p) × SmoothGerm p),
      A.part = resonancePart (SmoothGerm p) ∧
      (∀ i, A.anchor (Pi.single i 1, 0) = alongField (smoothNear_resonanceField i p)) ∧
      A.d (0, 1) = (![-coordinateGerm p 1, coordinateGerm p 0, 0], 0) ∧
      A.bracket (Pi.single 0 1, 0) (Pi.single 1 1, 0) =
        (![coordinateGerm p 0, coordinateGerm p 1, 0], 0) ∧
      (∀ i, A.bracket (Pi.single i 1, 0) (Pi.single 2 1, 0) = 0) ∧
      ∀ i, A.bracket (Pi.single i 1, 0) (0, 1) = 0 := by
  let A := resonanceData p
  have single (a : (Fin 3 → SmoothGerm p) × SmoothGerm p) (i j : Fin 3) :
      A.anchor a ((Pi.single i 1 : Fin 3 → SmoothGerm p) j) = 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨A.algebroid, rfl, fun i ↦ ?_, Prod.ext (one_smul (SmoothGerm p) ![-A.y, A.x, 0]) rfl,
    Prod.ext (funext fun j ↦ ?_) ?_, fun i ↦ Prod.ext (funext fun j ↦ ?_) ?_,
    fun i ↦ Prod.ext (funext fun j ↦ ?_) ?_⟩
  · refine (Fintype.linearCombination_apply_single (SmoothGerm p) _ i 1).trans ?_
    have q : SmoothNear (fun x : E × Coord 4 ↦ x.2 0 ^ 2 + x.2 1 ^ 2) p :=
      .of_contDiff (by fun_prop)
    rw [one_smul]
    fin_cases i
    · exact (resonanceAlgebroid_alongField_smul _ (smoothNear_coordinate p 0) _ fun _ ↦ rfl).symm
    · exact (resonanceAlgebroid_alongField_smul _ (smoothNear_coordinate p 1) _ fun _ ↦ rfl).symm
    · exact (resonanceAlgebroid_alongField_smul _ q _ fun _ ↦ rfl).symm
  · refine (A.resonanceAlgebroid_lie_fst _ _ j).trans ?_
    change _ = ![A.x, A.y, 0] j
    simp [single]
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)
  · exact (A.resonanceAlgebroid_lie_fst _ _ j).trans (by simp [single])
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)
  · exact (A.resonanceAlgebroid_lie_fst _ _ j).trans (by simp [single])
  · exact (A.resonanceAlgebroid_lie_snd _ _).trans (by simp)

/-- The germ of a variable of the polynomial ring is the germ of the coordinate. -/
theorem toGerm_X {V : Opens E} (s : V) (y : Coord c) (i : Fin c) :
    toGerm s y (MvPolynomial.X i) = coordinateGerm ((s : E), y) i := by
  refine (germAt_eq_iff (hf := smoothNear_value _ s y)).mpr ?_
  filter_upwards [(isOpen_tube V c).mem_nhds s.2] with x hx using value_X i hx

/-- The differential of the algebroid is the relation in the resolution. -/
theorem resonanceData_differential {V : Opens E} (s : V) (y : Coord 4)
    (g : SmoothGerm ((s : E), y)) :
    ((resonanceData ((s : E), y)).algebroid.d (0, g)).1 =
      ((resonanceRelation V).map (toGerm s y)).mulVec fun _ ↦ g := by
  funext i
  change g * ![-coordinateGerm ((s : E), y) 1, coordinateGerm ((s : E), y) 0, 0] i = _
  fin_cases i <;> simp [resonanceRelation, Matrix.mulVec, dotProduct, toGerm_X, mul_comm]

/-- **The dg Lie algebroid is a resolution** of the module of the fields: the elements of degree
zero with zero anchor are boundaries, and the differential is injective in degree `-1`. -/
theorem resonanceData_exact [FiniteDimensional ℝ E] {V : Opens E} (s : V) (y : Coord 4) :
    let A := (resonanceData ((s : E), y)).algebroid
    (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ a ∈ A.part 1, A.d a = 0 → a = 0 := by
  let p : E × Coord 4 := ((s : E), y)
  obtain ⟨injective, exact⟩ :=
    (GradedComplex.ofTwo_smoothExact_iff _ _).mp (resonance_smoothExact s y)
  constructor
  · rintro _ ⟨u, rfl⟩ zero
    -- the components of the anchor are its values on the coordinates
    have first (j : Fin 4) : (resonanceData p).rotation (coordinateGerm p j) =
        ![-coordinateGerm p 1, coordinateGerm p 0, 0, 0] j := by
      fin_cases j
      exacts [alongField_firstRotation_zero p, alongField_firstRotation_one p,
        resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl,
        resonanceAlgebroid_alongField _ (.const 0) fun _ ↦ rfl]
    have second (j : Fin 4) : (resonanceData p).transverse (coordinateGerm p j) =
        ![0, 0, -coordinateGerm p 3, coordinateGerm p 2] j := by
      fin_cases j
      exacts [alongField_secondRotation_zero p, alongField_secondRotation_one p,
        resonanceAlgebroid_alongField _ (smoothNear_coordinate p 3).neg fun _ ↦ rfl,
        resonanceAlgebroid_alongField _ (smoothNear_coordinate p 2) fun _ ↦ rfl]
    have cycle : ((resonanceAnchor V).map (toGerm s y)).mulVec u = 0 := by
      funext j
      refine .trans ?_ (((resonanceData p).anchor_apply _ _).symm.trans
        (DFunLike.congr_fun zero (coordinateGerm p j)))
      rw [first, second]
      change _ = (u 0 * coordinateGerm p 0 + u 1 * coordinateGerm p 1) * _ +
        u 2 * (coordinateGerm p 0 ^ 2 + coordinateGerm p 1 ^ 2) * _
      fin_cases j <;> simp [resonanceAnchor, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        toGerm_X] <;> ring
    obtain ⟨w, hw⟩ := (exact u).mp cycle
    have const : (fun _ ↦ w 0) = w := funext fun i ↦ congrArg w (Subsingleton.elim 0 i)
    exact ⟨(0, w 0), ⟨_, rfl⟩, Prod.ext ((resonanceData_differential s y (w 0)).trans
      ((congrArg _ const).trans hw)) rfl⟩
  · rintro _ ⟨g, rfl⟩ zero
    have h := (resonanceData_differential s y g).symm.trans (congrArg Prod.fst zero)
    exact Prod.ext rfl (congrFun (injective (h.trans (Matrix.mulVec_zero _).symm)) 0)

/-- The derivative of a function of the parameter along a vertical field vanishes. -/
theorem alongField_parameter {p : E × Coord c} {Y : E × Coord c → E × Coord c}
    (hY : SmoothNear Y p) (vertical : ∀ x, (Y x).1 = 0) {η : E → ℝ}
    (hη : SmoothNear (fun x : E × Coord c ↦ η x.1) p) : alongField hY (germAt hη) = 0 := by
  rw [alongField_germAt]
  refine (germAt_eq_iff (hg := .const 0)).mpr (hη.mono fun x hx ↦ ?_)
  have const : (fun t : ℝ ↦ η (x + t • Y x).1) = fun _ ↦ η x.1 := funext fun t ↦ by simp [vertical]
  have line := (hx.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (Y x)
  rw [HasLineDerivAt, const] at line
  exact line.unique (hasDerivAt_const 0 _)

/-- **The resonance is exact in the complex of derivations.** Let `η` be a smooth function of the
parameter. The operator `h` with `h e₃ = -η ε` and `h e₁ = h e₂ = 0` is a derivation of degree `-1`
of the bracket, and `d h + h d` is the derivation `Nᵀ` with `e₃ ↦ η (y e₁ - x e₂)`. -/
theorem resonanceData_homotopy_derivation {η : E → ℝ} {p : E × Coord 4}
    (hη : SmoothNear (fun x : E × Coord 4 ↦ η x.1) p) :
    let A := (resonanceData p).algebroid
    let h := ResonanceData.homotopy (germAt hη)
    (∀ {i : ℕ} {a : (Fin 3 → SmoothGerm p) × SmoothGerm p}, a ∈ A.part i → ∀ b,
      h (A.bracket a b) = A.bracket (h a) b + (-1 : SmoothGerm p) ^ i • A.bracket a (h b)) ∧
      ∀ a, A.d (h a) + h (A.d a) =
        ((a.1 2 * germAt hη) • ![coordinateGerm p 1, -coordinateGerm p 0, 0], 0) :=
  (resonanceData p).homotopy_derivation (alongField_parameter _ (fun _ ↦ rfl) hη)
    (alongField_parameter _ (fun _ ↦ rfl) hη)

end Resolution
