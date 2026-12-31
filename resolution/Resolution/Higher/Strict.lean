module

public import HolFol.Components
public import Resolution.Higher.BaseChange
public import Resolution.Higher.Grading
public import Resolution.Quadratic.Algebroid

/-!
# Structures without higher brackets

A structure of an `L∞`-algebroid on a finite complex `F₀ ← F₁ ← F₂ ← ⋯` of free modules whose
brackets with at least three inputs vanish is a strict dg Lie algebroid after the shift by one,
which places `F₁` in degree zero.

The brackets with at least three inputs are multilinear, so they vanish if they vanish on the frame.
Over a polynomial ring this holds for all structures of weight zero if the frame of `Fᵢ₊₁` has the
weight `i`: the coefficients of a bracket of `n` frame elements have the degree `2 - n`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

namespace FreeComplex

/-! ### Brackets of frame elements -/

section Frame

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

variable {F : FreeComplex R} {D : Fin (F.rank 0) → Derivation k R R}
  {s : LInfAlgebroid (F.gradedModule k)}

variable (k F) in
/-- An additive property of the elements of the total module holds if it holds for the elements of
the terms `Fᵢ₊₁`. -/
private theorem strict_induction {P : F.Total → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (part : ∀ i : ℕ, ∀ x ∈ (F.gradedModule k).gr (-(i + 1)), P x) (x : F.Total) : P x := by
  induction x using Decomposition.inductionOn (F.gradedModule k).gr with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | @homogeneous n x =>
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i + 1) := ⟨(-n - 1).toNat, by omega⟩
      exact part i x x.2
    · have hx : (x : F.Total) ∈ F.degreePart k n := x.2
      rw [F.degreePart_eq_bot_of_nonneg k hn, Submodule.mem_bot] at hx
      rwa [hx]

/-- The frame generates the total module. -/
private theorem strict_span_frameElement (F : FreeComplex R) :
    Submodule.span R (Set.range F.frameElement) = ⊤ :=
  eq_top_iff.2 fun x _ ↦ F.sum_smul_frameElement x ▸ sum_mem fun _ _ ↦ sum_mem fun _ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The elements of the frame of `Fᵢ₊₁` have the degree `-(i + 1)`. -/
private theorem strict_frameElement_mem (x : Σ i, Fin (F.rank (i + 1))) :
    F.frameElement x ∈ (F.gradedModule k).gr (-(x.1 + 1)) :=
  fun i hi ↦ Pi.single_eq_of_ne (by omega) _

/-- A multilinear map that vanishes on the words with `n` letters from the frame vanishes on all
words with `n` letters. -/
private theorem strict_nary_eq_zero {n : ℕ} {m : ℤ} {f : GSym (F.gradedModule k).gr →ₗ[k] F.Total}
    (hf : IsLin (F.gradedModule k) m f)
    (zero : ∀ x : Fin n → Σ i, Fin (F.rank (i + 1)),
      nary (F.gradedModule k).gr f (fun j ↦ F.frameElement (x j)) = 0) (x : Fin n → F.Total) :
    nary (F.gradedModule k).gr f x = 0 := by
  induction n generalizing m f with
  | zero => exact (congrArg _ (Subsingleton.elim _ _)).trans (zero Fin.elim0)
  | succ n ih =>
    rw [nary, List.ofFn_succ, List.prod_cons]
    generalize x 0 = y
    have hy : y ∈ Submodule.span R (Set.range F.frameElement) :=
      (strict_span_frameElement F).symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, rfl⟩ := hy
      exact ih (hf.curry (strict_frameElement_mem y)) (fun z ↦ by
        simpa [nary, List.ofFn_succ] using zero (Fin.cons y z)) fun j ↦ x j.succ
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul, map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [hf (Cdga.mem_ofComm_gr.2 (.inl rfl)), hy, smul_zero, smul_zero]

/-- The brackets with at least three inputs are linear over `R` in the first input. -/
private theorem strict_q_smul {n : ℕ} (hn : 2 ≤ n) (a : R) (x : F.Total)
    {c : GSym (F.gradedModule k).gr} (hc : c ∈ ar (F.gradedModule k).gr n) :
    s.q (ι _ (a • x) * c) = a • s.q (ι _ x * c) := by
  induction x using Decomposition.inductionOn (F.gradedModule k).gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous i x =>
    have h : s.Q a (sg (gr (F.gradedModule k).gr) i c) = 0 := by
      rw [(F.strictAnchor _).Q_apply, letter_eq_zero (by omega) (sg_mem_ar hc i), map_zero,
        map_zero, add_zero]
      exact smul_zero _
    rw [s.leibniz (Cdga.mem_ofComm_gr.2 (.inl rfl)) x.2, h, zero_smul, add_zero,
      Int.negOnePow_zero, one_smul]

/-- A bracket with at least three inputs vanishes if it vanishes on the frame. -/
theorem q_eq_zero_of_frame {n : ℕ} (hn : 3 ≤ n)
    (zero : ∀ x : Fin n → Σ i, Fin (F.rank (i + 1)),
      nary (F.gradedModule k).gr s.q (fun j ↦ F.frameElement (x j)) = 0)
    {c : GSym (F.gradedModule k).gr} (hc : c ∈ ar (F.gradedModule k).gr n) : s.q c = 0 := by
  -- the part of `s.q` that consists of the brackets with at least three inputs is multilinear
  let f : GSym (F.gradedModule k).gr →ₗ[k] F.Total := glue fun n ↦ if 3 ≤ n then s.q else 0
  have eq : ∀ c ∈ ar (F.gradedModule k).gr n, f c = s.q c := fun c hc ↦ by
    rw [glue_apply _ hc, ite_eq_left hn]
  have hf : IsLin (F.gradedModule k) 0 f := by
    intro i a ha x c
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul]
      refine LinearMap.congr_fun (f := f ∘ₗ mulι (a • x))
        (g := Algebra.lsmul k k F.Total a ∘ₗ f ∘ₗ mulι x) (hom_ext_ar fun n c hc ↦ ?_) c
      change f (ι _ (a • x) * c) = a • f (ι _ x * c)
      rw [glue_apply _ (ι_mul_mem_ar_succ _ hc), glue_apply _ (ι_mul_mem_ar_succ _ hc)]
      split_ifs with h
      · exact strict_q_smul (by omega) a x hc
      · exact (smul_zero a).symm
    · simp
  rw [← eq c hc]
  refine eq_zero_of_nary (fun x _ ↦ strict_nary_eq_zero hf (fun x ↦ ?_) x) hc
  exact (eq _ (prod_ι_mem_ar _)).trans (zero x)

/-- If all brackets with at least three inputs vanish, then they also vanish after an extension of
scalars. -/
theorem q_eq_zero_baseChange {R' : Type} [CommRing R'] [Algebra k R'] {φ : R →ₐ[k] R'}
    {s' : LInfAlgebroid ((F.baseChange φ).gradedModule k)} (extend : F.Extends φ s s')
    (zero : ∀ n, 3 ≤ n → ∀ c ∈ ar (F.gradedModule k).gr n, s.q c = 0) {n : ℕ} (hn : 3 ≤ n)
    {c : GSym ((F.baseChange φ).gradedModule k).gr}
    (hc : c ∈ ar ((F.baseChange φ).gradedModule k).gr n) : s'.q c = 0 := by
  refine q_eq_zero_of_frame hn (fun x ↦ ?_) hc
  refine (congrArg (nary _ s'.q) (funext fun j ↦ F.frameElement_baseChange φ (x j))).trans ?_
  have h := extend.map_q (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod
  rw [zero n hn _ (prod_ι_mem_ar _), map_zero, map_list_prod, List.map_ofFn] at h
  simpa only [nary, Function.comp_def, GSym.map_ι] using h.symm

/-! ### Strict dg Lie algebroids -/

/-- The strict dg Lie algebroid `G` is the structure `s` after the shift by one: `Fᵢ₊₁` is the part
of degree `-i`, the differential and the anchor are those of the complex, and the bracket of an
element `x` of `Fᵢ₊₁` with `z` is `(-1)ⁱ` times the binary bracket of `s`. -/
structure IsShifted (F : FreeComplex R) (D : Fin (F.rank 0) → Derivation k R R)
    (s : LInfAlgebroid (F.gradedModule k)) (G : StrictDGLieAlgebroid k R F.Total) : Prop where
  mem_part : ∀ i x, x ∈ G.part i ↔ ∀ l, l ≠ i → x l = 0
  d_eq : G.d = F.differential
  anchor_eq : G.anchor = F.anchor D
  bracket_eq : ∀ i, ∀ x ∈ G.part i, ∀ z, G.bracket x z = (-1 : R) ^ i • s.q (ι _ x * ι _ z)

/-- There is at most one shifted structure. -/
private theorem strict_isShifted_unique {G G' : StrictDGLieAlgebroid k R F.Total}
    (h : F.IsShifted D s G) (h' : F.IsShifted D s G') : G = G' := by
  refine StrictDGLieAlgebroid.ext
    (funext fun i ↦ Submodule.ext fun x ↦ (h.mem_part i x).trans (h'.mem_part i x).symm)
    (h.d_eq.trans h'.d_eq.symm) (AddMonoidHom.ext fun x ↦ AddMonoidHom.ext fun z ↦ ?_)
    (h.anchor_eq.trans h'.anchor_eq.symm)
  induction x using strict_induction k F with
  | zero => simp
  | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy]
  | part i x hx =>
    have hx' : ∀ l, l ≠ i → x l = 0 := fun l hl ↦ hx l (by omega)
    rw [h.bracket_eq i x ((h.mem_part i x).2 hx'), h'.bracket_eq i x ((h'.mem_part i x).2 hx')]

/-- The total module is the direct sum of the terms `Fᵢ₊₁`. -/
private theorem strict_isInternal (F : FreeComplex R) :
    IsInternal fun i : ℕ ↦ F.degreePart R (-(i + 1)) := by
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 (F.isInternal_degreePart R)
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h.1.comp (f := fun i : ℕ ↦ (-(i + 1) : ℤ)) fun i j h ↦ by simpa using h,
      eq_top_iff.2 fun x _ ↦ ?_⟩
  exact strict_induction R F (zero_mem _) (fun _ _ ↦ add_mem)
    (fun i x hx ↦ Submodule.mem_iSup_of_mem i hx) x

/-! #### The differential and the anchor -/

/-- The differential raises the degree by one. -/
private theorem strict_differential_mem (hs : F.IsAlgebroid D s) {n : ℤ} {x : F.Total}
    (hx : x ∈ (F.gradedModule k).gr n) : F.differential x ∈ (F.gradedModule k).gr (n + 1) := by
  rw [← hs.differential]
  exact s.isHomog_q _ _ (ι_mem_gr hx)

/-- The square of the differential is zero. -/
private theorem strict_differential_differential (hs : F.IsAlgebroid D s) (x : F.Total) :
    F.differential (F.differential x) = 0 := by
  induction x using strict_induction k F with
  | zero => simp
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', add_zero]
  | part i x hx => simpa only [hs.differential] using s.jacobi₁ hx

/-- The anchor vanishes on the terms after `F₁`. -/
private theorem strict_anchor_eq_zero {n : ℤ} (hn : n ≠ -1) {x : F.Total}
    (hx : x ∈ (F.gradedModule k).gr n) : F.anchor D x = 0 := by
  rw [anchor_apply, hx 0 (by simpa using hn), Matrix.mulVec_zero]
  simp

/-- The anchor vanishes on boundaries. -/
private theorem strict_anchor_differential (hs : F.IsAlgebroid D s) (x : F.Total) :
    F.anchor D (F.differential x) = 0 := by
  have h := hs.anchor_q x 1
  rwa [mul_one, hs.differential, letter_one, map_zero, lie_zero] at h

/-! #### The shifted bracket -/

/-- The bracket after the shift by one. -/
private def strictBracket (s : LInfAlgebroid (F.gradedModule k)) :
    F.Total →ₗ[k] F.Total →ₗ[k] F.Total :=
  -(curry s.q ∘ₗ sg (F.gradedModule k).gr 1).compl₂ (ι _)

/-- If `x` has the degree `n`, then the shifted bracket is `(-1)ⁿ⁺¹` times the binary bracket. -/
private theorem strict_bracket_apply {n : ℤ} {x : F.Total} (hx : x ∈ (F.gradedModule k).gr n)
    (z : F.Total) : strictBracket s x z = (n + 1).negOnePow • s.q (ι _ x * ι _ z) := by
  change -s.q (ι _ (sg (F.gradedModule k).gr 1 x) * ι _ z) = _
  rw [sg_apply hx, one_mul, map_units_smul, smul_mul_assoc, map_units_smul, ← Units.neg_smul,
    ← Int.negOnePow_succ]

/-- The shifted bracket raises the sum of the degrees by one. -/
private theorem strict_bracket_mem {m n : ℤ} {x z : F.Total} (hx : x ∈ (F.gradedModule k).gr m)
    (hz : z ∈ (F.gradedModule k).gr n) :
    strictBracket s x z ∈ (F.gradedModule k).gr (m + n + 1) := by
  rw [strict_bracket_apply hx]
  exact units_smul_mem _ _ (s.isHomog_q _ _ (ι_mul_mem_gr hx (ι_mem_gr hz)))

/-- The shifted bracket is graded skew. -/
private theorem strict_bracket_skew {m n : ℤ} {x z : F.Total} (hx : x ∈ (F.gradedModule k).gr m)
    (hz : z ∈ (F.gradedModule k).gr n) :
    strictBracket s z x = -(((m + 1) * (n + 1)).negOnePow • strictBracket s x z) := by
  rw [strict_bracket_apply hx, strict_bracket_apply hz, ι_mul_ι hz hx, map_units_smul,
    negOnePow_smul_smul, negOnePow_smul_smul, ← Units.neg_smul, ← Int.negOnePow_succ]
  congr 1
  sign

/-- An equation `x + α y + β z = 0` with signs `α` and `β`, solved for `z` up to a sign. -/
private theorem strict_signs {M : Type} [AddCommGroup M] {x y z : M} {α β γ δ ε : ℤˣ}
    (h : x + α • y + β • z = 0) (hγ : γ = -(δ * β)) (hε : ε = δ * α) :
    γ • z = δ • x + ε • y := by
  rw [hγ, hε, Units.neg_smul, mul_smul, mul_smul, ← smul_add, ← smul_neg,
    eq_neg_of_add_eq_zero_left h]

/-- The differential is a derivation of the shifted bracket. -/
private theorem strict_d_bracket (hs : F.IsAlgebroid D s) {n : ℤ} {x : F.Total}
    (hx : x ∈ (F.gradedModule k).gr n) (z : F.Total) :
    F.differential (strictBracket s x z) = strictBracket s (F.differential x) z +
      (n + 1).negOnePow • strictBracket s x (F.differential z) := by
  induction z using strict_induction k F with
  | zero => simp
  | add z z' h h' =>
    simp only [map_add, h, h', smul_add]
    abel
  | part j z hz =>
    have h := s.jacobi₂ hx hz
    simp only [hs.differential] at h
    rw [strict_bracket_apply hx, strict_bracket_apply hx,
      strict_bracket_apply (strict_differential_mem hs hx), map_units_smul F.differential,
      negOnePow_smul_smul]
    refine strict_signs (α := n.negOnePow) (β := 1) (by rw [one_smul, ← h]; abel) ?_ ?_
    · rw [mul_one, Int.negOnePow_succ (n + 1), neg_neg]
    · rw [← Int.negOnePow_add]
      sign

/-- The shifted bracket of a shifted bracket and another element. -/
private theorem strict_bracket_bracket {m n : ℤ} {x y : F.Total}
    (hx : x ∈ (F.gradedModule k).gr m) (hy : y ∈ (F.gradedModule k).gr n) (z : F.Total) :
    strictBracket s (strictBracket s x y) z =
      (n + 1).negOnePow • s.q (ι _ (s.q (ι _ x * ι _ y)) * ι _ z) := by
  rw [strict_bracket_apply (strict_bracket_mem hx hy), strict_bracket_apply hx, map_units_smul,
    smul_mul_assoc, map_units_smul, negOnePow_smul_smul]
  congr 1
  sign

/-- The Jacobi identity for the shifted bracket. -/
private theorem strict_bracket_jacobi
    (zero : ∀ n, 3 ≤ n → ∀ c ∈ ar (F.gradedModule k).gr n, s.q c = 0) {m n : ℤ} {x y : F.Total}
    (hx : x ∈ (F.gradedModule k).gr m) (hy : y ∈ (F.gradedModule k).gr n) (z : F.Total) :
    strictBracket s x (strictBracket s y z) = strictBracket s (strictBracket s x y) z +
      ((m + 1) * (n + 1)).negOnePow • strictBracket s y (strictBracket s x z) := by
  induction z using strict_induction k F with
  | zero => simp
  | add z z' h h' =>
    simp only [map_add, h, h', smul_add]
    abel
  | part j z hz =>
    have three (x y z : F.Total) : s.q (ι _ x * (ι _ y * ι _ z)) = 0 :=
      zero 3 le_rfl _ (by simpa using prod_ι_mem_ar (𝒲 := (F.gradedModule k).gr) ![x, y, z])
    have h := s.jacobi₃ hx hy hz
    simp only [three, map_zero, smul_zero, zero_add] at h
    rw [strict_bracket_skew (strict_bracket_mem hy hz) hx,
      strict_bracket_skew (strict_bracket_mem hx hz) hy, strict_bracket_bracket hx hy,
      strict_bracket_bracket hx hz, strict_bracket_bracket hy hz]
    simp only [negOnePow_smul_smul, ← Units.neg_smul, ← Int.negOnePow_succ]
    refine strict_signs h ?_ ?_
    · rw [← Int.negOnePow_add, ← Int.negOnePow_succ]
      koszul_sign
    · rw [← Int.negOnePow_add]
      koszul_sign

/-- The sign of an element in the shifted bracket has no effect on its anchor. -/
private theorem strict_sign_anchor {n : ℤ} {x : F.Total} (hx : x ∈ (F.gradedModule k).gr n) :
    (n + 1).negOnePow • F.anchor D x = F.anchor D x := by
  obtain rfl | hn := eq_or_ne n (-1)
  · simp
  · rw [strict_anchor_eq_zero hn hx, smul_zero]

/-- The Leibniz rule for the shifted bracket. -/
private theorem strict_bracket_smul (hs : F.IsAlgebroid D s) (x : F.Total) (a : R) (z : F.Total) :
    strictBracket s x (a • z) = a • strictBracket s x z + F.anchor D x a • z := by
  induction x using Decomposition.inductionOn (F.gradedModule k).gr with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, _root_.add_apply, hx, hx', smul_add, add_smul]
    abel
  | @homogeneous m x =>
    induction z using Decomposition.inductionOn (F.gradedModule k).gr with
    | zero => simp
    | add z z' hz hz' =>
      simp only [smul_add, map_add, hz, hz']
      abel
    | @homogeneous n z =>
      have ha : a ∈ (Cdga.ofComm k R).gr 0 := Cdga.mem_ofComm_gr.2 (.inl rfl)
      have hz : a • (z : F.Total) ∈ (F.gradedModule k).gr n := by
        simpa using (F.gradedModule k).smul_mem ha z.2
      have h := s.leibniz ha z.2 (ι _ (x : F.Total))
      rw [sg_apply (ι_mem_gr x.2), map_units_smul, hs.Q_ι, Int.negOnePow_zero, one_smul,
        mul_comm] at h
      have hx : (m + 1).negOnePow • F.anchor D x a • (z : F.Total) = F.anchor D x a • z := by
        rw [← smul_assoc]
        exact congrArg (· • (z : F.Total)) (DFunLike.congr_fun (strict_sign_anchor x.2) a)
      rw [strict_bracket_apply x.2, strict_bracket_apply x.2, ι_mul_ι x.2 hz, ι_mul_ι x.2 z.2,
        map_units_smul, map_units_smul, h, smul_assoc, smul_comm a, smul_comm a]
      rcases Int.units_eq_one_or (m * n).negOnePow with e | e <;> simp [e, hx]

/-- The anchor of the shifted bracket is the commutator of the anchors. -/
private theorem strict_anchor_bracket (hs : F.IsAlgebroid D s) (x z : F.Total) :
    F.anchor D (strictBracket s x z) = ⁅F.anchor D x, F.anchor D z⁆ := by
  induction x using strict_induction k F with
  | zero => simp
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, add_lie]
  | part i x hx =>
    rw [strict_bracket_apply hx, map_units_smul (F.anchor D), hs.anchor_bracket]
    nth_rewrite 2 [← strict_sign_anchor hx]
    rw [Units.smul_def, Units.smul_def, zsmul_lie]

/-! #### The structure after the shift -/

/-- The sign of an element of `Fᵢ₊₁` in the shifted bracket is `(-1)ⁱ`. -/
private theorem strict_sign (i : ℕ) (x : F.Total) :
    (-(i + 1) + 1 : ℤ).negOnePow • x = (-1 : R) ^ i • x := by
  rw [show (-(i + 1) + 1 : ℤ) = -i by ring, Int.negOnePow_neg, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast]

/-- The sign of the exchange of elements of `Fᵢ₊₁` and `Fⱼ₊₁` is `(-1)ⁱʲ`. -/
private theorem strict_sign_mul (i j : ℕ) (x : F.Total) :
    ((-(i + 1) + 1) * (-(j + 1) + 1) : ℤ).negOnePow • x = (-1 : R) ^ (i * j) • x := by
  rw [show ((-(i + 1) + 1) * (-(j + 1) + 1) : ℤ) = (i * j : ℕ) by push_cast; ring, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast]

/-- The structure `s` after the shift by one, if its brackets with at least three inputs vanish. -/
private def strictAlgebroid (hs : F.IsAlgebroid D s)
    (zero : ∀ n, 3 ≤ n → ∀ c ∈ ar (F.gradedModule k).gr n, s.q c = 0) :
    StrictDGLieAlgebroid k R F.Total where
  part i := F.degreePart R (-(i + 1))
  isInternal := strict_isInternal F
  d := F.differential
  bracket := LinearMap.toAddMonoidHom'.comp (strictBracket s).toAddMonoidHom
  anchor := F.anchor D
  d_mem ha l hl := strict_differential_mem hs ha l (by omega)
  d_zero ha := funext fun l ↦ strict_differential_mem hs ha l (by omega)
  d_d := strict_differential_differential hs
  bracket_mem ha hb l hl := strict_bracket_mem (s := s) ha hb l (by omega)
  anchor_zero ha := strict_anchor_eq_zero (by omega) ha
  skew ha hb := (strict_bracket_skew (s := s) ha hb).trans (congrArg _ (strict_sign_mul _ _ _))
  jacobi ha hb c :=
    (strict_bracket_jacobi zero ha hb c).trans (congrArg (_ + ·) (strict_sign_mul _ _ _))
  leibniz := strict_bracket_smul hs
  d_bracket ha b := (strict_d_bracket hs ha b).trans (congrArg (_ + ·) (strict_sign _ _))
  anchor_bracket := strict_anchor_bracket hs
  anchor_d := strict_anchor_differential hs

/-- If the brackets with at least three inputs vanish, then the structure is a strict dg Lie
algebroid after the shift by one, and this dg Lie algebroid is unique. -/
theorem IsAlgebroid.existsUnique_isShifted (hs : F.IsAlgebroid D s)
    (zero : ∀ n, 3 ≤ n → ∀ c ∈ ar (F.gradedModule k).gr n, s.q c = 0) :
    ∃! G : StrictDGLieAlgebroid k R F.Total, F.IsShifted D s G := by
  have h : F.IsShifted D s (strictAlgebroid hs zero) :=
    ⟨fun i x ↦ ⟨fun hx l hl ↦ hx l (by omega), fun hx l hl ↦ hx l (by omega)⟩, rfl, rfl,
      fun i x hx z ↦ (strict_bracket_apply (s := s) hx z).trans (strict_sign i _)⟩
  exact ⟨_, h, fun G hG ↦ strict_isShifted_unique hG h⟩

end Frame

/-! ### Structures of weight zero -/

section Weights

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {c : ℕ}
  {F : FreeComplex (MvPolynomial (Fin c) S)} {w : ∀ i, Fin (F.rank i) → ℤ}
  {D : Fin (F.rank 0) → Derivation k (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) S)}
  {s : LInfAlgebroid (F.gradedModule k)}

/-- The weight of a frame element of `Fᵢ₊₁` is given by `w (i + 1)`. -/
private theorem strict_frameElement_mem_weightPart (x : Σ i, Fin (F.rank (i + 1))) :
    F.frameElement x ∈ F.weightPart w k (w (x.1 + 1) x.2) := by
  refine mem_weightPart.2 fun i b l hl ↦ ?_
  obtain rfl | hi := eq_or_ne i x.1
  · obtain rfl | hb := eq_or_ne b x.2
    · by_contra h
      refine hl ?_
      rw [frameElement, Pi.single_eq_same, Pi.single_eq_same, MvPolynomial.coeff_one, ite_eq_right]
      rintro rfl
      simp at h
    · simp [frameElement, hb] at hl
  · simp [frameElement, hi] at hl

/-- For brackets of weight zero, the coefficient of a frame element in the bracket of frame elements
is a homogeneous polynomial. Its degree is the sum of the weights of the inputs minus the weight of
the frame element, and it vanishes if this number is negative. -/
theorem homogeneous_nary
    (hw : HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q) {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F.rank (i + 1))) {l : Fin c →₀ ℕ}
    (hl : (nary (F.gradedModule k).gr s.q (fun j ↦ F.frameElement (x j)) i b).coeff l ≠ 0) :
    (l.degree : ℤ) = ∑ j, w ((x j).1 + 1) (x j).2 - w (i + 1) b := by
  have h := mem_weightPart.1 (hw.nary_mem (F.compatible_weightPart w)
    fun j ↦ strict_frameElement_mem_weightPart (x j)) i b l hl
  rwa [add_zero] at h

/-- If the frame of `Fᵢ₊₁` has the weight `i`, then the brackets with at least three inputs of every
structure of weight zero vanish. -/
theorem q_eq_zero_of_weight
    (hw : HasWeight (F.gradedModule k).gr (F.weightPart w k) (F.weightPart w k) 0 s.q)
    (linear : ∀ i b, w (i + 1) b = i) {n : ℕ} (hn : 3 ≤ n) {x : GSym (F.gradedModule k).gr}
    (hx : x ∈ ar (F.gradedModule k).gr n) : s.q x = 0 := by
  refine q_eq_zero_of_frame hn (fun x ↦ funext fun i ↦ funext fun b ↦
    MvPolynomial.ext _ _ fun l ↦ ?_) hx
  by_contra hl
  have weight := homogeneous_nary hw x i b (by simpa using hl)
  -- the cohomological degree of the bracket determines `i`
  have mem := s.isHomog_q _ _ (SetLike.list_prod_ofFn_mem_graded (A := gr (F.gradedModule k).gr)
    (fun j ↦ -((x j).1 + 1 : ℤ)) (fun j ↦ ι _ (F.frameElement (x j)))
    fun j ↦ ι_mem_gr (strict_frameElement_mem (x j)))
  have degree : ∑ j, -((x j).1 + 1 : ℤ) + 1 = -(i + 1) := by
    by_contra h
    refine hl ?_
    rw [nary, mem i (by rwa [List.sum_ofFn])]
    rfl
  simp only [linear, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at weight degree
  omega

end Weights

end FreeComplex

end Resolution
