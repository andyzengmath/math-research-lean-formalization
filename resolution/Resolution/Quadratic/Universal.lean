module

public import Resolution.Higher.Universal
public import Resolution.Quadratic.Calculus
public import HolFol.Independence

/-!
# The universal property of the exterior dg model

A strict dg Lie algebroid in the degrees `0, -1, -2, …` is an `L∞`-algebroid after the shift by
one. If its module is projective and it is a resolution of the image of its anchor, then this
`L∞`-algebroid is a geometric resolution of the image in the sense of the library `HolFol`, so it is
universal. The exterior dg model of a quadratic-orbit family of corank at most one has these
properties, so it is a universal `L∞`-algebroid of the foliation (Proposition 9.3 of the paper).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym

namespace Resolution

/-! ### Strict dg Lie algebroids as `L∞`-algebroids -/

namespace StrictDGLieAlgebroid

variable {k R L : Type} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup L] [Module R L]
  [Module k L] [IsScalarTower k R L] (A : StrictDGLieAlgebroid k R L)

/-- The elements of cohomological degree `n`: the part with index `i` has the degree `-i`. -/
def degreePart (n : ℤ) : Submodule k L :=
  if n ≤ 0 then (A.part (-n).toNat).restrictScalars k else ⊥

theorem mem_degreePart {n : ℤ} {a : L} :
    a ∈ A.degreePart n ↔ (∃ i : ℕ, n = -i ∧ a ∈ A.part i) ∨ a = 0 := by
  unfold degreePart
  split_ifs with h
  · refine ⟨fun ha ↦ .inl ⟨(-n).toNat, by lia, ha⟩, ?_⟩
    rintro (⟨i, rfl, ha⟩ | rfl)
    · simpa using ha
    · exact zero_mem _
  · refine ⟨fun ha ↦ .inr ha, ?_⟩
    rintro (⟨i, rfl, ha⟩ | rfl)
    · exact absurd (by lia) h
    · exact zero_mem _

theorem isInternal_degreePart : IsInternal A.degreePart := by
  have h := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
    fun i ↦ (A.part i).restrictScalars k).1 A.isInternal
  have part (i : ℕ) : A.degreePart (-i) = (A.part i).restrictScalars k := by
    simp [degreePart]
  have bot (n : ℤ) (hn : 0 < n) : A.degreePart n = ⊥ := by
    simp [degreePart, not_le.2 hn]
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun n ↦ ?_, ?_⟩
  · rcases lt_or_ge 0 n with hn | hn
    · rw [bot n hn]
      exact disjoint_bot_left
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -i := ⟨(-n).toNat, by lia⟩
      rw [part]
      refine (h.1 i).mono_right (iSup₂_le fun m hm ↦ ?_)
      rcases lt_or_ge 0 m with hm' | hm'
      · rw [bot m hm']
        exact bot_le
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -j := ⟨(-m).toNat, by lia⟩
        rw [part]
        exact le_iSup₂_of_le (f := fun j (_ : j ≠ i) ↦ (A.part j).restrictScalars k) j
          (fun e ↦ hm (by rw [e])) le_rfl
  · refine eq_top_iff.2 (h.2.symm.le.trans (iSup_le fun i ↦ ?_))
    rw [← part]
    exact le_iSup A.degreePart _

/-- A strict dg Lie algebroid as a dg module over the ring in degree zero. -/
def dgModule : DGModule (Cdga.ofComm k R) L where
  gr := A.degreePart
  decomposition := A.isInternal_degreePart.chooseDecomposition
  smul_mem {i j a x} ha hx := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [zero_add]
      rcases A.mem_degreePart.1 hx with ⟨i, rfl, hx'⟩ | rfl
      · exact A.mem_degreePart.2 (.inl ⟨i, rfl, Submodule.smul_mem _ a hx'⟩)
      · rw [smul_zero]; exact zero_mem _
    · rw [zero_smul]; exact zero_mem _
  d := A.d.restrictScalars k
  d_mem {i x} hx := by
    change A.d x ∈ _
    rcases A.mem_degreePart.1 hx with ⟨i, rfl, hx⟩ | rfl
    · cases i with
      | zero => rw [A.d_zero hx]; exact zero_mem _
      | succ i => exact A.mem_degreePart.2 (.inl ⟨i, by push_cast; ring, A.d_mem hx⟩)
    · rw [map_zero]; exact zero_mem _
  d_smul {i a} ha x := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · simp [Cdga.ofComm]
    · simp
  d_d := A.d_d

/-- The sign of an exponent in `ℕ`, as an element of the ring. -/
private theorem negOnePow_smul (i : ℕ) (x : L) : (i : ℤ).negOnePow • x = (-1 : R) ^ i • x := by
  rcases i.even_or_odd with h | h
  · rw [Int.negOnePow_even _ (by exact_mod_cast h), h.neg_one_pow, one_smul, one_smul]
  · rw [Int.negOnePow_odd _ (by exact_mod_cast h), h.neg_one_pow, Units.neg_smul, one_smul,
      neg_smul, one_smul]

omit [Module k L] [IsScalarTower k R L] in
/-- The bracket is linear over the constants in its second argument. -/
theorem bracket_algebraMap_smul (a b : L) (r : k) :
    A.bracket a (algebraMap k R r • b) = algebraMap k R r • A.bracket a b := by
  rw [A.leibniz, Derivation.map_algebraMap, zero_smul, add_zero]

/-- The bracket is linear over the constants in its first argument. -/
theorem bracket_smul_left (r : k) (a b : L) :
    A.bracket (r • a) b = r • A.bracket a b := by
  induction a using A.induction_part with
  | zero => simp
  | add a a' h h' => rw [smul_add, map_add, AddMonoidHom.add_apply, h, h', map_add,
      AddMonoidHom.add_apply, smul_add]
  | part i a ha =>
    induction b using A.induction_part with
    | zero => simp
    | add b b' h h' => rw [map_add, h, h', map_add, smul_add]
    | part j b hb =>
      have hra : algebraMap k R r • a ∈ A.part i := Submodule.smul_mem _ _ ha
      rw [← algebraMap_smul R r a, ← algebraMap_smul R r (A.bracket a b), A.skew hb hra,
        A.bracket_algebraMap_smul, A.skew hb ha, smul_neg, smul_comm]

/-- A strict dg Lie algebroid as a dg Lie algebroid in the sense of the library `HolFol`. -/
def toDGLie : DGLieAlgebroid A.dgModule where
  bracket := LinearMap.mk₂ k (fun a b ↦ A.bracket a b) (fun a a' b ↦ by simp)
    A.bracket_smul_left (fun a b b' ↦ by simp) fun r a b ↦ by
      rw [← algebraMap_smul R r b, A.bracket_algebraMap_smul, algebraMap_smul]
  anchor := LinearMap.mk₂ k (fun a f ↦ A.anchor a f) (fun a a' f ↦ by simp)
    (fun r a f ↦ by rw [← algebraMap_smul R r a, map_smul]; simp [Algebra.smul_def])
    (fun a f g ↦ by simp) fun r a f ↦ by simp
  bracket_mem {i j a b} ha hb := by
    rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
    · rcases A.mem_degreePart.1 hb with ⟨j, rfl, hb'⟩ | rfl
      · exact A.mem_degreePart.2 (.inl ⟨i + j, by push_cast; ring, A.bracket_mem ha' hb'⟩)
      · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  anchor_mem {i j a f} ha hf := by
    rcases Cdga.mem_ofComm_gr.1 hf with rfl | rfl
    · rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
      · cases i with
        | zero => exact Cdga.mem_ofComm_gr.2 (.inl (by simp))
        | succ i => exact Cdga.mem_ofComm_gr.2 (.inr (by simp [A.anchor_zero ha']))
      · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  bracket_skew {i j a b} ha hb := by
    rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
    · rcases A.mem_degreePart.1 hb with ⟨j, rfl, hb'⟩ | rfl
      · have sign : ((-i : ℤ) * -j).negOnePow = ((j * i : ℕ) : ℤ).negOnePow := by
          push_cast
          congr 1
          ring
        rw [sign, negOnePow_smul (R := R)]
        exact A.skew hb' ha'
      · simp
    · simp
  jacobi {i j a b} ha hb c := by
    rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
    · rcases A.mem_degreePart.1 hb with ⟨j, rfl, hb'⟩ | rfl
      · have sign : ((-i : ℤ) * -j).negOnePow = ((i * j : ℕ) : ℤ).negOnePow := by
          push_cast
          congr 1
          ring
        rw [sign, negOnePow_smul (R := R)]
        exact A.jacobi ha' hb' c
      · simp
    · simp
  d_bracket {i a} ha b := by
    rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
    · rw [Int.negOnePow_neg, negOnePow_smul (R := R)]
      exact A.d_bracket ha' b
    · simp
  anchor_mul {i j a f} ha hf g := by
    rcases Cdga.mem_ofComm_gr.1 hf with rfl | rfl
    · simp [Derivation.leibniz, add_comm, mul_comm]
    · simp
  anchor_smul f a g := by simp
  anchor_bracket {i j a b} ha hb f := by
    have h : A.anchor (A.bracket a b) f =
        A.anchor a (A.anchor b f) - A.anchor b (A.anchor a f) := by
      rw [A.anchor_bracket, Derivation.commutator_apply]
    rcases A.mem_degreePart.1 ha with ⟨i, rfl, ha'⟩ | rfl
    · cases i with
      | zero => simpa using h
      | succ i => simpa [A.anchor_zero ha'] using h
    · simp
  anchor_d {i a} ha f := by
    simp [dgModule, A.anchor_d, Cdga.ofComm]
  leibniz {i j a f} ha hf b := by
    rcases Cdga.mem_ofComm_gr.1 hf with rfl | rfl
    · simp [A.leibniz, add_comm]
    · simp

/-- If the elements of degree zero with zero anchor and the cycles of negative degree are
boundaries, then all cycles with zero anchor are boundaries. -/
theorem exists_d_eq (exact_zero : ∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a)
    (exact_succ : ∀ i, ∀ a ∈ A.part (i + 1), A.d a = 0 → ∃ b ∈ A.part (i + 2), A.d b = a) {a : L}
    (da : A.d a = 0) (ha : A.anchor a = 0) : ∃ b, A.d b = a := by
  -- the anchor and the differential of the homogeneous components of `a` vanish
  have anchor (a : L) : A.anchor (degCut A.dgModule.gr (· = 0) a) = A.anchor a := by
    induction a using A.induction_part with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | part i a ha =>
      have ha' : a ∈ A.dgModule.gr (-i) := A.mem_degreePart.2 (.inl ⟨i, rfl, ha⟩)
      cases i with
      | zero => rw [degCut_self (by simpa using ha')]
      | succ i => rw [degCut_ne ha' (by lia), map_zero, A.anchor_zero ha]
  have cycle (n : ℤ) : A.d (degCut A.dgModule.gr (· = n) a) = 0 :=
    (map_degCut_eq (𝒴 := A.dgModule.gr) (f := A.dgModule.d) (m := 1)
      (fun _ _ ↦ A.dgModule.d_mem) n a).trans <| by
        rw [show A.dgModule.d a = 0 from da, map_zero]
  refine mem_of_degCut_mem (𝒳 := A.dgModule.gr) (s := LinearMap.range A.d) fun n ↦ ?_
  rcases A.mem_degreePart.1 (degCut_mem (𝒳 := A.dgModule.gr) n a) with ⟨i, rfl, h⟩ | h
  · cases i with
    | zero =>
      obtain ⟨b, -, hb⟩ := exact_zero _ h ((anchor a).trans ha)
      exact ⟨b, hb⟩
    | succ i =>
      obtain ⟨b, -, hb⟩ := exact_succ i _ h (cycle _)
      exact ⟨b, hb⟩
  · rw [h]; exact zero_mem _

/-- The anchor after the shift by one. -/
theorem anchor_shift {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule} (hℓ : A.toDGLie.IsShift ℓ)
    (a : L) : ℓ.anchor (shift _ L a) = A.anchor a := by
  induction a using A.induction_part with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | part i a ha =>
    refine Derivation.ext fun f ↦ ?_
    rw [ℓ.anchor_apply, hℓ.Q_ι (-i) 0 a (A.mem_degreePart.2 (.inl ⟨i, rfl, ha⟩)) f
      (Cdga.mem_ofComm_gr.2 (.inl rfl)), zero_mul, Int.negOnePow_zero, one_smul]
    rfl

end StrictDGLieAlgebroid

/-- Over a commutative ring in degree zero the shift by one is linear. -/
def shiftOfComm (k : Type) {R : Type} (L : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup L] [Module R L] [Module k L] : L ≃ₗ[R] Shift (Cdga.ofComm k R) L where
  __ := (shift (Cdga.ofComm k R) L).toAddEquiv
  map_smul' a x := by
    change shift (Cdga.ofComm k R) L (a • x) = a • shift (Cdga.ofComm k R) L x
    rw [smul_shift, (Cdga.ofComm k R).sg_of_mem_zero 1 (Cdga.mem_ofComm_gr.2 (.inl rfl))]

/-- **Exact strict dg Lie algebroids are geometric resolutions.** Let the module of the strict dg
Lie algebroid `A` be projective, and let `A` be a resolution of the image `F` of its anchor: the
elements of degree zero with zero anchor and the cycles of negative degree are boundaries. Then the
`L∞`-algebroid `ℓ` that `A` defines on the shifted module is a geometric resolution of `F`. So it is
universal among the `L∞`-algebroids on graded projective modules in negative degrees whose anchor
takes values in `F` (`HolFol.LInfAlgebroidCat.IsResolution.isContractibleKan_mapSSet`). -/
theorem StrictDGLieAlgebroid.isResolution {k R L : Type} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [AddCommGroup L] [Module R L] [Module k L] [IsScalarTower k R L]
    [Module.Projective R L] (A : StrictDGLieAlgebroid k R L)
    (exact_zero : ∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a)
    (exact_succ : ∀ i, ∀ a ∈ A.part (i + 1), A.d a = 0 → ∃ b ∈ A.part (i + 2), A.d b = a)
    {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule} (hℓ : A.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution ⟨Shift (Cdga.ofComm k R) L, A.dgModule.shift, ℓ, hℓ.q_eq_d⟩
      (LinearMap.range A.anchor) where
  projective := .of_equiv (shiftOfComm k L)
  gr_eq_bot i hi := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    obtain ⟨x, rfl⟩ := (shift (Cdga.ofComm k R) L).surjective x
    rcases A.mem_degreePart.1 (A.dgModule.shift_mem.1 hx) with ⟨j, hj, -⟩ | rfl
    · exact absurd hj (by lia)
    · exact map_zero _
  range_anchor := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (shift (Cdga.ofComm k R) L).surjective x
      exact ⟨x, (A.anchor_shift hℓ x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨shift _ L x, A.anchor_shift hℓ x⟩
  exact x dx hx := by
    obtain ⟨x, rfl⟩ := (shift (Cdga.ofComm k R) L).surjective x
    obtain ⟨b, hb⟩ : ∃ b, A.d b = x := A.exists_d_eq exact_zero exact_succ (neg_eq_zero.1 dx)
      ((A.anchor_shift hℓ x).symm.trans hx)
    refine ⟨shift (Cdga.ofComm k R) L (-b), ?_⟩
    change -A.d (-b) = x
    rw [map_neg, neg_neg, hb]

/-- **Universality of exact strict dg Lie algebroids.** Let the module of the strict dg Lie
algebroid `A` be projective, and let `A` be a resolution of the image of its anchor. Then the
`L∞`-algebroid `ℓ` that `A` defines on the shifted module is a geometric resolution of this image.
Let `X` be an `L∞`-algebroid on graded projective modules in negative degrees whose anchor takes
values in this image. Then there is an `L∞`-morphism from `X` to `ℓ`, and the simplicial set of
these morphisms, whose `m`-simplices have coefficients in the polynomial forms on the `m`-simplex,
is a contractible Kan complex. -/
theorem StrictDGLieAlgebroid.universal {k R L : Type} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [AddCommGroup L] [Module R L] [Module k L] [IsScalarTower k R L]
    [Module.Projective R L] (A : StrictDGLieAlgebroid k R L)
    (exact : (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ i, ∀ a ∈ A.part (i + 1), A.d a = 0 → ∃ b ∈ A.part (i + 2), A.d b = a)
    {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule} (hℓ : A.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution ⟨_, A.dgModule.shift, ℓ, hℓ.q_eq_d⟩ (LinearMap.range A.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm k R)) [Module.Projective R X.carrier],
        (∀ i, 0 ≤ i → X.dg.gr i = ⊥) → (∀ a, X.str.anchor a ∈ LinearMap.range A.anchor) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) :=
  have r := A.isResolution exact.1 exact.2 hℓ
  ⟨r, fun _ _ neg mem ↦ ⟨r.nonempty_hom neg mem, r.isContractibleKan_mapSSet neg mem⟩⟩

/-! ### The exterior dg model of a quadratic-orbit family -/

section Quadratic

open Filter Topology TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)} {s : V} {y : Coord n}
  {A : StrictDGLieAlgebroid ℝ (SmoothGerm ((s : E), y))
    (exteriorTail (SmoothGerm ((s : E), y)) n)}

/-- The image of the anchor of the exterior dg model consists of the derivations along the vector
fields of the quadratic-orbit foliation. -/
theorem IsQuadraticModel.mem_range_anchor (h : IsQuadraticModel B s y A)
    {D : Derivation ℝ (SmoothGerm ((s : E), y)) (SmoothGerm ((s : E), y))} :
    D ∈ LinearMap.range A.anchor ↔
      ∃ (Y : E × Coord n → E × Coord n) (hY : SmoothNear Y ((s : E), y)),
        (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∈ quadraticModule B ((s : E), y) ∧
          alongField hY = D := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_part_zero a
    rw [h.part_eq] at hb
    obtain ⟨Y, hY, eY, eq⟩ := h.anchor_eq ⟨b, hb⟩
    exact ⟨Y, hY, by rw [eY, ← range_quadraticAnchor]; exact ⟨_, rfl⟩, eq.symm.trans e⟩
  · rintro ⟨Y, hY, mem, rfl⟩
    rw [← range_quadraticAnchor] at mem
    obtain ⟨a, ha⟩ := mem
    obtain ⟨Z, hZ, eZ, eq⟩ := h.anchor_eq a
    exact ⟨_, eq.trans (alongField_congr hZ hY (Germ.coe_eq.1 (eZ.trans ha)))⟩

/-- **Universality of the exterior dg model** (Proposition 9.3). Let the forms have rank at least
`n - 1` at every parameter, let `A` be the exterior dg model at a point of the tube, and let `ℓ` be
the `L∞`-algebroid that `A` defines after the shift by one (`HolFol.DGLieAlgebroid.exists_isShift`).
Let `𝓕` be the image of the anchor of `A`; it consists of the derivations along the fields of the
quadratic-orbit foliation (`IsQuadraticModel.mem_range_anchor`). Then:

* `ℓ` is a geometric resolution of `𝓕`: an `L∞`-algebroid on graded projective modules in negative
  degrees for which the complex with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth germs on graded projective modules in negative
  degrees, of any rank and of any length, whose anchor takes values in the foliation. Then there is
  an `L∞`-morphism from `X` to `ℓ`. The simplicial set of these morphisms, whose `m`-simplices have
  coefficients in the polynomial forms on the `m`-simplex, is a contractible Kan complex. In
  particular any two `L∞`-morphisms from `X` to `ℓ` are homotopic. -/
theorem IsQuadraticModel.universal [FiniteDimensional ℝ E] (hB : CorankLEOne B)
    (h : IsQuadraticModel B s y A) {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule}
    (hℓ : A.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution ⟨_, A.dgModule.shift, ℓ, hℓ.q_eq_d⟩ (LinearMap.range A.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (SmoothGerm ((s : E), y))))
        [Module.Projective (SmoothGerm ((s : E), y)) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
        (∀ x, ∃ (Y : E × Coord n → E × Coord n) (hY : SmoothNear Y ((s : E), y)),
          (Y : Germ (𝓝 ((s : E), y)) (E × Coord n)) ∈ quadraticModule B ((s : E), y) ∧
            X.str.anchor x = alongField hY) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) := by
  obtain ⟨r, universal⟩ := A.universal (h.exact hB) hℓ
  refine ⟨r, fun X _ neg hX ↦ universal X neg fun x ↦ ?_⟩
  obtain ⟨Y, hY, mem, eq⟩ := hX x
  exact h.mem_range_anchor.2 ⟨Y, hY, mem, eq.symm⟩

end Quadratic

end Resolution
