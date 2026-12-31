module

public import HolFol.BaseChange
public import Resolution.Higher.Complex

/-!
# Extension of scalars for structures on complexes of free modules

Let `φ : R → R'` be a homomorphism of algebras, and let frames of commuting derivations of `R` and
of `R'` be compatible with `φ`. Let the derivations of `R` in the frame be linearly independent.
Then every structure of an `L∞`-algebroid on a finite complex of free modules over `R` extends in a
unique way to the complex over `R'` with the same matrices: the brackets of the frame elements are
the images of their brackets over `R`, and the anchor is given by the frame of derivations of `R'`.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

variable {k R R' : Type*} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']

/-- A homomorphism of commutative algebras as a homomorphism of dg algebras in degree zero. -/
def ofCommHom (φ : R →ₐ[k] R') : CdgaHom (Cdga.ofComm k R) (Cdga.ofComm k R') where
  toAlgHom := φ
  map_mem h := by
    rcases Cdga.mem_ofComm_gr.1 h with rfl | rfl
    · exact Cdga.mem_ofComm_gr.2 (.inl rfl)
    · rw [map_zero]; exact zero_mem _
  map_d b := map_zero φ

namespace FreeComplex

/-- The complex after extension of scalars. -/
def baseChange (F : FreeComplex R) (φ : R →ₐ[k] R') : FreeComplex R' where
  rank := F.rank
  d i := (F.d i).map φ
  length := F.length
  rank_eq_zero := F.rank_eq_zero

/-- The map of the total modules that applies `φ` to the coefficients. -/
def totalMap (F : FreeComplex R) (φ : R →ₐ[k] R') : F.Total →ₗ[k] (F.baseChange φ).Total where
  toFun x i b := φ (x i b)
  map_add' x y := funext fun i ↦ funext fun b ↦ map_add φ (x i b) (y i b)
  map_smul' r x := funext fun i ↦ funext fun b ↦ map_smul φ r (x i b)

variable (F : FreeComplex R) (φ : R →ₐ[k] R')

/-- The frame of the complex over `R'` is the image of the frame. -/
theorem frameElement_baseChange (x : Σ i, Fin (F.rank (i + 1))) :
    (F.baseChange φ).frameElement x = F.totalMap φ (F.frameElement x) := by
  refine funext fun i ↦ funext fun b : Fin (F.rank (i + 1)) ↦ ?_
  change (Pi.single x.1 (Pi.single x.2 1) : ∀ i, Fin (F.rank (i + 1)) → R') i b =
    φ ((Pi.single x.1 (Pi.single x.2 1) : F.Total) i b)
  obtain rfl | h := eq_or_ne i x.1
  · simp only [Pi.single_eq_same, Pi.single_apply, apply_ite φ, map_one, map_zero]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    exact (map_zero φ).symm

open TensorProduct in
/-- The total module of the complex over `R'` is the base change of the total module. -/
theorem isBaseChange_totalMap : IsBaseChange (ofCommHom φ) (F.gradedModule k)
    ((F.baseChange φ).gradedModule k) (F.totalMap φ) := by
  let e (i : ℕ) (b : Fin (F.rank (i + 1))) : F.Total := F.frameElement ⟨i, b⟩
  let j : F.Total →ₗ[k] ∀ i : ℕ, Fin (F.rank (i + 1)) → R' := F.totalMap φ
  -- a section of the action map
  let ρ : (∀ i : ℕ, Fin (F.rank (i + 1)) → R') →ₗ[k] R' ⊗[k] F.Total :=
    ∑ i ∈ Finset.range F.length, ∑ b,
      (TensorProduct.mk k R' F.Total).flip (e i b) ∘ₗ LinearMap.proj b ∘ₗ LinearMap.proj i
  have hρ (y) : ρ y = ∑ i ∈ Finset.range F.length, ∑ b, y i b ⊗ₜ e i b := by
    simp [ρ, LinearMap.sum_apply]
  have surj (y) : actMap R' j (ρ y) = y := by
    simp only [hρ, map_sum, extMap_tmul]
    refine Eq.trans ?_ ((F.baseChange φ).sum_smul_frameElement y)
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
      congrArg (y i b • ·) (F.frameElement_baseChange φ ⟨i, b⟩).symm
  let N := Submodule.span k {z : R' ⊗[k] F.Total |
    ∃ a' a x, z = (a' * (ofCommHom φ).toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)}
  have ker : N.mkQ ∘ₗ ρ ∘ₗ actMap R' j = N.mkQ := TensorProduct.ext' fun a x ↦ by
    refine (Submodule.Quotient.eq N).2 ?_
    rw [LinearMap.comp_apply, extMap_tmul, hρ]
    nth_rw 2 [← F.sum_smul_frameElement x]
    simp only [tmul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ ↦ sum_mem fun b _ ↦ Submodule.subset_span ⟨a, x i b, e i b, rfl⟩
  refine ⟨⟨fun n x hx i hi ↦ funext fun b ↦ (congrArg φ (congrFun (hx i hi) b)).trans (map_zero φ),
    fun a x ↦ funext fun i ↦ funext fun b ↦ map_mul φ a (x i b)⟩, fun y ↦ ⟨ρ y, surj y⟩,
    fun z (hz : actMap R' j z = 0) ↦ ?_⟩
  change z ∈ N
  rw [← N.ker_mkQ, LinearMap.mem_ker, ← ker, LinearMap.comp_apply, LinearMap.comp_apply, hz,
    map_zero, map_zero]

/-- The `L∞`-algebroid `s'` on the complex over `R'` extends the `L∞`-algebroid `s` on the complex
over `R`: the map that applies `φ` to the coefficients commutes with all brackets and with the
anchors. -/
def Extends (s : LInfAlgebroid (F.gradedModule k))
    (s' : LInfAlgebroid ((F.baseChange φ).gradedModule k)) : Prop :=
  IsStrictHomOver (ofCommHom φ) s.toPreLInfAlgebroid s'.toPreLInfAlgebroid (F.totalMap φ)

/-! ### Combinations of commuting derivations -/

section Derivations

variable {ι : Type*} [Fintype ι] {D : ι → Derivation k R R} {D' : ι → Derivation k R' R'}

variable {φ}

/-- The combination with the images of the coefficients is compatible with `φ`. -/
private theorem baseChange_sum_smul_apply (compat : ∀ a f, D' a (φ f) = φ (D a f)) (u : ι → R)
    (f : R) : (∑ a, φ (u a) • D' a) (φ f) = φ ((∑ a, u a • D a) f) := by
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, compat, map_sum, map_mul]

/-- If a combination of an independent commuting frame is the commutator of two others, then the
same holds for the combinations with the images of the coefficients. -/
private theorem baseChange_sum_smul_eq_lie (compat : ∀ a f, D' a (φ f) = φ (D a f))
    (indep : LinearIndependent R D) (comm : ∀ a b, ⁅D a, D b⁆ = 0)
    (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0) {u v w : ι → R}
    (h : ∑ a, w a • D a = ⁅∑ a, u a • D a, ∑ a, v a • D a⁆) :
    ∑ a, φ (w a) • D' a = ⁅∑ a, φ (u a) • D' a, ∑ a, φ (v a) • D' a⁆ := by
  rw [lie_sum_smul comm] at h
  rw [lie_sum_smul comm', indep.fintypeLinearCombination_injective h]
  simp only [frameBracket, compat, map_sum, map_sub, map_mul]

end Derivations

/-! ### The structure on the complex over `R'` -/

variable {F φ} {D : Fin (F.rank 0) → Derivation k R R} {D' : Fin (F.rank 0) → Derivation k R' R'}
  {s : LInfAlgebroid (F.gradedModule k)}

/-- The map that applies `φ` to the coefficients commutes with the differentials. -/
private theorem baseChange_totalMap_differential (x : F.Total) :
    F.totalMap φ (F.differential x) = (F.baseChange φ).differential (F.totalMap φ x) :=
  funext fun i ↦ funext fun b ↦
    RingHom.map_mulVec (φ : R →+* R') (F.d (i + 1)) (x (i + 1)) b

/-- The anchor for `D'` has the images of the coefficients of the anchor for `D`. -/
private theorem baseChange_anchor_totalMap (x : F.Total) :
    (F.baseChange φ).anchor D' (F.totalMap φ x) = ∑ a, φ ((F.d 0 *ᵥ x 0) a) • D' a :=
  ((F.baseChange φ).anchor_apply D' _).trans <| Finset.sum_congr rfl fun a _ ↦
    congrArg (· • D' a) (RingHom.map_mulVec (φ : R →+* R') (F.d 0) (x 0) a).symm

/-- The anchor for `D'` is a strict morphism over `φ` from `s` to the Lie–Rinehart algebra of every
closed module of derivations of `R'` that contains its image. -/
private theorem baseChange_isStrictHomOver (hs : F.IsAlgebroid D s)
    (compat : ∀ a f, D' a (φ f) = φ (D a f)) (indep : LinearIndependent R D)
    (comm : ∀ a b, ⁅D a, D b⁆ = 0) (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0)
    (L : Submodule R' (Derivation k R' R')) (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)
    (hD : ∀ x, (F.baseChange φ).anchor D' x ∈ L) :
    IsStrictHomOver (ofCommHom φ) s.toPreLInfAlgebroid
      (LInfAlgebroid.ofDerivations L hL).toPreLInfAlgebroid
      ((((F.baseChange φ).anchor D').codRestrict L hD).restrictScalars k ∘ₗ F.totalMap φ) := by
  have hj := isBaseChange_totalMap F φ
  let p := ((F.baseChange φ).anchor D').codRestrict L hD
  refine ⟨⟨fun i x hx ↦ anchor_mem_ofDerivations hD i _ (hj.map_mem i x hx), fun a x ↦
    (congrArg p (hj.map_smul a x)).trans (map_smul p _ _)⟩, fun c ↦ ?_, fun f c ↦ ?_⟩
  · induction c using GSym.induction with
    | one => rw [s.q_one, map_zero, map_one, (LInfAlgebroid.ofDerivations L hL).q_one]
    | add c c' h h' => simp only [map_add, h, h']
    | smul r c h => simp only [map_smul, h]
    | mul i x _ c _ =>
      refine Subtype.ext ?_
      rw [GSym.map_ι_mul, LInfAlgebroid.ofDerivations_q_ι_mul, letter_map]
      change (F.baseChange φ).anchor D' (F.totalMap φ _) =
        ⁅(F.baseChange φ).anchor D' (F.totalMap φ _), (F.baseChange φ).anchor D' (F.totalMap φ _)⁆
      simp only [baseChange_anchor_totalMap]
      exact baseChange_sum_smul_eq_lie compat indep comm comm' (hs.anchor_q x c)
  · rw [(F.strictAnchor _).Q_apply, (LInfAlgebroid.strictAnchor_ofDerivations L hL).Q_apply,
      counit_map, letter_map, hs.Q_ι, LInfAlgebroid.ofDerivations_Q_ι]
    change φ (counit _ c • 0 + F.anchor D _ f) =
      counit _ c • 0 + (F.baseChange φ).anchor D' (F.totalMap φ _) (φ f)
    rw [smul_zero, smul_zero, zero_add, zero_add, baseChange_anchor_totalMap,
      baseChange_sum_smul_apply compat, anchor_apply]

/-- The unary bracket of an extension is the differential of the complex over `R'`. -/
private theorem baseChange_q_ι (hs : F.IsAlgebroid D s)
    {s' : LInfAlgebroid ((F.baseChange φ).gradedModule k)} (hs' : F.Extends φ s s')
    (y : (F.baseChange φ).Total) : s'.q (ι _ y) = (F.baseChange φ).differential y := by
  have hj := isBaseChange_totalMap F φ
  induction y using actMap_induction (Cdga.ofComm k R') (F.gradedModule k) hj.surjective with
  | zero => simp only [map_zero]
  | add y y' h h' => simp only [map_add, h, h']
  | smul i a ha l x hx =>
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · have h := s'.leibniz ha (hj.map_mem l x hx) 1
      rw [mul_one, mul_one, sg_one, s'.Q_one, Int.negOnePow_zero, one_smul,
        ← GSym.map_ι (F.totalMap φ) hj.map_mem, ← hs'.map_q, hs.differential,
        baseChange_totalMap_differential] at h
      rw [h, map_smul]
      exact add_eq_left.2 (zero_smul R' _)
    · simp only [zero_smul, map_zero]

/-- **Extension of scalars.** Let `D` and `D'` be frames of commuting derivations of `R` and `R'`
that are compatible with `φ`, and let `D` be independent. Every structure of an `L∞`-algebroid on
`F` with the anchor for `D` extends in exactly one way to a structure on the complex over `R'` with
the anchor for `D'`. -/
theorem IsAlgebroid.existsUnique_baseChange (hs : F.IsAlgebroid D s)
    (compat : ∀ a f, D' a (φ f) = φ (D a f)) (indep : LinearIndependent R D)
    (comm : ∀ a b, ⁅D a, D b⁆ = 0) (comm' : ∀ a b, ⁅D' a, D' b⁆ = 0) :
    ∃! s' : LInfAlgebroid ((F.baseChange φ).gradedModule k),
      (F.baseChange φ).IsAlgebroid D' s' ∧ F.Extends φ s s' := by
  have hj := isBaseChange_totalMap F φ
  obtain ⟨s', p, hp, hjs, hps⟩ := LInfAlgebroid.exists_baseChange hj s _
    (baseChange_isStrictHomOver hs compat indep comm comm' ⊤ (fun _ _ _ _ ↦ Submodule.mem_top)
      fun _ ↦ Submodule.mem_top)
  obtain rfl : p = ((F.baseChange φ).anchor D').codRestrict ⊤ (fun _ ↦ Submodule.mem_top) :=
    hj.linearMap_ext hp
  exact ⟨s', ⟨.of_isStrictHom (baseChange_q_ι hs hjs) _ _ hps, hjs⟩, fun t ht ↦
    LInfAlgebroid.baseChange_unique hj (fun _ ↦ rfl) ht.2 hjs (ht.1.isStrictHom ⊤ _ _) hps⟩

end FreeComplex

end Resolution
