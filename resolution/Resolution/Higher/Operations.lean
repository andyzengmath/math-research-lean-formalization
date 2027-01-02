module

public import Resolution.Higher.ComplexBaseChange

/-!
# Operations on complexes of free modules

Let `F` and `F'` be finite complexes of free modules over a commutative algebra `R`. An operation is
a linear map on the words in the terms `Fᵢ₊₁` with values in the terms `F'ᵢ₊₁` that is multilinear
over `R`. The operations form the module `FreeComplex.operations`. For `F' = F` these are the
vertical operators of Section 8 of the paper, the sections of `Sym(E*) ⊗ E`.

* `FreeComplex.operationDifferential`: the differential `f ↦ d' ∘ f - (-1) ^ m f ∘ d` on the
  operations of degree `m`. For `F' = F` it is the differential `W ↦ [Q⁽⁰⁾, W]` of the paper, the
  commutator with the coderivation that is given by the differential of the complex
  (`FreeComplex.commutator_coder_operation`).
* `FreeComplex.extendOperation`: the extension of scalars along a homomorphism `φ : R → R'`. Every
  operation over `R` extends in exactly one way to an operation over `R'`
  (`FreeComplex.existsUnique_operation_extends`). The coefficients of the extension on frame
  elements are the images of the given coefficients (`FreeComplex.nary_extendOperation`), and the
  extension commutes with the differentials (`FreeComplex.extendOperation_differential`). If `φ` is
  injective, then the operations over `R'` whose coefficients lie in the image of `φ` are extensions
  (`FreeComplex.exists_extendOperation_eq`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

namespace FreeComplex

variable {k R R' : Type} [CommRing k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

variable (k) in
/-- The operations with inputs in the terms `Fᵢ₊₁` and values in the terms `F'ᵢ₊₁` of two complexes
over `R`: the linear maps on the words that are multilinear over `R`. By symmetry it is enough to
require that they are linear in the first letter. -/
def operations (F F' : FreeComplex R) :
    Submodule k (GSym (F.gradedModule k).gr →ₗ[k] F'.Total) where
  carrier := {f | ∀ (a : R) (x : F.Total) (c : GSym (F.gradedModule k).gr),
    f (ι (F.gradedModule k).gr (a • x) * c) = a • f (ι (F.gradedModule k).gr x * c)}
  add_mem' hf hg a x c := by rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, smul_add]
  zero_mem' a x c := by simp
  smul_mem' r f hf a x c := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, smul_comm]

variable {F F' : FreeComplex R}

/-- All scalars have degree zero. So the operations of every degree `m` are multilinear without
signs. -/
theorem mem_operations_iff (m : ℤ) {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total} :
    f ∈ F.operations k F' ↔ IsLin (F.gradedModule k) m f := by
  refine ⟨fun hf i a ha x c ↦ ?_, fun hf a x c ↦ ?_⟩
  · rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul, hf]
    · simp
  · rw [hf (Cdga.mem_ofComm_gr.2 (.inl rfl)), mul_zero, Int.negOnePow_zero, one_smul]

/-- The composition of an operation with the derivation of the words that extends the differential
is an operation. -/
theorem comp_der_differential_mem {f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total}
    (hf : f ∈ F.operations k F') :
    f ∘ₗ der (F.differential.restrictScalars k) ∈ F.operations k F' := fun a x c ↦ by
  induction x using Decomposition.inductionOn (F.gradedModule k).gr with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
  | @homogeneous i x =>
    have ha : a • (x : F.Total) ∈ (F.gradedModule k).gr i := by
      have := (F.gradedModule k).smul_mem (Cdga.mem_ofComm_gr.2 (.inl rfl) : a ∈ _) x.2
      rwa [zero_add] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, der_ι_mul F.isHomog_differential ha,
      der_ι_mul F.isHomog_differential x.2, map_add, map_add, map_units_smul, map_units_smul, hf,
      smul_add, smul_comm a]
    refine congrArg (· + _) ?_
    rw [← hf]
    exact congrArg (fun y ↦ f (ι _ y * c)) (F.differential.map_smul a x)

/-- **Extension of scalars for operations.** Every operation over `R` extends in exactly one way to
an operation over `R'`. -/
theorem existsUnique_operation_extends (φ : R →ₐ[k] R') (f : F.operations k F') :
    ∃! g : (F.baseChange φ).operations k (F'.baseChange φ),
      ∀ c, g.1 (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) =
        F'.totalMap φ (f.1 c) := by
  have hj := isBaseChange_totalMap F φ
  obtain ⟨g, -, hg, hgf⟩ := exists_isLin_of_isBaseChange (𝒩 := fun _ ↦ ⊤)
    (f := F'.totalMap φ ∘ₗ f.1) hj (fun _ _ ↦ Submodule.mem_top) (fun _ _ _ ↦ Submodule.mem_top)
    fun a x c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, f.2]
      exact (isBaseChange_totalMap F' φ).map_smul a _
  refine ⟨⟨g, (mem_operations_iff 0).2 hg⟩, hgf, fun g' hg' ↦ Subtype.ext ?_⟩
  exact eq_of_isBaseChange hj ((mem_operations_iff 0).1 g'.2) hg fun c ↦
    (hg' c).trans (hgf c).symm

/-- The extension of scalars for operations, as a linear map: the coefficients of the extended
operation on frame elements are the images of those of the given one. -/
def extendOperation (φ : R →ₐ[k] R') :
    F.operations k F' →ₗ[k] (F.baseChange φ).operations k (F'.baseChange φ) where
  toFun f := (existsUnique_operation_extends φ f).exists.choose
  map_add' f g := (existsUnique_operation_extends φ (f + g)).unique
    (existsUnique_operation_extends φ (f + g)).exists.choose_spec fun c ↦
      (congrArg₂ (· + ·) ((existsUnique_operation_extends φ f).exists.choose_spec c)
        ((existsUnique_operation_extends φ g).exists.choose_spec c)).trans
          (map_add (F'.totalMap φ) _ _).symm
  map_smul' r f := (existsUnique_operation_extends φ (r • f)).unique
    (existsUnique_operation_extends φ (r • f)).exists.choose_spec fun c ↦
      (congrArg (r • ·) ((existsUnique_operation_extends φ f).exists.choose_spec c)).trans
        (map_smul (F'.totalMap φ) r _).symm

theorem extendOperation_map (φ : R →ₐ[k] R') (f : F.operations k F')
    (c : GSym (F.gradedModule k).gr) :
    (extendOperation φ f).1 (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) =
      F'.totalMap φ (f.1 c) := (existsUnique_operation_extends φ f).exists.choose_spec c

/-- An operation over `R'` that agrees with the operation `f` on the words over `R` is the extension
of `f`. -/
theorem eq_extendOperation {φ : R →ₐ[k] R'} {f : F.operations k F'}
    {g : (F.baseChange φ).operations k (F'.baseChange φ)}
    (h : ∀ c, g.1 (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) =
      F'.totalMap φ (f.1 c)) : g = extendOperation φ f :=
  (existsUnique_operation_extends φ f).unique h (extendOperation_map φ f)

/-- The word in the frame elements over `R'` is the image of the word in the frame elements
over `R`. -/
theorem map_prod_frameElement (φ : R →ₐ[k] R') {n : ℕ} (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem
        (List.ofFn fun j ↦ ι (F.gradedModule k).gr (F.frameElement (x j))).prod =
      (List.ofFn fun j ↦ ι ((F.baseChange φ).gradedModule k).gr
        ((F.baseChange φ).frameElement (x j))).prod := by
  rw [map_list_prod, List.map_ofFn]
  refine congrArg (fun g ↦ (List.ofFn g).prod) (funext fun j ↦ ?_)
  exact (GSym.map_ι _ _ _).trans (congrArg _ (F.frameElement_baseChange φ (x j)).symm)

/-- The values of the extension of an operation on frame elements. -/
theorem nary_extendOperation (φ : R →ₐ[k] R') (f : F.operations k F') {n : ℕ}
    (x : Fin n → Σ i, Fin (F.rank (i + 1))) :
    nary ((F.baseChange φ).gradedModule k).gr (extendOperation φ f).1
        (fun j ↦ (F.baseChange φ).frameElement (x j)) =
      F'.totalMap φ (nary (F.gradedModule k).gr f.1 fun j ↦ F.frameElement (x j)) := by
  rw [nary, ← map_prod_frameElement, extendOperation_map]
  rfl

/-- The extension of scalars preserves the degree of an operation. -/
theorem isHomog_extendOperation (φ : R →ₐ[k] R') {m : ℤ} {f : F.operations k F'}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F'.gradedModule k).gr m f.1) :
    IsHomog (gr ((F.baseChange φ).gradedModule k).gr) ((F'.baseChange φ).gradedModule k).gr m
      (extendOperation φ f).1 := by
  have hj := isBaseChange_totalMap F φ
  have hi := isBaseChange_totalMap F' φ
  obtain ⟨g, hg, hg', hgf⟩ := exists_isLin_of_isBaseChange
    (𝒩 := fun l ↦ ((F'.baseChange φ).gradedModule k).gr (l + m)) (f := F'.totalMap φ ∘ₗ f.1) hj
    (fun ha hx ↦ by rw [add_assoc]; exact ((F'.baseChange φ).gradedModule k).smul_mem ha hx)
    (fun i c hc ↦ by rw [add_zero]; exact hi.map_mem _ _ (hf i c hc)) fun a x c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, f.2]
      exact hi.map_smul a _
  have e : ⟨g, (mem_operations_iff 0).2 hg'⟩ = extendOperation φ f := eq_extendOperation hgf
  rw [← e]
  exact fun i c hc ↦ by simpa only [add_zero] using hg i c hc

/-- A map that is linear over `R'` and that vanishes on the values of an operation over `R'` on the
words over `R` vanishes on all its values. -/
theorem map_apply_eq_zero {φ : R →ₐ[k] R'} {N : Type*} [AddCommGroup N] [Module k N] [Module R' N]
    [IsScalarTower k R' N] (L : (F'.baseChange φ).Total →ₗ[R'] N)
    (g : (F.baseChange φ).operations k (F'.baseChange φ))
    (h : ∀ c, L (g.1 (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c)) = 0)
    (c : GSym ((F.baseChange φ).gradedModule k).gr) : L (g.1 c) = 0 := by
  refine LinearMap.congr_fun (f := L.restrictScalars k ∘ₗ g.1) (g := 0)
    (eq_of_isBaseChange (isBaseChange_totalMap F φ) (m := 0) (fun i a ha x c ↦ ?_)
      (fun i a ha x c ↦ by simp) h) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (mem_operations_iff 0).1 g.2 ha, zero_mul,
    Int.negOnePow_zero, one_smul, one_smul]
  exact L.map_smul a _

/-- If the coefficients of a multilinear map over `R'` on frame elements lie in the image of `φ`,
then its values on the words over `R` come from elements over `R`. -/
private theorem mem_range_of_frame {φ : R →ₐ[k] R'} (c : GSym (F.gradedModule k).gr) : ∀ {m : ℤ}
    {g : GSym ((F.baseChange φ).gradedModule k).gr →ₗ[k] (F'.baseChange φ).Total},
    IsLin ((F.baseChange φ).gradedModule k) m g →
    (∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))),
      nary ((F.baseChange φ).gradedModule k).gr g (fun j ↦ (F.baseChange φ).frameElement (x j)) ∈
        LinearMap.range (F'.totalMap φ)) →
    g (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) ∈
      LinearMap.range (F'.totalMap φ) := by
  induction c using GSym.induction with
  | one => exact fun _ h ↦ by simpa [nary] using h 0 Fin.elim0
  | add c c' hc hc' =>
    exact fun hg h ↦ by rw [map_add, map_add]; exact add_mem (hc hg h) (hc' hg h)
  | smul r c hc =>
    exact fun hg h ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ r (hc hg h)
  | mul i x hx c hc =>
    intro m g hg h
    rw [GSym.map_ι_mul, ← F.sum_smul_frameElement x]
    simp only [map_sum, Finset.sum_mul]
    refine sum_mem fun i _ ↦ sum_mem fun b _ ↦ ?_
    let y : Σ i, Fin (F.rank (i + 1)) := ⟨i, b⟩
    have e : F.totalMap φ (x i b • F.frameElement y) =
        φ (x i b) • (F.baseChange φ).frameElement y :=
      ((isBaseChange_totalMap F φ).map_smul _ _).trans
        (congrArg (φ (x i b) • ·) (F.frameElement_baseChange φ y).symm)
    rw [e, hg (Cdga.mem_ofComm_gr.2 (.inl rfl)), mul_zero, Int.negOnePow_zero, one_smul]
    obtain ⟨z, hz⟩ := hc (hg.curry (frameElement_mem_gr (F := F.baseChange φ) y)) fun n z ↦ by
      simpa [nary, List.ofFn_succ] using h (n + 1) (Fin.cons y z)
    exact ⟨x i b • z, ((isBaseChange_totalMap F' φ).map_smul _ _).trans
      (congrArg (φ (x i b) • ·) hz)⟩

/-- **Restriction of operations.** Let `φ` be injective. An operation over `R'` whose coefficients
on frame elements lie in the image of `φ` is the extension of an operation over `R`. -/
theorem exists_extendOperation_eq {φ : R →ₐ[k] R'} (hφ : Function.Injective φ)
    (g : (F.baseChange φ).operations k (F'.baseChange φ))
    (range : ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))) (i : ℕ) (b : Fin (F'.rank (i + 1))),
      ∃ r, nary ((F.baseChange φ).gradedModule k).gr g.1
        (fun j ↦ (F.baseChange φ).frameElement (x j)) i b = φ r) :
    ∃ f : F.operations k F', extendOperation φ f = g := by
  have hj := isBaseChange_totalMap F φ
  have inj := totalMap_injective hφ F'
  have mem (c) := mem_range_of_frame (F := F) c ((mem_operations_iff 0).1 g.2) fun n x ↦ by
    choose r hr using range n x
    exact ⟨r, funext fun i ↦ funext fun b ↦ (hr i b).symm⟩
  let f : GSym (F.gradedModule k).gr →ₗ[k] F'.Total :=
    (LinearEquiv.ofInjective _ inj).symm.toLinearMap ∘ₗ
      (g.1 ∘ₗ (GSym.map (F.totalMap φ) hj.map_mem).toLinearMap).codRestrict _ mem
  have hf (c) : F'.totalMap φ (f c) = g.1 (GSym.map (F.totalMap φ) hj.map_mem c) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective _ inj).apply_symm_apply ⟨_, mem c⟩)
  refine ⟨⟨f, fun a x c ↦ inj ?_⟩, (eq_extendOperation fun c ↦ (hf c).symm).symm⟩
  refine ((hf _).trans ?_).trans ((isBaseChange_totalMap F' φ).map_smul a _).symm
  rw [GSym.map_ι_mul, hj.map_smul, g.2, ← GSym.map_ι_mul (F.totalMap φ) hj.map_mem, ← hf]

/-- The differential on the operations of degree `m`. It sends `f` to `d' ∘ f - (-1) ^ m f ∘ d`,
where `d` acts on the words as a derivation. -/
def operationDifferential (m : ℤ) : F.operations k F' →ₗ[k] F.operations k F' where
  toFun f := ⟨F'.differential.restrictScalars k ∘ₗ f.1 -
      m.negOnePow • (f.1 ∘ₗ der (F.differential.restrictScalars k)),
    sub_mem (fun a x c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, f.2]
      exact F'.differential.map_smul a _)
      (units_smul_mem _ _ (comp_der_differential_mem f.2))⟩
  map_add' f g := Subtype.ext <| LinearMap.ext fun c ↦ by
    simp only [Submodule.coe_add, LinearMap.comp_add, LinearMap.add_comp, smul_add,
      LinearMap.sub_apply, LinearMap.add_apply]
    abel
  map_smul' r f := Subtype.ext <| LinearMap.ext fun c ↦ by
    simp only [Submodule.coe_smul, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, RingHom.id_apply, smul_sub, smul_comm r]

/-- The value of the differential of an operation. -/
theorem operationDifferential_apply (m : ℤ) (f : F.operations k F')
    (c : GSym (F.gradedModule k).gr) :
    (operationDifferential m f).1 c =
      F'.differential (f.1 c) - m.negOnePow • f.1 (der (F.differential.restrictScalars k) c) := rfl

/-- For `F' = F` the differential of an operation `f` of degree `m` corresponds to the graded
commutator of the coderivations of the differential of the complex and of `f`. -/
theorem commutator_coder_operation {m : ℤ} {f : F.operations k F}
    (hf : IsHomog (gr (F.gradedModule k).gr) (F.gradedModule k).gr m f.1) :
    der (F.differential.restrictScalars k) ∘ₗ GSym.coder f.1 -
        m.negOnePow • (GSym.coder f.1 ∘ₗ der (F.differential.restrictScalars k)) =
      GSym.coder (operationDifferential m f).1 := der_comp_coder_sub F.isHomog_differential hf

/-- The map of the words that applies `φ` to the coefficients commutes with the derivations that
extend the differentials. -/
theorem map_der_differential (φ : R →ₐ[k] R') (c : GSym (F.gradedModule k).gr) :
    GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem
        (der (F.differential.restrictScalars k) c) =
      der ((F.baseChange φ).differential.restrictScalars k)
        (GSym.map (F.totalMap φ) (isBaseChange_totalMap F φ).map_mem c) := by
  refine map_coder _ _ (fun c ↦ ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, letter_map]
  exact totalMap_differential φ _

/-- The extension of scalars commutes with the differentials of the operations. -/
theorem extendOperation_differential (φ : R →ₐ[k] R') (m : ℤ) (f : F.operations k F') :
    extendOperation φ (operationDifferential m f) = operationDifferential m (extendOperation φ f) :=
  Eq.symm <| eq_extendOperation fun c ↦ by
    rw [operationDifferential_apply, operationDifferential_apply, extendOperation_map,
      ← map_der_differential, extendOperation_map, map_sub, map_units_smul, totalMap_differential]

/-- Two operations are equal if they agree on the words in the elements of the frame. -/
theorem operations_ext {f g : F.operations k F'}
    (h : ∀ (n : ℕ) (x : Fin n → Σ i, Fin (F.rank (i + 1))),
      nary (F.gradedModule k).gr f.1 (fun j ↦ F.frameElement (x j)) =
        nary (F.gradedModule k).gr g.1 fun j ↦ F.frameElement (x j)) : f = g :=
  Subtype.ext <| hom_ext_frame ((mem_operations_iff 0).1 f.2) ((mem_operations_iff 0).1 g.2) h

end FreeComplex

end Resolution
