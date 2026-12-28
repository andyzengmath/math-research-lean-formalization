module

public import HolFol.BaseChange
public import HolFol.Concentrated

/-!
# The Dolbeault realization

Let `𝓐` be a dg algebra and let `O` be a commutative algebra which maps to closed elements of degree
zero of `𝓐`. In the application `𝓐` is the Dolbeault algebra of a Stein open set `U` and `O` is the
algebra of holomorphic functions on `U`. The Dolbeault realization of a dg module `𝓔` over `O` is
`𝓐 ⊗ 𝓔`.

Let `F` be a Lie algebroid over `O`, not necessarily projective, which acts on `𝓐` by derivations of
degree zero that commute with the differential. In the paper these are the Lie derivatives of forms
along holomorphic vector fields. Then `𝓐 ⊗ F` is a dg Lie algebroid over `𝓐`. This is the algebraic
form of Proposition `prop:dol-lie-rinehart` for the sections over `U`. The proposition itself is
about the sheaf on `X`, and the sections over `X` are not of the form `𝓐 ⊗ F` in general.

* `HolFol.Cdga.IsClosedBase`: the hypothesis on `O → 𝓐`;
* `HolFol.DGModule.dolbeault`: the dg module `𝓐 ⊗ 𝓔`, which is the base change of `𝓔`;
* `HolFol.DGLieAlgebroid.FormAction`: the action of a Lie algebroid on the forms;
* `HolFol.DGLieAlgebroid.dolbeault`: the dg Lie algebroid `𝓐 ⊗ F`, with the bracket and the anchor
  of the paper.

The module `𝓐 ⊗ 𝓔` is the tensor product over `O`. The homogeneous parts of `𝓐` and of `𝓔` are
submodules over `O`, and this gives the grading of `𝓐 ⊗ 𝓔`. The bracket of `𝓐 ⊗ F` is constructed
from the formula `[α ⊗ u, β ⊗ v] = α β ⊗ [u, v] + α (u · β) ⊗ v - (v · α) β ⊗ u`, which has no
signs. It is balanced over `O` as a whole, although its summands are not.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k O A : Type*} [CommRing k] [CommRing O] [Algebra k O] [Ring A] [Algebra k A]
variable [Algebra O A] [IsScalarTower k O A] {𝓐 : Cdga k A}

variable (O) in
/-- The algebra `O` maps to closed elements of degree zero of `𝓐`. -/
structure Cdga.IsClosedBase (𝓐 : Cdga k A) : Prop where
  algebraMap_mem : ∀ f : O, algebraMap O A f ∈ 𝓐.gr 0
  d_algebraMap : ∀ f : O, 𝓐.d (algebraMap O A f) = 0

/-- The homomorphism of dg algebras `O → 𝓐`, where `O` is in degree zero. -/
noncomputable def Cdga.IsClosedBase.hom (h : 𝓐.IsClosedBase O) : CdgaHom (Cdga.ofComm k O) 𝓐 where
  toAlgHom := IsScalarTower.toAlgHom k O A
  map_mem {i b} hb := by
    rcases Cdga.mem_ofComm_gr.1 hb with rfl | rfl
    · exact h.algebraMap_mem b
    · rw [map_zero]
      exact zero_mem _
  map_d b := (map_zero (IsScalarTower.toAlgHom k O A)).trans (h.d_algebraMap b).symm

section Lift

variable {E X : Type*} [AddCommGroup E] [Module k E] [Module O E] [AddCommGroup X] [Module k X]

omit [Module k E] in
/-- Two linear maps over `k` on `A ⊗[O] E` agree if they agree on the products `a ⊗ e`. -/
theorem dolbeault_ext {f g : A ⊗[O] E →ₗ[k] X} (h : ∀ a e, f (a ⊗ₜ e) = g (a ⊗ₜ e)) : f = g := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a e => exact h a e
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The linear map over `k` on `A ⊗[O] E` which a bilinear map over `k` defines, if the bilinear map
is balanced over `O`. The module `X` need not be a module over `O`. -/
noncomputable def dolbeaultLift (f : A →ₗ[k] E →ₗ[k] X)
    (hf : ∀ (r : O) a e, f (r • a) e = f a (r • e)) : A ⊗[O] E →ₗ[k] X where
  toFun := TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom) hf
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | tmul a e =>
      rw [TensorProduct.smul_tmul']
      exact LinearMap.congr_fun (map_smul f c a) e
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem dolbeaultLift_tmul (f : A →ₗ[k] E →ₗ[k] X)
    (hf : ∀ (r : O) a e, f (r • a) e = f a (r • e)) (a : A) (e : E) :
    dolbeaultLift f hf (a ⊗ₜ e) = f a e := rfl

end Lift

section Base

/-- The homogeneous parts of `𝓐` as modules over `O`. -/
def Cdga.IsClosedBase.gr (h : 𝓐.IsClosedBase O) (i : ℤ) : Submodule O A where
  carrier := 𝓐.gr i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' f a ha := by
    rw [Algebra.smul_def, ← zero_add i]
    exact SetLike.mul_mem_graded (h.algebraMap_mem f) ha

omit [Algebra k O] [IsScalarTower k O A] in
theorem Cdga.IsClosedBase.mem_gr (h : 𝓐.IsClosedBase O) {i : ℤ} {a : A} :
    a ∈ h.gr i ↔ a ∈ 𝓐.gr i := .rfl

noncomputable instance (h : 𝓐.IsClosedBase O) : Decomposition h.gr :=
  ⟨Decomposition.decompose' (ℳ := 𝓐.gr), Decomposition.left_inv, Decomposition.right_inv⟩

/-- The differential of `𝓐` is linear over `O`. -/
noncomputable def Cdga.IsClosedBase.dLin (h : 𝓐.IsClosedBase O) : A →ₗ[O] A where
  toFun := 𝓐.d
  map_add' := map_add _
  map_smul' f a := by
    rw [Algebra.smul_def, 𝓐.d_mul (h.algebraMap_mem f), h.d_algebraMap, zero_mul, zero_add,
      Int.negOnePow_zero, one_smul, RingHom.id_apply, Algebra.smul_def]

variable {E : Type*} [AddCommGroup E] [Module k E] [Module O E]

/-- The homogeneous parts of a dg module over `O` as modules over `O`. -/
def DGModule.baseGr (𝓔 : DGModule (Cdga.ofComm k O) E) (i : ℤ) : Submodule O E where
  carrier := 𝓔.gr i
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' f e he := by
    rw [← zero_add i]
    exact 𝓔.smul_mem (Cdga.mem_ofComm_gr.2 (.inl rfl)) he

noncomputable instance (𝓔 : DGModule (Cdga.ofComm k O) E) : Decomposition 𝓔.baseGr :=
  ⟨Decomposition.decompose' (ℳ := 𝓔.gr), Decomposition.left_inv, Decomposition.right_inv⟩

/-- The differential of a dg module over `O` is linear over `O`. -/
noncomputable def DGModule.dLin (𝓔 : DGModule (Cdga.ofComm k O) E) : E →ₗ[O] E where
  toFun := 𝓔.d
  map_add' := map_add _
  map_smul' f e := by
    have hd : (Cdga.ofComm k O).d f = 0 := rfl
    rw [𝓔.d_smul (Cdga.mem_ofComm_gr.2 (.inl rfl)), hd, zero_smul, zero_add, Int.negOnePow_zero,
      one_smul, RingHom.id_apply]

end Base

section Module

variable {E : Type*} [AddCommGroup E] [Module k E] [Module O E]

/-- The elements of total degree `m` of `𝓐 ⊗ 𝓔`. -/
noncomputable def dolbeaultGr (h : 𝓐.IsClosedBase O) (𝓔 : DGModule (Cdga.ofComm k O) E) (m : ℤ) :
    Submodule O (A ⊗[O] E) :=
  .span O {z | ∃ i j, i + j = m ∧ ∃ a ∈ h.gr i, ∃ e ∈ 𝓔.baseGr j, z = a ⊗ₜ e}

noncomputable instance (h : 𝓐.IsClosedBase O) (𝓔 : DGModule (Cdga.ofComm k O) E) :
    Decomposition (dolbeaultGr h 𝓔) :=
  tensorDecomposition (𝒳 := h.gr) (𝒴 := 𝓔.baseGr) (.refl O (A ⊗[O] E)) _ fun _ ↦ rfl

/-- The differential of `𝓐 ⊗ 𝓔`. -/
noncomputable def dolbeaultD (h : 𝓐.IsClosedBase O) (𝓔 : DGModule (Cdga.ofComm k O) E) :
    A ⊗[O] E →ₗ[O] A ⊗[O] E :=
  TensorProduct.map h.dLin .id + TensorProduct.map (sg h.gr 1) 𝓔.dLin

variable {h : 𝓐.IsClosedBase O} {𝓔 : DGModule (Cdga.ofComm k O) E}

omit [IsScalarTower k O A] in
theorem tmul_mem_dolbeaultGr {i j m : ℤ} (hm : i + j = m) {a : A} (ha : a ∈ 𝓐.gr i) {e : E}
    (he : e ∈ 𝓔.gr j) : a ⊗ₜ e ∈ dolbeaultGr h 𝓔 m :=
  Submodule.subset_span ⟨i, j, hm, a, ha, e, he, rfl⟩

omit [IsScalarTower k O A] in
/-- A property of the elements of total degree `m` holds if it holds for products of homogeneous
elements and for sums. -/
theorem dolbeaultGr_induction {m : ℤ} {P : A ⊗[O] E → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (tmul : ∀ i j, i + j = m → ∀ a ∈ 𝓐.gr i, ∀ e ∈ 𝓔.gr j, P (a ⊗ₜ e)) {z : A ⊗[O] E}
    (hz : z ∈ dolbeaultGr h 𝓔 m) : P z := by
  induction hz using Submodule.closure_induction with
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul_mem f x hx =>
    obtain ⟨i, j, hij, a, ha, e, he, rfl⟩ := hx
    rw [TensorProduct.smul_tmul']
    exact tmul i j hij _ ((h.gr i).smul_mem f ha) e he

omit [Algebra k O] [IsScalarTower k O A] [Module k E] in
/-- A property of the elements of `𝓐 ⊗ 𝓔` holds if it holds for products `a ⊗ e` with homogeneous
`a` and for sums. -/
theorem dolbeault_induction (𝓐 : Cdga k A) {P : A ⊗[O] E → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (tmul : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ e, P (a ⊗ₜ e))
    (z : A ⊗[O] E) : P z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul a e =>
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => rwa [TensorProduct.zero_tmul]
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact add _ _ ha hb
    | homogeneous a => exact tmul _ a a.2 e

omit [IsScalarTower k O A] in
theorem dolbeaultD_tmul {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (e : E) :
    dolbeaultD h 𝓔 (a ⊗ₜ e) = 𝓐.d a ⊗ₜ e + i.negOnePow • (a ⊗ₜ 𝓔.d e) := by
  have e₁ : dolbeaultD h 𝓔 (a ⊗ₜ e) = 𝓐.d a ⊗ₜ e + sg h.gr 1 a ⊗ₜ 𝓔.d e := rfl
  rw [e₁, sg_apply (h.mem_gr.2 ha), one_mul, ParamExt.units_smul_tmul]

omit [IsScalarTower k O A] in
theorem dolbeaultD_mem {m : ℤ} {z : A ⊗[O] E} (hz : z ∈ dolbeaultGr h 𝓔 m) :
    dolbeaultD h 𝓔 z ∈ dolbeaultGr h 𝓔 (m + 1) := by
  refine dolbeaultGr_induction (P := fun z ↦ dolbeaultD h 𝓔 z ∈ dolbeaultGr h 𝓔 (m + 1)) ?_
    (fun x y hx hy ↦ ?_) (fun i j hij a ha e he ↦ ?_) hz
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hy
  · rw [dolbeaultD_tmul ha]
    exact add_mem (tmul_mem_dolbeaultGr (by omega) (𝓐.d_mem ha) he)
      (units_smul_mem _ _ (tmul_mem_dolbeaultGr (by omega) ha (𝓔.d_mem he)))

omit [IsScalarTower k O A] in
theorem dolbeaultD_smul {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (z : A ⊗[O] E) :
    dolbeaultD h 𝓔 (a • z) = 𝓐.d a • z + i.negOnePow • a • dolbeaultD h 𝓔 z := by
  induction z using dolbeault_induction (O := O) (E := E) 𝓐 with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
  | tmul j b hb e =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      dolbeaultD_tmul (SetLike.mul_mem_graded ha hb), dolbeaultD_tmul hb, 𝓐.d_mul ha, smul_add,
      smul_comm a, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      TensorProduct.add_tmul, ParamExt.units_smul_tmul, smul_add, negOnePow_smul_smul, add_assoc]

omit [IsScalarTower k O A] in
theorem dolbeaultD_dolbeaultD (z : A ⊗[O] E) : dolbeaultD h 𝓔 (dolbeaultD h 𝓔 z) = 0 := by
  induction z using dolbeault_induction (O := O) (E := E) 𝓐 with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul i a ha e =>
    rw [dolbeaultD_tmul ha, map_add, map_units_smul, dolbeaultD_tmul (𝓐.d_mem ha),
      dolbeaultD_tmul ha, 𝓐.d_d, 𝓔.d_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      Int.negOnePow_succ, Units.neg_smul]
    simp

omit [IsScalarTower k O A] in
theorem smul_mem_dolbeaultGr {i j : ℤ} {a : A} {z : A ⊗[O] E} (ha : a ∈ 𝓐.gr i)
    (hz : z ∈ dolbeaultGr h 𝓔 j) : a • z ∈ dolbeaultGr h 𝓔 (i + j) := by
  refine dolbeaultGr_induction (P := fun z ↦ a • z ∈ dolbeaultGr h 𝓔 (i + j)) ?_
    (fun x y hx hy ↦ ?_) (fun i' j' hij b hb e he ↦ ?_) hz
  · rw [smul_zero]
    exact zero_mem _
  · rw [smul_add]
    exact add_mem hx hy
  · rw [TensorProduct.smul_tmul']
    exact tmul_mem_dolbeaultGr (by omega) (SetLike.mul_mem_graded ha hb) he

variable [IsScalarTower k O E]

/-- **The Dolbeault realization of a dg module.** The module `𝓐 ⊗ 𝓔` over `𝓐`, with the total
grading and the differential `d (a ⊗ e) = d a ⊗ e + (-1) ^ |a| a ⊗ d e`. -/
noncomputable def DGModule.dolbeault (h : 𝓐.IsClosedBase O) (𝓔 : DGModule (Cdga.ofComm k O) E) :
    DGModule 𝓐 (A ⊗[O] E) where
  gr m := (dolbeaultGr h 𝓔 m).restrictScalars k
  decomposition := ⟨Decomposition.decompose' (ℳ := dolbeaultGr h 𝓔), Decomposition.left_inv,
    Decomposition.right_inv⟩
  smul_mem := smul_mem_dolbeaultGr
  d := (dolbeaultD h 𝓔).restrictScalars k
  d_mem := dolbeaultD_mem
  d_smul := dolbeaultD_smul
  d_d := dolbeaultD_dolbeaultD

variable (h 𝓔)

omit [IsScalarTower k O E] in
theorem DGModule.dolbeault_d_tmul {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (e : E) :
    (𝓔.dolbeault h).d (a ⊗ₜ e) = 𝓐.d a ⊗ₜ e + i.negOnePow • (a ⊗ₜ 𝓔.d e) :=
  dolbeaultD_tmul ha e

omit [IsScalarTower k O E] in
theorem DGModule.tmul_mem_dolbeault {i j : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) {e : E}
    (he : e ∈ 𝓔.gr j) : a ⊗ₜ e ∈ (𝓔.dolbeault h).gr (i + j) :=
  tmul_mem_dolbeaultGr rfl ha he

variable (k A E) in
/-- The map `e ↦ 1 ⊗ e`. -/
noncomputable def dolbeaultInc : E →ₗ[k] A ⊗[O] E where
  toFun e := 1 ⊗ₜ e
  map_add' := TensorProduct.tmul_add 1
  map_smul' c e := TensorProduct.tmul_smul c 1 e

theorem dolbeaultInc_apply (e : E) : dolbeaultInc k A E e = (1 : A) ⊗ₜ[O] e := rfl

theorem actMap_dolbeaultInc_tmul (a : A) (e : E) :
    actMap A (dolbeaultInc k A E) (a ⊗ₜ e) = a ⊗ₜ[O] e := by
  change a • ((1 : A) ⊗ₜ[O] e) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The Dolbeault realization is the base change along `O → 𝓐`. -/
theorem DGModule.isBaseChange_dolbeault :
    IsBaseChange h.hom 𝓔.toGrModule (𝓔.dolbeault h).toGrModule (dolbeaultInc k A E) where
  map_mem i x hx := by
    rw [← zero_add i]
    exact 𝓔.tmul_mem_dolbeault h SetLike.GradedOne.one_mem hx
  map_smul f x := by
    change (1 : A) ⊗ₜ[O] (f • x) = algebraMap O A f • ((1 : A) ⊗ₜ[O] x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  surjective z := by
    induction z using TensorProduct.inductionOn with
    | tmul a e => exact ⟨a ⊗ₜ e, actMap_dolbeaultInc_tmul a e⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ x y⟩
  ker_le z hz := by
    set N := Submodule.span k {z : A ⊗[k] E | ∃ a' a x,
      z = (a' * h.hom.toAlgHom a) ⊗ₜ x - a' ⊗ₜ (a • x)} with hN
    let g : A ⊗[O] E →ₗ[k] (A ⊗[k] E) ⧸ N :=
      dolbeaultLift ((TensorProduct.mk k A E).compr₂ N.mkQ) fun f a e ↦ by
        refine (Submodule.Quotient.eq N).2 (Submodule.subset_span ⟨a, f, e, ?_⟩)
        rw [Algebra.smul_def, Algebra.commutes]
        rfl
    have hg : g ∘ₗ actMap A (dolbeaultInc k A E) = N.mkQ := TensorProduct.ext' fun a e ↦ by
      rw [LinearMap.comp_apply, actMap_dolbeaultInc_tmul]
      rfl
    rw [← Submodule.ker_mkQ N, LinearMap.mem_ker, ← hg, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hz, map_zero]

theorem DGModule.dolbeaultInc_d (e : E) :
    dolbeaultInc k A E (𝓔.d e) = (𝓔.dolbeault h).d (dolbeaultInc k A E e) := by
  rw [dolbeaultInc_apply, dolbeaultInc_apply,
    𝓔.dolbeault_d_tmul h SetLike.GradedOne.one_mem, 𝓐.d_one, TensorProduct.zero_tmul, zero_add,
    Int.negOnePow_zero, one_smul]

end Module

section LieAlgebroid

variable {F : Type*} [AddCommGroup F] [Module k F] [Module O F] [IsScalarTower k O F]

/-- An action of a Lie algebroid `F` over `O` on the dg algebra `𝓐` by derivations of degree zero
which commute with the differential. It is linear over `O` in `F` and extends the action of `F` on
`O`. In the paper it is the Lie derivative of forms along holomorphic vector fields. -/
structure DGLieAlgebroid.FormAction (Λ : DGLieAlgebroid (DGModule.ofModule k O F))
    (𝓐 : Cdga k A) where
  /-- The action. -/
  act : F →ₗ[k] A →ₗ[k] A
  act_mem : ∀ u {i a}, a ∈ 𝓐.gr i → act u a ∈ 𝓐.gr i
  act_mul : ∀ u a b, act u (a * b) = act u a * b + a * act u b
  act_smul : ∀ (f : O) u a, act (f • u) a = f • act u a
  act_algebraMap : ∀ u (f : O), act u (algebraMap O A f) = algebraMap O A (Λ.anchor u f)
  act_bracket : ∀ u v a, act (Λ.bracket u v) a = act u (act v a) - act v (act u a)
  act_d : ∀ u a, act u (𝓐.d a) = 𝓐.d (act u a)

section Construction

variable {h : 𝓐.IsClosedBase O} {Λ : DGLieAlgebroid (DGModule.ofModule k O F)}

omit [IsScalarTower k O F] in
theorem mem_ofModule_zero (u : F) : u ∈ (DGModule.ofModule k O F).gr 0 := mem_concGr.2 (.inl rfl)

omit [IsScalarTower k O F] in
theorem tmul_mem_dolbeault_ofModule {i : ℤ} {α : A} (hα : α ∈ 𝓐.gr i) (u : F) :
    α ⊗ₜ u ∈ ((DGModule.ofModule k O F).dolbeault h).gr i := by
  rw [← add_zero i]
  exact DGModule.tmul_mem_dolbeault h _ hα (mem_ofModule_zero u)

omit [IsScalarTower k O F] in
theorem dolbeault_ofModule_d_tmul {i : ℤ} {α : A} (hα : α ∈ 𝓐.gr i) (u : F) :
    ((DGModule.ofModule k O F).dolbeault h).d (α ⊗ₜ u) = 𝓐.d α ⊗ₜ u := by
  have hd : (DGModule.ofModule k O F).d u = 0 := rfl
  rw [DGModule.dolbeault_d_tmul h _ hα, hd, TensorProduct.tmul_zero, smul_zero, add_zero]

omit [IsScalarTower k O F] in
/-- A property of the elements of degree `i` of `𝓐 ⊗ F` holds if it holds for the products `α ⊗ u`
with `α` of degree `i` and for sums. -/
theorem dolbeault_ofModule_induction {i : ℤ} {P : A ⊗[O] F → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (tmul : ∀ α ∈ 𝓐.gr i, ∀ u, P (α ⊗ₜ u)) {z : A ⊗[O] F}
    (hz : z ∈ ((DGModule.ofModule k O F).dolbeault h).gr i) : P z := by
  refine dolbeaultGr_induction (h := h) (𝓔 := DGModule.ofModule k O F) zero add
    (fun i' j hij α hα u hu ↦ ?_) hz
  rcases mem_concGr.1 hu with rfl | rfl
  · rw [add_zero] at hij
    exact tmul α (hij ▸ hα) u
  · rwa [TensorProduct.tmul_zero]

omit [IsScalarTower k O F] in
theorem DGLieAlgebroid.ofModule_skew (Λ : DGLieAlgebroid (DGModule.ofModule k O F)) (u v : F) :
    Λ.bracket v u = -Λ.bracket u v := by
  simpa using Λ.bracket_skew (mem_ofModule_zero v) (mem_ofModule_zero u)

omit [IsScalarTower k O F] in
theorem DGLieAlgebroid.ofModule_leibniz (Λ : DGLieAlgebroid (DGModule.ofModule k O F)) (u v : F)
    (f : O) : Λ.bracket u (f • v) = Λ.anchor u f • v + f • Λ.bracket u v := by
  simpa using Λ.leibniz (mem_ofModule_zero u)
    (Cdga.mem_ofComm_gr.2 (.inl rfl) : f ∈ (Cdga.ofComm k O).gr 0) v

omit [IsScalarTower k O F] in
theorem DGLieAlgebroid.ofModule_leibniz_left (Λ : DGLieAlgebroid (DGModule.ofModule k O F))
    (u v : F) (f : O) : Λ.bracket (f • u) v = f • Λ.bracket u v - Λ.anchor v f • u := by
  rw [Λ.ofModule_skew v, Λ.ofModule_leibniz, Λ.ofModule_skew u, smul_neg]
  abel

omit [IsScalarTower k O F] in
theorem DGLieAlgebroid.ofModule_jacobi (Λ : DGLieAlgebroid (DGModule.ofModule k O F))
    (u v w : F) : Λ.bracket u (Λ.bracket v w) =
      Λ.bracket (Λ.bracket u v) w + Λ.bracket v (Λ.bracket u w) := by
  simpa using Λ.jacobi (mem_ofModule_zero u) (mem_ofModule_zero v) w

omit [IsScalarTower k O A] [IsScalarTower k O F] in
/-- The action is a derivation over the action of `F` on `O`. -/
theorem DGLieAlgebroid.FormAction.act_apply_smul (θ : Λ.FormAction 𝓐) (u : F) (f : O) (a : A) :
    θ.act u (f • a) = Λ.anchor u f • a + f • θ.act u a := by
  rw [Algebra.smul_def, θ.act_mul, θ.act_algebraMap, Algebra.smul_def, Algebra.smul_def]

/-- The bracket `[α ⊗ u, β ⊗ v] = α β ⊗ [u, v] + α (u · β) ⊗ v - (v · α) β ⊗ u`, as a function of
`β` and `v`. -/
noncomputable def DGLieAlgebroid.FormAction.bracketAux (θ : Λ.FormAction 𝓐) (α : A) (u : F) :
    A →ₗ[k] F →ₗ[k] A ⊗[O] F :=
  LinearMap.mk₂ k (fun β v ↦ (α * β) ⊗ₜ Λ.bracket u v + (α * θ.act u β) ⊗ₜ v -
      (θ.act v α * β) ⊗ₜ u)
    (fun β β' v ↦ by
      simp only [mul_add, map_add, TensorProduct.add_tmul]
      abel)
    (fun c β v ↦ by
      simp only [mul_smul_comm, map_smul, ← TensorProduct.smul_tmul', smul_add, smul_sub])
    (fun β v v' ↦ by
      simp only [map_add, LinearMap.add_apply, add_mul, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel)
    (fun c β v ↦ by
      simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_sub])

theorem DGLieAlgebroid.FormAction.bracketAux_apply (θ : Λ.FormAction 𝓐) (α β : A) (u v : F) :
    θ.bracketAux α u β v = (α * β) ⊗ₜ Λ.bracket u v + (α * θ.act u β) ⊗ₜ v -
      (θ.act v α * β) ⊗ₜ u := rfl

theorem DGLieAlgebroid.FormAction.bracketAux_smul (θ : Λ.FormAction 𝓐) (α : A) (u : F) (f : O)
    (β : A) (v : F) : θ.bracketAux α u (f • β) v = θ.bracketAux α u β (f • v) := by
  simp only [bracketAux_apply, θ.act_apply_smul, θ.act_smul, Λ.ofModule_leibniz, mul_add,
    mul_smul_comm, smul_mul_assoc, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  abel

theorem DGLieAlgebroid.FormAction.bracketAux_smul_left (θ : Λ.FormAction 𝓐) (α : A) (u : F)
    (f : O) (β : A) (v : F) : θ.bracketAux (f • α) u β v = θ.bracketAux α (f • u) β v := by
  simp only [bracketAux_apply, θ.act_apply_smul, θ.act_smul, Λ.ofModule_leibniz_left, add_mul,
    mul_smul_comm, smul_mul_assoc, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  abel

/-- The bracket of `𝓐 ⊗ F`. -/
noncomputable def DGLieAlgebroid.FormAction.bracket (θ : Λ.FormAction 𝓐) :
    A ⊗[O] F →ₗ[k] A ⊗[O] F →ₗ[k] A ⊗[O] F :=
  dolbeaultLift
    (LinearMap.mk₂ k (fun α u ↦ dolbeaultLift (θ.bracketAux α u) (θ.bracketAux_smul α u))
      (fun α α' u ↦ dolbeault_ext fun β v ↦ by
        simp only [dolbeaultLift_tmul, LinearMap.add_apply, bracketAux_apply, map_add, add_mul,
          TensorProduct.add_tmul]
        abel)
      (fun c α u ↦ dolbeault_ext fun β v ↦ by
        simp only [dolbeaultLift_tmul, LinearMap.smul_apply, bracketAux_apply, map_smul,
          smul_mul_assoc, ← TensorProduct.smul_tmul', smul_add, smul_sub])
      (fun α u u' ↦ dolbeault_ext fun β v ↦ by
        simp only [dolbeaultLift_tmul, LinearMap.add_apply, bracketAux_apply, map_add, mul_add,
          TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel)
      (fun c α u ↦ dolbeault_ext fun β v ↦ by
        simp only [dolbeaultLift_tmul, LinearMap.smul_apply, bracketAux_apply, map_smul,
          mul_smul_comm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_sub]))
    (fun f α u ↦ dolbeault_ext fun β v ↦ θ.bracketAux_smul_left α u f β v)

theorem DGLieAlgebroid.FormAction.bracket_tmul (θ : Λ.FormAction 𝓐) (α β : A) (u v : F) :
    θ.bracket (α ⊗ₜ u) (β ⊗ₜ v) = (α * β) ⊗ₜ Λ.bracket u v + (α * θ.act u β) ⊗ₜ v -
      (θ.act v α * β) ⊗ₜ u := rfl

/-- The anchor of `𝓐 ⊗ F`. -/
noncomputable def DGLieAlgebroid.FormAction.anchor (θ : Λ.FormAction 𝓐) :
    A ⊗[O] F →ₗ[k] A →ₗ[k] A :=
  dolbeaultLift
    (LinearMap.mk₂ k (fun α u ↦ LinearMap.mulLeft k α ∘ₗ θ.act u)
      (fun α α' u ↦ LinearMap.ext fun γ ↦ add_mul α α' (θ.act u γ))
      (fun c α u ↦ LinearMap.ext fun γ ↦ smul_mul_assoc c α (θ.act u γ))
      (fun α u u' ↦ by rw [map_add, LinearMap.comp_add])
      (fun c α u ↦ by rw [map_smul, LinearMap.comp_smul]))
    fun f α u ↦ LinearMap.ext fun γ ↦ by
      change (f • α) * θ.act u γ = α * θ.act (f • u) γ
      rw [θ.act_smul, smul_mul_assoc, mul_smul_comm]

omit [IsScalarTower k O F] in
theorem DGLieAlgebroid.FormAction.anchor_tmul (θ : Λ.FormAction 𝓐) (α : A) (u : F) (γ : A) :
    θ.anchor (α ⊗ₜ u) γ = α * θ.act u γ := rfl

/-- Two factors change their places in a product, with the sign of graded commutativity. -/
theorem Cdga.smul_mul_left_comm {i j : ℤ} {a b : A} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j) (c : A) :
    (i * j).negOnePow • (b * (a * c)) = a * (b * c) := by
  rw [← mul_assoc, ← mul_assoc, 𝓐.comm ha hb, smul_mul_assoc]

omit [Algebra k O] [IsScalarTower k O A] [Module k F] [IsScalarTower k O F] in
theorem smul_mul_left_comm_tmul {i j : ℤ} {a b : A} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j) (c : A)
    (u : F) : (i * j).negOnePow • ((b * (a * c)) ⊗ₜ[O] u) = (a * (b * c)) ⊗ₜ[O] u := by
  rw [← ParamExt.units_smul_tmul, 𝓐.smul_mul_left_comm ha hb]

omit [Algebra k O] [IsScalarTower k O A] [Module k F] [IsScalarTower k O F] in
theorem smul_mul_comm_tmul {i j : ℤ} {a b : A} (ha : a ∈ 𝓐.gr i) (hb : b ∈ 𝓐.gr j) (u : F) :
    (i * j).negOnePow • ((b * a) ⊗ₜ[O] u) = (a * b) ⊗ₜ[O] u := by
  rw [← ParamExt.units_smul_tmul, 𝓐.comm ha hb]

namespace DGLieAlgebroid.FormAction

variable (θ : Λ.FormAction 𝓐) {i j : ℤ} {x y : A ⊗[O] F}

theorem bracket_mem (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (hy : y ∈ ((DGModule.ofModule k O F).dolbeault h).gr j) :
    θ.bracket x y ∈ ((DGModule.ofModule k O F).dolbeault h).gr (i + j) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.bracket x y ∈ _) ?_
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  · rw [map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂
  refine dolbeault_ofModule_induction (h := h) (P := fun y ↦ θ.bracket (α ⊗ₜ u) y ∈ _) ?_
    (fun y y' h₁ h₂ ↦ ?_) (fun β hβ v ↦ ?_) hy
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem h₁ h₂
  · rw [bracket_tmul]
    exact sub_mem (add_mem (tmul_mem_dolbeault_ofModule (SetLike.mul_mem_graded hα hβ) _)
      (tmul_mem_dolbeault_ofModule (SetLike.mul_mem_graded hα (θ.act_mem u hβ)) _))
      (tmul_mem_dolbeault_ofModule (SetLike.mul_mem_graded (θ.act_mem v hα) hβ) _)

omit [IsScalarTower k O F] in
theorem anchor_mem {a : A} (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (ha : a ∈ 𝓐.gr j) : θ.anchor x a ∈ 𝓐.gr (i + j) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.anchor x a ∈ _) ?_
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  · rw [map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂
  · exact SetLike.mul_mem_graded hα (θ.act_mem u ha)

theorem bracket_skew (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (hy : y ∈ ((DGModule.ofModule k O F).dolbeault h).gr j) :
    θ.bracket x y = -((i * j).negOnePow • θ.bracket y x) := by
  refine dolbeault_ofModule_induction (h := h)
    (P := fun x ↦ θ.bracket x y = -((i * j).negOnePow • θ.bracket y x)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · rw [map_add, LinearMap.add_apply, h₁, h₂, map_add, smul_add, neg_add]
  refine dolbeault_ofModule_induction (h := h) (P := fun y ↦ θ.bracket (α ⊗ₜ u) y =
    -((i * j).negOnePow • θ.bracket y (α ⊗ₜ u))) (by simp)
    (fun y y' h₁ h₂ ↦ ?_) (fun β hβ v ↦ ?_) hy
  · rw [map_add, h₁, h₂, map_add, LinearMap.add_apply, smul_add, neg_add]
  · rw [bracket_tmul, bracket_tmul, smul_sub, smul_add, smul_mul_comm_tmul hα hβ,
      smul_mul_comm_tmul (θ.act_mem v hα) hβ, smul_mul_comm_tmul hα (θ.act_mem u hβ),
      Λ.ofModule_skew u v, TensorProduct.tmul_neg]
    abel

/-- The Jacobi identity for products. -/
theorem jacobi_tmul {α β : A} (hα : α ∈ 𝓐.gr i) (hβ : β ∈ 𝓐.gr j) (γ : A) (u v w : F) :
    θ.bracket (α ⊗ₜ u) (θ.bracket (β ⊗ₜ v) (γ ⊗ₜ w)) =
      θ.bracket (θ.bracket (α ⊗ₜ u) (β ⊗ₜ v)) (γ ⊗ₜ w) +
        (i * j).negOnePow • θ.bracket (β ⊗ₜ v) (θ.bracket (α ⊗ₜ u) (γ ⊗ₜ w)) := by
  have hα₂ (z z' : F) : θ.act z (θ.act z' α) ∈ 𝓐.gr i := θ.act_mem z (θ.act_mem z' hα)
  have hβ₂ (z z' : F) : θ.act z (θ.act z' β) ∈ 𝓐.gr j := θ.act_mem z (θ.act_mem z' hβ)
  simp only [bracket_tmul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_add,
    smul_sub, smul_neg, θ.act_mul, θ.act_bracket, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    Λ.ofModule_jacobi u v w, Λ.ofModule_skew u v, smul_mul_left_comm_tmul (𝓐 := 𝓐), hα, hβ, hα₂,
    hβ₂, θ.act_mem]
  abel

theorem jacobi (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (hy : y ∈ ((DGModule.ofModule k O F).dolbeault h).gr j) (z : A ⊗[O] F) :
    θ.bracket x (θ.bracket y z) = θ.bracket (θ.bracket x y) z +
      (i * j).negOnePow • θ.bracket y (θ.bracket x z) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.bracket x (θ.bracket y z) =
    θ.bracket (θ.bracket x y) z + (i * j).negOnePow • θ.bracket y (θ.bracket x z)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  refine dolbeault_ofModule_induction (h := h) (P := fun y ↦ θ.bracket (α ⊗ₜ u) (θ.bracket y z) =
    θ.bracket (θ.bracket (α ⊗ₜ u) y) z + (i * j).negOnePow • θ.bracket y (θ.bracket (α ⊗ₜ u) z))
    (by simp) (fun y y' h₁ h₂ ↦ ?_) (fun β hβ v ↦ ?_) hy
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  induction z using TensorProduct.inductionOn with
  | tmul γ w => exact θ.jacobi_tmul hα hβ γ u v w
  | add z z' h₁ h₂ =>
    simp only [map_add, smul_add, h₁, h₂]
    abel

theorem d_bracket (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i) (y : A ⊗[O] F) :
    ((DGModule.ofModule k O F).dolbeault h).d (θ.bracket x y) =
      θ.bracket (((DGModule.ofModule k O F).dolbeault h).d x) y +
        i.negOnePow • θ.bracket x (((DGModule.ofModule k O F).dolbeault h).d y) := by
  set 𝓓 := (DGModule.ofModule k O F).dolbeault h with h𝓓
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ 𝓓.d (θ.bracket x y) =
    θ.bracket (𝓓.d x) y + i.negOnePow • θ.bracket x (𝓓.d y)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  induction y using dolbeault_induction (O := O) (E := F) 𝓐 with
  | zero => simp
  | add y y' h₁ h₂ =>
    simp only [map_add, smul_add, h₁, h₂]
    abel
  | tmul j β hβ v =>
    rw [h𝓓, dolbeault_ofModule_d_tmul hα, dolbeault_ofModule_d_tmul hβ, bracket_tmul, map_sub,
      map_add, dolbeault_ofModule_d_tmul (SetLike.mul_mem_graded hα hβ),
      dolbeault_ofModule_d_tmul (SetLike.mul_mem_graded hα (θ.act_mem u hβ)),
      dolbeault_ofModule_d_tmul (SetLike.mul_mem_graded (θ.act_mem v hα) hβ), 𝓐.d_mul hα,
      𝓐.d_mul hα, 𝓐.d_mul (θ.act_mem v hα)]
    simp only [bracket_tmul, θ.act_d, TensorProduct.add_tmul, ParamExt.units_smul_tmul, smul_add,
      smul_sub]
    abel

omit [IsScalarTower k O F] in
theorem anchor_mul {a : A} (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (ha : a ∈ 𝓐.gr j) (b : A) :
    θ.anchor x (a * b) = θ.anchor x a * b + (i * j).negOnePow • (a * θ.anchor x b) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.anchor x (a * b) =
    θ.anchor x a * b + (i * j).negOnePow • (a * θ.anchor x b)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, add_mul, mul_add, h₁, h₂]
    abel
  · rw [anchor_tmul, anchor_tmul, anchor_tmul, 𝓐.smul_mul_left_comm hα ha, θ.act_mul, mul_add,
      mul_assoc]

omit [IsScalarTower k O F] in
theorem anchor_smul (a : A) (x : A ⊗[O] F) (b : A) : θ.anchor (a • x) b = a * θ.anchor x b := by
  induction x using TensorProduct.inductionOn with
  | tmul α u => rw [TensorProduct.smul_tmul', anchor_tmul, anchor_tmul, smul_eq_mul, mul_assoc]
  | add x y hx hy =>
    rw [smul_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, mul_add]

theorem anchor_bracket (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (hy : y ∈ ((DGModule.ofModule k O F).dolbeault h).gr j) (a : A) :
    θ.anchor (θ.bracket x y) a = θ.anchor x (θ.anchor y a) -
      (i * j).negOnePow • θ.anchor y (θ.anchor x a) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.anchor (θ.bracket x y) a =
    θ.anchor x (θ.anchor y a) - (i * j).negOnePow • θ.anchor y (θ.anchor x a)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  refine dolbeault_ofModule_induction (h := h) (P := fun y ↦ θ.anchor (θ.bracket (α ⊗ₜ u) y) a =
    θ.anchor (α ⊗ₜ u) (θ.anchor y a) - (i * j).negOnePow • θ.anchor y (θ.anchor (α ⊗ₜ u) a))
    (by simp) (fun y y' h₁ h₂ ↦ ?_) (fun β hβ v ↦ ?_) hy
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  · rw [bracket_tmul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    simp only [anchor_tmul, θ.act_mul, θ.act_bracket, mul_add, mul_sub, smul_add, mul_assoc]
    rw [𝓐.smul_mul_left_comm hα hβ, 𝓐.smul_mul_left_comm (θ.act_mem v hα) hβ]
    abel

omit [IsScalarTower k O F] in
theorem anchor_d (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i) (a : A) :
    θ.anchor (((DGModule.ofModule k O F).dolbeault h).d x) a =
      𝓐.d (θ.anchor x a) - i.negOnePow • θ.anchor x (𝓐.d a) := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦
    θ.anchor (((DGModule.ofModule k O F).dolbeault h).d x) a =
      𝓐.d (θ.anchor x a) - i.negOnePow • θ.anchor x (𝓐.d a)) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    abel
  · rw [dolbeault_ofModule_d_tmul hα, anchor_tmul, anchor_tmul, anchor_tmul, 𝓐.d_mul hα, θ.act_d,
      add_sub_cancel_right]

theorem leibniz {a : A} (hx : x ∈ ((DGModule.ofModule k O F).dolbeault h).gr i)
    (ha : a ∈ 𝓐.gr j) (y : A ⊗[O] F) :
    θ.bracket x (a • y) = θ.anchor x a • y + (i * j).negOnePow • a • θ.bracket x y := by
  refine dolbeault_ofModule_induction (h := h) (P := fun x ↦ θ.bracket x (a • y) =
    θ.anchor x a • y + (i * j).negOnePow • a • θ.bracket x y) (by simp)
    (fun x x' h₁ h₂ ↦ ?_) (fun α hα u ↦ ?_) hx
  · simp only [map_add, LinearMap.add_apply, smul_add, add_smul, h₁, h₂]
    abel
  induction y using TensorProduct.inductionOn with
  | add y y' h₁ h₂ =>
    simp only [map_add, smul_add, h₁, h₂]
    abel
  | tmul β v =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, bracket_tmul, anchor_tmul, smul_add, smul_sub,
      θ.act_mul, mul_add, TensorProduct.add_tmul]
    rw [smul_mul_left_comm_tmul hα ha, smul_mul_left_comm_tmul hα ha,
      smul_mul_left_comm_tmul (θ.act_mem v hα) ha, mul_assoc]
    abel

end DGLieAlgebroid.FormAction

end Construction

/-- **The Dolbeault dg Lie algebroid** (the algebraic form of Proposition
`prop:dol-lie-rinehart`). The structure of a dg Lie algebroid over `𝓐` on `𝓐 ⊗ F`. The formulas for
the bracket and the anchor are `DGLieAlgebroid.dolbeault_bracket_tmul` and
`DGLieAlgebroid.dolbeault_anchor_tmul`. -/
noncomputable def DGLieAlgebroid.dolbeault (h : 𝓐.IsClosedBase O)
    (Λ : DGLieAlgebroid (DGModule.ofModule k O F)) (θ : Λ.FormAction 𝓐) :
    DGLieAlgebroid ((DGModule.ofModule k O F).dolbeault h) where
  bracket := θ.bracket
  anchor := θ.anchor
  bracket_mem := θ.bracket_mem
  anchor_mem := θ.anchor_mem
  bracket_skew := θ.bracket_skew
  jacobi := θ.jacobi
  d_bracket := θ.d_bracket
  anchor_mul := θ.anchor_mul
  anchor_smul := θ.anchor_smul
  anchor_bracket := θ.anchor_bracket
  anchor_d := θ.anchor_d
  leibniz := θ.leibniz

variable (h : 𝓐.IsClosedBase O) {Λ : DGLieAlgebroid (DGModule.ofModule k O F)}
  (θ : Λ.FormAction 𝓐)

/-- The bracket of the paper,
`[α ⊗ u, β ⊗ v] = α β ⊗ [u, v] + α (u · β) ⊗ v - (-1) ^ (|α| |β|) β (v · α) ⊗ u`. -/
theorem DGLieAlgebroid.dolbeault_bracket_tmul {i j : ℤ} {α β : A} (hα : α ∈ 𝓐.gr i)
    (hβ : β ∈ 𝓐.gr j) (u v : F) :
    (Λ.dolbeault h θ).bracket (α ⊗ₜ u) (β ⊗ₜ v) = (α * β) ⊗ₜ Λ.bracket u v +
      (α * θ.act u β) ⊗ₜ v - (i * j).negOnePow • ((β * θ.act v α) ⊗ₜ u) := by
  rw [smul_mul_comm_tmul (θ.act_mem v hα) hβ]
  exact θ.bracket_tmul α β u v

/-- The anchor of the paper, `ρ (α ⊗ u) γ = α (u · γ)`. -/
theorem DGLieAlgebroid.dolbeault_anchor_tmul (α : A) (u : F) (γ : A) :
    (Λ.dolbeault h θ).anchor (α ⊗ₜ u) γ = α * θ.act u γ := rfl

omit [IsScalarTower k O A] [IsScalarTower k O F] in
theorem DGLieAlgebroid.FormAction.act_one (θ : Λ.FormAction 𝓐) (u : F) : θ.act u 1 = 0 := by
  have e := θ.act_mul u 1 1
  rw [mul_one, mul_one, one_mul] at e
  exact left_eq_add.1 e

theorem DGLieAlgebroid.dolbeaultInc_bracket (u v : F) :
    dolbeaultInc k A F (Λ.bracket u v) =
      (Λ.dolbeault h θ).bracket (dolbeaultInc k A F u) (dolbeaultInc k A F v) := by
  refine Eq.trans ?_ (θ.bracket_tmul 1 1 u v).symm
  rw [θ.act_one, θ.act_one, mul_zero, zero_mul, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
    add_zero, sub_zero, mul_one, dolbeaultInc_apply]

theorem DGLieAlgebroid.dolbeaultInc_anchor (u : F) (f : O) :
    h.hom.toAlgHom (Λ.anchor u f) =
      (Λ.dolbeault h θ).anchor (dolbeaultInc k A F u) (h.hom.toAlgHom f) :=
  (θ.act_algebraMap u f).symm.trans (one_mul _).symm

end LieAlgebroid

end HolFol
