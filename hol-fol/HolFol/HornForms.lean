module

public import HolFol.Filling
public import HolFol.FormHomotopy
public import HolFol.Points

/-!
# Polynomial forms on the horns

Let `i` be a vertex of the simplex `Δ ^ (n + 1)`. The horn with the vertex `i` is the union of the
faces opposite to the vertices `j ≠ i`. These are the faces of codimension one which contain `i`.

* `HolFol.exists_form_extension_horn`: forms on the faces `j ≠ i` which agree on all common
  simplices extend to the simplex. This holds with coefficients in any module.
* `HolFol.formMap_vertexHomotopy`: the contractions of the forms to the vertices of the simplices
  (`HolFol.vertexHomotopy`) are natural for all maps of the vertices. In particular the contraction
  to `i` preserves each face which contains `i`.
* `HolFol.hornCdga`: the dg algebra of polynomial forms on the horn. Its elements are the compatible
  families of forms on the faces (`HolFol.existsUnique_hornForm`), and the restriction from the
  simplex to the horn is surjective (`HolFol.hornRestrict_surjective`).
* `HolFol.exists_d_eq_of_hornRestrict_eq_zero`: the complex of the forms on the simplex which vanish
  on the horn is acyclic, since the contraction to `i` preserves it.

In the statements on the contraction and on the forms which vanish on the horn, the ground ring
contains the rational numbers. Then the first statement and the last one together say that the
restriction to the horn is a surjective map with an acyclic kernel. This is the algebraic form of
the fact that the inclusion of a horn is a trivial cofibration.
-/

@[expose] public section

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial

section Homotopy

variable (k : Type*) [CommRing k]

/-- The action of a map `f` of the vertices with `f 0 = 0` on the linear combinations of the
coordinates `t₁, …, tₙ`. -/
private def letterPull {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : (Fin n → k) →ₗ[k] (Fin m → k) :=
  LinearMap.pi fun l ↦ (Fin.cases 0 (fun j ↦ LinearMap.proj j) (f l.succ) : (Fin n → k) →ₗ[k] k)

private theorem letterPull_single {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (j : Fin n)
    (l : Fin m) : letterPull k f (Pi.single j 1) l = if f l.succ = j.succ then 1 else 0 := by
  change (Fin.cases 0 (fun j ↦ LinearMap.proj j) (f l.succ) : (Fin n → k) →ₗ[k] k) _ = _
  induction f l.succ using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero j).symm]
  | succ i => simp [Pi.single_apply, Fin.succ_inj]

private theorem formMap_ι {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : f 0 = 0)
    (x : FormLetter k n) : (formMap k f).toAlgHom (ι (formGr k n) x) =
      ι (formGr k m) ((letterPull k f).prodMap (letterPull k f) x) := by
  have h (j : Fin n) : (formMap k f).toAlgHom (ι (formGr k n) (Pi.single j 1, 0)) =
      ι (formGr k m) (letterPull k f (Pi.single j 1), 0) := by
    have e : ((letterPull k f (Pi.single j 1), 0) : FormLetter k m) =
        ∑ l : Fin m, if f l.succ = j.succ then ((Pi.single l 1, 0) : FormLetter k m) else 0 := by
      refine Prod.ext (funext fun l ↦ ?_) ?_
      · refine (letterPull_single k f j l).trans ?_
        rw [Prod.fst_sum, Finset.sum_apply]
        simp only [apply_ite Prod.fst, Prod.fst_zero, ite_apply, Pi.zero_apply, Pi.single_apply]
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb
          simp [hb.symm]
        · simp
      · rw [Prod.snd_sum]
        exact (Finset.sum_eq_zero fun l _ ↦ by split_ifs <;> rfl).symm
    rw [← coordForm_succ, formMap_coordForm, Finset.sum_filter, Fin.sum_univ_succ, hf,
      ite_eq_right (Fin.succ_ne_zero j).symm, zero_add, e, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · rw [coordForm_succ]
    · rw [map_zero]
  refine LinearMap.congr_fun (f := (formMap k f).toAlgHom.toLinearMap ∘ₗ ι (formGr k n))
    (g := ι (formGr k m) ∘ₗ (letterPull k f).prodMap (letterPull k f)) ?_ x
  refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
  · refine (h j).trans (congrArg (ι (formGr k m)) (Prod.ext rfl ?_))
    exact (map_zero (letterPull k f)).symm
  · change (formMap k f).toAlgHom (ι (formGr k n) (0, Pi.single j 1)) =
      ι (formGr k m) (letterPull k f 0, letterPull k f (Pi.single j 1))
    rw [← formCdga_d_ι, (formMap k f).map_d, h, formCdga_d_ι, map_zero]

private theorem letterPull_mem {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : ℤ)
    (x : FormLetter k n) (hx : x ∈ formGr k n i) :
    (letterPull k f).prodMap (letterPull k f) x ∈ formGr k m i := by
  by_cases h0 : i = 0
  · subst h0
    rw [mem_formGr_zero] at hx ⊢
    rw [LinearMap.prodMap_apply, hx, map_zero]
  by_cases h1 : i = 1
  · subst h1
    rw [mem_formGr_one] at hx ⊢
    rw [LinearMap.prodMap_apply, hx, map_zero]
  · rw [eq_zero_of_mem_formGr k h0 h1 hx, map_zero]
    exact zero_mem _

/-- A map of the vertices which preserves the first vertex maps letters to letters, so the pullback
of forms is the corresponding map of words. -/
private theorem formMap_eq_map {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : f 0 = 0)
    (c : Form k n) : (formMap k f).toAlgHom c = GSym.map _ (letterPull_mem k f) c := by
  refine LinearMap.congr_fun (f := (formMap k f).toAlgHom.toLinearMap)
    (g := (GSym.map _ (letterPull_mem k f)).toLinearMap) (hom_ext (by simp) fun i x _ c hc ↦ ?_) c
  simp only [AlgHom.toLinearMap_apply] at hc ⊢
  rw [map_mul, map_mul, hc, formMap_ι k hf, map_ι]

private theorem formMap_der_formE {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : f 0 = 0)
    (c : Form k n) : (formMap k f).toAlgHom (der (formE k n) c) =
      der (formE k m) ((formMap k f).toAlgHom c) := by
  refine LinearMap.congr_fun (f := (formMap k f).toAlgHom.toLinearMap ∘ₗ der (formE k n))
    (g := der (formE k m) ∘ₗ (formMap k f).toAlgHom.toLinearMap)
    (hom_ext (by simp) fun i x hx c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc ⊢
  have hE : (letterPull k f).prodMap (letterPull k f) (formE k n x) =
      formE k m ((letterPull k f).prodMap (letterPull k f) x) :=
    Prod.ext rfl (map_zero (letterPull k f))
  rw [der_ι_mul (isHomog_formE k n) hx, map_add, map_mul, map_mul, formMap_ι k hf, formMap_ι k hf,
    ← AlgHom.toLinearMap_apply _ (_ • _), map_units_smul, AlgHom.toLinearMap_apply, map_mul,
    formMap_ι k hf, der_ι_mul (isHomog_formE k m) (letterPull_mem k f i x hx), hc, hE]

variable [Algebra ℚ k]

private theorem formMap_formHomotopy {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : f 0 = 0)
    (c : Form k n) : (formMap k f).toAlgHom (formHomotopy k n c) =
      formHomotopy k m ((formMap k f).toAlgHom c) := by
  refine LinearMap.congr_fun (f := (formMap k f).toAlgHom.toLinearMap ∘ₗ formHomotopy k n)
    (g := formHomotopy k m ∘ₗ (formMap k f).toAlgHom.toLinearMap)
    (hom_ext_ar fun r c hc ↦ ?_) c
  have hc' : (formMap k f).toAlgHom c ∈ ar (formGr k m) r := by
    rw [formMap_eq_map k hf]
    exact map_mem_wt _ _ _ hc
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [formHomotopy_apply k hc, formHomotopy_apply k hc', map_smul, formMap_der_formE k hf]

/-- **Naturality of the contractions.** Let `f` be a map of the vertices. Then the pullback along
`f` maps the contraction to the vertex `f i` to the contraction to the vertex `i`. For the inclusion
of a face which contains the vertex `f i` this says that the contraction to this vertex preserves
the face. -/
theorem formMap_vertexHomotopy {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1))
    (c : Form k n) : (formMap k f).toAlgHom (vertexHomotopy k n (f i) c) =
      vertexHomotopy k m i ((formMap k f).toAlgHom c) := by
  let g : Fin (m + 1) → Fin (n + 1) := Equiv.swap 0 (f i) ∘ f ∘ Equiv.swap 0 i
  have hg : g 0 = 0 := by
    change Equiv.swap 0 (f i) (f (Equiv.swap 0 i 0)) = 0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have e₁ : ⇑(Equiv.swap 0 (f i)) ∘ f = g ∘ ⇑(Equiv.swap 0 i) := funext fun j ↦ by
    change _ = Equiv.swap 0 (f i) (f (Equiv.swap 0 i (Equiv.swap 0 i j)))
    rw [Equiv.swap_apply_self]
    rfl
  have e₂ : f ∘ ⇑(Equiv.swap 0 i) = ⇑(Equiv.swap 0 (f i)) ∘ g := funext fun j ↦ by
    change _ = Equiv.swap 0 (f i) (Equiv.swap 0 (f i) (f (Equiv.swap 0 i j)))
    rw [Equiv.swap_apply_self]
    rfl
  rw [vertexHomotopy_apply, vertexHomotopy_apply, formMap_formMap k _ f, e₁, ← formMap_formMap,
    formMap_formHomotopy k hg, formMap_formMap k _ g, ← e₂, ← formMap_formMap]

end Homotopy

section Extension

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

omit [IsScalarTower k A W] in
private theorem bmap_formPullback (𝓦 : GrModule 𝓐 W) {a b c : SimplexCategory} (f : a ⟶ b)
    (g : b ⟶ c) (x : TMod (formCdga k c.len) 𝓦) :
    bmap 𝓦 (formPullback k f) (bmap 𝓦 (formPullback k g) x) =
      bmap 𝓦 (formPullback k (f ≫ g)) x := by
  rw [formPullback_comp, bmap_comp]

/-- For compatible forms on the faces `j ≠ i` there is a form on the face `i` which is compatible
with them. -/
private theorem exists_form_face (𝓦 : GrModule 𝓐 W) {n : ℕ} (i : Fin (n + 2))
    (x : {j : Fin (n + 2) // j ≠ i} → TMod (formCdga k n) 𝓦)
    (hx : ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
        bmap 𝓦 (formPullback k f) (x j) = bmap 𝓦 (formPullback k g) (x l)) :
    ∃ y : TMod (formCdga k n) 𝓦, ∀ j : {j : Fin (n + 2) // j ≠ i},
      ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
        f ≫ SimplexCategory.δ i = g ≫ SimplexCategory.δ j.1 →
          bmap 𝓦 (formPullback k f) y = bmap 𝓦 (formPullback k g) (x j) := by
  -- a simplex of the face `j` does not contain the vertex `j`
  have hne {a : SimplexCategory} {m : ℕ} (f : a ⟶ ⦋m⦌) (j : Fin (m + 2)) (t) :
      (f ≫ SimplexCategory.δ j).toOrderHom t ≠ j := fun h ↦
    Fin.succAbove_ne j (f.toOrderHom t) h
  cases n with
  | zero =>
    refine ⟨0, fun j a f g h ↦ (j.2 ?_).elim⟩
    have h₁ := hne f i 0
    have h₂ := hne g j.1 0
    rw [h] at h₁
    revert h₁ h₂
    generalize (g ≫ SimplexCategory.δ j.1).toOrderHom 0 = t
    intro h₁ h₂
    change Fin 2 at t
    change t ≠ i at h₁
    change t ≠ j.1 at h₂
    omega
  | succ m =>
    have hl (l : Fin (m + 2)) (t : Fin (m + 1)) :
        (SimplexCategory.δ l ≫ SimplexCategory.δ i).toOrderHom t ≠ i.succAbove l := fun h ↦
      Fin.succAbove_ne l t (Fin.succAbove_right_injective h)
    let r (l : Fin (m + 2)) : ⦋m⦌ ⟶ ⦋m + 1⦌ :=
      SimplexCategory.factor_δ (SimplexCategory.δ l ≫ SimplexCategory.δ i) (i.succAbove l)
    have hr (l : Fin (m + 2)) : r l ≫ SimplexCategory.δ (i.succAbove l) =
        SimplexCategory.δ l ≫ SimplexCategory.δ i :=
      SimplexCategory.factor_δ_spec _ _ (hl l)
    obtain ⟨y, hy⟩ := exists_form_extension 𝓦
      (fun l ↦ bmap 𝓦 (formPullback k (r l)) (x ⟨i.succAbove l, Fin.succAbove_ne i l⟩))
      fun l l' a f g h ↦ by
        rw [bmap_formPullback, bmap_formPullback]
        refine hx _ _ _ _ _ ?_
        rw [Category.assoc, Category.assoc, hr, hr, ← Category.assoc, h, Category.assoc]
    refine ⟨y, fun j a f g h ↦ ?_⟩
    induction a using SimplexCategory.rec with
    | _ p =>
      obtain ⟨j, hj⟩ := j
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      have hf (t : Fin (p + 1)) : f.toOrderHom t ≠ l := fun ht ↦ hne g (i.succAbove l) t (by
        rw [← h]
        exact congrArg i.succAbove ht)
      have hf' := SimplexCategory.factor_δ_spec f l hf
      rw [← hf', ← bmap_formPullback, hy, bmap_formPullback]
      refine hx _ _ _ _ _ ?_
      rw [Category.assoc, hr, ← Category.assoc, hf', h]

/-- **Extension of forms from a horn.** Let `x j` be forms on the faces `j ≠ i` of `Δ ^ (n + 1)`,
with coefficients in a module, which agree on all common simplices of the faces. Then there is a
form on `Δ ^ (n + 1)` with these restrictions. -/
theorem exists_form_extension_horn (𝓦 : GrModule 𝓐 W) {n : ℕ} (i : Fin (n + 2))
    (x : {j : Fin (n + 2) // j ≠ i} → TMod (formCdga k n) 𝓦)
    (hx : ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
        bmap 𝓦 (formPullback k f) (x j) = bmap 𝓦 (formPullback k g) (x l)) :
    ∃ y : TMod (formCdga k (n + 1)) 𝓦, ∀ j,
      bmap 𝓦 (formPullback k (SimplexCategory.δ j.1)) y = x j := by
  obtain ⟨y, hy⟩ := exists_form_face 𝓦 i x hx
  obtain ⟨z, hz⟩ := exists_form_extension 𝓦
    (fun j ↦ if h : j = i then y else x ⟨j, h⟩) fun j l a f g h ↦ by
      by_cases hj : j = i <;> by_cases hl : l = i
      · subst hj
        subst hl
        rw [(cancel_mono _).1 h]
      · subst hj
        rw [dite_eq_left rfl, dite_eq_right hl]
        exact hy ⟨l, hl⟩ a f g h
      · subst hl
        rw [dite_eq_left rfl, dite_eq_right hj]
        exact (hy ⟨j, hj⟩ a g f h.symm).symm
      · rw [dite_eq_right hj, dite_eq_right hl]
        exact hx ⟨j, hj⟩ ⟨l, hl⟩ a f g h
  exact ⟨z, fun j ↦ (hz j.1).trans (dite_eq_right j.2)⟩

/-- Forms on the faces of a horn which agree on all common simplices extend to the simplex. -/
theorem exists_form_of_horn {n : ℕ} {i : Fin (n + 2)}
    (ω : {j : Fin (n + 2) // j ≠ i} → Form k n)
    (h : ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
        (formPullback k f).toAlgHom (ω j) = (formPullback k g).toAlgHom (ω l)) :
    ∃ η : Form k (n + 1), ∀ j, (formPullback k (SimplexCategory.δ j.1)).toAlgHom η = ω j := by
  let 𝓦 : GrModule (Cdga.ofComm k k) k := (DGModule.ofModule k k k).toGrModule
  obtain ⟨y, hy⟩ := exists_form_extension_horn 𝓦 i (fun j ↦ tmk (formCdga k n) 𝓦 (ω j) 1)
    fun j l a f g e ↦ by rw [bmap_tmk, bmap_tmk, h j l a f g e]
  refine ⟨evR (𝓑 := formCdga k (n + 1)) (𝓦 := 𝓦) LinearMap.id y, fun j ↦ ?_⟩
  have h₁ := evR_bmap (𝓦 := 𝓦) (formPullback k (SimplexCategory.δ j.1)) LinearMap.id y
  rw [hy, evR_tmk, LinearMap.id_apply, one_smul] at h₁
  exact h₁.symm

end Extension

section Horn

variable (k : Type*) [CommRing k] (n : ℕ) (i : Fin (n + 2))

/-- The algebra of polynomial forms on the horn of `Δ ^ (n + 1)` which consists of the faces
`j ≠ i`: the families of forms on these faces which agree on all common simplices of the faces. -/
def hornForms : Subalgebra k ({j : Fin (n + 2) // j ≠ i} → Form k n) where
  carrier := {ω | ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
    f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
      (formPullback k f).toAlgHom (ω j) = (formPullback k g).toAlgHom (ω l)}
  mul_mem' h h' j l a f g e := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, h j l a f g e, h' j l a f g e]
  add_mem' h h' j l a f g e := by
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, h j l a f g e, h' j l a f g e]
  algebraMap_mem' r j l a f g _ := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes, AlgHom.commutes]

/-- The forms of degree `m` on the horn: all restrictions to the faces have degree `m`. -/
def hornGr (m : ℤ) : Submodule k (hornForms k n i) where
  carrier := {ω | ∀ j, ω.1 j ∈ (formCdga k n).gr m}
  add_mem' h h' j := add_mem (h j) (h' j)
  zero_mem' _ := zero_mem _
  smul_mem' r _ h j := Submodule.smul_mem _ r (h j)

/-- The differential of forms on the horn. -/
noncomputable def hornD : hornForms k n i →ₗ[k] hornForms k n i where
  toFun ω := ⟨fun j ↦ (formCdga k n).d (ω.1 j), fun j l a f g h ↦ by
    rw [(formPullback k f).map_d, (formPullback k g).map_d]
    exact congrArg _ (ω.2 j l a f g h)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add (formCdga k n).d _ _)
  map_smul' r _ := Subtype.ext (funext fun _ ↦ map_smul (formCdga k n).d r _)

/-- The restriction of forms from the simplex to the horn, as a homomorphism of algebras. -/
noncomputable def hornRestrictAlg : Form k (n + 1) →ₐ[k] hornForms k n i :=
  (AlgHom.pi fun j : {j : Fin (n + 2) // j ≠ i} ↦
    (formPullback k (SimplexCategory.δ j.1)).toAlgHom).codRestrict _ fun c j l a f g h ↦ by
      change ((formPullback k f).comp (formPullback k (SimplexCategory.δ j.1))).toAlgHom c =
        ((formPullback k g).comp (formPullback k (SimplexCategory.δ l.1))).toAlgHom c
      rw [← formPullback_comp, ← formPullback_comp, h]

theorem hornRestrictAlg_surjective : Function.Surjective (hornRestrictAlg k n i) := fun ω ↦ by
  obtain ⟨η, hη⟩ := exists_form_of_horn ω.1 ω.2
  exact ⟨η, Subtype.ext (funext hη)⟩

/-- The restriction to the horn commutes with the homogeneous components. -/
theorem hornRestrictAlg_decompose (c : Form k (n + 1)) (m : ℤ) (j : {j : Fin (n + 2) // j ≠ i}) :
    (hornRestrictAlg k n i (decompose (formCdga k (n + 1)).gr c m)).1 j =
      decompose (formCdga k n).gr ((hornRestrictAlg k n i c).1 j) m :=
  map_decompose_of_homog (𝒳 := (formCdga k (n + 1)).gr) (𝒴 := (formCdga k n).gr)
    (f := (formPullback k (SimplexCategory.δ j.1)).toAlgHom)
    (fun _ _ hx ↦ (formPullback k (SimplexCategory.δ j.1)).map_mem hx) c m

/-- The forms of degree `m` on the horn are the restrictions of the forms of degree `m`. -/
theorem hornGr_eq_map (m : ℤ) : hornGr k n i m =
    ((formCdga k (n + 1)).gr m).map (hornRestrictAlg k n i).toLinearMap := by
  refine le_antisymm (fun ω hω ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ := hornRestrictAlg_surjective k n i ω
    refine ⟨decompose (formCdga k (n + 1)).gr y m, (decompose _ y m).2,
      Subtype.ext (funext fun j ↦ ?_)⟩
    exact (hornRestrictAlg_decompose k n i y m j).trans (decompose_of_mem_same _ (hω j))
  · rintro _ ⟨y, hy, rfl⟩ j
    exact (formPullback k (SimplexCategory.δ j.1)).map_mem hy

/-- The homogeneous components of a form on the horn are the families of the homogeneous
components. -/
noncomputable instance : Decomposition (hornGr k n i) := by
  rw [show hornGr k n i = fun m ↦ ((formCdga k (n + 1)).gr m).map
    (hornRestrictAlg k n i).toLinearMap from funext (hornGr_eq_map k n i)]
  refine decompositionMap _ (hornRestrictAlg_surjective k n i) fun c hc m ↦
    Subtype.ext (funext fun j ↦ ?_)
  have h : (hornRestrictAlg k n i c).1 j = 0 := congrFun (congrArg Subtype.val hc) j
  refine (hornRestrictAlg_decompose k n i c m j).trans ?_
  rw [h, decompose_zero]
  rfl

/-- **The dg algebra of polynomial forms on a horn.** The horn consists of the faces `j ≠ i` of
`Δ ^ (n + 1)`. A form on the horn is a family of forms on these faces which agree on all common
simplices of the faces. The products, the degrees and the differentials are defined on each face. -/
noncomputable def hornCdga : Cdga k (hornForms k n i) where
  gr := hornGr k n i
  gradedAlgebra :=
    { one_mem := fun _ ↦ SetLike.GradedOne.one_mem (A := (formCdga k n).gr)
      mul_mem := fun _ _ _ _ h h' j ↦ SetLike.mul_mem_graded (h j) (h' j)
      toDecomposition := inferInstance }
  d := hornD k n i
  comm {p q a b} ha hb := Subtype.ext (funext fun j ↦ ((formCdga k n).comm (ha j) (hb j)).trans
    (congrFun (map_units_smul (hornForms k n i).val.toLinearMap (p * q).negOnePow (b * a))
      j).symm)
  d_mem ha j := (formCdga k n).d_mem (ha j)
  d_mul {p a} ha b := Subtype.ext (funext fun j ↦ by
    have h := congrFun (map_units_smul (hornForms k n i).val.toLinearMap p.negOnePow
      (a * hornD k n i b)) j
    exact ((formCdga k n).d_mul (ha j) (b.1 j)).trans
      (congrArg (fun z ↦ (formCdga k n).d (a.1 j) * b.1 j + z) h.symm))
  d_d ω := Subtype.ext (funext fun j ↦ (formCdga k n).d_d (ω.1 j))

/-- The restriction of a form on the horn to the face `j`. -/
noncomputable def hornFace (j : {j : Fin (n + 2) // j ≠ i}) :
    CdgaHom (hornCdga k n i) (formCdga k n) where
  toAlgHom := (Pi.evalAlgHom k _ j).comp (hornForms k n i).val
  map_mem h := h j
  map_d _ := rfl

/-- The restriction of forms from the simplex to the horn. -/
noncomputable def hornRestrict : CdgaHom (formCdga k (n + 1)) (hornCdga k n i) where
  toAlgHom := hornRestrictAlg k n i
  map_mem h j := (formPullback k (SimplexCategory.δ j.1)).map_mem h
  map_d ω := Subtype.ext (funext fun j ↦ (formPullback k (SimplexCategory.δ j.1)).map_d ω)

variable {k n i}

/-- The restriction of a form to the horn and then to the face `j` is the restriction of the form to
the face `j`. -/
theorem hornFace_comp_hornRestrict (j : {j : Fin (n + 2) // j ≠ i}) :
    (hornFace k n i j).comp (hornRestrict k n i) = formPullback k (SimplexCategory.δ j.1) := rfl

/-- A form on the horn is determined by its restrictions to the faces. -/
theorem hornForms_ext {ω η : hornForms k n i}
    (h : ∀ j, (hornFace k n i j).toAlgHom ω = (hornFace k n i j).toAlgHom η) : ω = η :=
  Subtype.ext (funext h)

/-- **The forms on a horn are the compatible families of forms on its faces.** If the forms `ω j` on
the faces `j ≠ i` agree on all common simplices of the faces, then there is a unique form on the
horn with these restrictions. -/
theorem existsUnique_hornForm (ω : {j : Fin (n + 2) // j ≠ i} → Form k n)
    (h : ∀ j l, ∀ (a : SimplexCategory) (f g : a ⟶ ⦋n⦌),
      f ≫ SimplexCategory.δ j.1 = g ≫ SimplexCategory.δ l.1 →
        (formPullback k f).toAlgHom (ω j) = (formPullback k g).toAlgHom (ω l)) :
    ∃! η : hornForms k n i, ∀ j, (hornFace k n i j).toAlgHom η = ω j :=
  ⟨⟨ω, h⟩, fun _ ↦ rfl, fun _ h' ↦ Subtype.ext (funext h')⟩

/-- **Every form on a horn extends to the simplex.** -/
theorem hornRestrict_surjective : Function.Surjective (hornRestrict k n i).toAlgHom :=
  hornRestrictAlg_surjective k n i

/-- A form on the simplex vanishes on the horn if and only if it vanishes on the faces `j ≠ i`. -/
theorem hornRestrict_eq_zero_iff {c : Form k (n + 1)} :
    (hornRestrict k n i).toAlgHom c = 0 ↔
      ∀ j, j ≠ i → (formPullback k (SimplexCategory.δ j)).toAlgHom c = 0 :=
  ⟨fun h j hj ↦ congrFun (congrArg Subtype.val h) ⟨j, hj⟩,
    fun h ↦ Subtype.ext (funext fun j ↦ h j.1 j.2)⟩

variable (k n i) in
/-- The value of a form on the horn at the vertex `i`, which belongs to all faces of the horn. -/
noncomputable def hornVertex : (hornCdga k n i).Point :=
  (formVertex k n (Fin.exists_succAbove_eq (Fin.succAbove_ne i 0).symm).choose).comp
    (hornFace k n i ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩)

/-- The value at the vertex `i` of the restriction of a form from the simplex to the horn. -/
theorem hornVertex_comp_hornRestrict :
    (hornVertex k n i).comp (hornRestrict k n i) = formVertex k (n + 1) i := by
  have h := (Fin.exists_succAbove_eq (Fin.succAbove_ne i 0).symm).choose_spec
  refine (formVertex_comp_formMap k (SimplexCategory.δ (i.succAbove 0)).toOrderHom
    (Fin.exists_succAbove_eq (Fin.succAbove_ne i 0).symm).choose).trans ?_
  exact congrArg (formVertex k (n + 1)) h

variable [Algebra ℚ k]

/-- **The contraction to the vertex of a horn preserves the horn.** If a form on the simplex
vanishes on the faces `j ≠ i`, then its contraction to the vertex `i` vanishes on these faces. -/
theorem hornRestrict_vertexHomotopy {c : Form k (n + 1)}
    (hc : (hornRestrict k n i).toAlgHom c = 0) :
    (hornRestrict k n i).toAlgHom (vertexHomotopy k (n + 1) i c) = 0 := by
  rw [hornRestrict_eq_zero_iff] at hc ⊢
  intro j hj
  obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hj.symm
  have h := formMap_vertexHomotopy k (SimplexCategory.δ j).toOrderHom v c
  have hv' : (SimplexCategory.δ j).toOrderHom v = i := hv
  rw [hv'] at h
  exact h.trans ((congrArg _ (hc j hj)).trans (map_zero _))

/-- **The forms which vanish on a horn are acyclic.** Let the ground ring contain the rational
numbers. A closed form of degree `m` on the simplex which vanishes on the horn is the differential
of a form of degree `m - 1` which vanishes on the horn. -/
theorem exists_d_eq_of_hornRestrict_eq_zero {m : ℤ} {c : Form k (n + 1)}
    (hc : c ∈ (formCdga k (n + 1)).gr m) (h : (hornRestrict k n i).toAlgHom c = 0)
    (hd : (formCdga k (n + 1)).d c = 0) :
    ∃ b ∈ (formCdga k (n + 1)).gr (m - 1), (hornRestrict k n i).toAlgHom b = 0 ∧
      (formCdga k (n + 1)).d b = c := by
  refine ⟨vertexHomotopy k (n + 1) i c, isHomog_vertexHomotopy k (n + 1) i m c hc,
    hornRestrict_vertexHomotopy h, ?_⟩
  have h₀ : (formVertex k (n + 1) i).toAlgHom c = 0 := by
    rw [← hornVertex_comp_hornRestrict]
    exact (congrArg (hornVertex k n i).toAlgHom h).trans (map_zero _)
  have h₁ := vertexHomotopy_d_add k (n + 1) i c
  rwa [hd, map_zero, add_zero, h₀, map_zero, sub_zero] at h₁

end Horn

end HolFol
