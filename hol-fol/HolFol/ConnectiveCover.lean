module

public import HolFol.Cotensor

/-!
# The connective cover

Let `A` be a commutative algebra in degree zero. In the shifted convention the good connective cover
of a dg module `𝓦` consists of the elements whose components of degree `i ≥ 0` vanish and whose
component of degree `-1` is a cycle. If `𝓦` has the structure of an `L∞`-algebroid, then the
brackets of elements of the connective cover lie in the connective cover, because the binary bracket
of two cycles is a cycle. So the connective cover is an `L∞`-algebroid
(`HolFol.LInfAlgebroid.connectiveCover`). Every `L∞`-morphism from an `L∞`-algebroid in negative
degrees factors through the connective cover in a unique way
(`HolFol.LInfHom.existsUnique_connectiveCover`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A W : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] [IsScalarTower k A W]

section Module

variable (𝓦 : DGModule (Cdga.ofComm k A) W)

/-- The elements of the connective cover: the components of degree `i ≥ 0` vanish, and the component
of degree `-1` is a cycle. -/
def DGModule.connSub : Submodule A W where
  carrier := {x | (∀ i, 0 ≤ i → (decompose 𝓦.gr x i : W) = 0) ∧ 𝓦.d (decompose 𝓦.gr x (-1)) = 0}
  add_mem' {x y} hx hy := ⟨fun i hi ↦ by
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, hx.1 i hi, hy.1 i hi, add_zero], by
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := by simp
  smul_mem' a x hx := ⟨fun i hi ↦ by rw [𝓦.decompose_smul_ofComm, hx.1 i hi, smul_zero], by
    rw [𝓦.decompose_smul_ofComm, 𝓦.d_smul_ofComm, hx.2, smul_zero]⟩

variable {𝓦}

omit [IsScalarTower k A W] in
theorem DGModule.mem_connSub_of_mem {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) (h₀ : 0 ≤ i → x = 0)
    (h₁ : i = -1 → 𝓦.d x = 0) : x ∈ 𝓦.connSub := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · by_cases h : i = j
    · rw [h₀ (h ▸ hj), decompose_zero]
      rfl
    · exact decompose_of_mem_ne 𝓦.gr hx h
  · by_cases h : i = -1
    · subst h
      rw [decompose_of_mem_same 𝓦.gr hx, h₁ rfl]
    · rw [decompose_of_mem_ne 𝓦.gr hx h, map_zero]

omit [IsScalarTower k A W] in
theorem DGModule.eq_zero_of_mem_connSub {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) (h : x ∈ 𝓦.connSub)
    (hi : 0 ≤ i) : x = 0 := by
  rw [← h.1 i hi, decompose_of_mem_same 𝓦.gr hx]

omit [IsScalarTower k A W] in
theorem DGModule.d_eq_zero_of_mem_connSub {x : W} (hx : x ∈ 𝓦.gr (-1)) (h : x ∈ 𝓦.connSub) :
    𝓦.d x = 0 := by
  rw [← h.2, decompose_of_mem_same 𝓦.gr hx]

omit [IsScalarTower k A W] in
theorem DGModule.decompose_mem_connSub {x : W} (h : x ∈ 𝓦.connSub) (i : ℤ) :
    (decompose 𝓦.gr x i : W) ∈ 𝓦.connSub :=
  mem_connSub_of_mem (SetLike.coe_mem _) (h.1 i) fun hi ↦ by subst hi; exact h.2

omit [IsScalarTower k A W] in
theorem DGModule.d_mem_connSub {x : W} (h : x ∈ 𝓦.connSub) : 𝓦.d x ∈ 𝓦.connSub := by
  classical
  rw [← sum_support_decompose 𝓦.gr x, map_sum]
  refine sum_mem fun i _ ↦ ?_
  have hi := decompose_mem_connSub h i
  have hi' : (decompose 𝓦.gr x i : W) ∈ 𝓦.gr i := SetLike.coe_mem _
  refine mem_connSub_of_mem (𝓦.d_mem hi') (fun h' ↦ ?_) fun _ ↦ 𝓦.d_d _
  rcases eq_or_ne i (-1) with rfl | h''
  · exact d_eq_zero_of_mem_connSub hi' hi
  · rw [eq_zero_of_mem_connSub hi' hi (by lia), map_zero]

variable (𝓦) in
/-- The connective cover of a dg module over an algebra in degree zero. -/
noncomputable def DGModule.connectiveCover : DGModule (Cdga.ofComm k A) 𝓦.connSub where
  gr i := (𝓦.gr i).comap (𝓦.connSub.subtype.restrictScalars k)
  decomposition := decompositionComap 𝓦.gr (j := 𝓦.connSub.subtype.restrictScalars k)
    Subtype.val_injective fun i x ↦ ⟨⟨_, decompose_mem_connSub x.2 i⟩, rfl⟩
  smul_mem ha hx := 𝓦.smul_mem ha hx
  d :=
    { toFun x := ⟨𝓦.d x, d_mem_connSub x.2⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  d_mem hx := 𝓦.d_mem hx
  d_smul ha x := Subtype.ext (𝓦.d_smul ha x.1)
  d_d x := Subtype.ext (𝓦.d_d x.1)

variable (𝓦) in
theorem DGModule.connectiveCover_gr_eq_bot {i : ℤ} (hi : 0 ≤ i) : 𝓦.connectiveCover.gr i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx ↦ Subtype.ext (eq_zero_of_mem_connSub hx x.2 hi)

variable (𝓦) in
theorem DGModule.connSub_subtype_mem (i : ℤ) (x : 𝓦.connSub) (hx : x ∈ 𝓦.connectiveCover.gr i) :
    𝓦.connSub.subtype.restrictScalars k x ∈ 𝓦.gr i := hx

end Module

section Structure

variable {𝓦 : DGModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦.toGrModule)
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

omit [IsScalarTower k A W] in
include hs in
/-- The binary bracket of two cycles is a cycle. -/
theorem LInfAlgebroid.d_q_ι_mul_ι {i j : ℤ} {x y : W} (hx : x ∈ 𝓦.gr i) (hy : y ∈ 𝓦.gr j)
    (dx : 𝓦.d x = 0) (dy : 𝓦.d y = 0) : 𝓦.d (s.q (ι 𝓦.gr x * ι 𝓦.gr y)) = 0 := by
  have h := s.jacobi (ι 𝓦.gr x * ι 𝓦.gr y)
  rwa [coder_ι_mul_ι s.isHomog_q s.q_one hx hy, hs, hs, dx, dy, map_zero, mul_zero, mul_zero,
    smul_zero, smul_zero, add_zero, add_zero, hs] at h

include hs in
/-- The brackets of elements of the connective cover lie in the connective cover. -/
theorem LInfAlgebroid.q_map_mem_connSub (c : GSym 𝓦.connectiveCover.gr) :
    s.q (GSym.map _ 𝓦.connSub_subtype_mem c) ∈ 𝓦.connSub := by
  have neg (i : ℤ) (hi : 0 ≤ i) := 𝓦.connectiveCover_gr_eq_bot hi
  refine GSym.mem_of_word (S := (𝓦.connSub.restrictScalars k).comap (s.q ∘ₗ
    (GSym.map _ 𝓦.connSub_subtype_mem).toLinearMap)) (fun l c hc ↦ ?_) c
  change s.q (GSym.map _ 𝓦.connSub_subtype_mem c) ∈ 𝓦.connSub
  have hc' := s.isHomog_q _ _ (map_mem_wt _ 𝓦.connSub_subtype_mem (fun i ↦ i)
    (hc.mem_wt fun i ↦ i))
  rw [List.map_id'] at hc'
  rcases eq_zero_or_sum_le_of_word neg hc with rfl | hl
  · rw [map_zero, map_zero]
    exact zero_mem _
  cases hc with
  | one =>
    rw [map_one, s.q_one]
    exact zero_mem _
  | @cons i x hx l c hc =>
    cases hc with
    | one =>
      rw [mul_one, map_ι, hs]
      exact DGModule.d_mem_connSub x.2
    | @cons j y hy l c hc =>
      simp only [List.sum_cons, List.length_cons] at hc' hl
      refine DGModule.mem_connSub_of_mem hc' (fun h ↦ by lia) fun h ↦ ?_
      -- both letters have degree `-1`, and there are no other letters
      cases hc with
      | one =>
        rcases lt_or_ge i 0 with hi | hi
        · rcases lt_or_ge j 0 with hj | hj
          · obtain rfl : i = -1 := by simp only [List.sum_nil] at h; lia
            obtain rfl : j = -1 := by simp only [List.sum_nil] at h; lia
            rw [mul_one, map_ι_mul, map_ι]
            exact s.d_q_ι_mul_ι hs hx hy (DGModule.d_eq_zero_of_mem_connSub hx x.2)
              (DGModule.d_eq_zero_of_mem_connSub hy y.2)
          · rw [neg j hj, Submodule.mem_bot] at hy
            rw [hy, map_zero, zero_mul, mul_zero, map_zero, map_zero, map_zero]
        · rw [neg i hi, Submodule.mem_bot] at hx
          rw [hx, map_zero, zero_mul, map_zero, map_zero, map_zero]
      | @cons m z hz l c hc => simp only [List.sum_cons, List.length_cons] at h hl; lia

include hs in
theorem LInfAlgebroid.exists_connectiveCover : ∃ t : LInfAlgebroid 𝓦.connectiveCover.toGrModule,
    IsStrictHom t.toPreLInfAlgebroid s.toPreLInfAlgebroid 𝓦.connSub.subtype := by
  obtain ⟨t, htq, htQ⟩ := LInfAlgebroid.exists_restrict (.id (Cdga.ofComm k A))
    Function.injective_id (𝓦 := 𝓦.connectiveCover.toGrModule)
    (j := 𝓦.connSub.subtype.restrictScalars k) Subtype.val_injective 𝓦.connSub_subtype_mem
    (fun _ _ ↦ rfl) s
    (q := (s.q ∘ₗ (GSym.map _ 𝓦.connSub_subtype_mem).toLinearMap).codRestrict
      (𝓦.connSub.restrictScalars k) (s.q_map_mem_connSub hs))
    (Q := s.Q.compl₂ (GSym.map _ 𝓦.connSub_subtype_mem).toLinearMap) (fun _ ↦ rfl) fun _ _ ↦ rfl
  exact ⟨t, 𝓦.connSub_subtype_mem, fun c ↦ by rw [htq]; rfl, fun a c ↦ by rw [htQ]; rfl⟩

/-- The connective cover of an `L∞`-algebroid over an algebra in degree zero. Its operations are the
restrictions of the operations of `s` (`HolFol.LInfAlgebroid.isStrictHom_connSub_subtype`). -/
noncomputable def LInfAlgebroid.connectiveCover : LInfAlgebroid 𝓦.connectiveCover.toGrModule :=
  (s.exists_connectiveCover hs).choose

theorem LInfAlgebroid.isStrictHom_connSub_subtype :
    IsStrictHom (s.connectiveCover hs).toPreLInfAlgebroid s.toPreLInfAlgebroid 𝓦.connSub.subtype :=
  (s.exists_connectiveCover hs).choose_spec

theorem LInfAlgebroid.connectiveCover_q_ι (x : 𝓦.connSub) :
    (s.connectiveCover hs).q (ι _ x) = 𝓦.connectiveCover.d x :=
  Subtype.ext <| ((s.isStrictHom_connSub_subtype hs).map_q _).trans <|
    (congrArg s.q (map_ι _ _ x)).trans (hs x.1)

end Structure

section Morphisms

variable [Algebra ℚ k]

variable {𝓦 : DGModule (Cdga.ofComm k A) W} (s : LInfAlgebroid 𝓦.toGrModule)
  (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {𝓥 : DGModule (Cdga.ofComm k A) V} {r : LInfAlgebroid 𝓥.toGrModule}
  (hr : ∀ x, r.q (ι 𝓥.gr x) = 𝓥.d x) (neg : ∀ i, 0 ≤ i → 𝓥.gr i = ⊥)

omit [IsScalarTower k A V] in
include hs hr neg in
/-- The values of an `L∞`-morphism from an `L∞`-algebroid in negative degrees lie in the connective
cover. -/
theorem LInfHom.mem_connSub (F : LInfHom r.toPreLInfAlgebroid s.toPreLInfAlgebroid)
    (c : GSym 𝓥.gr) : F.F c ∈ 𝓦.connSub := by
  refine GSym.mem_of_word (S := (𝓦.connSub.restrictScalars k).comap F.F) (fun l c hc ↦ ?_) c
  change F.F c ∈ 𝓦.connSub
  have hc' := F.isHomog_F _ _ (hc.mem_wt fun i ↦ i)
  rw [List.map_id', add_zero] at hc'
  rcases eq_zero_or_sum_le_of_word neg hc with rfl | hl
  · rw [map_zero]
    exact zero_mem _
  refine DGModule.mem_connSub_of_mem hc' (fun h ↦ ?_) fun h ↦ ?_
  · cases hc with
    | one => exact F.F_one
    | cons => simp only [List.sum_cons, List.length_cons] at h hl; lia
  · cases hc with
    | one => simp at h
    | @cons i x hx l c hc =>
      cases hc with
      | one =>
        obtain rfl : i = -1 := by simpa using h
        have hx' : 𝓥.d x = 0 := by simpa [neg 0 le_rfl] using 𝓥.d_mem hx
        have e := F.map_q (ι 𝓥.gr x)
        rwa [coder_ι r.isHomog_q r.q_one, hr, hx', map_zero, map_zero,
          expo_ι F.isHomog_F F.F_one, hs, ← mul_one (ι 𝓥.gr x)] at e
      | cons => simp only [List.sum_cons, List.length_cons] at h hl; lia

omit [IsScalarTower k A V] in
include hr neg in
/-- **The universal property of the connective cover.** Each `L∞`-morphism from an `L∞`-algebroid in
negative degrees factors through the connective cover in a unique way. -/
theorem LInfHom.existsUnique_connectiveCover
    (F : LInfHom r.toPreLInfAlgebroid s.toPreLInfAlgebroid) :
    ∃! G : LInfHom r.toPreLInfAlgebroid (s.connectiveCover hs).toPreLInfAlgebroid,
      (s.isStrictHom_connSub_subtype hs).toLInfHom.comp G = F :=
  existsUnique_comp_eq _ Subtype.val_injective F fun c ↦
    ⟨⟨_, F.mem_connSub s hs hr neg c⟩, rfl⟩

end Morphisms

end HolFol
