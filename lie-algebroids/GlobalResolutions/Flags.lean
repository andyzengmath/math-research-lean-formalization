module

public import Mathlib.AlgebraicTopology.SimplicialNerve

@[expose] public section

/-!
# Flags in the simplicial thickening

A simplex in a thickened hom is a chain of subsets of an interval.
Composition takes unions level by level. Comparing two factorizations of one
flag gives a common refinement by intersection on the overlapping interval.
-/

open CategoryTheory CategoryTheory.SimplicialCategory

universe v

namespace GlobalResolutions.Coherent

variable {J : Type v} [LinearOrder J] {i j k l : J} {m m' : SimplexCategoryᵒᵖ}

/-- A simplex of the hom from `i` to `j` in the simplicial thickening. -/
abbrev Flag (i j : J) (m : SimplexCategoryᵒᵖ) :=
  (nerve (SimplicialThickening.Path i j)).obj m

/-- Composition in the simplicial thickening, evaluated at `m`. -/
def join (p : Flag i j m) (q : Flag j k m) : Flag i k m :=
  (sHomComp (SimplicialThickening.mk i) (.mk j) (.mk k)).app m (p, q)

/-- All vertices used at any level of the flag. -/
def support (p : Flag i j m) : Set J := {a | ∃ t, a ∈ (p.obj t).I}

/-- Some vertex of the ambient order is absent from every level. -/
def Small (p : Flag i j m) : Prop := ∃ a, a ∉ support p

/-- The constant flag on the singleton path. -/
def idFlag (i : J) (m : SimplexCategoryᵒᵖ) : Flag i i m :=
  (CategoryTheory.Functor.const _).obj (𝟙 (SimplicialThickening.mk i))

/-- Pull back a flag along a simplex operator. -/
def reindex (θ : m ⟶ m') (p : Flag i j m) : Flag i j m' :=
  (nerve (SimplicialThickening.Path i j)).map θ p

@[simp] theorem join_obj (p : Flag i j m) (q : Flag j k m) (t : Fin (m.unop.len + 1)) :
    ((join p q).obj t).I = (p.obj t).I ∪ (q.obj t).I := rfl

@[simp] theorem idFlag_obj (i : J) (m : SimplexCategoryᵒᵖ) (t : Fin (m.unop.len + 1)) :
    ((idFlag i m).obj t).I = {i} := rfl

@[simp] theorem reindex_obj (θ : m ⟶ m') (p : Flag i j m) (t : Fin (m'.unop.len + 1)) :
    (reindex θ p).obj t = p.obj (θ.unop.toOrderHom t) := rfl

private theorem path_hom_ext {x y : SimplicialThickening.Path i j} (f g : x ⟶ y) :
    f = g := by
  obtain ⟨⟨⟨_⟩⟩⟩ := f
  obtain ⟨⟨⟨_⟩⟩⟩ := g
  rfl

@[ext] theorem flag_ext {p q : Flag i j m}
    (h : ∀ t, (p.obj t).I = (q.obj t).I) : p = q := by
  refine CategoryTheory.Functor.ext (fun t => SimplicialThickening.Path.ext (h t)) ?_
  intro x y f
  apply path_hom_ext

theorem flag_self_eq_id (p : Flag i i m) : p = idFlag i m := by
  apply flag_ext
  intro t
  rw [idFlag_obj]
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (p.obj t).left)
  exact fun a ha => le_antisymm ((p.obj t).le_right a ha) ((p.obj t).left_le a ha)

@[simp] theorem id_join (p : Flag i j m) : join (idFlag i m) p = p := by
  apply flag_ext
  intro t
  rw [join_obj, idFlag_obj, Set.union_eq_right, Set.singleton_subset_iff]
  exact (p.obj t).left

@[simp] theorem join_id (p : Flag i j m) : join p (idFlag j m) = p := by
  apply flag_ext
  intro t
  rw [join_obj, idFlag_obj, Set.union_eq_left, Set.singleton_subset_iff]
  exact (p.obj t).right

theorem join_assoc (p : Flag i j m) (q : Flag j k m) (r : Flag k l m) :
    join (join p q) r = join p (join q r) := by
  apply flag_ext
  intro t
  simp only [join_obj, Set.union_assoc]

@[simp] theorem reindex_join (θ : m ⟶ m') (p : Flag i j m) (q : Flag j k m) :
    reindex θ (join p q) = join (reindex θ p) (reindex θ q) := rfl

theorem support_left (p : Flag i j m) : i ∈ support p :=
  ⟨0, (p.obj 0).left⟩

theorem support_right (p : Flag i j m) : j ∈ support p :=
  ⟨0, (p.obj 0).right⟩

theorem support_le {p : Flag i j m} {a : J} (ha : a ∈ support p) :
    i ≤ a ∧ a ≤ j := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨(p.obj t).left_le _ ht, (p.obj t).le_right _ ht⟩

@[simp] theorem support_join (p : Flag i j m) (q : Flag j k m) :
    support (join p q) = support p ∪ support q := by
  ext a
  simp only [support, Set.mem_ofPred_eq, join_obj, Set.mem_union, exists_or]

theorem support_reindex (θ : m ⟶ m') (p : Flag i j m) :
    support (reindex θ p) ⊆ support p := by
  rintro a ⟨t, ht⟩
  exact ⟨θ.unop.toOrderHom t, ht⟩

/-- Two cuts of the same flag at ordered vertices have a common refinement.
The middle flag at level `t` is the intersection of the two overlapping paths. -/
theorem refine_join {p : Flag i j m} {q : Flag j l m} {a : Flag i k m} {b : Flag k l m}
    (hjk : j ≤ k) (h : join p q = join a b) :
    ∃ c : Flag j k m, a = join p c ∧ q = join c b := by
  have levels (t : Fin (m.unop.len + 1)) :
      (p.obj t).I ∪ (q.obj t).I = (a.obj t).I ∪ (b.obj t).I :=
    congrArg (fun u : Flag i l m => (u.obj t).I) h
  have left (t : Fin (m.unop.len + 1)) : (p.obj t).I ⊆ (a.obj t).I := by
    intro x hx
    have hmem : x ∈ (a.obj t).I ∪ (b.obj t).I := by
      rw [← levels]
      exact Or.inl hx
    rcases hmem with ha | hb
    · exact ha
    · have hxk := le_antisymm (((p.obj t).le_right x hx).trans hjk) ((b.obj t).left_le x hb)
      exact hxk.symm ▸ (a.obj t).right
  have right (t : Fin (m.unop.len + 1)) : (b.obj t).I ⊆ (q.obj t).I := by
    intro x hx
    have hmem : x ∈ (p.obj t).I ∪ (q.obj t).I := by
      rw [levels]
      exact Or.inr hx
    rcases hmem with hp | hq
    · have hxj := le_antisymm ((p.obj t).le_right x hp) (hjk.trans ((b.obj t).left_le x hx))
      exact hxj.symm ▸ (q.obj t).left
    · exact hq
  let c : Flag j k m := {
    obj t := {
      I := (q.obj t).I ∩ (a.obj t).I
      left := ⟨(q.obj t).left, left t (p.obj t).right⟩
      right := ⟨right t (b.obj t).left, (a.obj t).right⟩
      left_le x hx := (q.obj t).left_le x hx.1
      le_right x hx := (a.obj t).le_right x hx.2 }
    map f := ⟨⟨⟨Set.inter_subset_inter (q.map f).hom.down.down (a.map f).hom.down.down⟩⟩⟩
    map_id _ := path_hom_ext _ _
    map_comp _ _ := path_hom_ext _ _ }
  refine ⟨c, flag_ext ?_, flag_ext ?_⟩
  · intro t
    rw [join_obj]
    refine Set.Subset.antisymm ?_ (Set.union_subset (left t) Set.inter_subset_right)
    intro x hx
    have hmem : x ∈ (p.obj t).I ∪ (q.obj t).I := by
      rw [levels]
      exact Or.inl hx
    exact hmem.imp_right fun hq => ⟨hq, hx⟩
  · intro t
    rw [join_obj]
    refine Set.Subset.antisymm ?_ (Set.union_subset Set.inter_subset_left (right t))
    intro x hx
    have hmem : x ∈ (a.obj t).I ∪ (b.obj t).I := by
      rw [← levels]
      exact Or.inr hx
    exact hmem.imp_left fun ha => ⟨hx, ha⟩

/-- With the cut fixed, a composite determines both of its factors. -/
theorem join_injective {p a : Flag i j m} {q b : Flag j l m}
    (h : join p q = join a b) : p = a ∧ q = b := by
  obtain ⟨c, ha, hq⟩ := refine_join (le_refl j) h
  rw [flag_self_eq_id c, join_id] at ha
  rw [flag_self_eq_id c, id_join] at hq
  exact ⟨ha.symm, hq⟩

end GlobalResolutions.Coherent
