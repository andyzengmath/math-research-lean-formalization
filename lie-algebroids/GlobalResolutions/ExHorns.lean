module

public import GlobalResolutions.ExFunctor
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Fillers in `Ex² X` for the horns in `Ex X`

Let `X` be an arbitrary simplicial set. Every horn `λ : Λ[n + 1, k] → Ex X` has a filler after the
composition with the last vertex map `j : Ex X → Ex (Ex X)`: there is a simplex
`Φ : Δ[n + 1] → Ex (Ex X)` whose restriction to the horn is `j ∘ λ` (`exists_horn_filler`). This is
the reason why the colimit of the sequence `X → Ex X → Ex² X → ⋯` is a Kan complex.

The filler is given by an explicit formula (`hornFiller`), so it is natural in `X`
(`hornFiller_comp`). Let `P` be the set of the nonempty subsets of `{0, …, n + 1}`, and let `P'` be
the subset of the faces of the horn: these are the sets `A` in `P` with `A ∪ {k} ≠ {0, …, n + 1}`
(`Face.InHorn`).

1. *The map `λ' : N(P') → X` of the horn* (`hornMap`). For a nonempty subset `S` of `{0, …, n + 1}`
   let `r_S` be the monotone retraction onto `S` which sends `i` to the greatest element of `S`
   which is at most `i`, or to the least element of `S` if there is none (`Face.retraction`). It is
   a simplex of the horn if `S` is in `P'`. A chain `A 0 ⊆ ⋯ ⊆ A m` in `P'` is sent to the value of
   `λ(r_S)` on this chain, where `S = A m`. The equation `r_S θ r_T = θ r_T` for `S ⊇ θ(T)` shows
   that `λ'` is a map of simplicial sets, and that the value of `λ(θ)` on a chain `B` is the value
   of `λ'` on `θ(B)`, for every simplex `θ` of the horn (`hornValue_toFun`, `hornMap_toFun`).
2. *The vertex of a face.* Let `v(A) = max A` if `A` is in `P'`, and `v(A) = k` otherwise
   (`Face.hornVertex`). If `a 0 ⊆ ⋯ ⊆ a r` is a chain in `P`, then the set of the `v(a s)` is in
   `P'` (`Face.exists_notMem_hornVertex`). Otherwise all elements different from `k` are maxima of
   members of the chain which lie in `P'`. The largest member of this kind contains all these
   elements, but then it is not in `P'`.
3. *The filler.* The simplex `Φ` sends the chain `a` to the simplex of `Ex X` which is the
   composition of `λ'` with `N(B ↦ {v(a s) | s ∈ B})`. If `a` is the image `θ(b)` of a chain `b`
   under a simplex `θ` of the horn, then `v(θ(b s)) = θ(max (b s))`, and so `Φ` restricts to
   `j ∘ λ`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.KanEx

universe u

variable {X Y : SSet.{u}} {n m r : ℕ} {k : Fin (n + 2)}

/-! ### The retraction onto a face -/

namespace Face

/-- The monotone retraction of `{0, …, n}` onto a nonempty subset `S`. It sends `i` to the greatest
element of `S` which is at most `i`, or to the least element of `S` if there is no such element. -/
def retraction (S : Face n) : Fin (n + 1) →o Fin (n + 1) where
  toFun i := (S.1.filter (· ≤ i)).sup id ⊔ S.1.min' S.2
  monotone' _ _ h := sup_le_sup_right (Finset.sup_mono fun _ hs =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.trans h⟩) _

theorem retraction_mem (S : Face n) (i : Fin (n + 1)) : S.retraction i ∈ S.1 := by
  change (S.1.filter (· ≤ i)).sup id ⊔ S.1.min' S.2 ∈ S.1
  rcases (S.1.filter (· ≤ i)).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sup_empty, bot_sup_eq]
    exact Finset.min'_mem _ _
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup _ h id
    have hs' := (Finset.mem_filter.mp hs).1
    rw [e, id, sup_eq_left.mpr (Finset.min'_le _ s hs')]
    exact hs'

theorem retraction_eq {S : Face n} {i : Fin (n + 1)} (h : i ∈ S.1) : S.retraction i = i :=
  le_antisymm
    (sup_le (Finset.sup_le fun _ hs => (Finset.mem_filter.mp hs).2) (Finset.min'_le _ i h))
    ((Finset.le_sup (s := S.1.filter (· ≤ i)) (f := id)
      (Finset.mem_filter.mpr ⟨h, le_rfl⟩)).trans le_sup_left)

/-- The retraction onto `S` fixes the subsets of `S`. -/
theorem map_retraction {S A : Face n} (h : A ≤ S) : map S.retraction A = A :=
  Subtype.ext ((Finset.image_congr fun _ hi => retraction_eq (h hi)).trans Finset.image_id)

/-! ### The faces of a horn -/

/-- The faces of the horn `Λ[n + 1, k]`: the nonempty subsets `A` of `{0, …, n + 1}` which together
with `k` are not the whole set. -/
def InHorn (k : Fin (n + 2)) (A : Face (n + 1)) : Prop := ∃ i, i ≠ k ∧ i ∉ A.1

open Classical in
/-- The vertex `v(A)` of a face `A` of the simplex: `max A` if `A` is a face of the horn
`Λ[n + 1, k]`, and `k` otherwise. -/
def hornVertex (k : Fin (n + 2)) (A : Face (n + 1)) : Fin (n + 2) :=
  if A.InHorn k then max A else k

theorem hornVertex_of_inHorn {A : Face (n + 1)} (h : A.InHorn k) : hornVertex k A = max A :=
  ite_eq_left h

theorem hornVertex_of_not_inHorn {A : Face (n + 1)} (h : ¬ A.InHorn k) : hornVertex k A = k :=
  ite_eq_right h

/-- The vertices `v(a s)` of the members of a chain of faces form a face of the horn. -/
theorem exists_notMem_hornVertex (k : Fin (n + 2)) (a : Fin (r + 1) →o Face (n + 1)) :
    ∃ i, i ≠ k ∧ ∀ s, hornVertex k (a s) ≠ i := by
  classical
  by_contra! H
  have key (i : Fin (n + 2)) (hi : i ≠ k) : ∃ s, (a s).InHorn k ∧ i ∈ (a s).1 := by
    obtain ⟨s, hs⟩ := H i hi
    have h : (a s).InHorn k := by
      by_contra h
      exact hi (hs.symm.trans (hornVertex_of_not_inHorn h))
    exact ⟨s, h, by rw [← hs, hornVertex_of_inHorn h]; exact max_mem _⟩
  obtain ⟨i, hi⟩ := exists_ne k
  obtain ⟨s, hs, -⟩ := key i hi
  let T : Finset (Fin (r + 1)) := {s | (a s).InHorn k}
  have hT : T.Nonempty := ⟨s, by simpa [T] using hs⟩
  have ht : (a (T.max' hT)).InHorn k := by simpa [T] using T.max'_mem hT
  obtain ⟨i, hi, hia⟩ := ht
  obtain ⟨s, hs, his⟩ := key i hi
  exact hia (a.monotone (T.le_max' s (by simpa [T] using hs)) his)

end Face

/-- The ordered set `P'` of the faces of the horn `Λ[n + 1, k]`. -/
abbrev HornFace (k : Fin (n + 2)) : Type := {A : Face (n + 1) // A.InHorn k}

/-! ### The map of a horn -/

/-- The simplex of the horn `Λ[n + 1, k]` which belongs to a monotone map `θ` to `{0, …, n + 1}`,
whose image together with `k` is not the whole set. -/
def hornSimplex (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i) :
    (Λ[n + 1, k] : SSet.{u}) _⦋r⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom θ), by
    obtain ⟨i, hi, h⟩ := h
    exact (SSet.mem_horn_iff_notMem_range _ _).mpr ⟨i, hi, fun ⟨s, hs⟩ => h s hs⟩⟩

/-- Every simplex of the horn belongs to a monotone map. -/
theorem exists_eq_hornSimplex (x : (Λ[n + 1, k] : SSet.{u}) _⦋r⦌) :
    ∃ (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i), x = hornSimplex θ h := by
  obtain ⟨i, hi, h⟩ := (SSet.mem_horn_iff_notMem_range x.1 k).mp x.2
  exact ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom, ⟨i, hi, fun s hs => h ⟨s, hs⟩⟩, rfl⟩

variable (f : (Λ[n + 1, k] : SSet.{u}) ⟶ SSet.ex.obj X)

/-- The value of a horn `f : Λ[n + 1, k] → Ex X` on the simplex `θ`, as a map `N(P[r]) → X`. -/
def hornValue (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i) :
    NerveMap (Face r) X :=
  exEquiv X r (f.app _ (hornSimplex θ h))

theorem hornValue_congr {θ θ' : Fin (r + 1) →o Fin (n + 2)} (e : θ = θ')
    (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i) (h' : ∃ i, i ≠ k ∧ ∀ s, θ' s ≠ i) :
    hornValue f θ h = hornValue f θ' h' := by
  subst e
  rfl

theorem hornValue_comp (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i)
    (α : Fin (m + 1) →o Fin (r + 1)) (h' : ∃ i, i ≠ k ∧ ∀ s, θ.comp α s ≠ i) :
    hornValue f (θ.comp α) h' = (hornValue f θ h).comp (Face.map α) := by
  refine (congrArg (exEquiv X m) ?_).trans
    (exEquiv_map (SimplexCategory.mkHom α) (f.app _ (hornSimplex θ h)))
  exact NatTrans.naturality_apply f (SimplexCategory.mkHom α).op (hornSimplex θ h)

theorem Face.InHorn.exists_retraction_ne {S : Face (n + 1)} (hS : S.InHorn k) :
    ∃ i, i ≠ k ∧ ∀ s, S.retraction s ≠ i := by
  obtain ⟨i, hi, h⟩ := hS
  exact ⟨i, hi, fun s hs => h (hs ▸ S.retraction_mem s)⟩

/-- Let `θ` be a simplex of the horn, let `c` be a chain of faces of its source, and let `S` be a
face of the horn which contains the images `θ(c t)`. Then the value of `f(θ)` on `c` is the value of
`f(r_S)` on the chain `θ(c)`. -/
theorem hornValue_toFun (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i)
    (c : Fin (m + 1) →o Face r) {S : Face (n + 1)} (hS : S.InHorn k)
    (hc : Face.map θ (c (Fin.last m)) ≤ S) :
    (hornValue f θ h).toFun c =
      (hornValue f S.retraction hS.exists_retraction_ne).toFun ((Face.map θ).comp c) := by
  let T := c (Fin.last m)
  have hT : (Face.map T.retraction).comp c = c :=
    OrderHom.ext _ _ (funext fun t => Face.map_retraction (c.monotone (Fin.le_last t)))
  have hθ : θ.comp T.retraction = S.retraction.comp (θ.comp T.retraction) :=
    OrderHom.ext _ _ (funext fun s => (Face.retraction_eq
      (hc (Finset.mem_image_of_mem θ (T.retraction_mem s)))).symm)
  obtain ⟨i, hi, h₀⟩ := h
  have h₁ : ∃ i, i ≠ k ∧ ∀ s, θ.comp T.retraction s ≠ i := ⟨i, hi, fun s => h₀ _⟩
  have h₂ : ∃ i, i ≠ k ∧ ∀ s, S.retraction.comp (θ.comp T.retraction) s ≠ i := hθ ▸ h₁
  calc (hornValue f θ ⟨i, hi, h₀⟩).toFun c
      = ((hornValue f θ ⟨i, hi, h₀⟩).comp (Face.map T.retraction)).toFun c :=
        (congrArg (hornValue f θ ⟨i, hi, h₀⟩).toFun hT).symm
    _ = (hornValue f (S.retraction.comp (θ.comp T.retraction)) h₂).toFun c := by
        rw [← hornValue_comp f θ _ T.retraction h₁, hornValue_congr f hθ h₁ h₂]
    _ = (hornValue f S.retraction hS.exists_retraction_ne).toFun
          ((Face.map (θ.comp T.retraction)).comp c) := by
        rw [hornValue_comp f S.retraction hS.exists_retraction_ne _ h₂, NerveMap.comp_toFun]
    _ = _ := by
        refine congrArg (hornValue f S.retraction hS.exists_retraction_ne).toFun ?_
        refine Eq.trans ?_ (congrArg (Face.map θ).comp hT)
        exact congrArg (fun g => OrderHom.comp g c) (Face.map_comp θ T.retraction).symm

/-- The map `N(P') → X` of a horn `f : Λ[n + 1, k] → Ex X`, where `P'` is the ordered set of the
faces of the horn. A chain with the greatest member `S` is sent to the value of `f(r_S)` on this
chain, where `r_S` is the retraction onto `S`. -/
def hornMap : NerveMap (HornFace k) X where
  toFun {m} c := (hornValue f (c (Fin.last m)).1.retraction
    (c (Fin.last m)).2.exists_retraction_ne).toFun ((OrderHom.Subtype.val _).comp c)
  toFun_comp {m m'} θ c := by
    let S := (c (Fin.last m')).1
    let T := (c (θ.toOrderHom (Fin.last m))).1
    have hS (t : Fin (m + 1)) : Face.map S.retraction (c (θ.toOrderHom t)).1 =
        (c (θ.toOrderHom t)).1 := Face.map_retraction (c.monotone (Fin.le_last _))
    refine Eq.trans ?_ (NerveMap.toFun_comp _ θ _)
    refine Eq.trans ?_ (hornValue_toFun f S.retraction _
      (((OrderHom.Subtype.val _).comp c).comp θ.toOrderHom) (S := T)
        (c (θ.toOrderHom (Fin.last m))).2 (hS _).le).symm
    exact congrArg (hornValue f T.retraction _).toFun
      (OrderHom.ext _ _ (funext fun t => (hS t).symm))

/-- For a simplex `θ` of the horn the value of `f(θ)` on a chain `c` is the value of the map of the
horn on the chain `θ(c)`. -/
theorem hornMap_toFun (θ : Fin (r + 1) →o Fin (n + 2)) (h : ∃ i, i ≠ k ∧ ∀ s, θ s ≠ i)
    (c : Fin (m + 1) →o Face r) (c' : Fin (m + 1) →o HornFace k)
    (hc : ∀ t, (c' t).1 = Face.map θ (c t)) :
    (hornMap f).toFun c' = (hornValue f θ h).toFun c := by
  rw [hornValue_toFun f θ h c (c' (Fin.last m)).2 (hc _).ge]
  exact congrArg (hornValue f (c' (Fin.last m)).1.retraction _).toFun
    (OrderHom.ext _ _ (funext hc))

/-! ### The filler -/

/-- For a chain `a` of faces of the simplex, the map `B ↦ {v(a s) | s ∈ B}` from the nonempty
subsets of `{0, …, r}` to the faces of the horn. -/
def hornSupport (k : Fin (n + 2)) (a : Fin (r + 1) →o Face (n + 1)) : Face r →o HornFace k where
  toFun B := ⟨⟨B.1.image fun s => (a s).hornVertex k, B.2.image _⟩, by
    obtain ⟨i, hi, h⟩ := Face.exists_notMem_hornVertex k a
    refine ⟨i, hi, fun hB => ?_⟩
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hB
    exact h s hs⟩
  monotone' _ _ h := Finset.image_subset_image h

theorem hornSupport_comp (k : Fin (n + 2)) (a : Fin (r + 1) →o Face (n + 1))
    (θ : Fin (m + 1) →o Fin (r + 1)) :
    hornSupport k (a.comp θ) = (hornSupport k a).comp (Face.map θ) := by
  refine OrderHom.ext _ _ (funext fun B => Subtype.ext (Subtype.ext ?_))
  exact (Finset.image_image (s := B.1) (f := θ) (g := fun s => (a s).hornVertex k)).symm

/-- The filler in `Ex (Ex X)` of a horn `f : Λ[n + 1, k] → Ex X`, as a map from the nerve of the
ordered set of the faces of the simplex: a chain `a` is sent to the simplex of `Ex X` which is the
composition of the map of the horn with `N(B ↦ {v(a s) | s ∈ B})`. -/
def hornFillerMap : NerveMap (Face (n + 1)) (SSet.ex.obj X) where
  toFun {r} a := (exEquiv X r).symm ((hornMap f).comp (hornSupport k a))
  toFun_comp {r r'} θ a := by
    rw [map_exEquiv_symm, hornSupport_comp]
    rfl

/-- The filler `Δ[n + 1] → Ex (Ex X)` of a horn `f : Λ[n + 1, k] → Ex X`. -/
def hornFiller : Δ[n + 1] ⟶ SSet.ex.obj (SSet.ex.obj X) :=
  SSet.yonedaEquiv.symm ((exEquiv (SSet.ex.obj X) (n + 1)).symm (hornFillerMap f))

/-- The restriction of the filler to the horn is the composition of the horn with the last vertex
map `Ex X → Ex (Ex X)`. -/
theorem ι_comp_hornFiller :
    Λ[n + 1, k].ι ≫ hornFiller f = f ≫ toEx.app (SSet.ex.obj X) := by
  ext d x
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ r
  obtain ⟨θ, h, rfl⟩ := exists_eq_hornSimplex x
  refine (exEquiv (SSet.ex.obj X) r).injective ?_
  have hl : exEquiv (SSet.ex.obj X) r
      ((Λ[n + 1, k].ι ≫ hornFiller f).app (op ⦋r⦌) (hornSimplex θ h)) =
        (hornFillerMap f).comp (Face.map θ) := by
    refine (exEquiv_map (SimplexCategory.mkHom θ) _).trans ?_
    rw [Equiv.apply_symm_apply]
    rfl
  refine hl.trans (Eq.trans ?_ (exEquiv_toEx (f.app (op ⦋r⦌) (hornSimplex θ h))).symm)
  refine NerveMap.ext (funext fun {m} => funext fun a => (exEquiv X m).injective ?_)
  refine ((exEquiv X m).apply_symm_apply _).trans
    (Eq.trans ?_ (exEquiv_map (SimplexCategory.mkHom (Face.max.comp a)) _).symm)
  refine NerveMap.ext (funext fun {l} => funext fun b => ?_)
  refine hornMap_toFun f θ h ((Face.map (Face.max.comp a)).comp b) _ fun t => ?_
  refine Subtype.ext (Eq.trans (Finset.image_congr fun s _ => ?_) Finset.image_image.symm)
  have hs : (Face.map θ (a s)).InHorn k := by
    obtain ⟨i, hi, h⟩ := h
    refine ⟨i, hi, fun hm => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    exact h j hj
  exact (Face.hornVertex_of_inHorn hs).trans (Face.max_map θ (a s))

/-- The filler is natural in `X`. -/
theorem hornFiller_comp (g : X ⟶ Y) :
    hornFiller (f ≫ SSet.ex.map g) = hornFiller f ≫ SSet.ex.map (SSet.ex.map g) := by
  have h : hornFillerMap (f ≫ SSet.ex.map g) = (hornFillerMap f).map (SSet.ex.map g) := by
    refine NerveMap.ext (funext fun {r} => funext fun a => (exEquiv Y r).injective ?_)
    refine ((exEquiv Y r).apply_symm_apply _).trans (Eq.trans ?_ (exEquiv_app g _).symm)
    exact congrArg (fun φ => NerveMap.map φ g) ((exEquiv X r).apply_symm_apply
      ((hornMap f).comp (hornSupport k a))).symm
  rw [hornFiller, hornFiller, SSet.yonedaEquiv_symm_comp, h]
  rfl

/-- Every horn in `Ex X` has a filler in `Ex (Ex X)`: for every map `f : Λ[n + 1, k] → Ex X` there
is a simplex `Δ[n + 1] → Ex (Ex X)` whose restriction to the horn is the composition of `f` with the
last vertex map. Here `X` is an arbitrary simplicial set. -/
theorem exists_horn_filler (f : (Λ[n + 1, k] : SSet.{u}) ⟶ SSet.ex.obj X) :
    ∃ g : Δ[n + 1] ⟶ SSet.ex.obj (SSet.ex.obj X),
      Λ[n + 1, k].ι ≫ g = f ≫ toEx.app (SSet.ex.obj X) :=
  ⟨hornFiller f, ι_comp_hornFiller f⟩

end GlobalResolutions.KanEx
