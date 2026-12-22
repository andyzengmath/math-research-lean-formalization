module

public import GlobalResolutions.EnrichedValues
public import GlobalResolutions.Flags
public import GlobalResolutions.NerveFaces

@[expose] public section

/-!
# Values on flags contained in a proper face

A flag using a proper set of vertices can be evaluated on any face fixing
its support. Retraction onto its support proves independence, including for
degenerate faces. These values already respect composition on proper faces.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.SimplicialThickening

noncomputable section

namespace GlobalResolutions.Coherent

universe v u

variable {J : Type v} [LinearOrder J] {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {i j k l : J} {m n : SimplexCategoryᵒᵖ}

theorem Small.of_subset {p : Flag i j m} {q : Flag k l n} (hp : Small p)
    (h : support q ⊆ support p) : Small q := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨a, fun hq => ha (h hq)⟩

def image (a : J →o J) (p : Flag i j m) : Flag (a i) (a j) m :=
  ((functor a).map (.mk i) (.mk j)).app m p

theorem support_image (a : J →o J) (p : Flag i j m) : support (image a p) = a '' support p := by
  ext x
  change (∃ t, x ∈ a '' (p.obj t).I) ↔ _
  constructor
  · rintro ⟨t, y, hy, rfl⟩
    exact ⟨y, ⟨t, hy⟩, rfl⟩
  · rintro ⟨y, ⟨t, hy⟩, rfl⟩
    exact ⟨t, y, hy, rfl⟩

theorem small_image {a : J →o J} (ha : ¬Function.Surjective a) (p : Flag i j m) :
    Small (image a p) := by
  obtain ⟨x, hx⟩ := not_forall.mp ha
  refine ⟨x, ?_⟩
  rw [support_image]
  exact fun ⟨y, _, e⟩ => hx ⟨y, e⟩

private theorem flag_heq {p : Flag i j m} {q : Flag k l m} (h : i = k) (h' : j = l)
    (e : ∀ t, (p.obj t).I = (q.obj t).I) : HEq p q := by
  subst k l
  exact heq_of_eq (flag_ext e)

theorem image_heq {a : J →o J} {p : Flag i j m} (h : ∀ x ∈ support p, a x = x) :
    HEq (image a p) p := by
  refine flag_heq (h i (support_left p)) (h j (support_right p)) ?_
  intro t
  change a '' (p.obj t).I = (p.obj t).I
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h y ⟨t, hy⟩]
    exact hy
  · exact fun hx => ⟨x, hx, h x ⟨t, hx⟩⟩

def evaluate (F : EnrichedFunctor SSet (SimplicialThickening J) C) (p : Flag i j m) :
    (sHom (F.obj (.mk i)) (F.obj (.mk j))).obj m :=
  (F.map (.mk i) (.mk j)).app m p

theorem evaluate_heq (F : EnrichedFunctor SSet (SimplicialThickening J) C)
    {p : Flag i j m} {q : Flag k l m} (hi : i = k) (hj : j = l) (hp : HEq p q) :
    HEq (evaluate F p) (evaluate F q) := by
  subst k l
  rw [eq_of_heq hp]

theorem evaluate_natural (F : EnrichedFunctor SSet (SimplicialThickening J) C)
    (θ : m ⟶ n) (p : Flag i j m) :
    (sHom _ _).map θ (evaluate F p) = evaluate F (reindex θ p) :=
  ((F.map (.mk i) (.mk j)).naturality_apply θ p).symm

theorem evaluate_join (F : EnrichedFunctor SSet (SimplicialThickening J) C)
    (p : Flag i j m) (q : Flag j k m) :
    evaluate F (join p q) = compose (evaluate F p) (evaluate F q) :=
  congr($(F.map_comp (.mk i) (.mk j) (.mk k)).app m (p, q))

theorem evaluate_id (F : EnrichedFunctor SSet (SimplicialThickening J) C) (i : J)
    (m : SimplexCategoryᵒᵖ) :
    evaluate F (idFlag i m) = unitAt (F.obj (.mk i)) m :=
  congr($(F.map_id (.mk i)).app m PUnit.unit)

theorem small_id [Nontrivial J] (i : J) (m : SimplexCategoryᵒᵖ) : Small (idFlag i m) := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, fun ⟨_, e⟩ => hj e⟩

structure Retraction (p : Flag i j m) where
  r : J →o J
  into : ∀ x, r x ∈ support p
  fixes : ∀ x ∈ support p, r x = x

def flagRetraction [Finite J] (p : Flag i j m) : Retraction p := by
  classical
  exact Classical.choice (show Nonempty (Retraction p) from by
    obtain ⟨r, hr, e⟩ := retract_exists (support p) ⟨_, support_left p⟩
    exact ⟨⟨r, hr, e⟩⟩)

theorem Retraction.proper {p : Flag i j m} (r : Retraction p) (h : Small p) :
    ¬Function.Surjective r.r := by
  obtain ⟨x, hx⟩ := h
  intro he
  obtain ⟨y, rfl⟩ := he x
  exact hx (r.into y)

namespace Faces

variable (B : Faces J C)

theorem obj_eq [Nontrivial J] (a : J →o J) (ha : ¬Function.Surjective a) {i : J} (h : a i = i) :
    (B.face a ha).obj (.mk i) = B.label i := (B.vertex a ha i).trans (congrArg B.label h)

variable [Finite J] [Nontrivial J]

def value (p : Flag i j m) (hp : Small p) : (sHom (B.label i) (B.label j)).obj m :=
  let r := flagRetraction p
  castValue (B.obj_eq r.r (r.proper hp) (r.fixes i (support_left p)))
    (B.obj_eq r.r (r.proper hp) (r.fixes j (support_right p)))
    (evaluate (B.face r.r (r.proper hp)) p)

omit [Finite J] [Nontrivial J] in
private theorem face_congr {a b : J →o J} {ha : ¬Function.Surjective a}
    {hb : ¬Function.Surjective b} (e : a = b) : B.face a ha = B.face b hb := by
  subst b
  rfl

/-- A face fixing the flag gives the same answer as its chosen retraction. -/
theorem value_heq (p : Flag i j m) (hp : Small p) (a : J →o J) (ha : ¬Function.Surjective a)
    (h : ∀ x ∈ support p, a x = x) :
    HEq (B.value p hp) (evaluate (B.face a ha) p) := by
  let r := flagRetraction p
  have ar : r.r = a.comp r.r := OrderHom.ext _ _ <| funext fun x => (h _ (r.into x)).symm
  have e : B.face r.r (r.proper hp) = (functor r.r).comp SSet (B.face a ha) :=
    (B.face_congr ar).trans (B.natural a ha r.r)
  refine (cast_heq (B.obj_eq r.r (r.proper hp) (r.fixes i (support_left p)))
    (B.obj_eq r.r (r.proper hp) (r.fixes j (support_right p)))
    (evaluate (B.face r.r (r.proper hp)) p)).trans ?_
  rw [e]
  exact evaluate_heq (B.face a ha) (r.fixes i (support_left p)) (r.fixes j (support_right p))
    (image_heq r.fixes)

theorem value_map (θ : m ⟶ n) (p : Flag i j m) (hp : Small p) :
    (sHom _ _).map θ (B.value p hp) =
      B.value (reindex θ p) (hp.of_subset (support_reindex θ p)) := by
  let r := flagRetraction p
  apply eq_of_heq
  refine (map_heq θ (B.obj_eq r.r (r.proper hp) (r.fixes _ (support_left p))).symm
    (B.obj_eq r.r (r.proper hp) (r.fixes _ (support_right p))).symm (B.value_heq p hp _ (r.proper hp) r.fixes)).trans ?_
  rw [evaluate_natural]
  exact (B.value_heq _ _ _ (r.proper hp) (fun x hx => r.fixes x (support_reindex θ p hx))).symm

theorem value_join (p : Flag i j m) (q : Flag j k m) (h : Small (join p q))
    (hp : Small p) (hq : Small q) :
    B.value (join p q) h = compose (B.value p hp) (B.value q hq) := by
  let r := flagRetraction (join p q)
  have hf := r.fixes
  rw [support_join] at hf
  have h₁ : ∀ x ∈ support p, r.r x = x := fun x hx => hf x (.inl hx)
  have h₂ : ∀ x ∈ support q, r.r x = x := fun x hx => hf x (.inr hx)
  apply eq_of_heq
  refine (B.value_heq _ h _ (r.proper h) r.fixes).trans ?_
  rw [evaluate_join]
  exact compose_heq (B.obj_eq _ _ (h₁ i (support_left p))) (B.obj_eq _ _ (h₁ j (support_right p)))
    (B.obj_eq _ _ (h₂ k (support_right q))) (B.value_heq p hp _ (r.proper h) h₁).symm
    (B.value_heq q hq _ (r.proper h) h₂).symm

theorem value_id (i : J) (m : SimplexCategoryᵒᵖ) :
    B.value (idFlag i m) (small_id i m) = unitAt (B.label i) m := by
  let h := small_id i m
  let r := flagRetraction (idFlag i m)
  apply eq_of_heq
  refine (B.value_heq _ h _ (r.proper h) r.fixes).trans ?_
  rw [evaluate_id]
  exact unitAt_heq m (B.obj_eq _ _ (r.fixes _ (support_left _)))

end Faces

end GlobalResolutions.Coherent
