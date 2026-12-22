module

public import CohesiveK.FormMaps

/-!
# Strict sequences and rotated cones in the general point case

A splitting of a strict short exact sequence need only preserve the grading.
On extension to forms, its off-diagonal entry is a closed map of degree one.
Conversely a cone has a strict inclusion and projection.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open Cubic.Twist (Splitting component component_on component_degree)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

/-- Graded splitting with the original strict arrows. -/
theorem ShortExact.splitting (h : ShortExact E F G) :
    ∃ t : Splitting E.M F.M G.M, Strict E F t.i ∧ Strict F G t.p := by
  obtain ⟨i, p, fi, fp, hi, he, hp⟩ := h
  obtain ⟨u, hu⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨v, hv⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let r₀ := component F.M E.M 0 u
  let s := component G.M F.M 0 v
  have ri₀ (a : E.V) : r₀ (i a) = a := by
    have e : r₀.comp i = LinearMap.id := by
      apply E.M.on_pieces
      intro j x hx
      have eq : u (i x) = x := DFunLike.congr_fun hu x
      change component F.M E.M 0 u (i x) = x
      rw [component_on _ _ _ _ (fi.chain.graded _ _ hx), eq, add_zero]
      exact (E.M.projection j).map_id x hx
    exact DFunLike.congr_fun e a
  have ps (c : G.V) : p (s c) = c := by
    have e : p.comp s = LinearMap.id := by
      apply G.M.on_pieces
      intro j x hx
      have eq : p (v x) = x := DFunLike.congr_fun hv x
      change p (component G.M F.M 0 v x) = x
      rw [component_on _ _ _ _ hx, add_zero, ← fp.chain.proj, eq]
      exact (G.M.projection j).map_id x hx
    exact DFunLike.congr_fun e c
  let r := r₀.comp (LinearMap.id - s.comp p)
  have gs : G.M.Degree F.M 0 s := component_degree _ _ _ _
  have gr : F.M.Degree E.M 0 r := fun j x hx ↦
    component_degree F.M E.M 0 u j _ (sub_mem hx (gs.preserves (fp.chain.graded _ _ hx)))
  have ri (a : E.V) : r (i a) = a := by simp [r, he.apply_apply_eq_zero, ri₀]
  have rs (c : G.V) : r (s c) = 0 := by simp [r, ps]
  have decomp (b : F.V) : i (r b) + s (p b) = b := by
    obtain ⟨a, ha⟩ := (he (b - s (p b))).mp (by simp [ps])
    change i (r₀ (b - s (p b))) + _ = _
    rw [← ha, ri₀, ha, sub_add_cancel]
  exact ⟨⟨i, r, s, p, fi.chain.degree, gr, gs, fp.chain.degree, ri, rs,
    he.apply_apply_eq_zero, ps, decomp⟩, fi, fp⟩

section

variable {U V W : Cubic.Twist k} (A : Positive k ι J) (t : Splitting U V W)

theorem form_ri (x) : extendMap A t.r (extendMap A t.i x) = x := by
  rw [extendMap_comp, show t.r.comp t.i = LinearMap.id from LinearMap.ext t.ri, extendMap_id]

theorem form_pi (x) : extendMap A t.p (extendMap A t.i x) = 0 := by
  rw [extendMap_comp, show t.p.comp t.i = 0 from LinearMap.ext t.pi, extendMap_zero]

theorem form_rs (x) : extendMap A t.r (extendMap A t.s x) = 0 := by
  rw [extendMap_comp, show t.r.comp t.s = 0 from LinearMap.ext t.rs, extendMap_zero]

theorem form_ps (x) : extendMap A t.p (extendMap A t.s x) = x := by
  rw [extendMap_comp, show t.p.comp t.s = LinearMap.id from LinearMap.ext t.ps, extendMap_id]

theorem form_decompose (x) :
    extendMap A t.i (extendMap A t.r x) + extendMap A t.s (extendMap A t.p x) = x := by
  rw [extendMap_comp, extendMap_comp, ← extendMap_add,
    show t.i.comp t.r + t.s.comp t.p = LinearMap.id from LinearMap.ext t.decompose,
    extendMap_id]

end

theorem lift_mem (E F : Bounded A) {f : E.V →ₗ[k] F.V} (h : E.M.Degree F.M 0 f)
    {n : ℤ} {x : E.Space} (hx : x ∈ E.piece n) : extendMap A f x ∈ F.piece n := by
  have he := extendMap_degree (E := E) (F := F) h n x hx
  rwa [add_zero] at he

/-- The two columns of a cone differential in some graded coordinates. -/
def RotatedCone (E F G : Bounded A) : Prop :=
  ∃ (t : Splitting E.M F.M G.M) (f : G.Space →ₗ[k] E.Space), ClosedOne G E f ∧
    (∀ x, F.total (extendMap A t.i x) = extendMap A t.i (E.total x)) ∧
    ∀ y, F.total (extendMap A t.s y) =
      extendMap A t.i (f y) + extendMap A t.s (G.total y)

theorem RotatedCone.exact (h : RotatedCone E F G) : ShortExact E F G := by
  obtain ⟨t, f, _, left, right⟩ := h
  refine ⟨t.i, t.p, (extendMap_closed_iff (E := E) (F := F) t.gi).mpr left,
    (extendMap_closed_iff (E := F) (F := G) t.gp).mpr ?_,
    (show LeftInverse t.r t.i from t.ri).injective, t.sequence_exact,
    (show LeftInverse t.p t.s from t.ps).surjective⟩
  intro v
  have e := congrArg (fun u ↦ extendMap A t.p (F.total u)) (form_decompose A t v)
  rwa [map_add, left, right, map_add, map_add, form_pi, form_pi, form_ps, zero_add, zero_add] at e

theorem ShortExact.rotated (h : ShortExact E F G) : RotatedCone E F G := by
  obtain ⟨t, hi, hp⟩ := h.splitting
  let f := (extendMap A t.r).comp (F.total.comp (extendMap A t.s))
  have left := hi.closed.comm
  have right (x : G.Space) :
      F.total (extendMap A t.s x) = extendMap A t.i (f x) + extendMap A t.s (G.total x) := by
    have e := form_decompose A t (F.total (extendMap A t.s x))
    rw [← hp.closed.comm, form_ps] at e
    exact e.symm
  refine ⟨t, f, ⟨?_, ?_, ?_⟩, left, right⟩
  · intro j x hx
    exact lift_mem F E t.gr (F.total_degree j _ (lift_mem G F t.gs hx))
  · intro x p
    change extendMap A t.r (F.total (extendMap A t.s (G.act x p))) = _
    rw [extendMap_linear G F, F.signed_rule, map_add, extendMap_linear F E, extendMap_linear F E,
      extendMap_sign_zero (E := G) (F := F) t.gs, form_rs, act_zero, add_zero]
    rfl
  · intro x
    have e := congrArg F.total (right x)
    rw [F.square_zero, map_add, left, right, G.square_zero, map_zero, add_zero, ← map_add] at e
    exact (show LeftInverse (extendMap A t.r) (extendMap A t.i) from form_ri A t).injective
      (e.symm.trans (map_zero _).symm)

theorem cone_iff (E F G : Bounded A) : RotatedCone E F G ↔ ShortExact E F G :=
  ⟨RotatedCone.exact, ShortExact.rotated⟩

end CohesiveK.Bounded
