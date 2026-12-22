module

public import CohesiveK.Contraction

/-!
# Strict exact sequences and rotated cones

A rotated cone A → B → C is given in graded coordinates B = A ⊕ C. The diagonal
differentials are those of A and C. Its off-diagonal entry is an arbitrary closed
degree-one right-linear morphism C → A, or equivalently the degree-zero map C[−1] → A.
The splitting is only graded. The proof recovers the off-diagonal map from a strict
short exact sequence and verifies closedness on the whole module of forms.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B C : Twist k}

/-- A choice of graded direct sum coordinates. -/
structure Splitting (A B C : Twist k) where
  i : A.V →ₗ[k] B.V
  r : B.V →ₗ[k] A.V
  s : C.V →ₗ[k] B.V
  p : B.V →ₗ[k] C.V
  gi : Degree A B 0 i
  gr : Degree B A 0 r
  gs : Degree C B 0 s
  gp : Degree B C 0 p
  ri : ∀ v, r (i v) = v
  rs : ∀ v, r (s v) = 0
  pi : ∀ v, p (i v) = 0
  ps : ∀ v, p (s v) = v
  decompose : ∀ v, i (r v) + s (p v) = v

theorem Degree.preserves {f : A.V →ₗ[k] B.V} (h : Degree A B 0 f)
    {i : ℤ} {v : A.V} (hv : v ∈ A.piece i) : f v ∈ B.piece i := by
  simpa using h i v hv

theorem Degree.preserves_total {f : A.V →ₗ[k] B.V} (h : Degree A B 0 f)
    {i : ℤ} {v : Forms A.V} (hv : A.InDegree i v) : B.InDegree i (liftMap f v) := by
  simpa using h.lift i v hv

/-- Project an arbitrary splitting onto degree zero, then adjust the retraction. -/
theorem ShortExact.splitting (h : ShortExact A B C) :
    ∃ t : Splitting A B C, Strict A B t.i ∧ Strict B C t.p := by
  obtain ⟨i, p, fi, fp, hi, he, hp⟩ := h
  obtain ⟨u, hu⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨v, hv⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let r₀ := component B A 0 u
  let s := component C B 0 v
  have ri₀ (a : A.V) : r₀ (i a) = a := by
    have e : r₀.comp i = LinearMap.id := by
      apply A.on_pieces
      intro j w hw
      have eq : u (i w) = w := DFunLike.congr_fun hu w
      change component B A 0 u (i w) = w
      rw [component_on _ _ _ _ (fi.graded _ _ hw), eq, add_zero]
      exact (A.projection j).map_id w hw
    exact DFunLike.congr_fun e a
  have ps (c : C.V) : p (s c) = c := by
    have e : p.comp s = LinearMap.id := by
      apply C.on_pieces
      intro j w hw
      have eq : p (v w) = w := DFunLike.congr_fun hv w
      change p (component C B 0 v w) = w
      rw [component_on _ _ _ _ hw, add_zero, ← fp.proj, eq]
      exact (C.projection j).map_id w hw
    exact DFunLike.congr_fun e c
  let r := r₀.comp (LinearMap.id - s.comp p)
  have gs : Degree C B 0 s := component_degree _ _ _ _
  have gr : Degree B A 0 r := by
    intro j w hw
    exact component_degree B A 0 u j _ (sub_mem hw (gs.preserves (fp.graded _ _ hw)))
  have ri (a : A.V) : r (i a) = a := by simp [r, he.apply_apply_eq_zero, ri₀]
  have rs (c : C.V) : r (s c) = 0 := by simp [r, ps]
  have dec (b : B.V) : i (r b) + s (p b) = b := by
    obtain ⟨a, ha⟩ := (he (b - s (p b))).mp (by simp [ps])
    change i (r₀ (b - s (p b))) + _ = _
    rw [← ha, ri₀, ha, sub_add_cancel]
  exact ⟨⟨i, r, s, p, fi.degree, gr, gs, fp.degree, ri, rs, he.apply_apply_eq_zero, ps, dec⟩,
    fi, fp⟩

namespace Splitting

variable (t : Splitting A B C)

theorem sequence_exact : Exact t.i t.p := by
  intro v
  constructor
  · intro e
    exact ⟨t.r v, by simpa [e] using t.decompose v⟩
  · rintro ⟨u, rfl⟩
    exact t.pi u

theorem lift_decompose (v : Forms B.V) :
    liftMap t.i (liftMap t.r v) + liftMap t.s (liftMap t.p v) = v := by
  ext <;> simp [liftMap_apply, t.decompose]

theorem lift_ri (v : Forms A.V) : liftMap t.r (liftMap t.i v) = v := by
  ext <;> simp [liftMap_apply, t.ri]

theorem lift_rs (v : Forms C.V) : liftMap t.r (liftMap t.s v) = 0 := by
  ext <;> simp [liftMap_apply, t.rs]

theorem lift_pi (v : Forms A.V) : liftMap t.p (liftMap t.i v) = 0 := by
  ext <;> simp [liftMap_apply, t.pi]

theorem lift_ps (v : Forms C.V) : liftMap t.p (liftMap t.s v) = v := by
  ext <;> simp [liftMap_apply, t.ps]

end Splitting

/-- A closed degree-one morphism with all form components allowed. -/
def ClosedOne (C A : Twist k) (f : Forms C.V →ₗ[k] Forms A.V) : Prop :=
  FormDegree C A 1 f ∧ RightLinear f ∧ ∀ w, A.total (f w) + f (C.total w) = 0

/-- In a graded splitting the two columns of the cone differential are (D_A,0)
and (f,D_C). -/
def RotatedCone (A B C : Twist k) : Prop :=
  ∃ (t : Splitting A B C) (f : Forms C.V →ₗ[k] Forms A.V), ClosedOne C A f ∧
    (∀ v, B.total (liftMap t.i v) = liftMap t.i (A.total v)) ∧
    ∀ w, B.total (liftMap t.s w) = liftMap t.i (f w) + liftMap t.s (C.total w)

theorem RotatedCone.exact (h : RotatedCone A B C) : ShortExact A B C := by
  obtain ⟨t, f, _, left, right⟩ := h
  refine ⟨t.i, t.p, (strict_iff t.gi).mpr left, (strict_iff t.gp).mpr ?_,
    (show LeftInverse t.r t.i from t.ri).injective, t.sequence_exact,
    (show LeftInverse t.p t.s from t.ps).surjective⟩
  intro v
  have e := congrArg (fun u ↦ liftMap t.p (B.total u)) (t.lift_decompose v)
  rwa [map_add, left, right, map_add, map_add, t.lift_pi, t.lift_pi, t.lift_ps,
    zero_add, zero_add] at e

theorem ShortExact.rotatedCone (h : ShortExact A B C) : RotatedCone A B C := by
  obtain ⟨t, hi, hp⟩ := h.splitting
  let f := (liftMap t.r).comp (B.total.comp (liftMap t.s))
  have left := (strict_iff t.gi).mp hi
  have right (w : Forms C.V) :
      B.total (liftMap t.s w) = liftMap t.i (f w) + liftMap t.s (C.total w) := by
    have e := t.lift_decompose (B.total (liftMap t.s w))
    rw [← (strict_iff t.gp).mp hp, t.lift_ps] at e
    exact e.symm
  refine ⟨t, f, ⟨?_, ?_, ?_⟩, left, right⟩
  · intro j v hv
    exact t.gr.preserves_total (B.total_degree _ _ (t.gs.preserves_total hv))
  · intro v a
    have sign : B.formSign (liftMap t.s v) = liftMap t.s (C.formSign v) := by
      simpa using t.gs.lift_sign v
    change liftMap t.r (B.total (liftMap t.s (act v a))) = _
    rw [lift_right, signed_rule, map_add, lift_right, lift_right, sign, t.lift_rs]
    have zero : act (0 : Forms A.V) (d a) = 0 := by ext <;> simp [act]
    rw [zero, add_zero]
    rfl
  · intro w
    have e := congrArg B.total (right w)
    rw [B.total_sq, map_add, left, right, C.total_sq, map_zero, add_zero, ← map_add] at e
    exact (show LeftInverse (liftMap t.r) (liftMap t.i) from t.lift_ri).injective
      (e.symm.trans (map_zero _).symm)

theorem cone_iff (A B C : Twist k) : RotatedCone A B C ↔ ShortExact A B C :=
  ⟨RotatedCone.exact, ShortExact.rotatedCone⟩

/-- The presentation by rotated cone triangles and contractible objects. -/
def coneRelations (k : Type u) [Field k] : Relations (Twist k) where
  sequence := RotatedCone
  null := Contractible

/-- The strict presentation and the full cone presentation have exactly the same relations. -/
theorem cone_relations_eq (k : Type u) [Field k] : coneRelations k = relations k := by
  unfold coneRelations relations
  congr 1
  · funext A B C
    exact propext (cone_iff A B C)
  · funext A
    exact propext (contractible_iff A)

end CohesiveK.Cubic.Twist
