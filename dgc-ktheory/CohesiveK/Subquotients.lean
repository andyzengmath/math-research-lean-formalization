module

public import CohesiveK.Operators

/-!
# Intersecting a composition series with a subrepresentation

Given S ↪ B ↠ T with S simple, and A ↪ B ↠ C, either S lies in A or
S embeds in C. In each case construct both exact rows on the smaller objects.
The auxiliary vector space splittings are used only to construct induced maps.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open Function LinearMap

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {A B C S T : Rep P}

/-- The unique factorization of a horizontal map through a horizontal injection
is horizontal. -/
theorem Hom.lift {i : A.V →ₗ[k] B.V} {f : S.V →ₗ[k] B.V}
    (hi : Hom A B i) (inj : Injective i) (hf : Hom S B f)
    (h : ∀ x, f x ∈ i.range) :
    ∃ g : S.V →ₗ[k] A.V, Hom S A g ∧ ∀ x, i (g x) = f x := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr inj)
  have ri (x) : r (i x) = x := DFunLike.congr_fun hr x
  have eq (x) : i ((r.comp f) x) = f x := by
    obtain ⟨y, hy⟩ := h x
    rw [LinearMap.comp_apply, ← hy, ri]
  refine ⟨_, ?_, eq⟩
  intro a x
  apply inj
  rw [← hi, eq, eq, hf]

/-- Descent along a horizontal surjection. -/
theorem Hom.descend {p : B.V →ₗ[k] C.V} {f : B.V →ₗ[k] T.V}
    (hp : Hom B C p) (surj : Surjective p) (hf : Hom B T f)
    (h : ∀ x, p x = 0 → f x = 0) :
    ∃ g : C.V →ₗ[k] T.V, Hom C T g ∧ ∀ x, g (p x) = f x := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr surj)
  have ps (y) : p (s y) = y := DFunLike.congr_fun hs y
  have eq (x) : (f.comp s) (p x) = f x := by
    have hx := h (s (p x) - x) (by rw [map_sub, ps, sub_self])
    exact sub_eq_zero.mp ((map_sub f _ _).symm.trans hx)
  refine ⟨_, ?_, eq⟩
  intro a y
  obtain ⟨x, rfl⟩ := surj y
  rw [eq, hp, eq, hf]

/-- If the simple subobject lies in A, passing to T replaces A by A/S. -/
private theorem inside {i : S.V →ₗ[k] B.V} {p : B.V →ₗ[k] T.V}
    {j : A.V →ₗ[k] B.V} {q : B.V →ₗ[k] C.V}
    (hi : Hom S B i) (hp : Hom B T p) (inj : Injective i) (he : Exact i p)
    (surj : Surjective p) (hj : Hom A B j) (hq : Hom B C q) (j_inj : Injective j)
    (hex : Exact j q) (q_surj : Surjective q) (hz : q.comp i = 0) :
    ∃ A' : Rep P, ShortExact S A A' ∧ ShortExact A' T C := by
  obtain ⟨f, hf, jf⟩ := hj.lift j_inj hi fun x ↦ (hex _).mp (DFunLike.congr_fun hz x)
  obtain ⟨r, hr, rp⟩ := hp.descend surj hq (by
    intro x hx
    obtain ⟨s, rfl⟩ := (he x).mp hx
    exact DFunLike.congr_fun hz s)
  let g := p.comp j
  have hg : Hom A T g := hp.comp hj
  refine ⟨T.sub g.range hg.range, ⟨f, g.rangeRestrict, hf, ?_, ?_, ?_, ?_⟩,
    g.range.subtype, r, sub_hom hg.range, hr, g.range.subtype_injective, ?_, ?_⟩
  · exact fun a x ↦ Subtype.ext (hg a x)
  · exact fun x y h ↦ inj ((jf x).symm.trans ((congrArg j h).trans (jf y)))
  · intro x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := (he (j x)).mp (congrArg Subtype.val hx)
      exact ⟨s, j_inj ((jf s).trans hs)⟩
    · rintro ⟨s, rfl⟩
      apply Subtype.ext
      change p (j (f s)) = 0
      rw [jf, he.apply_apply_eq_zero]
  · exact LinearMap.range_eq_top.mp (range_rangeRestrict _)
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    rw [rp, hex x]
    change x ∈ Set.range j ↔ p x ∈ g.range.subtype.range
    rw [Submodule.range_subtype]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      change p (j a) = p x at ha
      have : q (j a) = q x := by rw [← rp, ha, rp]
      exact (hex x).mp (this.symm.trans (hex.apply_apply_eq_zero a))
  · intro c
    obtain ⟨x, rfl⟩ := q_surj c
    exact ⟨p x, rp x⟩

/-- If S embeds in C, passing to T replaces C by C/S. -/
private theorem outside {i : S.V →ₗ[k] B.V} {p : B.V →ₗ[k] T.V}
    {j : A.V →ₗ[k] B.V} {q : B.V →ₗ[k] C.V}
    (hi : Hom S B i) (hp : Hom B T p) (he : Exact i p) (surj : Surjective p)
    (hj : Hom A B j) (hq : Hom B C q) (j_inj : Injective j)
    (hex : Exact j q) (q_surj : Surjective q) (inj : Injective (q.comp i)) :
    ∃ C' : Rep P, ShortExact S C C' ∧ ShortExact A T C' := by
  have hf := hq.comp hi
  have ses := hf.quotient_exact inj
  let U := (q.comp i).range
  have zero (s) : U.mkQ (q (i s)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, rfl⟩
  obtain ⟨r, hr, rp⟩ := hp.descend surj ((factor_hom hf.range).comp hq) (by
    intro x hx
    obtain ⟨s, rfl⟩ := (he x).mp hx
    exact zero s)
  refine ⟨_, ses, p.comp j, r, hp.comp hj, hr, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := (he (j x)).mp hx
    have h : (q.comp i) s = 0 := (congrArg q hs).trans (hex.apply_apply_eq_zero x)
    have : s = 0 := inj (h.trans (map_zero _).symm)
    rw [this, map_zero] at hs
    exact j_inj (hs.symm.trans (map_zero _).symm)
  · intro y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := surj y
      rw [rp] at hy
      obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero U).mp hy
      have h : q (x - i s) = 0 := by rw [map_sub, ← show q (i s) = q x from hs, sub_self]
      obtain ⟨a, ha⟩ := (hex _).mp h
      exact ⟨a, by rw [LinearMap.comp_apply, ha, map_sub, he.apply_apply_eq_zero, sub_zero]⟩
    · rintro ⟨a, rfl⟩
      rw [LinearMap.comp_apply, rp, LinearMap.comp_apply, hex.apply_apply_eq_zero, map_zero]
  · intro z
    obtain ⟨c, rfl⟩ := U.mkQ_surjective z
    obtain ⟨x, rfl⟩ := q_surj c
    exact ⟨p x, rp x⟩

/-- Remove the first simple factor from exactly one side of an exact sequence. -/
theorem ShortExact.remove_simple (h : ShortExact A B C) (hs : S.Simple)
    (ht : ShortExact S B T) :
    (∃ A' : Rep P, ShortExact S A A' ∧ ShortExact A' T C) ∨
    (∃ C' : Rep P, ShortExact S C C' ∧ ShortExact A T C') := by
  obtain ⟨i, p, hi, hp, inj, he, surj⟩ := ht
  obtain ⟨j, q, hj, hq, j_inj, hex, q_surj⟩ := h
  rcases hs.injective_or_zero (hq.comp hi) with hinj | hz
  · exact Or.inr (outside hi hp he surj hj hq j_inj hex q_surj hinj)
  · exact Or.inl (inside hi hp inj he surj hj hq j_inj hex q_surj hz)

end CohesiveK.Rep
