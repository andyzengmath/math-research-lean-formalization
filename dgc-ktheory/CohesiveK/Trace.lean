module

public import CohesiveK.Twist
public import Mathlib.LinearAlgebra.Trace

/-!
# Signed trace invariants of bounded twists

The traces of S and SX vanish on acyclic coefficients. Indeed δ identifies the quotient
by its kernel with that kernel, reversing the sign of either operator. Exact additivity
then gives two invariants on the actual relation quotient, without assuming integrality.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B C : Twist k}

/-- Trace is additive across any short exact sequence of intertwined endomorphisms.
The chosen section of the projection need not intertwine the operators. -/
theorem trace_exact {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] [FiniteDimensional k U] [FiniteDimensional k V]
    [FiniteDimensional k W] {i : U →ₗ[k] V} {p : V →ₗ[k] W} (hi : Injective i)
    (he : Exact i p) (hp : Surjective p) (a : Module.End k U) (b : Module.End k V)
    (c : Module.End k W) (ha : ∀ x, b (i x) = i (a x)) (hc : ∀ y, c (p y) = p (b y)) :
    trace k V b = trace k U a + trace k W c := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have ri (x : U) : r (i x) = x := DFunLike.congr_fun hr x
  have ps (z : W) : p (s z) = z := DFunLike.congr_fun hs z
  let l := r.comp (LinearMap.id - s.comp p)
  have li (x : U) : l (i x) = x := by simp [l, he.apply_apply_eq_zero, ri]
  have decomp (v : V) : i (l v) + s (p v) = v := by
    obtain ⟨x, hx⟩ := (he (v - s (p v))).mp (by simp [ps])
    change i (r (v - s (p v))) + _ = _
    rw [← hx, ri, hx, sub_add_cancel]
  have cut : b = (b.comp i).comp l + (b.comp s).comp p := by
    apply LinearMap.ext
    intro v
    change b v = b (i (l v)) + b (s (p v))
    rw [← map_add, decomp]
  have first : l.comp (b.comp i) = a := LinearMap.ext fun x ↦ by simp [ha, li]
  have last : p.comp (b.comp s) = c := LinearMap.ext fun z ↦ by simp [← hc, ps]
  rw [cut, map_add, trace_comp_comm' l (b.comp i), trace_comp_comm' p (b.comp s), first, last]

/-- Cancellation for an operator anticommuting with an acyclic differential. -/
theorem Acyclic.trace_zero (h : A.Acyclic) (f : Module.End k A.V)
    (hf : ∀ v, A.δ (f v) = -f (A.δ v)) : trace k A.V f = 0 := by
  let p : A.V →ₗ[k] A.δ.ker := A.δ.codRestrict _ fun v ↦ A.δ_sq v
  let g : Module.End k A.δ.ker := f.restrict fun v hv ↦ by
    rw [mem_ker, hf, mem_ker.mp hv, map_zero, neg_zero]
  have ex : Exact A.δ.ker.subtype p := by
    intro v
    change (⟨A.δ v, _⟩ : A.δ.ker) = 0 ↔ _
    rw [Subtype.ext_iff]
    exact exact_subtype_ker_map A.δ v
  have surj : Surjective p := by
    intro z
    obtain ⟨v, hv⟩ := h z.val z.property
    exact ⟨v, Subtype.ext hv⟩
  have anti (v : A.V) : (-g) (p v) = p (f v) := Subtype.ext (hf v).symm
  rw [trace_exact A.δ.ker.subtype_injective ex surj g f (-g) (fun _ ↦ rfl) anti,
    map_neg, add_neg_cancel]

/-- Trace of the total sign and of the sign times the normalized one-form component. -/
def character (A : Twist k) : k × k :=
  (trace k A.V A.sign, trace k A.V (A.sign.comp A.X))

theorem ShortExact.character_add (h : ShortExact A B C) :
    B.character = A.character + C.character := by
  obtain ⟨i, p, fi, fp, hi, he, hp⟩ := h
  apply Prod.ext
  · exact trace_exact hi he hp _ _ _ fi.sign fp.sign
  · exact trace_exact hi he hp (A.sign.comp A.X) (B.sign.comp B.X) (C.sign.comp C.X)
      (fun v ↦ by simp [fi.X, fi.sign]) (fun w ↦ by simp [fp.X, fp.sign])

theorem Acyclic.character_zero (h : A.Acyclic) : A.character = 0 := by
  have e (v : A.V) : A.δ (A.sign v) = -A.sign (A.δ v) := by rw [sign_δ, neg_neg]
  exact Prod.ext (h.trace_zero _ e)
    (h.trace_zero (A.sign.comp A.X) fun v ↦ by simp [e, A.horizontal])

/-- The signed traces descend to K₀. -/
def detect (k : Type u) [Field k] : K₀ k →+ k × k :=
  (relations k).descend character
    (fun _ _ _ h ↦ ShortExact.character_add h) (fun _ h ↦ Acyclic.character_zero h)

@[simp] theorem detect_cls (A : Twist k) : detect k (cls A) = A.character :=
  (relations k).descend_cls _ _ _ A

end CohesiveK.Cubic.Twist
