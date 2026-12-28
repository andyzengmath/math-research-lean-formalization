module

public import HolFol.Transfer

/-!
# Strictness of the augmentation over an injectively anchored target

Let `𝓜` be an `L∞`-algebroid without higher anchors whose anchor is injective, such as the shifted
dg Lie algebroid of a singular foliation. If `𝓦` is an `L∞`-algebroid without higher anchors whose
anchor is the anchor of `𝓜` composed with `p`, then `p` is a strict morphism. So for a structure on
`𝓦` the condition in Theorem `thm:adapted-independence` that `p` remains strict holds automatically
for such targets. This is Remark `rem:strict-fiber`; for a dg Lie algebroid `𝓜` it is
`HolFol.DGLieAlgebroid.IsShift.isStrictHom_of_injective_anchor`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

omit [IsScalarTower k A W] in
/-- Without higher anchors, the Chevalley–Eilenberg differential of a function has only the
components of arity zero and one. -/
theorem PreLInfAlgebroid.StrictAnchor.Q_apply {𝓦 : GrModule 𝓐 W} {s : PreLInfAlgebroid 𝓦}
    (hs : s.StrictAnchor) (a : A) (c : GSym 𝓦.gr) :
    s.Q a c = counit 𝓦.gr c • 𝓐.d a + s.Q a (ι 𝓦.gr (letter 𝓦.gr c)) := by
  refine LinearMap.congr_fun (f := s.Q a) (g := (counit 𝓦.gr).smulRight (𝓐.d a) +
    s.Q a ∘ₗ ι 𝓦.gr ∘ₗ letter 𝓦.gr) (hom_ext (by simp [s.Q_one]) fun i x _ c _ ↦ ?_) c
  refine LinearMap.congr_fun (f := s.Q a ∘ₗ mulι x) (g := ((counit 𝓦.gr).smulRight (𝓐.d a) +
    s.Q a ∘ₗ ι 𝓦.gr ∘ₗ letter 𝓦.gr) ∘ₗ mulι x) (hom_ext ?_ fun j y _ c _ ↦ ?_) c
  · have h : counit 𝓦.gr (ι 𝓦.gr x) = 0 := by simpa using counit_ι_mul (𝒲 := 𝓦.gr) x 1
    simp [h]
  · simp [counit_ι_mul, letter_ι_mul, hs a x y c]

/-- **Strictness is automatic over an injectively anchored target** (Remark `rem:strict-fiber`). Let
`s` and `t` have no higher anchors, let the anchor of `s` be the anchor of `t` composed with `p`,
and let the anchor of `t` be injective. Then `p` is a strict morphism. -/
theorem IsStrictHom.of_injective_anchor {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M}
    {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} (hs : s.StrictAnchor) (ht : t.StrictAnchor)
    {p : W →ₗ[A] M}
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i)
    (hQ : ∀ a x, s.Q a (ι 𝓦.gr x) = t.Q a (ι 𝓜.gr (p x)))
    (hinj : ∀ y, (∀ a, t.Q a (ι 𝓜.gr y) = 0) → y = 0) : IsStrictHom s t p := by
  have hQ' : ∀ a c, s.Q a c = t.Q a (GSym.map (p.restrictScalars k) hp c) := fun a c ↦ by
    rw [hs.Q_apply, ht.Q_apply, hQ, counit_map, letter_map]; rfl
  refine ⟨hp, fun c ↦ sub_eq_zero.1 (hinj _ fun a ↦ ?_), hQ'⟩
  rw [map_sub, map_sub, sub_eq_zero]
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | @homogeneous i a =>
    have h1 : ins (s.Q a) s.Q c = ins (t.Q a) t.Q (GSym.map (p.restrictScalars k) hp c) :=
      ins_map _ hp .id .id (hQ' a) hQ' c
    have h2 := s.Q_Q a.2 c
    rw [h1, ← t.Q_Q a.2 (GSym.map (p.restrictScalars k) hp c), add_right_inj, hs.Q_apply,
      ht.Q_apply, counit_coder, counit_coder, letter_coder, letter_coder, hQ] at h2
    have h3 := congrArg (i.negOnePow • ·) h2
    simpa [negOnePow_smul_smul, ← two_mul] using h3

end HolFol
