module

public import HolFol.Classical
public import HolFol.Comparison

/-!
# The derived normal complex

Let `p : 𝓔 → 𝓛` be a resolution of the dg module `𝓛` of a foliation, let `j : 𝓛 → 𝓣` be the
inclusion into the dg module of vector fields, and let `𝓠 = 𝓣 / 𝓛`. The derived normal complex is
the cone of `j ∘ p : 𝓔 → 𝓣`. This file contains the algebraic form of Definition
`def:derived-normal-complex` and Proposition `prop:normal-complex-independence`: the derived normal
complex is quasi-isomorphic to `𝓠`, and a comparison from `𝓔` to `𝓔'` over `𝓛` induces a
quasi-isomorphism of the derived normal complexes. We do not treat the structure of a cohesive
module on the cone, and the maps of cones over the polynomial forms on a simplex.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {E : Type*} [AddCommGroup E] [Module k E] [Module A E] [IsScalarTower k A E]
variable {E' : Type*} [AddCommGroup E'] [Module k E'] [Module A E'] [IsScalarTower k A E']
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable {T : Type*} [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- The cone of a homomorphism `f : 𝓔 → 𝓣` of dg modules, with `Cone(f) ^ i = 𝓣 ^ i ⊕ 𝓔 ^ (i + 1)`
and the differential `(t, s x) ↦ (d t + f x, - s (d x))`. For the anchor `f = j ∘ p` of a resolution
this is the derived normal complex. -/
noncomputable def cone {𝓔 : DGModule 𝓐 E} {𝓣 : DGModule 𝓐 T} (f : E →ₗ[A] T)
    (hf : ∀ i, ∀ x ∈ 𝓔.gr i, f x ∈ 𝓣.gr i) (hd : ∀ x, f (𝓔.d x) = 𝓣.d (f x)) :
    DGModule 𝓐 (T × Shift 𝓐 E) where
  gr i := (𝓣.gr i).prod (𝓔.shift.gr i)
  decomposition := prodDecomposition 𝓣.gr 𝓔.shift.gr
  smul_mem ha hx := ⟨𝓣.smul_mem ha hx.1, 𝓔.shift.smul_mem ha hx.2⟩
  d := LinearMap.prod (𝓣.d ∘ₗ LinearMap.fst k T (Shift 𝓐 E) +
      f.restrictScalars k ∘ₗ (shift 𝓐 E).symm.toLinearMap ∘ₗ LinearMap.snd k T (Shift 𝓐 E))
    (𝓔.shift.d ∘ₗ LinearMap.snd k T (Shift 𝓐 E))
  d_mem {i x} hx := by
    obtain ⟨t, x⟩ := x
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    refine ⟨add_mem (𝓣.d_mem hx.1) ?_, 𝓔.shift.d_mem hx.2⟩
    simpa using hf _ _ (𝓔.shift_mem.1 hx.2)
  d_smul {i a} ha x := by
    obtain ⟨t, x⟩ := x
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    refine Prod.ext ?_ (𝓔.shift.d_smul ha _)
    change 𝓣.d (a • t) + f (sg 𝓐.gr 1 a • x) = 𝓐.d a • t + i.negOnePow • a • (𝓣.d t + f x)
    have h : f (i.negOnePow • a • x) = i.negOnePow • a • f x := by
      rw [← LinearMap.coe_restrictScalars k f, map_units_smul, LinearMap.coe_restrictScalars,
        map_smul]
    rw [𝓣.d_smul ha, sg_apply ha, one_mul, smul_assoc, h, smul_add, smul_add, add_assoc]
  d_d x := by
    obtain ⟨t, x⟩ := x
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    refine Prod.ext ?_ (𝓔.shift.d_d _)
    change 𝓣.d (𝓣.d t + f x) + f (-𝓔.d x) = 0
    rw [map_add, 𝓣.d_d, map_neg, hd, zero_add, add_neg_cancel]

section Cone

variable {𝓔 : DGModule 𝓐 E} {𝓔' : DGModule 𝓐 E'} {𝓛 : DGModule 𝓐 L} {𝓣 : DGModule 𝓐 T}
  {𝓠 : DGModule 𝓐 N}

theorem mem_cone {f : E →ₗ[A] T} {hf : ∀ i, ∀ x ∈ 𝓔.gr i, f x ∈ 𝓣.gr i}
    {hd : ∀ x, f (𝓔.d x) = 𝓣.d (f x)} {i : ℤ} {t : T} {x : E} :
    (t, shift 𝓐 E x) ∈ (cone f hf hd).gr i ↔ t ∈ 𝓣.gr i ∧ x ∈ 𝓔.gr (i + 1) :=
  and_congr Iff.rfl 𝓔.shift_mem

theorem cone_d {f : E →ₗ[A] T} {hf : ∀ i, ∀ x ∈ 𝓔.gr i, f x ∈ 𝓣.gr i}
    {hd : ∀ x, f (𝓔.d x) = 𝓣.d (f x)} (t : T) (x : E) :
    (cone f hf hd).d (t, shift 𝓐 E x) = (𝓣.d t + f x, -shift 𝓐 E (𝓔.d x)) := rfl

omit [IsScalarTower k A T] in
theorem IsQuasiIso.comp_mem {p : E →ₗ[A] L} (hp : IsQuasiIso 𝓔 𝓛 (p.restrictScalars k))
    {j : L →ₗ[A] T} (hj : ∀ i, ∀ x ∈ 𝓛.gr i, j x ∈ 𝓣.gr i) (i : ℤ) (x : E) (hx : x ∈ 𝓔.gr i) :
    (j ∘ₗ p) x ∈ 𝓣.gr i :=
  hj i _ (hp.map_mem i x hx)

omit [IsScalarTower k A T] in
theorem IsQuasiIso.comp_d {p : E →ₗ[A] L} (hp : IsQuasiIso 𝓔 𝓛 (p.restrictScalars k))
    {j : L →ₗ[A] T} (hjd : ∀ x, j (𝓛.d x) = 𝓣.d (j x)) (x : E) :
    (j ∘ₗ p) (𝓔.d x) = 𝓣.d ((j ∘ₗ p) x) :=
  (congrArg j (hp.map_d x)).trans (hjd _)

/-- **The derived normal complex represents the normal module** (Proposition
`prop:normal-complex-independence`, first part). Let `p : 𝓔 → 𝓛` be a quasi-isomorphism and let
`0 → 𝓛 → 𝓣 → 𝓠 → 0` be an exact sequence of dg modules with the maps `j` and `q`. Then the map
`(t, s x) ↦ q t` from the cone of `j ∘ p` to `𝓠` is a quasi-isomorphism. -/
theorem isQuasiIso_cone {p : E →ₗ[A] L} (hp : IsQuasiIso 𝓔 𝓛 (p.restrictScalars k)) {j : L →ₗ[A] T}
    (hj : ∀ i, ∀ x ∈ 𝓛.gr i, j x ∈ 𝓣.gr i) (hjd : ∀ x, j (𝓛.d x) = 𝓣.d (j x))
    (hj' : Function.Injective j) {q : T →ₗ[A] N} (hq : ∀ i, ∀ x ∈ 𝓣.gr i, q x ∈ 𝓠.gr i)
    (hqd : ∀ x, q (𝓣.d x) = 𝓠.d (q x)) (hq' : Function.Surjective q)
    (hjq : LinearMap.ker q = LinearMap.range j) :
    IsQuasiIso (cone (j ∘ₗ p) (hp.comp_mem hj) (hp.comp_d hjd)) 𝓠
      (q.restrictScalars k ∘ₗ LinearMap.fst k T (Shift 𝓐 E)) := by
  have hqj : ∀ x, q (j x) = 0 := fun x ↦ LinearMap.mem_ker.1 (hjq ▸ LinearMap.mem_range_self j x)
  have hlift : ∀ i, ∀ t ∈ 𝓣.gr i, q t = 0 → ∃ l ∈ 𝓛.gr i, j l = t := fun i t ht h ↦ by
    obtain ⟨l, rfl⟩ : t ∈ LinearMap.range j := hjq ▸ LinearMap.mem_ker.2 h
    exact ⟨l, mem_gr_of_map_mem hj' hj ht, rfl⟩
  have hpm : ∀ i, ∀ x ∈ 𝓔.gr i, p x ∈ 𝓛.gr i := hp.map_mem
  have hpd : ∀ x, p (𝓔.d x) = 𝓛.d (p x) := hp.map_d
  refine ⟨fun i x hx ↦ hq i _ hx.1, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    rw [cone_d]
    change q (𝓣.d t + j (p x)) = 𝓠.d (q t)
    rw [map_add, hqj, add_zero, hqd]
  · rintro i ⟨t, x⟩ hx hdx n' hn' h
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    obtain ⟨ht, hx⟩ := mem_cone.1 hx
    rw [cone_d, Prod.mk_eq_zero, neg_eq_zero, LinearEquiv.map_eq_zero_iff] at hdx
    obtain ⟨hdt, hdx⟩ := hdx
    rw [LinearMap.comp_apply] at hdt
    obtain ⟨t₁, ht₁, rfl⟩ := exists_mem_gr_of_surjective hq hq' (i - 1) n' hn'
    have hdt₁ : 𝓣.d t₁ ∈ 𝓣.gr i := by simpa using 𝓣.d_mem ht₁
    obtain ⟨l, hl, hl'⟩ := hlift i (t - 𝓣.d t₁) (sub_mem ht hdt₁) (by
      rw [map_sub, hqd, sub_eq_zero]; exact h)
    have hdl : 𝓛.d l = -p x := hj' (by
      rw [hjd, hl', map_sub, 𝓣.d_d, sub_zero, map_neg]; exact eq_neg_of_add_eq_zero_left hdt)
    obtain ⟨x₁, hx₁, rfl⟩ := hp.injective (i + 1) x hx hdx (-l) (by simpa using neg_mem hl) (by
      rw [map_neg, hdl, neg_neg]; rfl)
    rw [add_sub_cancel_right] at hx₁
    obtain ⟨x₂, hx₂, hdx₂, l₂, hl₂, h₂⟩ := hp.surjective i (l + p x₁) (add_mem hl (hpm _ _ hx₁)) (by
      rw [map_add, hdl, hpd, neg_add_cancel])
    replace h₂ : l + p x₁ = p x₂ + 𝓛.d l₂ := h₂
    refine ⟨(t₁ + j l₂, shift 𝓐 E (x₂ - x₁)), mem_cone.2 ⟨add_mem ht₁ (hj _ _ hl₂), ?_⟩, ?_⟩
    · rw [sub_add_cancel]; exact sub_mem hx₂ hx₁
    · rw [cone_d]
      refine Prod.ext ?_ (by simp [hdx₂])
      have h₃ : l = p x₂ + 𝓛.d l₂ - p x₁ := eq_sub_of_add_eq h₂
      have h₄ : t = 𝓣.d t₁ + j l := by rw [hl']; abel
      simp only [h₄, h₃, map_add, map_sub, hjd, LinearMap.comp_apply]
      abel
  · intro i n hn hdn
    obtain ⟨t, ht, rfl⟩ := exists_mem_gr_of_surjective hq hq' i n hn
    obtain ⟨l, hl, hl'⟩ := hlift (i + 1) (𝓣.d t) (𝓣.d_mem ht) (by rw [hqd, hdn])
    obtain ⟨x, hx, hdx, l', hl'', h⟩ := hp.surjective (i + 1) l hl (hj' (by
      rw [hjd, hl', 𝓣.d_d, map_zero]))
    rw [add_sub_cancel_right] at hl''
    replace h : l = p x + 𝓛.d l' := h
    refine ⟨(t - j l', shift 𝓐 E (-x)), mem_cone.2 ⟨sub_mem ht (hj _ _ hl''), neg_mem hx⟩, ?_, 0,
      zero_mem _, ?_⟩
    · rw [cone_d]
      refine Prod.ext ?_ (by simp [hdx])
      simp only [map_sub, map_neg, LinearMap.comp_apply, ← hl', h, map_add, hjd]
      simp
    · simp [hqj]

/-- **Quasi-isomorphisms over `𝓣` induce quasi-isomorphisms of cones.** Let `g : 𝓔 → 𝓣` and
`g' : 𝓔' → 𝓣` be homomorphisms of dg modules, such as `j ∘ p` and `j ∘ p'`, and let `f : 𝓔 → 𝓔'` be
a quasi-isomorphism with `g' ∘ f = g`. Then the map `(t, s x) ↦ (t, s (f x))` from the cone of `g`
to the cone of `g'` is a quasi-isomorphism. -/
theorem isQuasiIso_cone_map {g : E →ₗ[A] T} {hg : ∀ i, ∀ x ∈ 𝓔.gr i, g x ∈ 𝓣.gr i}
    {hgd : ∀ x, g (𝓔.d x) = 𝓣.d (g x)} {g' : E' →ₗ[A] T}
    {hg' : ∀ i, ∀ x ∈ 𝓔'.gr i, g' x ∈ 𝓣.gr i} {hgd' : ∀ x, g' (𝓔'.d x) = 𝓣.d (g' x)}
    {f : E →ₗ[k] E'} (hf : IsQuasiIso 𝓔 𝓔' f) (h : ∀ x, g' (f x) = g x) :
    IsQuasiIso (cone g hg hgd) (cone g' hg' hgd')
      (LinearMap.prodMap .id ((shift 𝓐 E').toLinearMap ∘ₗ f ∘ₗ (shift 𝓐 E).symm.toLinearMap)) := by
  have hφ (t : T) (x : E) : (LinearMap.prodMap (.id : T →ₗ[k] T) ((shift 𝓐 E').toLinearMap ∘ₗ f ∘ₗ
      (shift 𝓐 E).symm.toLinearMap)) (t, shift 𝓐 E x) = (t, shift 𝓐 E' (f x)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i ⟨t, x⟩ hx
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    obtain ⟨ht, hx⟩ := mem_cone.1 hx
    exact mem_cone.2 ⟨ht, hf.map_mem _ _ hx⟩
  · rintro ⟨t, x⟩
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    rw [cone_d, hφ, cone_d, h, ← hf.map_d]
    exact Prod.ext rfl (by simp)
  · rintro i ⟨t, x⟩ hx hdx ⟨t', x'⟩ hx' hxx'
    obtain ⟨x, rfl⟩ := (shift 𝓐 E).surjective x
    obtain ⟨x', rfl⟩ := (shift 𝓐 E').surjective x'
    obtain ⟨ht, hx⟩ := mem_cone.1 hx
    obtain ⟨ht', hx'⟩ := mem_cone.1 hx'
    rw [sub_add_cancel] at hx'
    rw [cone_d, Prod.mk_eq_zero, neg_eq_zero, LinearEquiv.map_eq_zero_iff] at hdx
    obtain ⟨hdt, hdx⟩ := hdx
    rw [hφ, cone_d, Prod.mk.injEq, ← map_neg, (shift 𝓐 E').injective.eq_iff] at hxx'
    obtain ⟨h₁, h₂⟩ := hxx'
    obtain ⟨x₁, hx₁, rfl⟩ := hf.injective (i + 1) x hx hdx (-x') (by simpa using neg_mem hx')
      (by rw [map_neg]; exact h₂)
    rw [add_sub_cancel_right] at hx₁
    obtain ⟨x₂, hx₂, hdx₂, x₃, hx₃, h₃⟩ := hf.surjective i (f x₁ + x')
      (add_mem (hf.map_mem _ _ hx₁) hx') (by rw [map_add, ← hf.map_d, h₂, neg_add_cancel])
    refine ⟨(t' + g' x₃, shift 𝓐 E (x₂ - x₁)), mem_cone.2 ⟨add_mem ht' (hg' _ _ hx₃), ?_⟩, ?_⟩
    · rw [sub_add_cancel]; exact sub_mem hx₂ hx₁
    · rw [cone_d]
      refine Prod.ext ?_ (by simp [hdx₂])
      have h₄ : x' = f x₂ + 𝓔'.d x₃ - f x₁ := eq_sub_of_add_eq' h₃
      simp only [h₁, h₄, map_add, map_sub, hgd', h]
      abel
  · rintro i ⟨t, x'⟩ hx' hdx'
    obtain ⟨x', rfl⟩ := (shift 𝓐 E').surjective x'
    obtain ⟨ht, hx'⟩ := mem_cone.1 hx'
    rw [cone_d, Prod.mk_eq_zero, neg_eq_zero, LinearEquiv.map_eq_zero_iff] at hdx'
    obtain ⟨hdt, hdx'⟩ := hdx'
    obtain ⟨x, hx, hdx, y', hy', rfl⟩ := hf.surjective (i + 1) x' hx' hdx'
    rw [add_sub_cancel_right] at hy'
    refine ⟨(t + g' y', shift 𝓐 E x), mem_cone.2 ⟨add_mem ht (hg' _ _ hy'), hx⟩, ?_,
      (0, shift 𝓐 E' (-y')), mem_cone.2 ⟨zero_mem _, by simpa using neg_mem hy'⟩, ?_⟩
    · rw [cone_d]
      refine Prod.ext ?_ (by simp [hdx])
      rw [map_add, hgd', h] at hdt
      change 𝓣.d (t + g' y') + g x = 0
      rw [← hdt, map_add]
      abel
    · rw [hφ, cone_d]
      refine Prod.ext (by simp) ?_
      change shift 𝓐 E' (f x + 𝓔'.d y') = shift 𝓐 E' (f x) + -shift 𝓐 E' (𝓔'.d (-y'))
      simp

/-- **`L∞`-comparisons induce quasi-isomorphisms of derived normal complexes** (Proposition
`prop:normal-complex-independence`, second part). Let `p : 𝓔 → 𝓛` and `p' : 𝓔' → 𝓛` be
quasi-isomorphisms and let `j : 𝓛 → 𝓣` be a homomorphism of dg modules. Let `F` be an `L∞`-morphism
from `𝓔[1]` to `𝓔'[1]` over `𝓛[1]`, for structures whose unary brackets are the given differentials,
and let `F₁` be its first component. Then the map `(t, x) ↦ (t, F₁ x)` from the cone of `j ∘ p` to
the cone of `j ∘ p'` is a quasi-isomorphism. -/
theorem isQuasiIso_cone_comparison [Algebra ℚ k] {p : E →ₗ[A] L}
    (hp : IsQuasiIso 𝓔 𝓛 (p.restrictScalars k)) {p' : E' →ₗ[A] L}
    (hp' : IsQuasiIso 𝓔' 𝓛 (p'.restrictScalars k)) {j : L →ₗ[A] T}
    (hj : ∀ i, ∀ x ∈ 𝓛.gr i, j x ∈ 𝓣.gr i) (hjd : ∀ x, j (𝓛.d x) = 𝓣.d (j x))
    {s : LInfAlgebroid 𝓔.shift.toGrModule} (hs : ∀ x, s.q (ι 𝓔.shift.gr x) = 𝓔.shift.d x)
    {s' : LInfAlgebroid 𝓔'.shift.toGrModule} (hs' : ∀ x, s'.q (ι 𝓔'.shift.gr x) = 𝓔'.shift.d x)
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid)
    (hF : ∀ c, shiftHom 𝓐 p' (F.F c) = shiftHom 𝓐 p (letter 𝓔.shift.gr c)) :
    IsQuasiIso (cone (j ∘ₗ p) (hp.comp_mem hj) (hp.comp_d hjd))
      (cone (j ∘ₗ p') (hp'.comp_mem hj) (hp'.comp_d hjd))
      (LinearMap.prodMap .id (F.F ∘ₗ ι 𝓔.shift.gr)) := by
  let f : E →ₗ[k] E' := (shift 𝓐 E').symm.toLinearMap ∘ₗ (F.F ∘ₗ ι 𝓔.shift.gr) ∘ₗ
    (shift 𝓐 E).toLinearMap
  have hf (x : E) : shift 𝓐 E' (f x) = F.F (ι 𝓔.shift.gr (shift 𝓐 E x)) :=
    (shift 𝓐 E').apply_symm_apply _
  have hpf (x : E) : p' (f x) = p x := (shift 𝓐 L).injective (by
    have h := hF (ι 𝓔.shift.gr (shift 𝓐 E x))
    rw [letter_ι, ← hf] at h
    exact h)
  have h := isQuasiIso_cone_map (hg := hp.comp_mem hj) (hgd := hp.comp_d hjd)
    (hg' := hp'.comp_mem hj) (hgd' := hp'.comp_d hjd) (f := f)
    (.of_comp hp hp' (fun i x hx ↦ ?_) (fun x ↦ (shift 𝓐 E').injective ?_) hpf)
    fun x ↦ congrArg j (hpf x)
  · convert h using 2
    exact LinearMap.ext fun x ↦ by simp [f]
  · have h := F.isHomog_F (i - 1) _
      (ι_mem_gr (𝓔.shift_mem.2 (by rwa [sub_add_cancel] : x ∈ 𝓔.gr (i - 1 + 1))))
    rw [add_zero, ← hf, 𝓔'.shift_mem, sub_add_cancel] at h
    exact h
  · have h := F.map_d_letter hs hs' (shift 𝓐 E x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, 𝓔.shift_d, map_neg, map_neg, ← hf, ← hf,
      𝓔'.shift_d, neg_inj] at h
    exact h

end Cone

end HolFol
