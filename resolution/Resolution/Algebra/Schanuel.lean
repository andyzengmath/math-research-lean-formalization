module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Change of the generators in a finite free resolution

Let `R` be a commutative local ring, and let `M` be a module with a resolution of length `m` by
finitely generated free modules. Then the kernel of every surjection from a finitely generated free
module onto `M` has such a resolution of length at most `max (m - 1) 0`. This is Lemma 2.2 of the
paper for modules over a local ring. For sheaves of modules it applies to the stalks at one point,
but it does not give a resolution on a neighborhood of this point. The latter is proved in
`Stalks/SheafOfModules.lean` for sheaves of modules and in `Perfection/Syzygies.lean` for matrices
of smooth functions. The result is a form of Schanuel's lemma. For projective modules instead of
free modules the ring need not be local.

Let `P₁ → P₀ → M → 0` be the end of the given resolution. The surjection `q : F₀ → M` lifts to a map
`a : F₀ → P₀`. The map `(x, y) ↦ ∂ x + a y` from `P₁ × F₀` to `P₀` is surjective, and hence its
kernel `L` is projective. The projection to `F₀` maps `L` onto the kernel of `q`, and its kernel is
that of `P₁ → P₀`. So `L` replaces `P₁` and `P₀`.

Resolutions of a given length are defined in Mathlib: `ObjectProperty.hasFiniteResolutionOfLength`.
Their modules can be zero. So "of length `m`" means "of length at most `m`".
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Resolution

/-- The finitely generated projective modules over `R`. -/
def isFiniteProjective (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun N ↦ Module.Finite R N ∧ Module.Projective R N

/-- The finitely generated free modules over `R`. -/
def isFiniteFree (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun N ↦ Module.Finite R N ∧ Module.Free R N

variable {R : Type u} [CommRing R]

/-- Over a local ring the finitely generated projective modules are the finitely generated free
modules. -/
theorem isFiniteProjective_eq_isFiniteFree [IsLocalRing R] :
    isFiniteProjective.{u, v} R = isFiniteFree R := by
  ext N
  refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  exact Module.free_of_flat_of_isLocalRing

/-- The kernel of a surjection from a finitely generated projective module onto a projective module
is finitely generated and projective. -/
theorem isFiniteProjective_ker {P₁ P₀ : Type v} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₀]
    [Module R P₀] [Module.Finite R P₁] [Module.Projective R P₁] [Module.Projective R P₀]
    {d : P₁ →ₗ[R] P₀} (surj : Function.Surjective d) :
    isFiniteProjective R (ModuleCat.of R (LinearMap.ker d)) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d .id surj
  let π : P₁ →ₗ[R] LinearMap.ker d := (LinearMap.id - s ∘ₗ d).codRestrict _ fun x ↦ by
    simp [← LinearMap.comp_apply d s, hs]
  have split : π ∘ₗ (LinearMap.ker d).subtype = .id := by
    ext x
    simp [π]
  exact ⟨.of_surjective π fun x ↦ ⟨x, LinearMap.congr_fun split x⟩, .of_split _ π split⟩

/-- **The splitting.** Let `0 → N → P₁ → P₀ → M → 0` be exact, and let `q` be a surjection from `F₀`
onto `M`, where `P₁` and `F₀` are finitely generated and projective and `P₀` is projective. Then
there is an exact sequence `0 → N → L → ker q → 0` with a finitely generated projective module
`L`. -/
private theorem schanuel_exists_cover {N P₁ P₀ F₀ M : Type v} [AddCommGroup N] [Module R N]
    [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
    [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀]
    [AddCommGroup F₀] [Module R F₀] [Module.Finite R F₀] [Module.Projective R F₀]
    [AddCommGroup M] [Module R M] {f : N →ₗ[R] P₁} {d : P₁ →ₗ[R] P₀} {ε : P₀ →ₗ[R] M}
    (inj : Function.Injective f) (ex₁ : Function.Exact f d) (ex₀ : Function.Exact d ε)
    (hε : Function.Surjective ε) {q : F₀ →ₗ[R] M} (hq : Function.Surjective q) :
    ∃ (L : ModuleCat.{v} R) (g : N →ₗ[R] L) (π : L →ₗ[R] LinearMap.ker q),
      isFiniteProjective R L ∧ Function.Injective g ∧ Function.Exact g π ∧
        Function.Surjective π := by
  obtain ⟨a, ha⟩ := Module.projective_lifting_property ε q hε
  have lift (y : F₀) : ε (a y) = q y := LinearMap.congr_fun ha y
  have surj : Function.Surjective (d.coprod a) := fun z ↦ by
    obtain ⟨y, hy⟩ := hq (ε z)
    obtain ⟨x, hx⟩ := (ex₀ (z - a y)).mp (by rw [map_sub, lift, hy, sub_self])
    exact ⟨(x, y), by simp [hx]⟩
  let g : N →ₗ[R] LinearMap.ker (d.coprod a) :=
    (LinearMap.inl R P₁ F₀ ∘ₗ f).codRestrict _ fun z ↦ by simp [ex₁.apply_apply_eq_zero]
  let π : LinearMap.ker (d.coprod a) →ₗ[R] LinearMap.ker q :=
    (LinearMap.snd R P₁ F₀ ∘ₗ Submodule.subtype _).codRestrict _ fun ⟨(x, y), h⟩ ↦ by
      have : ε (d x + a y) = 0 := (congrArg ε h).trans (map_zero ε)
      simpa [ex₀.apply_apply_eq_zero, lift] using this
  refine ⟨ModuleCat.of R (LinearMap.ker (d.coprod a)), g, π, isFiniteProjective_ker surj,
    fun z z' h ↦ inj (congrArg (fun v ↦ v.1.1) h), fun v ↦ ⟨fun h ↦ ?_, ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨⟨x, y⟩, mem⟩ := v
    obtain rfl : y = 0 := congrArg Subtype.val h
    obtain ⟨z, rfl⟩ := (ex₁ x).mp (by simpa using mem)
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    rfl
  · obtain ⟨x, hx⟩ := (ex₀ (a y)).mp ((lift y).trans y.2)
    exact ⟨⟨(-x, y), by simp [hx]⟩, rfl⟩

/-- Let `0 → K → P₀ → M → 0` be exact, where `P₀` is projective and `K` has a resolution of length
`n` by finitely generated projective modules. Then the kernel of every surjection from a finitely
generated projective module onto `M` has a resolution of length `n` by finitely generated projective
modules. -/
private theorem schanuel_ker_of_exact {P₀ F₀ M : Type v} {n : ℕ} {K : ModuleCat.{v} R}
    (h : (isFiniteProjective R).hasFiniteResolutionOfLength n K)
    [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀]
    [AddCommGroup F₀] [Module R F₀] [Module.Finite R F₀] [Module.Projective R F₀]
    [AddCommGroup M] [Module R M] {i : K →ₗ[R] P₀} {ε : P₀ →ₗ[R] M}
    (inj : Function.Injective i) (ex : Function.Exact i ε) (hε : Function.Surjective ε)
    {q : F₀ →ₗ[R] M} (hq : Function.Surjective q) :
    (isFiniteProjective R).hasFiniteResolutionOfLength n (ModuleCat.of R (LinearMap.ker q)) := by
  cases h with
  | zero _ h =>
    obtain ⟨_, _⟩ := h
    obtain ⟨L, g, π, ⟨_, _⟩, -, exact, surj⟩ := schanuel_exists_cover (N := PUnit) (f := 0)
      (Function.injective_of_subsingleton _) ((LinearMap.exact_zero_iff_injective _ i).mpr inj) ex
      hε hq
    let e : L ≃ₗ[R] LinearMap.ker q := .ofBijective π ⟨(injective_iff_map_eq_zero π).mpr
      fun v hv ↦ by
        obtain ⟨z, rfl⟩ := (exact v).mp hv
        rw [Subsingleton.elim z 0, map_zero], surj⟩
    exact .zero _ ⟨.equiv e, .of_equiv' e⟩
  | succ S n hS h₂ h₁ =>
    obtain ⟨_, _⟩ := h₂
    have surj := hS.moduleCat_surjective_g
    have exS := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    obtain ⟨L, g, π, hL, injL, exL, surjL⟩ := schanuel_exists_cover (f := S.f.hom)
      (d := i ∘ₗ S.g.hom) hS.moduleCat_injective_f
      ((Function.Injective.comp_exact_iff_exact inj).mpr exS)
      ((Function.Surjective.comp_exact_iff_exact surj).mpr ex) hε hq
    exact .succ (ModuleCat.shortComplexOfCompEqZero g π exL.linearMap_comp_eq_zero) n
      (ModuleCat.shortComplex_shortExact _ exL injL surjL) hL h₁

section Kernel

variable {F₀ M : Type v} [AddCommGroup F₀] [Module R F₀] [AddCommGroup M] [Module R M]
  {q : F₀ →ₗ[R] M}

/-- **Kernels of surjections, projective modules.** Let `0 → P_m → ⋯ → P_0 → M → 0` be exact, where
the modules `P_i` are finitely generated and projective, and let `q` be a surjection from a finitely
generated projective module onto `M`. Then the kernel of `q` has a resolution of length
`max (m - 1) 0` by finitely generated projective modules. The subtraction in the statement is that
of natural numbers. -/
theorem isFiniteProjective_hasFiniteResolutionOfLength_ker [Module.Finite R F₀]
    [Module.Projective R F₀] {m : ℕ}
    (h : (isFiniteProjective R).hasFiniteResolutionOfLength m (ModuleCat.of R M))
    (hq : Function.Surjective q) :
    (isFiniteProjective R).hasFiniteResolutionOfLength (m - 1)
      (ModuleCat.of R (LinearMap.ker q)) := by
  generalize eq : ModuleCat.of R M = M' at h
  cases h with
  | zero _ h =>
    subst eq
    have := h.2
    exact .zero _ (isFiniteProjective_ker hq)
  | succ S n hS h₂ h₁ =>
    obtain ⟨_, _, _⟩ := S
    subst eq
    have := h₂.2
    exact schanuel_ker_of_exact h₁ hS.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
      hS.moduleCat_surjective_g hq

/-- **Kernels of surjections** (Lemma 2.2 of the paper for modules over a local ring). Let `R` be
local, let `0 → P_m → ⋯ → P_0 → M → 0` be exact, where the modules `P_i` are finitely generated and
free, and let `q` be a surjection from a finitely generated free module onto `M`. Then the kernel of
`q` has a resolution of length `max (m - 1) 0` by finitely generated free modules. Together with `q`
it is a resolution of `M` of length `max m 1`. The subtraction in the statement is that of natural
numbers. -/
theorem isFiniteFree_hasFiniteResolutionOfLength_ker [IsLocalRing R] [Module.Finite R F₀]
    [Module.Free R F₀] {m : ℕ}
    (h : (isFiniteFree R).hasFiniteResolutionOfLength m (ModuleCat.of R M))
    (hq : Function.Surjective q) :
    (isFiniteFree R).hasFiniteResolutionOfLength (m - 1) (ModuleCat.of R (LinearMap.ker q)) := by
  rw [← isFiniteProjective_eq_isFiniteFree] at h ⊢
  exact isFiniteProjective_hasFiniteResolutionOfLength_ker h hq

/-- The kernel of a surjection between finitely generated free modules over a local ring is finitely
generated and free. This is the case `m = 0` of Lemma 2.2 of the paper for modules over a local
ring. -/
theorem finite_and_free_ker [IsLocalRing R] [Module.Finite R F₀] [Module.Free R F₀]
    [Module.Free R M] (hq : Function.Surjective q) :
    Module.Finite R (LinearMap.ker q) ∧ Module.Free R (LinearMap.ker q) := by
  obtain ⟨_, _⟩ := isFiniteProjective_ker hq
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

end Kernel

end Resolution
