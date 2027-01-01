module

public import GlobalResolutions.CohesiveCylinder
import GlobalResolutions.QuasiIsoCriteria

/-!
# The values at the end points of a cylinder

Let `𝓒` be a cylinder on a commutative dg algebra `𝓑` with the functions `f : A → B`, and let
`ev i : 𝓒 → 𝓑` be the value at the end point `i`. We show that for pointed cohesive modules `P` and
`P'` over `𝓒` the extension of scalars

  `(ev i)_* : Hom (P, P') → Hom ((ev i)_* P, (ev i)_* P')`

is a quasi-isomorphism (`CohesiveModule.IsPointed.quasiIso_mapHom_ev`).

* It is surjective, because a right linear map over `𝓑` is the value of a constant family
  (`GradedProjective.Hom.map_ev_const`).
* Let `θ` be a closed morphism in the part `F^r Hom` of the filtration which vanishes at the end
  point `i`. By the contraction formula `θ - d (K θ)` is a closed morphism in `F^(r+1) Hom` which
  vanishes at this end point. Since the filtration has finite length, we obtain after finitely many
  steps a morphism `κ ∈ F^r Hom` with `d κ = θ` which vanishes at the end point `i`
  (`CohesiveModule.IsPointed.exists_dHom_eq`). So the kernel of `(ev i)_*` is acyclic.
-/

@[expose] public section

noncomputable section

open CategoryTheory HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v v₁ v₂ w

variable {A : Type u} [CommRing A] [Algebra ℝ A]

/-- A right linear map over `𝓑` is the value of its constant family at both end points. -/
theorem GradedProjective.Hom.map_ev_const {B : Type v₁} [Ring B] [Algebra ℝ B] {C : Type v₂}
    [Ring C] [Algebra ℝ C] {𝓑 : Cdga ℝ B} {𝓒 : Cdga ℝ C} {f : 𝓑.Functions A}
    (Z : Cdga.Cylinder f 𝓒) {V W : GradedProjective.{u, w} A} (i : Fin 2) {m : ℤ}
    (F : V.Hom W f m) :
    map (Z.ev i) (Z.ev_isOver i) (map Z.const Z.const_isOver F) = F := by
  rw [map_map _ _ _ _ ((Z.ev_isOver i).comp Z.const_isOver)]
  exact (eq_map _ _ _ _ fun x => (push_eq_self W.right _ (Z.ev_const i) _).symm).symm

namespace CohesiveModule.IsPointed

open GradedProjective

section Exact

variable {B : Type v₁} [Ring B] [Algebra ℝ B] {C : Type v₂} [Ring C] [Algebra ℝ C] {𝓑 : Cdga ℝ B}
  {𝓒 : Cdga ℝ C} {f : 𝓑.Functions A} {Z : Cdga.Cylinder f 𝓒}
  {P P' : CohesiveModule.{u, v₂, w} Z.functions}
  {δ : P.carrier →ₗ[A] P.carrier} {δ' : P'.carrier →ₗ[A] P'.carrier}

/-- If a closed morphism `θ ∈ F^r Hom` between pointed modules vanishes at the end point `i`, then
the difference between `θ` and `d (K θ)` belongs to `F^(r+1) Hom`. -/
theorem sub_dHom_homContr_mem (hP : P.IsPointed Z δ) (hP' : P'.IsPointed Z δ') (i : Fin 2)
    {l m n : ℤ} (h : l + 1 = m) (h' : m + 1 = n) {r : ℕ} {θ : P.Hom P' m}
    (hθ : θ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective m r)
    (hd : P.dHom P' h' θ = 0) (h0 : Hom.map (Z.ev i) (Z.ev_isOver i) θ = 0) :
    θ - P.dHom P' h (Z.homContr i h θ) ∈
      Z.homFil P.toGradedProjective P'.toGradedProjective m (r + 1) := by
  have h1 := hP.homContr_homotopy hP' i h h' hθ
  have h2 : Z.homContr i h' (0 : P.Hom P' n) = 0 := Hom.ext_tmul_one fun x => by
    rw [Z.homContr_tmul_one]
    exact map_zero _
  rw [hd, h0, map_zero, add_zero, h2, add_zero] at h1
  intro x
  have h3 := neg_mem (h1 x)
  rwa [Hom.sub_apply, neg_sub] at h3

/-- Let `θ ∈ F^r Hom` be a closed morphism between pointed modules which vanishes at the end point
`i`. Then `θ = d κ` for a morphism `κ ∈ F^r Hom` which vanishes at the end point `i`. -/
theorem exists_dHom_eq (hP : P.IsPointed Z δ) (hP' : P'.IsPointed Z δ') (i : Fin 2)
    {l m n : ℤ} (h : l + 1 = m) (h' : m + 1 = n) {r : ℕ} {θ : P.Hom P' m}
    (hθ : θ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective m r)
    (hd : P.dHom P' h' θ = 0) (h0 : Hom.map (Z.ev i) (Z.ev_isOver i) θ = 0) :
    ∃ κ : P.Hom P' l, κ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective l r ∧
      Hom.map (Z.ev i) (Z.ev_isOver i) κ = 0 ∧ P.dHom P' h κ = θ := by
  obtain ⟨R, hR⟩ := Z.exists_homFil_eq_bot P.toGradedProjective P'.toGradedProjective m
  suffices H : ∀ (s r : ℕ) (θ : P.Hom P' m), R ≤ r + s →
      θ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective m r → P.dHom P' h' θ = 0 →
      Hom.map (Z.ev i) (Z.ev_isOver i) θ = 0 →
      ∃ κ : P.Hom P' l, κ ∈ Z.homFil P.toGradedProjective P'.toGradedProjective l r ∧
        Hom.map (Z.ev i) (Z.ev_isOver i) κ = 0 ∧ P.dHom P' h κ = θ from
    H R r θ (Nat.le_add_left R r) hθ hd h0
  intro s
  induction s with
  | zero =>
    intro r θ hr hθ _ _
    have h1 := Z.homFil_anti hr hθ
    rw [hR, Submodule.mem_bot] at h1
    exact ⟨0, zero_mem _, map_zero _, by rw [h1, map_zero]⟩
  | succ s ih =>
    intro r θ hr hθ hd h0
    obtain ⟨κ, hκ, hκ0, hκd⟩ := ih (r + 1) (θ - P.dHom P' h (Z.homContr i h θ)) (by omega)
      (hP.sub_dHom_homContr_mem hP' i h h' hθ hd h0)
      (by rw [dHom_sub, hd, dHom_dHom]; exact sub_self (0 : P.Hom P' n))
      (by
        rw [Hom.map_sub, h0, map_dHom, Z.map_homContr, map_zero]
        exact sub_self (0 : P.toGradedProjective.Hom P'.toGradedProjective f m))
    refine ⟨κ + Z.homContr i h θ, add_mem (Z.homFil_anti r.le_succ hκ)
      (Z.homContr_mem_homFil i h hθ), by rw [map_add, hκ0, Z.map_homContr, add_zero], ?_⟩
    rw [map_add, hκd]
    exact sub_add_cancel θ _

end Exact

/-- For pointed cohesive modules `P` and `P'` over a cylinder the value at an end point is a
quasi-isomorphism from the complex of the morphisms from `P` to `P'` to the complex of the morphisms
between the values of `P` and `P'` at this end point. -/
theorem quasiIso_mapHom_ev {B C : Type v} [Ring B] [Algebra ℝ B] [Ring C] [Algebra ℝ C]
    {𝓑 : Cdga ℝ B} {𝓒 : Cdga ℝ C} {f : 𝓑.Functions A} {Z : Cdga.Cylinder f 𝓒}
    {P P' : CohesiveModule.{u, v, w} Z.functions} {δ : P.carrier →ₗ[A] P.carrier}
    {δ' : P'.carrier →ₗ[A] P'.carrier} (hP : P.IsPointed Z δ) (hP' : P'.IsPointed Z δ')
    (i : Fin 2) : QuasiIso (mapHom (Z.ev i) (Z.ev_isOver i) P P') := by
  refine quasiIso_of_surjective _ (fun m F => ⟨Hom.map Z.const Z.const_isOver F, ?_⟩)
    fun l m n h h' θ hd h0 => ?_
  · exact Hom.map_ev_const Z i F
  · rw [homComplex_d_apply h'] at hd
    obtain ⟨κ, _, hκ0, hκd⟩ := hP.exists_dHom_eq hP' i h h' (r := 0) (θ := θ)
      (by rw [Z.homFil_zero]; trivial) hd h0
    exact ⟨κ, hκ0, (homComplex_d_apply h κ).trans hκd⟩

end CohesiveModule.IsPointed

end GlobalResolutions
