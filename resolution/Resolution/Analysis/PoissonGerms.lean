module

public import Resolution.Algebra.Poisson
public import Resolution.Analysis.Cotangent
public import Resolution.Analysis.CotangentAlgebroid

/-!
# The Poisson algebra of germs and the isotropy of the cotangent Lie algebroid

A Poisson bivector on an open set `U` of a normed space `X` defines a Poisson bracket on the ring of
the smooth germs at every point `p` of `U` (`PoissonBivector.germPoisson`). Let `X` have finite
dimension, and let `𝔪` be the ideal of the germs that vanish at `p`. The differential at `p`
identifies the Lie algebra of the germs `g ∈ 𝔪` with `{g, h} ∈ 𝔪` for all `h`, modulo `𝔪 ^ 2`, with
the isotropy of the cotangent Lie algebroid at `p`, the kernel of `π♯` in the cotangent space
(`PoissonBivector.exists_cotangentIsotropy_lieEquiv`).

If the bivector vanishes at `p`, then the isotropy is the whole cotangent space with the bracket
`[d_p g, d_p h] = d_p {g, h}` (`PoissonBivector.Isotropy.lie_covector_eq_fderiv`). In terms of germs
it is the quotient `𝔪 / 𝔪 ^ 2` with the bracket that is induced by the Poisson bracket
(`PoissonBivector.germPoisson_bracket_mem_iff` and `PoissonStructure.exists_linearEquiv_cotangent`).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace Resolution.PoissonBivector

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}
  (P : PoissonBivector U) {x : X} {g h : X → ℝ}

/-! ### The Poisson bracket on germs -/

/-- The bracket of two smooth functions is smooth. -/
theorem smoothNear_bivectorBracket (hx : x ∈ U) (hg : SmoothNear g x) (hh : SmoothNear h x) :
    SmoothNear (bivectorBracket P.sharp g h) x :=
  hh.fderiv_apply ((P.smoothNear_sharp hx).clm_apply hg.fderiv)

variable (p : U)

/-- The derivation `{g, ·}` of the ring of smooth germs at `p`. -/
def germHamiltonian (g : SmoothGerm (p : X)) :
    Derivation ℝ (SmoothGerm (p : X)) (SmoothGerm (p : X)) :=
  alongField (Y := fun x ↦ P.sharp x (fderiv ℝ (exists_germAt g).choose x))
    ((P.smoothNear_sharp p.2).clm_apply (exists_germAt g).choose_spec.choose.fderiv)

variable {p} in
/-- On germs of functions, the derivation is given by the bracket of the functions. -/
theorem germHamiltonian_germAt (hg : SmoothNear g (p : X)) (hh : SmoothNear h (p : X)) :
    P.germHamiltonian p (germAt hg) (germAt hh) =
      germAt (P.smoothNear_bivectorBracket p.2 hg hh) := by
  have near := germAt_eq_iff.mp (exists_germAt (germAt hg)).choose_spec.choose_spec
  refine (alongField_germAt _ hh).trans (germAt_eq_iff.mpr ?_)
  filter_upwards [near.fderiv (𝕜 := ℝ)] with x hx
  rw [hx, bivectorBracket]

variable {p} in
/-- The bracket of germs is additive and homogeneous in the first argument. -/
private theorem germHamiltonian_add_smul (r : ℝ) (g h k : SmoothGerm (p : X)) :
    P.germHamiltonian p (g + h) k = P.germHamiltonian p g k + P.germHamiltonian p h k ∧
      P.germHamiltonian p (r • g) k = r • P.germHamiltonian p g k := by
  obtain ⟨g, hg, rfl⟩ := exists_germAt g
  obtain ⟨h, hh, rfl⟩ := exists_germAt h
  obtain ⟨k, hk, rfl⟩ := exists_germAt k
  have add : germAt hg + germAt hh = germAt (hg.add hh) := rfl
  have smul : r • germAt hg = germAt ((SmoothNear.const r).mul hg) := rfl
  rw [add, smul, germHamiltonian_germAt, germHamiltonian_germAt, germHamiltonian_germAt,
    germHamiltonian_germAt]
  refine ⟨(germAt_eq_iff (hg := (P.smoothNear_bivectorBracket p.2 hg hk).add
    (P.smoothNear_bivectorBracket p.2 hh hk))).mpr ?_, (germAt_eq_iff
      (hg := (SmoothNear.const r).mul (P.smoothNear_bivectorBracket p.2 hg hk))).mpr ?_⟩
  · filter_upwards [hg, hh] with x a b
    rw [bivectorBracket, fderiv_fun_add (a.differentiableAt (by simp))
      (b.differentiableAt (by simp)), map_add, map_add]
    rfl
  · filter_upwards [hg] with x a
    rw [bivectorBracket, fderiv_const_mul (a.differentiableAt (by simp)), map_smul, map_smul]
    rfl

/-- **The Poisson algebra of the smooth germs** at the point `p`. -/
def germPoisson : PoissonStructure ℝ (SmoothGerm (p : X)) where
  hamiltonian :=
    { toFun := P.germHamiltonian p
      map_add' := by exact fun g h ↦ Derivation.ext fun k ↦ (P.germHamiltonian_add_smul 0 g h k).1
      map_smul' := by
        exact fun r g ↦ Derivation.ext fun k ↦ (P.germHamiltonian_add_smul r g 0 k).2 }
  self_eq_zero g := by
    obtain ⟨g, hg, rfl⟩ := exists_germAt g
    refine (P.germHamiltonian_germAt hg hg).trans ((germAt_eq_iff (hg := .const 0)).mpr ?_)
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx using P.apply_self x hx _
  jacobi f g h := by
    obtain ⟨f, hf, rfl⟩ := exists_germAt f
    obtain ⟨g, hg, rfl⟩ := exists_germAt g
    obtain ⟨h, hh, rfl⟩ := exists_germAt h
    change P.germHamiltonian p _ (P.germHamiltonian p _ _) + P.germHamiltonian p _
      (P.germHamiltonian p _ _) + P.germHamiltonian p _ (P.germHamiltonian p _ _) = 0
    have pair {g h : X → ℝ} (hg : SmoothNear g (p : X)) (hh : SmoothNear h (p : X)) :=
      P.smoothNear_bivectorBracket p.2 hg hh
    rw [germHamiltonian_germAt _ hg hh, germHamiltonian_germAt _ hh hf,
      germHamiltonian_germAt _ hf hg, germHamiltonian_germAt _ hf (pair hg hh),
      germHamiltonian_germAt _ hg (pair hh hf), germHamiltonian_germAt _ hh (pair hf hg)]
    refine (germAt_eq_iff (hf := ((pair hf (pair hg hh)).add (pair hg (pair hh hf))).add
      (pair hh (pair hf hg))) (hg := .const 0)).mpr ?_
    filter_upwards [U.isOpen.mem_nhds p.2, hf.eventually, hg.eventually, hh.eventually]
      with x hx a b c using P.jacobi x hx f g h a b c

variable {p} in
/-- The bracket of the germs of two functions is the germ of their bracket. -/
theorem germPoisson_germAt (hg : SmoothNear g (p : X)) (hh : SmoothNear h (p : X)) :
    (P.germPoisson p).bracket (germAt hg) (germAt hh) =
      germAt (P.smoothNear_bivectorBracket p.2 hg hh) :=
  P.germHamiltonian_germAt hg hh

/-- All brackets vanish at the point `p` if and only if the bivector vanishes at this point. -/
theorem germPoisson_bracket_mem_iff :
    (∀ g h, (P.germPoisson p).bracket g h ∈ vanishingIdeal (p : X)) ↔ P.sharp p = 0 := by
  constructor
  · intro mem
    refine ContinuousLinearMap.ext fun a ↦
      (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr fun c ↦ ?_
    have h := mem (germAt (.of_contDiff a.contDiff)) (germAt (.of_contDiff c.contDiff))
    rwa [germPoisson_germAt, germAt_mem_vanishingIdeal, bivectorBracket, a.fderiv, c.fderiv] at h
  · intro zero g h
    obtain ⟨g, hg, rfl⟩ := exists_germAt g
    obtain ⟨h, hh, rfl⟩ := exists_germAt h
    rw [germPoisson_germAt, germAt_mem_vanishingIdeal, bivectorBracket, zero, _root_.zero_apply,
      map_zero]

/-! ### The isotropy -/

variable {p} in
/-- The differential at `p` of a germ whose brackets with all germs vanish at `p` is in the kernel
of `π♯`. -/
private theorem sharp_germDifferential {g : SmoothGerm (p : X)}
    (hg : ∀ h, (P.germPoisson p).bracket g h ∈ vanishingIdeal (p : X)) :
    P.sharp p (germDifferential (p : X) g) = 0 := by
  obtain ⟨g, hg', rfl⟩ := exists_germAt g
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr fun c ↦ ?_
  have h := hg (germAt (.of_contDiff c.contDiff))
  rwa [germPoisson_germAt, germAt_mem_vanishingIdeal, bivectorBracket, c.fderiv] at h

/-- **The isotropy of the cotangent Lie algebroid in terms of functions.** Let `𝔪` be the ideal of
the smooth germs at `p` that vanish at `p`. The Lie algebra of the germs `g ∈ 𝔪` such that all
brackets `{g, h}` belong to `𝔪`, modulo `𝔪 ^ 2`, is isomorphic to the isotropy of the cotangent Lie
algebroid at `p`. The isomorphism maps the class of `g` to its differential at `p`. -/
theorem exists_cotangentIsotropy_lieEquiv [FiniteDimensional ℝ X] :
    ∃ e : (P.germPoisson p).CotangentIsotropy (vanishingIdeal (p : X)) ≃ₗ⁅ℝ⁆ P.Isotropy p,
      ∀ g, (e ((P.germPoisson p).isotropyClass _ g)).covector = germDifferential (p : X) g.1 := by
  let f : (P.germPoisson p).isotropySubalgebra (vanishingIdeal (p : X)) →ₗ⁅ℝ⁆ P.Isotropy p :=
    { toFun := fun g ↦ ⟨germDifferential (p : X) g.1, P.sharp_germDifferential g.2.2⟩
      map_add' := fun g h ↦ Isotropy.ext (map_add (germDifferential (p : X)) g.1 h.1)
      map_smul' := fun r g ↦ Isotropy.ext (map_smul (germDifferential (p : X)) r g.1)
      map_lie' := by
        rintro ⟨g, hg⟩ ⟨h, hh⟩
        obtain ⟨g, sg, rfl⟩ := exists_germAt g
        obtain ⟨h, sh, rfl⟩ := exists_germAt h
        exact Isotropy.ext ((congrArg (germDifferential (p : X)) (P.germPoisson_germAt sg sh)).trans
          (Isotropy.lie_covector_eq_fderiv sg sh rfl rfl).symm) }
  have surj : Function.Surjective f := fun u ↦ by
    obtain ⟨g, hg, eq⟩ := exists_germDifferential_eq (p : X) u.covector
    refine ⟨⟨g, hg, fun h ↦ ?_⟩, Isotropy.ext eq⟩
    have zero := u.sharp_covector
    obtain ⟨g, sg, rfl⟩ := exists_germAt g
    obtain ⟨h, sh, rfl⟩ := exists_germAt h
    rw [germDifferential_germAt] at eq
    change (P.germPoisson p).bracket (germAt sg) (germAt sh) ∈ vanishingIdeal (p : X)
    rw [germPoisson_germAt, germAt_mem_vanishingIdeal, bivectorBracket, eq, zero, map_zero]
  obtain ⟨e, he⟩ := PoissonStructure.exists_lieEquiv_of_surjective f surj
    fun g ↦ Subtype.ext_iff.trans (mem_vanishingIdeal_sq_iff g.2.1).symm
  exact ⟨e, fun g ↦ congrArg Isotropy.covector (he g)⟩

end Resolution.PoissonBivector
