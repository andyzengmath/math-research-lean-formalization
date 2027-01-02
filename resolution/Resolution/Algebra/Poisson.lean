module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.LinearCombination

/-!
# Poisson brackets and the isotropy of the cotangent Lie algebroid

A Poisson bracket on a commutative algebra `R` is a Lie bracket for which every `{g, ·}` is a
derivation. The cotangent Lie algebroid of a Poisson manifold has the anchor `dg ↦ {g, ·}` and the
bracket `[dg, dh] = d{g, h}`. Its isotropy at a point `p` is the kernel of the anchor at `p`. Hence
it consists of the differentials at `p` of the functions `g` such that `g` and all brackets `{g, h}`
vanish at `p`, and the differential at `p` of such a function is zero if and only if the function
belongs to the square of the ideal `𝔪` of the functions that vanish at `p`.

* `PoissonStructure` is a Poisson bracket on a commutative algebra, and `PoissonStructure.Functions`
  is the algebra with this bracket as a Lie algebra.
* `PoissonStructure.isotropySubalgebra` is the Lie algebra of the elements `g` of an ideal `I` such
  that all brackets `{g, h}` belong to `I`, and `PoissonStructure.CotangentIsotropy` is its quotient
  by `I ^ 2`. For the ideal of a point this is the isotropy of the cotangent Lie algebroid.
* If all brackets belong to `I`, then the isotropy is `I / I ^ 2` with the bracket that is induced
  by the Poisson bracket (`PoissonStructure.exists_linearEquiv_cotangent`). For the ideal of a point
  this is the case where the bivector vanishes at the point.
* For a Poisson bivector on an open set of a finite-dimensional space, the quotient is isomorphic to
  the kernel of the anchor of the cotangent Lie algebroid at the point
  (`PoissonBivector.exists_cotangentIsotropy_lieEquiv`).
* `AbelianLie M` is the module `M` with the bracket zero.
-/

@[expose] public section

noncomputable section

namespace Resolution

/-! ### Poisson brackets -/

/-- A Poisson bracket on a commutative algebra `R`. It is given by the derivations `{g, ·}`, which
depend linearly on `g`. -/
@[ext]
structure PoissonStructure (𝕜 R : Type) [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] where
  /-- The Hamiltonian derivation `{g, ·}` of `g`. -/
  hamiltonian : R →ₗ[𝕜] Derivation 𝕜 R R
  /-- The bracket is alternating. -/
  self_eq_zero : ∀ g, hamiltonian g g = 0
  /-- The Jacobi identity `{g, {h, k}} + {h, {k, g}} + {k, {g, h}} = 0`. -/
  jacobi : ∀ g h k, hamiltonian g (hamiltonian h k) + hamiltonian h (hamiltonian k g) +
    hamiltonian k (hamiltonian g h) = 0

namespace PoissonStructure

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] (P : PoissonStructure 𝕜 R)

/-- The Poisson bracket `{g, h}`. -/
def bracket (g h : R) : R := P.hamiltonian g h

theorem bracket_add_left (g h k : R) : P.bracket (g + h) k = P.bracket g k + P.bracket h k := by
  rw [bracket, map_add, _root_.add_apply]
  rfl

theorem bracket_zero_left (h : R) : P.bracket 0 h = 0 := by
  rw [bracket, map_zero, _root_.zero_apply]

theorem bracket_smul_left (t : 𝕜) (g h : R) : P.bracket (t • g) h = t • P.bracket g h := by
  rw [bracket, map_smul, _root_.smul_apply]
  rfl

theorem bracket_add_right (g h k : R) : P.bracket g (h + k) = P.bracket g h + P.bracket g k :=
  map_add _ _ _

theorem bracket_smul_right (t : 𝕜) (g h : R) : P.bracket g (t • h) = t • P.bracket g h :=
  (P.hamiltonian g).map_smul t h

/-- The Leibniz rule. -/
theorem bracket_mul_right (g h k : R) :
    P.bracket g (h * k) = h * P.bracket g k + k * P.bracket g h :=
  (P.hamiltonian g).leibniz h k

theorem bracket_self (g : R) : P.bracket g g = 0 := P.self_eq_zero g

theorem bracket_skew (g h : R) : P.bracket g h = -P.bracket h g := by
  have zero := P.bracket_self (g + h)
  rw [bracket_add_left, bracket_add_right, bracket_add_right, bracket_self, bracket_self, zero_add,
    add_zero] at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- The Jacobi identity as the Leibniz rule for the Poisson bracket. -/
theorem bracket_leibniz (g h k : R) :
    P.bracket g (P.bracket h k) = P.bracket (P.bracket g h) k + P.bracket h (P.bracket g k) := by
  have jacobi : P.bracket g (P.bracket h k) + P.bracket h (P.bracket k g) +
    P.bracket k (P.bracket g h) = 0 := P.jacobi g h k
  have neg : P.bracket h (-P.bracket g k) = -P.bracket h (P.bracket g k) := map_neg _ _
  rw [P.bracket_skew k g, P.bracket_skew k, neg] at jacobi
  linear_combination jacobi

/-- The algebra `R` with the Poisson bracket, as a Lie algebra. -/
def Functions (_ : PoissonStructure 𝕜 R) : Type := R

instance : AddCommGroup P.Functions := inferInstanceAs (AddCommGroup R)

instance : Module 𝕜 P.Functions := inferInstanceAs (Module 𝕜 R)

instance : LieRing P.Functions where
  bracket := P.bracket
  add_lie := P.bracket_add_left
  lie_add := P.bracket_add_right
  lie_self := P.bracket_self
  leibniz_lie := P.bracket_leibniz

instance : LieAlgebra 𝕜 P.Functions where
  lie_smul := P.bracket_smul_right

/-! ### The isotropy -/

section

variable {P} {I : Ideal R} {g h : R}

/-! The conditions `g ∈ I` and `{g, k} ∈ I` for all `k` define a Lie algebra, in which the square of
`I` is an ideal. -/

private theorem isotropy_add (hg : g ∈ I ∧ ∀ k, P.bracket g k ∈ I)
    (hh : h ∈ I ∧ ∀ k, P.bracket h k ∈ I) : g + h ∈ I ∧ ∀ k, P.bracket (g + h) k ∈ I :=
  ⟨I.add_mem hg.1 hh.1, fun k ↦ by
    rw [bracket_add_left]
    exact I.add_mem (hg.2 k) (hh.2 k)⟩

private theorem isotropy_smul (t : 𝕜) (hg : g ∈ I ∧ ∀ k, P.bracket g k ∈ I) :
    t • g ∈ I ∧ ∀ k, P.bracket (t • g) k ∈ I :=
  ⟨Submodule.smul_of_tower_mem I t hg.1, fun k ↦ by
    rw [bracket_smul_left]
    exact Submodule.smul_of_tower_mem I t (hg.2 k)⟩

private theorem isotropy_bracket (hg : g ∈ I ∧ ∀ k, P.bracket g k ∈ I)
    (hh : h ∈ I ∧ ∀ k, P.bracket h k ∈ I) :
    P.bracket g h ∈ I ∧ ∀ k, P.bracket (P.bracket g h) k ∈ I :=
  ⟨hg.2 h, fun k ↦ by
    rw [eq_sub_of_add_eq (P.bracket_leibniz g h k).symm]
    exact I.sub_mem (hg.2 _) (hh.2 _)⟩

private theorem isotropy_sq (hg : ∀ k, P.bracket g k ∈ I) (hh : h ∈ I ^ 2) :
    P.bracket g h ∈ I ^ 2 := by
  rw [pow_two] at hh ⊢
  induction hh using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [bracket_mul_right]
    exact add_mem (Ideal.mul_mem_mul ha (hg b)) (Ideal.mul_mem_mul hb (hg a))
  | add a _ b _ ha hb =>
    rw [bracket_add_right]
    exact add_mem ha hb

end

/-- The elements `g` of the ideal `I` for which all brackets `{g, h}` belong to `I`. If `I` is the
ideal of the functions that vanish at a point, these are the functions that vanish at this point
together with their Hamiltonian field. -/
def isotropySubalgebra (I : Ideal R) : LieSubalgebra 𝕜 P.Functions where
  carrier := {g : R | g ∈ I ∧ ∀ h : R, P.bracket g h ∈ I}
  add_mem' := by exact isotropy_add
  zero_mem' := ⟨I.zero_mem, fun k ↦ (P.bracket_zero_left k).symm ▸ I.zero_mem⟩
  smul_mem' := by exact fun t _ hg ↦ isotropy_smul t hg
  lie_mem' := by exact isotropy_bracket

/-- The square of the ideal `I`, as an ideal of the Lie algebra `isotropySubalgebra`. -/
def squares (I : Ideal R) : LieIdeal 𝕜 (P.isotropySubalgebra I) where
  carrier := {g | (g.1 : R) ∈ I ^ 2}
  add_mem' hg hh := (I ^ 2).add_mem hg hh
  zero_mem' := (I ^ 2).zero_mem
  smul_mem' t _ hg := by exact Submodule.smul_of_tower_mem (M := R) (I ^ 2) t hg
  lie_mem {g _} hh := by exact isotropy_sq g.2.2 hh

/-- **The isotropy Lie algebra of the cotangent Lie algebroid** at the point that is given by the
ideal `I`: the elements `g` of `I` for which all brackets `{g, h}` belong to `I`, modulo `I ^ 2`,
with the Poisson bracket. -/
def CotangentIsotropy (I : Ideal R) : Type := P.isotropySubalgebra I ⧸ P.squares I

instance (I : Ideal R) : LieRing (P.CotangentIsotropy I) :=
  inferInstanceAs (LieRing (P.isotropySubalgebra I ⧸ P.squares I))

instance (I : Ideal R) : LieAlgebra 𝕜 (P.CotangentIsotropy I) :=
  inferInstanceAs (LieAlgebra 𝕜 (P.isotropySubalgebra I ⧸ P.squares I))

/-- The class of an element in the isotropy, as a homomorphism of Lie algebras. -/
def isotropyClass (I : Ideal R) : P.isotropySubalgebra I →ₗ⁅𝕜⁆ P.CotangentIsotropy I :=
  LieIdeal.mkQ (P.squares I)

theorem isotropyClass_surjective (I : Ideal R) : Function.Surjective (P.isotropyClass I) :=
  LieIdeal.surjective_mkQ _

theorem isotropyClass_eq_zero_iff {I : Ideal R} {g : P.isotropySubalgebra I} :
    P.isotropyClass I g = 0 ↔ (g.1 : R) ∈ I ^ 2 :=
  LieIdeal.mkQ_eq_zero _

/-- If all brackets belong to `I`, which for the ideal of a point means that the bivector vanishes
at this point, then the isotropy is the quotient `I / I ^ 2`. -/
theorem exists_linearEquiv_cotangent {I : Ideal R} (zero : ∀ g h, P.bracket g h ∈ I) :
    ∃ e : P.CotangentIsotropy I ≃ₗ[𝕜] I.Cotangent,
      ∀ g (hg : g ∈ I), e (P.isotropyClass I ⟨g, hg, zero g⟩) = I.toCotangent ⟨g, hg⟩ := by
  let f : P.isotropySubalgebra I →ₗ[𝕜] I.Cotangent :=
    { toFun := fun g ↦ I.toCotangent ⟨g.1, g.2.1⟩
      map_add' := fun g h ↦ map_add I.toCotangent ⟨g.1, g.2.1⟩ ⟨h.1, h.2.1⟩
      map_smul' := fun t g ↦ (I.toCotangent.restrictScalars 𝕜).map_smul t ⟨g.1, g.2.1⟩ }
  let F : P.CotangentIsotropy I →ₗ[𝕜] I.Cotangent :=
    (P.squares I).toSubmodule.liftQ f fun g hg ↦ (I.toCotangent_eq_zero _).mpr hg
  refine ⟨.ofBijective F ⟨(injective_iff_map_eq_zero F).mpr fun x hx ↦ ?_, fun u ↦ ?_⟩,
    fun g hg ↦ rfl⟩
  · obtain ⟨g, rfl⟩ := P.isotropyClass_surjective I x
    exact P.isotropyClass_eq_zero_iff.mpr ((I.toCotangent_eq_zero _).mp hx)
  · obtain ⟨g, rfl⟩ := I.toCotangent_surjective u
    exact ⟨P.isotropyClass I ⟨g.1, g.2, zero g.1⟩, rfl⟩

variable {P} in
/-- A surjective homomorphism from the Lie algebra `isotropySubalgebra` to a Lie algebra `L` whose
kernel is `I ^ 2` identifies the isotropy with `L`. -/
theorem exists_lieEquiv_of_surjective {I : Ideal R} {L : Type} [LieRing L] [LieAlgebra 𝕜 L]
    (f : P.isotropySubalgebra I →ₗ⁅𝕜⁆ L) (surj : Function.Surjective f)
    (ker : ∀ g, f g = 0 ↔ (g.1 : R) ∈ I ^ 2) :
    ∃ e : P.CotangentIsotropy I ≃ₗ⁅𝕜⁆ L, ∀ g, e (P.isotropyClass I g) = f g := by
  let F : P.CotangentIsotropy I →ₗ⁅𝕜⁆ L :=
    { toLinearMap := (P.squares I).toSubmodule.liftQ (f : P.isotropySubalgebra I →ₗ[𝕜] L)
        fun g hg ↦ (ker g).mpr hg
      map_lie' := by
        intro x y
        obtain ⟨x, rfl⟩ := P.isotropyClass_surjective I x
        obtain ⟨y, rfl⟩ := P.isotropyClass_surjective I y
        rw [← LieHom.map_lie]
        exact f.map_lie x y }
  refine ⟨.ofBijective F ⟨(injective_iff_map_eq_zero F).mpr fun x hx ↦ ?_, fun u ↦ ?_⟩,
    fun g ↦ rfl⟩
  · obtain ⟨g, rfl⟩ := P.isotropyClass_surjective I x
    exact P.isotropyClass_eq_zero_iff.mpr ((ker g).mp hx)
  · obtain ⟨g, rfl⟩ := surj u
    exact ⟨P.isotropyClass I g, rfl⟩

end PoissonStructure

/-! ### Abelian Lie algebras -/

/-- The module `M` as an abelian Lie algebra. -/
def AbelianLie (M : Type) : Type := M

section AbelianLie

variable {𝕜 M : Type} [CommRing 𝕜] [AddCommGroup M] [Module 𝕜 M]

instance : AddCommGroup (AbelianLie M) := inferInstanceAs (AddCommGroup M)

instance : Module 𝕜 (AbelianLie M) := inferInstanceAs (Module 𝕜 M)

instance : LieRing (AbelianLie M) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

instance : LieAlgebra 𝕜 (AbelianLie M) where
  lie_smul t _ _ := (smul_zero t).symm

instance : IsLieAbelian (AbelianLie M) where
  trivial _ _ := rfl

end AbelianLie

end Resolution
