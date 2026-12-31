module

public import HUnital.Excision
public import HUnital.IntervalIdeal
public import HUnital.Multiplier
public import HUnital.RapidOperators

/-!
# H-unital algebras

An algebra `D` over a field `k`, possibly without unit, is H-unital if its bar complex, with the
tensor power `D^{⊗m}` over `k` in degree `m ≥ 1`, is acyclic. The library proves the results on
H-unital algebras listed below from the papers

* I, *Finite factorization and excision for singular foliation algebras*,
* II, *Negative algebraic K-theory of smooth kernel algebras*,
* III, *Coarse stabilization and negative classes for singular foliations*.

The bar complex is `barComplex` and H-unital algebras are `IsHUnital`. The formula for the
differential is `barDiff_tprod`, and `isHUnital_iff` is the definition in terms of elements.

**Algebra.**

* Lemma A.1 of I, the insertion of a first factor: `barDiff_insertion_zero` and
  `barDiff_insertion_add`.
* Corollary A.2 of I: `isHUnital_of_insertion`.
* Lemma A.3 of I, which is Lemma 2.2 of II and of III, a criterion in terms of right ideals with a
  right linear splitting of the multiplication: `isHUnital_of_splitting`. The proofs for flat
  functions and matrices use the special case `isHUnital_of_leftFactor`.
* Lemma A.4 of I, which is Lemma 2.3 of II and of III, excision for the bar complex:
  `quasiIso_barComplexMap`, `IsHUnital.of_extension` and `IsHUnital.of_quotient`.
* The algebraic part of Theorem 3.2 of III: `isHUnital_of_multiplier`. The factorization of Francis
  and the properties of the multiplication by an invariant function are hypotheses.

**Flat functions.** These are smooth functions which vanish with all their derivatives on a closed
set.

* Lemma A.1 of II, which is Lemma 2.17 of III, on the division of flat functions by a function of
  the base: `exists_flat_divisor`, and for the circle `exists_flat_divisor_quotient`.
* Lemma A.2 of II: the ideal of flat functions on the line or the circle is H-unital, and so is the
  ideal of the functions on an interval which are flat at both endpoints. See
  `isHUnital_flatFunctions`, `isHUnital_flatFunctions_addCircle` and `isHUnital_intervalFlatIdeal`.
  For the kernel of the Taylor map in `EndpointMatrices` see `isHUnital_flatIdeal`.

**Rapidly decreasing matrices.**

* Lemma 4.1 of II: these matrices form a complex algebra with involution (`rapidMatrices`), the
  estimate for the product is `rapidMatrices.rapidSeminorm_mul_le`, and the matrices act as compact
  operators on `ℓ²(ℕ)`, see `rapidMatrices.toOperator_apply`,
  `rapidMatrices.isCompactOperator_toOperator` and `rapidMatrices.operatorHom`.
* Lemma 4.2 of II: this algebra and its polynomial algebras are H-unital. See
  `isHUnital_rapidMatrices` and `isHUnital_rapidMatrices_polynomial`.

The examples are H-unital over every subfield of `ℂ`, in particular over `ℚ`. H-unitality over `ℚ`
is the condition for excision in algebraic K-theory in Corollary 2.7 of I. This corollary is not
part of the library.
-/
