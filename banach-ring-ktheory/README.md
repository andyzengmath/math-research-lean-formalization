# K₋₁ of Banach rings in Lean 4

For a Banach ring $E$, the inclusion of the constant functions induces an
isomorphism $K_{-1}(E)\to K_{-1}(C([0,1];E))$. For a filtered colimit of Banach
rings, the canonical map from the colimit of the groups $K_{-1}$ to $K_{-1}$ of the
colimit is injective. These are Theorems A and B of Ko Aoki,
[*Rosenberg's conjecture for the first negative K-group*](https://arxiv.org/abs/2409.09651v1)
(arXiv:2409.09651v1). This library proves both by an elementary argument, which is
different from Aoki's. Here $K_{-1}(E)$ is the algebraic $K$-group of the underlying
ring of $E$. Banach rings, their morphisms and $K_{-1}$ are defined
[below](#definitions).

## Results and verification

The declarations below are in the `BanachK` namespace.

| Result | Lean declaration |
| --- | --- |
| Aoki, Theorem A. For a Banach ring $E$, the inclusion of the constant functions induces an isomorphism $K_{-1}(E)\to K_{-1}(C([0,1];E))$. | [`isIso_kNegOne_map_const`](BanachK.lean#L69) |
| Aoki, Theorem B. For a filtered diagram of Banach rings $E_i$ with colimit $E$ in the category of Banach rings, the canonical map from the colimit of the groups $K_{-1}(E_i)$ to $K_{-1}(E)$ is injective. | [`mono_colimit_post_kNegOne`](BanachK.lean#L76) |
| For Banach rings $D$ and $E$, the two ends of a homotopy, that is, of a morphism $D\to C([0,1];E)$, induce the same map $K_{-1}(D)\to K_{-1}(E)$. | [`kNegOne_map_eval_eq`](BanachK.lean#L91) |
| $K_{-1}$ commutes with filtered colimits of rings. | [`isIso_colimit_post_kNegOneRing`](BanachK.lean#L98) |

Index categories are small and may lie in a smaller universe than the rings.

The comments in the Lean files call the first two results Theorem B.5 and the last
two Lemma B.6. These are their numbers in the manuscript *Negative algebraic
K-theory of smooth kernel algebras*, which is not published. The two labels at the
top of [BanachK.lean](BanachK.lean) are the names of these statements in its LaTeX
source.

| Check | Result |
| --- | --- |
| Build | The root module and the 16 modules in `BanachK` (3,810 lines of Lean) build with Lean 4.37.1 and Mathlib v4.37.1, with warnings treated as errors. |
| Axiom audit | All 618 declarations of the library use only the axioms `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | Starting from an empty environment, Lean's kernel checked again the four theorems above, the universal property `KZero.existsUnique_lift` of $K_0$ and everything on which these five statements depend. These are 28,041 declarations of the library, Mathlib and the core library. |
| Source scan | The library has no `sorry` or `admit` and declares no axioms. |

Claude Opus 5.6 wrote the Lean code and this README in Claude Code. GPT-6.3 Astra and
separate Claude agents reviewed the definitions, the statements and the proofs and
found no mathematical error in them. An independent review by a human expert has not
taken place.

### Scope

Three classical facts connect the Lean statements with other definitions of
these groups. They are not proved here:

- left and right modules give the same group $K_0(R)$;
- on projective modules, the map on $K_0$ induced by a ring homomorphism is
  base change;
- $K_{-1}(R)$, defined by Bass's formula, is naturally isomorphic to $\pi_{-1}$ of the
  nonconnective $K$-theory spectrum of $R$.

Aoki's Theorem C is not formalized. It gives examples in which the map of Theorem B is
not surjective and its analogue in lower degrees is not injective. The other results
of the manuscript are not formalized either.

## Build and inspect

With Git and [elan](https://github.com/leanprover/elan) installed, run these
commands from this directory. The [toolchain](lean-toolchain) and the
[manifest](lake-manifest.json) pin the versions used for verification.

```sh
lake exe cache get
lake --wfail build
```

To inspect the statements and their axioms, put this in a Lean file in this
directory and run it with `lake env lean`.

```lean
import BanachK

#check @BanachK.isIso_kNegOne_map_const
#check @BanachK.mono_colimit_post_kNegOne
#check @BanachK.kNegOne_map_eval_eq
#check @BanachK.isIso_colimit_post_kNegOneRing
#print axioms BanachK.isIso_kNegOne_map_const
#print axioms BanachK.mono_colimit_post_kNegOne
#print axioms BanachK.kNegOne_map_eval_eq
#print axioms BanachK.isIso_colimit_post_kNegOneRing
```

## Definitions

[BanachRing](BanachK/BanachRing.lean) is the category of Banach rings of Aoki's
Definition 2.9. Objects are complete normed rings with $\lVert 1\rVert\le 1$ and
$\lVert ab\rVert\le\lVert a\rVert\lVert b\rVert$, including the zero ring. Morphisms are the short
unital ring homomorphisms, that is, those which do not increase norms. No scalars
and no homogeneity of the norm are assumed. The same file proves that this category
has filtered colimits, so the second theorem is about colimits which exist. The ring
$C([0,1];E)$ of continuous functions has the supremum norm.

[KZero](BanachK/KZero.lean) defines $K_0(R)$ for any unital ring as the Grothendieck
group of idempotent matrices of all sizes under block sum, where $p$ and $q$ are
identified if $p=uv$ and $q=vu$ for rectangular matrices $u$ and $v$. A ring
homomorphism $f:R\to S$ acts by applying $f$ to the entries of a matrix.
[Projective](BanachK/Projective.lean) proves that $K_0(R)$ is the Grothendieck group of
finitely generated projective left modules, by its universal property
(`KZero.existsUnique_lift`).

[KNegOne](BanachK/KNegOne.lean) defines $K_{-1}$ by Bass's formula:

$$
K_{-1}(R)=\mathrm{coker}\bigl(K_0(R[z])\oplus K_0(R[z^{-1}])\to K_0(R[z,z^{-1}])\bigr).
$$

The map $K_{-1}(R)\to K_{-1}(S)$ is induced by the map $R[z,z^{-1}]\to S[z,z^{-1}]$ which
applies $f$ to the coefficients.

## The argument

The proof uses no $\infty$-categories, no spectra and no localization theorem for
categories of modules. Aoki describes $K_{-1}$ as $K_0$ of a Calkin-like algebra
(Corollary 4.3). Here a comparison of Laurent polynomials with absolutely summable
Laurent series takes the place of this description. Two parts are close to Aoki's
paper. That $K_0$ commutes with filtered colimits of Banach rings is his Theorem 3.1,
with a proof similar to items 1 and 2, and he also deduces homotopy invariance from
injectivity along filtered colimits.

1. **Idempotents.** [Idempotents](BanachK/Idempotents.lean) proves that nearby
   idempotents in a complete normed ring are conjugate. It also corrects an element
   $a$ of such a ring with $\lVert a^2-a\rVert\lt 1/4$ to an idempotent, by a power
   series with integral coefficients, and bounds the distance between the two.
2. **Continuity of $K_0$.** [ApproxColimit](BanachK/ApproxColimit.lean) defines
   approximate colimits: a filtered system of normed rings $E_i$ with short transition
   maps and compatible short maps to a normed ring $E$ such that the union of the
   images is dense, and an element whose image in $E$ has norm less than
   $\varepsilon$ has norm less than $\varepsilon$ at a later stage. Filtered colimits of
   Banach rings are of this kind. If $E$ and all $E_i$ are complete, then $K_0(E)$ is
   the colimit of the groups $K_0(E_i)$: every class comes from some stage, and a
   class which vanishes in $K_0(E)$ vanishes at a later stage
   ([KZeroContinuity](BanachK/KZeroContinuity.lean)). Lean proves this for
   elements and does not state it as an isomorphism of groups.
3. **Wiener rings.** For a complete normed ring $E$, the Wiener ring $W$ of $E$ is the
   completion of $E[z,z^{-1}]$ for the sum of the norms of the coefficients. It has the
   closed subrings $W_+$ and $W_-$ of series in $z$ and in $z^{-1}$
   ([WienerRing](BanachK/WienerRing.lean)). The ring $W$ is $\ell^1(\mathbb{Z},E)$. Lean
   does not prove this description, and the proofs do not use it. These constructions preserve approximate colimits
   ([WienerColimit](BanachK/WienerColimit.lean)).
4. **Factorization.** An invertible matrix over $W$ close to $1$ is a product of
   invertible matrices over $W_+$ and $W_-$, in either order.
   [Factorization](BanachK/Factorization.lean) proves this with the contraction
   mapping theorem. It uses the resulting factorizations to patch idempotents and to
   lift compatible classes in $K_0$ along two pullback squares
   ([Patching](BanachK/Patching.lean)). The matrices which have to be factored are
   products of three block unipotent matrices ([Whitehead](BanachK/Whitehead.lean)).
   Laurent polynomials are dense in $W$, so each of these products is a matrix close to
   $1$ times a product of the same kind over $E[z,z^{-1}]$, and it is enough to factor
   the matrix close to $1$.

   Let $M\subset W$ be the ring of series with finitely many negative powers. The first
   square says that $E[z^{-1}]$ is the intersection of $M$ and $W_-$ in $W$, the second
   that $E[z]$ is the intersection of $E[z,z^{-1}]$ and $W_+$ in $M$. For the second
   square the factor over $W_-$ has to come from $E[z,z^{-1}]$. It does, because it also
   comes from an invertible matrix over $M$, and hence by the first square from one over
   $E[z^{-1}]$. The result is `mem_extendedClasses_of_wiener`: a class in
   $K_0(E[z,z^{-1}])$ whose image in $K_0(W)$ is a sum of classes from $W_+$ and $W_-$ is
   a sum of classes from $E[z]$ and $E[z^{-1}]$.
5. **Injectivity.** [FilteredInjectivity](BanachK/FilteredInjectivity.lean) combines 2,
   3 and 4. Let $x\in K_0(E_i[z,z^{-1}])$ represent a class which vanishes in
   $K_{-1}(E)$. Over the Wiener ring of a later stage, $x$ becomes a sum of classes
   from $W_+$ and $W_-$. By 4 its class vanishes in $K_{-1}$ of that stage. Item 2 is
   applied only to $W$, $W_+$ and $W_-$, which are complete by construction. The
   completeness of the rings $E_i$ is used in 4.
6. **Homotopy invariance.** The rings of functions on compact neighbourhoods which
   shrink to a point approximate $E$ by evaluation at this point. By 5 a class in
   $K_{-1}(C([0,1];E))$ is constant near every point: its restriction to a small
   interval around the point comes from $K_{-1}(E)$. Subtract the constant class with
   the same value at $0$. [HomotopyInvariance](BanachK/HomotopyInvariance.lean) shows
   along a partition of $[0,1]$ that the difference is zero: a class which vanishes on
   $[a,b]$ and on $[b,c]$ vanishes on $[a,c]$, because evaluation at $b$ has a ring
   section, the constant functions (`KNegOne.eq_zero_of_split` in
   [Patching](BanachK/Patching.lean)). On $K_{-1}$ the evaluation at every point is
   therefore the inverse of the inclusion of the constant functions, so the two ends of a
   homotopy induce the same map.

[MatrixNorm](BanachK/MatrixNorm.lean) contains the bounds for matrices, which carry the
maximal row sum norm. [AlgebraicColimit](BanachK/AlgebraicColimit.lean) proves the
statement on filtered colimits of rings by descending finitely many matrix equations
to a stage.

## Citation and license

For Theorems A and B, cite Ko Aoki's preprint. For the code, cite this repository and
the Git revision used. The code is available under the [Apache License 2.0](../LICENSE).
