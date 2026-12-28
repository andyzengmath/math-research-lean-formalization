# Positive sectional curvature on S² × S² via a rotation commutator

This Lean 4 project formalizes Qingyun Zeng's construction of a smooth
metric of strictly positive sectional curvature on the standard product
of two unit two-spheres. The theorem `positive_sphere_product` fixes
one metric before quantifying over every point and every tangent
two-plane.
[Hexagon preprint](https://hexagonmath.org/2612.04966v1) ·
[Author's explanation](https://andyzengmath.github.io/blog/2026/rotation-commutator/) ·
[Existence theorem](Hopf/ArticleStandard.lean#L54) ·
[Build and check](#build-and-check)

## Results and verification

The [metric](Hopf/Tensors.lean) starts at the Cheeger background
$\frac{3}{2} G_{1/2}$. Its first deformation is $g_\tau$. The second is

$$
g_{\tau,r}=g_\tau+r p_\tau+r^2 q_\tau.
$$

On the remaining flat torus, $p_\tau$ vanishes on all pairs of vectors.
Its first normal derivatives prescribe a change of second fundamental
form $[J_\tau,u]f+\tau^2 W$. One trigonometric tensor $W$ solves both
cancellation equations for the moving plane.
[Prescription](Hopf/LatitudePrescription.lean) ·
[Paired identities](Hopf/ArticleMatrix.lean)

**Theorem I.** There are constants $\epsilon,c_0,K\gt 0$ such that
for $0\lt\tau\lt\epsilon$ and $0\lt\lvert r\rvert\leq c_0\tau^4$,
the minimum $m(\tau,r)$ over all tangent two-planes is attained,
strictly positive and satisfies

$$
\left(\frac{8}{9}-K\tau\right)r^2\tau^3
\leq m(\tau,r)\leq \frac{8}{9} r^2\tau^3.
$$

Let $b$ be the unit vector along the rotation axis. At $(b,b)$ the
plane tangent to the equatorial torus has curvature exactly
$\frac{8}{9} r^2\tau^3$. The lower bound controls every plane with the
same $K$ for either sign of $r$, even as $r$ tends to zero.
The metric is polynomial in $\tau,r$ with rational function coefficients
over $\mathbb Q$ in the ambient coordinates. Its common denominator is
$(9-(x\cdot y)^2)^n\geq 8^n$.
[Combined theorem](Hopf/ArticleTheorem.lean#L22) ·
[Upper bound](Hopf/AxisCurvature.lean#L52) ·
[Rationality](Hopf/ArticlePolynomial.lean)

**Theorem II.** At $r=0$ and $0\lt\lvert\tau\rvert\lt\epsilon$, sectional
curvature is nonnegative. Its only zeros are the tangent planes of the
flat, totally geodesic equatorial torus. The two longitude directions
span the kernel of the curvature Hessian. It is positive definite in
the six transverse directions, uniformly over the torus at each fixed
nonzero time in this interval.
[Zero planes](Hopf/CheegerFirst.lean) · [Hessian](Hopf/ArticleFirst.lean)

**Examples.** The leading terms of the minimum are $\frac{8}{9}\tau^{13}$
for $r=\tau^5$ and $\frac{8}{9}\tau^{33}$ for $r=\tau^{15}$. The respective
errors are $O(\tau^{14})$ and $O(\tau^{34})$. Taking half the radius
of the common interval on the fifth-power path gives one positive metric.
The proof establishes existence of the radius.
[Common interval and both examples](Hopf/ArticleWindow.lean)

**Comparison.** For every sufficiently small positive $\tau$, the same
$g_{\tau,\tau^5}$ lies outside every homothety class represented in one
fixed $C^0$ neighborhood of $\frac{1}{2}G_1$. The comparison allows any
diffeomorphism and any positive constant rescaling.
[Positivity and separation](Hopf/ArticleWitness.lean#L57) ·
[Proposition 7.1](Hopf/LimitTheorem.lean)

### Reading the proofs

The main declarations `rotation_commutator`, `positive_sphere_product`
and `positive_separated` are in `Hopf.Ambient.Article`. The formalization
uses Mathlib's sphere product charts. It computes the Levi-Civita
connection in four coordinates, proves positivity of the Gram determinant
on every independent pair and identifies the curvature range in charts
with the range on unoriented planes.
[Connection](Hopf/NormalRiemann.lean) · [Gram determinant](Hopf/ArticleWitness.lean#L24) ·
[Range equality](Hopf/ArticleValues.lean#L39)

| Preprint | What Lean checks |
| --- | --- |
| §2 | [Zero planes and Hessian of the Cheeger metric](Hopf/CheegerProposition.lean) and [smooth normal minimization](Hopf/TubeLemma.lean) |
| §3 | [Reduced coefficient and remainder](Hopf/ProfileLaw.lean), [both collinear cases](Hopf/ProfileEndpoints.lean) and [both auxiliary formulas in Remark 3.2](Hopf/CoeffTheorem.lean) |
| §4 | [Normal variation and naturality](Hopf/NormalArticle.lean) and [global realization](Hopf/LatitudeGlobal.lean) |
| §5 | [The two rotations](Hopf/LatitudeRotations.lean), [cancellation](Hopf/SurfaceFlux.lean) and [the uniform estimates](Hopf/LatitudeEstimates.lean) |
| §6 | [Change of planes](Hopf/ArticleShear.lean), [direct bound](Hopf/TheoremI.lean) and [proof in moving coordinates](Hopf/ArticleComparison.lean) |
| §7 | [Marked-circle integrals](Hopf/ArticleIntegral.lean), [distinct limiting metrics](Hopf/LimitSeparation.lean) and [the punctured limit](Hopf/ArticlePunctured.lean) |

Brendle and Hung gave the earlier existence proof. Here the rotation
construction supplies its own tensors, identities and estimates.
The dependency audit confirms that both proofs of the minimum are
independent of the auxiliary deformations in Remark 3.2 and of the
comparison of limiting metrics. The latter enters the separation result.
[Brendle–Hung](https://arxiv.org/abs/2608.19068v2) ·
[Dependency checks](Dependencies.lean)

The comparison with public work through December 22, 2026 found related
uses of a tilted plane and of rational metrics. The particular combination
examined here consists of the quartic in the first deformation, the
prescribed normal derivative and a single correction solving both equations.
The search leaves priority and uniqueness for this combination open.
[Li–Petersen, §6](https://arxiv.org/html/2612.08424v1#S6) ·
[Deng–Hu–Li, §6](https://arxiv.org/html/2612.20639v1#S6)

### Verification record

| Check | Result |
| --- | --- |
| Lean 4.37.1 | Successful build of `Hopf` |
| Axiom audit | 2,372 distinct named declarations across 24 audit files |
| Axioms reached | `propext`, `Classical.choice`, `Quot.sound` |
| Source scan | 685 Lean files, zero `sorry` or `admit` placeholders and zero custom axioms |
| Dependency checks | 10 conclusions, 361 required occurrences, 58 named exclusions and eight namespace exclusions |
| Proof replay | Six checkers accepted the same export, including dependencies |

The proof graph recorded the original goal as resolved at revision 1018.
The original formalization and audit at source revision `aa5644c5` took
about 22 hours and 8 minutes. A separate rebuild of thirteen modules produced
different `.olean` files and byte-identical proof exports.

For this release we moved [Rotation.lean](Rotation.lean) to the project
root and adjusted its [Lake configuration](lakefile.toml). All 685 Lean
files match the source snapshot byte for byte. We rebuilt the 659
library modules in a fresh checkout using the pinned dependency caches.
All 24 audits reproduced the original declarations and axiom lists.
The ten dependency checks also matched. The new proof export matched the original byte for byte.

## Build and check

Install Git and [elan](https://github.com/leanprover/elan), then run these
commands from this directory. The [toolchain](lean-toolchain) pins Lean
4.37.1. The [manifest](lake-manifest.json) pins Mathlib to
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records the transitive
dependencies. The first command retrieves precompiled dependency files.

```sh
lake exe cache get
lake build Hopf
lake env lean -DwarningAsError=true WitnessAudit.lean
lake env lean -DwarningAsError=true ArticleAudit.lean
lake env lean -DwarningAsError=true CoeffAudit.lean
lake env lean -DwarningAsError=true --run Dependencies.lean
```

[WitnessAudit.lean](WitnessAudit.lean) prints the definitions behind the
curvature quotient and the comparison. [ArticleAudit.lean](ArticleAudit.lean)
checks the main statements. [CoeffAudit.lean](CoeffAudit.lean) covers
the supplementary calculations. To run all 24 audits, use the loop for
your shell.

**POSIX shell**

```sh
for file in *Audit.lean
do
  lake env lean -DwarningAsError=true "$file" || exit 1
done
```

**PowerShell**

```powershell
foreach ($file in (Get-ChildItem -File -Filter *Audit.lean)) {
    lake env lean -DwarningAsError=true $file.Name
    if ($LASTEXITCODE -ne 0) { throw $file.Name }
}
```

### Proof export

[Export.lean](Export.lean) takes the names from the audit files in order.
Use a fresh output path. The reference export uses format 3.1.0 and
contains 523,900,575 bytes. Its SHA-256 is
`3b77868a8bcd4f37c7c8f3932abe8b891c93940844f935714342270d0c8ee9cf`.

```sh
lake env lean -DwarningAsError=true --run Export.lean .lake/witness.ndjson WitnessAudit.lean CoeffAudit.lean ArticleAudit.lean LimitAudit.lean RemarkAudit.lean ProfileAudit.lean TubeAudit.lean CheegerAudit.lean LatitudeAudit.lean OperatorAudit.lean SurfaceAudit.lean JetAudit.lean NormalAudit.lean TransverseAudit.lean ScaledAudit.lean MixedAudit.lean SlopeAudit.lean QuarticAudit.lean RankAudit.lean BackgroundAudit.lean SpatialAudit.lean AxisAudit.lean GeometryAudit.lean Audit.lean
```

To replay the file, run the following with the checker binaries on your
path. [Nanoda's configuration](witness-check.json) limits the permitted
axioms to the three listed above and requests thirteen theorem types.
Create an empty `.lake/witness_types.txt` for the printed types first.

```sh
leanchecker --from-export .lake/witness.ndjson
leanchecker-paranoid --from-export .lake/witness.ndjson
lean4lean --import .lake/witness.ndjson
nanoda_bin witness-check.json
con-leche .lake/witness.ndjson
con-ron .lake/witness.ndjson
```

Both Lean kernel replays succeeded. Lean4Lean checked 55,977 declarations,
Nanoda checked 58,116, and Con-leche and Con-ron each accepted 55,980.
The tools use different counting conventions.

## Errata and deviations

The [comparison with Hexagon v1](docs/ERRATA-AND-DEVIATIONS.md) records
zero confirmed errata and six grouped differences. These include the
exact upper bound, the fixed-base calculation at the collinear pairs
and the treatment of families defined away from zero.

## Citation and provenance

Qingyun Zeng, *Positive sectional curvature on S² × S² via a rotation
commutator*, Hexagon 2612.04966v1. Cite the preprint and the Git revision
used for the code. The preprint lists CC BY 4.0. The code is
available under the [Apache License 2.0](../LICENSE).
[Preprint and source files](https://hexagonmath.org/2612.04966v1#files)

Qingyun Zeng directed the project and supplied the earlier notes.
OpenAI Codex helped develop the construction and proofs, drafted the
manuscript and wrote the formalization. Xean coordinated checks of the
fifteenth-power path. Microsoft 365 Copilot assisted with reviews.
The full Lean verification followed the initial checks described in v1.
Independent expert review of the paper and its correspondence with the
formal statements remains open.
