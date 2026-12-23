# Errata and deviations

The reference is Qingyun Zeng, *Positive sectional curvature on S² × S² via
a rotation commutator*, Hexagon 2612.04966v1. Locations use the preprint's
section and theorem numbers. An erratum here means a mathematical assertion
that needs correction. We group changes of presentation, supplementary
arguments and stronger conclusions by topic. Typographical changes are
outside the count.

| Source | Confirmed errata | Deviations |
| --- | ---: | ---: |
| Hexagon 2612.04966v1 | 0 | 6 |

## Positive sectional curvature on S² × S² via a rotation commutator

### Errata

None identified. Theorems I and II hold with the parameters stated in the
paper. The combined theorem uses `propext`, `Classical.choice` and
`Quot.sound`. [Combined statement](../Hopf/ArticleTheorem.lean)

### Deviations

1. **Theorems I and II, §2.** The paper takes sectional curvature on the
   bundle of unoriented two-planes. Lean also computes it on independent
   pairs in the standard product charts. The proof of `sectionValues_eq`
   identifies the two sets of values. The coordinate Hessian at a zero
   has kernel equal to the two longitude directions and one positive lower
   bound on the six transverse directions over the torus for each fixed
   small nonzero time.
   [Standard charts](../Hopf/ArticleStandard.lean) ·
   [Range equality](../Hopf/ArticleValues.lean) ·
   [Hessian](../Hopf/ArticleFirst.lean)

2. **Theorem I, its example and §6.** The proof in the paper gets an
   asymptotic upper bound by testing a plane over the equatorial torus.
   At the particular point $(b,b)$ the rotation field vanishes.
   The calculation `axis_section` gives exactly $\frac89 r^2\tau^3$ on
   the torus plane there. This yields an upper bound for the minimum.
   The result `Interval.power` covers both signs of $r$ and every integer
   power $\lvert r\rvert=\tau^n$ with $n\geq 5$ on the same interval.
   [Axis calculation](../Hopf/AxisCurvature.lean) ·
   [Power paths](../Hopf/ArticleWindow.lean)

3. **Lemma 2.2, Proposition 3.1 and the proof of Theorem II.** The abstract
   lemma takes tubular coordinates as input. For the plane bundle the proof
   constructs the transverse disks, computes the minimum using graph slopes
   at $x\ne\pm y$ and extends the coefficient to $x=\pm y$. Lean includes
   the estimate $K\lvert\tau\rvert^5(\mu^2+\nu^2)$ from the proof of
   Theorem II in the conclusion of `proposition31`.
   [Lemma](../Hopf/TubeLemma.lean) · [Disks](../Hopf/ProfileDisk.lean) ·
   [Endpoints](../Hopf/ProfileEndpoints.lean) · [Estimate](../Hopf/ProfileLaw.lean)

4. **Remark 3.2.** The paper cites the reduced coefficients for the paths
   of Wulle and Li–Petersen. Lean derives both from the tensors. At a
   collinear pair, minimizing over slopes with fixed base point can give
   a larger value than minimizing over the full transverse disk.
   For Wulle's normalization `collinear_gap` computes the excess as
   $((1-C)\mu^2+(1+C)\nu^2)/96$ for $C=x\cdot y=\pm 1$.
   [Both applications](../Hopf/CoeffTheorem.lean) ·
   [Endpoint computation](../Hopf/CoeffSingular.lean)

5. **§2, Lemma 5.3 and §§5–6.** The paper uses $F=2\sec$. The calculation
   in a moving frame uses $18\sec=9F$. The leading coefficient of
   $r^2\tau^3$ is $16$ in that calculation, $16/9$ for $F$ and $8/9$
   for ordinary sectional curvature. The definition `angleW` divides
   `Rotation.fourW` by four to recover the tensor in Lemma 5.3.
   [Frame](../Hopf/Sheared.lean) · [Expansion](../Hopf/ArticleExpansion.lean) ·
   [Correction](../Hopf/Angles.lean) · [Paired equations](../Hopf/ArticleMatrix.lean)

6. **Proposition 7.1 and its corollary.** Lean bounds the scale using
   distances and diameter, recovers the Cheeger parameter from primitive
   periods and also computes the paper's marked-circle ratio.
   For a family converging uniformly at $s=0$, `independent_parameters`
   includes $s=0$. For convergence on a punctured neighborhood,
   `punctured` gives the conclusion for $0\lt\lvert s\rvert\lt\delta$.
   [Compactness](../Hopf/LimitCompact.lean) · [Periods](../Hopf/LimitParameter.lean) ·
   [Integrals](../Hopf/ArticleIntegral.lean) · [Full limit](../Hopf/LimitTheorem.lean) ·
   [Punctured limit](../Hopf/ArticlePunctured.lean)

## Proof routes and scope

One proof of the minimum compares all frames directly. A second proof,
`theoremI_recentered`, follows the moving disks of §6. Both use the same
rotation estimates. The direct calculation supplies the bound on the
standard product. The comparison of limiting metrics enters the additional
conclusion `positive_separated`.
[Direct estimate](../Hopf/TheoremI.lean) ·
[Moving disks](../Hopf/ArticleComparison.lean) ·
[Joint conclusion](../Hopf/ArticleWitness.lean)

The proofs use the coordinate Levi-Civita connection and the standard
atlas of the product. Identification with a separate bundled curvature
API, historical priority and a classification of families having the
same limiting Cheeger parameter are outside the results here.

## References used for comparison

Brendle–Hung (arXiv 2608.19068v2) supplies the historical comparison.
The paths in Remark 3.2 use the normalizations of Wulle (arXiv 2612.19318v1)
and Li–Petersen (arXiv 2612.08424v1). The positivity argument for the
rotation metric proves its own estimates.
