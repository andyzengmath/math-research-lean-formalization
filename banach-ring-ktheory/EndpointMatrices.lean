module

public import EndpointMatrices.FlatIdeal
public import EndpointMatrices.KOne
public import EndpointMatrices.KTheory
public import EndpointMatrices.Lifting
public import EndpointMatrices.ParallelTransport

/-!
# Lifting matrices from the endpoints of intervals

This library proves the results of Section 5 of the paper *Negative algebraic K-theory of smooth
kernel algebras*, label `sec:endpoint-lifting`. The introduction states three of them as
Theorem III, label `thm:intro-endpoint-lifting`.

For a family of intervals `[aᵢ, bᵢ]` with `aᵢ < bᵢ` let `R` be the product of the rings
`C^∞_ext([aᵢ, bᵢ]; ℂ)` of restrictions of smooth functions on open neighbourhoods (`SmoothRing`),
and let `Q` be the product of the rings of formal power series at all endpoints (`EndpointRing`).
The Taylor map `R → Q` is `endpointTaylor`. The paper considers finitely many intervals. Here the
family can be infinite, except where a finite index type is mentioned.

* The Taylor map is surjective: `endpointTaylor_surjective`. For finitely many disjoint intervals
  the elements of `R` are the restrictions of smooth functions on the line:
  `SmoothRing.exists_contDiff_eqOn`.
* Lemma 5.1, idempotent matrices are conjugate to diagonal ones: `exists_eq_conj_diagIdem` for
  smooth functions on one interval and `exists_eq_conj_diagIdem_powerSeries` for formal power
  series. `exists_parallelTransport` is the differential equation in the proof of the paper.
* `K₀(R) ≅ ℤᵐ` and `K₀(Q) ≅ ℤ²ᵐ` for a finite family of `m` intervals, and equation (5.1):
  `kZero_smoothRing_bijective`, `kZero_endpointRing_bijective` and `rankHom_map_endpointTaylor`.
* Theorem 5.2, invertible matrices: `generalLinearGroup_map_endpointTaylor_surjective` and
  `exists_lift_with_inverse`.
* Proposition 5.3, idempotent matrices: `exists_isIdempotentElem_lift_iff`.
* Proposition 5.4, rectangular matrices: `exists_rectangular_lift` and `rank_eval_eq_of_mul_eq`.
* Corollary 5.5, `K₁` and the ideal of functions which are flat at the endpoints:
  `kOne_map_endpointTaylor_surjective` and `scalarRelKZero_flatIdeal`.
-/
