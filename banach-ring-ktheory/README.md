# Banach rings, endpoint matrices and H-unital algebras in Lean 4

This project has six libraries.

| Library | Content |
| --- | --- |
| [BanachK](BanachK/README.md) | Theorems A and B of Ko Aoki, [*Rosenberg's conjecture for the first negative K-group*](https://arxiv.org/abs/2409.09651v1). For a Banach ring $E$, the inclusion of the constant functions induces an isomorphism $K_{-1}(E)\to K_{-1}(C([0,1];E))$. For a filtered colimit of Banach rings, the canonical map from the colimit of the groups $K_{-1}$ to $K_{-1}$ of the colimit is injective. The proof is elementary and different from Aoki's. |
| [EndpointMatrices](EndpointMatrices/README.md) | Invertible and idempotent matrices of smooth functions on intervals with prescribed Taylor series at the endpoints. An invertible matrix of formal power series always lifts to an invertible matrix. An idempotent one lifts to an idempotent matrix if and only if its ranks at the two endpoints of each interval agree. |
| [HUnital](HUnital/README.md) | Criteria for H-unital algebras and excision for the bar complex. Ideals of flat functions and the algebra of rapidly decreasing matrices are H-unital. |
| [SmoothKernels](SmoothKernels/README.md) | H-unital algebras of smooth kernels: the kernels with compact support on the line, the smooth families of kernels over a circle with a common bound for the supports, the ideal of the families which are flat over a given closed subset of the circle, the quotient by this ideal, and the formal power series of kernels with a common bound for the supports. |
| [KernelJets](KernelJets/README.md) | Borel's lemma with parameters and common support. For a given finite set of points of a circle, the Taylor series at these points identify the algebra of smooth families of kernels with a common bound for the supports, modulo the families which are flat at these points, with a product of algebras of formal power series of kernels with a common bound for the supports. The evaluation at these points, with values in a product of algebras of kernels on the line, induces an isomorphism of the groups $K_0$ relative to the scalars. |
| [KernelKZero](KernelKZero/README.md) | The groups $K_0$, relative to the scalars, of the algebra of the smooth kernels with compact support on the line and of the algebra of the smooth kernels on a circle. They are infinite cyclic, and the map from kernels to compact operators induces isomorphisms of these groups. For a closed arc of a circle, the group $K_0$ of the smooth functions on the arc and the relative group $K_0$ of the smooth families over the arc of kernels on the line with a common bound for their supports, and the same groups for the Taylor series of such functions and families at the two endpoints. |

`EndpointMatrices` uses the group $K_0$ defined in `BanachK`, `HUnital` uses the Taylor map of
`EndpointMatrices`, and `SmoothKernels` uses the criteria and the division of flat functions in `HUnital`.
`KernelJets` uses these four libraries, and `KernelKZero` uses all five.

## Results and verification

The page of each library lists its main theorems with links to the Lean statements, explains the
definitions and the proofs, and says what is not covered: [BanachK](BanachK/README.md#results),
[EndpointMatrices](EndpointMatrices/README.md#results), [HUnital](HUnital/README.md#results),
[SmoothKernels](SmoothKernels/README.md#results), [KernelJets](KernelJets/README.md#results),
[KernelKZero](KernelKZero/README.md#results).

| Check | BanachK | EndpointMatrices | HUnital | SmoothKernels | KernelJets | KernelKZero |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lean files | 17 | 12 | 15 | 9 | 10 | 24 |
| Lines | 3,810 | 1,995 | 3,324 | 1,539 | 1,486 | 5,520 |
| Declarations, which use no axioms other than `propext`, `Classical.choice` and `Quot.sound` | 618 | 226 | 336 | 160 | 158 | 785 |
| Declarations checked again by Lean's kernel | 28,041 | 52,954 | 53,511 | 58,313 | 49,921 | 55,808 |

- The project builds with Lean 4.37.1 and Mathlib v4.37.1, with warnings treated as errors.
- For the last row of the table, Lean's kernel started from an empty environment. It checked the main theorems of
  the library and everything on which they depend, including the declarations of Mathlib and of the core library.
- The project has no `sorry` or `admit` and declares no axioms.

Claude Opus 5.6 wrote the Lean code and these pages in Claude Code. GPT-6.3 Astra and separate Claude agents
reviewed the definitions, the statements and the proofs and found no mathematical error in them. No human has
reviewed the project.

## Source of the statements

The two theorems on Banach rings are due to Aoki. The statements of the six libraries are taken from
three manuscripts, which are not published:

- I, *Finite factorization and excision for singular foliation algebras*,
- II, *Negative algebraic K-theory of smooth kernel algebras*,
- III, *Coarse stabilization and negative classes for singular foliations*.

`HUnital` is about results of all three, and the other libraries are about results of II. The
comments in the Lean files give the numbers of the results in these manuscripts, and in some places the names of
the statements in the LaTeX sources. In the five libraries about II "the paper" is II, and the files of `HUnital`
name the manuscript. All definitions are in the Lean files, so the statements can be read without the manuscripts. Many
proofs differ from those in the manuscripts.

## Build and inspect

With Git and [elan](https://github.com/leanprover/elan) installed, run these
commands from this directory. The [toolchain](lean-toolchain) and the
[manifest](lake-manifest.json) pin the versions used for verification.

```sh
lake exe cache get
lake --wfail build
```

The second command builds all six libraries. To build one of them, add its name.

To inspect statements and their axioms, put this in a Lean file in this
directory and run it with `lake env lean`.

```lean
import BanachK
import EndpointMatrices
import HUnital
import SmoothKernels
import KernelJets
import KernelKZero

#check @BanachK.isIso_kNegOne_map_const
#check @BanachK.mono_colimit_post_kNegOne
#check @EndpointMatrices.generalLinearGroup_map_endpointTaylor_surjective
#check @EndpointMatrices.exists_isIdempotentElem_lift_iff
#check @HUnital.quasiIso_barComplexMap
#check @HUnital.exists_flat_divisor
#check @SmoothKernels.isHUnital_addCircle
#check @SmoothKernels.isHUnital_formalKernels
#check @KernelJets.exists_contDiff_taylor_eq
#check @KernelJets.quotientJets_bijective
#check @KernelKZero.zsmul_rankOneKernel_bijective
#check @KernelKZero.kZero_arc_kernels
#print axioms BanachK.isIso_kNegOne_map_const
#print axioms BanachK.mono_colimit_post_kNegOne
#print axioms EndpointMatrices.generalLinearGroup_map_endpointTaylor_surjective
#print axioms EndpointMatrices.exists_isIdempotentElem_lift_iff
#print axioms HUnital.quasiIso_barComplexMap
#print axioms HUnital.exists_flat_divisor
#print axioms SmoothKernels.isHUnital_addCircle
#print axioms SmoothKernels.isHUnital_formalKernels
#print axioms KernelJets.exists_contDiff_taylor_eq
#print axioms KernelJets.quotientJets_bijective
#print axioms KernelKZero.zsmul_rankOneKernel_bijective
#print axioms KernelKZero.kZero_arc_kernels
```

## Citation and license

For the theorems on Banach rings, cite Ko Aoki's preprint. For the code, cite this repository and
the Git revision used. The code is available under the [Apache License 2.0](../LICENSE).
