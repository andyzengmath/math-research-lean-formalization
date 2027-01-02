module

public import Resolution.Analysis.SectionSheaf
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight

/-!
# Completed complexes of graded vector bundles

Let `M` be a smooth manifold, and let `𝒫` be the sheaf of the polynomials in `c` normal variables
`y` with smooth coefficients on `M`.

* A `GradedSheaf` is a graded `𝒫`-module whose homogeneous components are sheaves of sections. It
  consists of a `SectionSheaf` for every degree `D`, its homogeneous component, and of the
  multiplications with the monomials `y ^ k`. Its completion over an open set `U` is the product
  over all `D` of the spaces of sections of the homogeneous components (`GradedSheaf.Completion`).
  `GradedSheaf.Hom` is the type of the `𝒫`-linear maps of degree zero that are given by linear maps
  of the fibres.
* `GradedSheaf.IsLocallyFree` says that the module is finite graded locally free: near every point
  it is isomorphic to a graded free module with finitely many generators. Every finite graded
  locally free `𝒫`-module in the usual sense is a `GradedSheaf`. Its homogeneous components are
  locally free of finite rank over the smooth functions, so they are the sheaves of sections of
  vector bundles, and the maps between them that are linear over the smooth functions are bundle
  maps. This fact is not proved here.
* `GradedBundle` is the type of the graded modules `⨁ j, 𝒫 ⊗ G_j` for finitely many vector bundles
  `G_j`, whose sections have the weight `w_j`. Its completion consists of the formal power series in
  `y` whose coefficients are sections of these bundles (`GradedBundle.Series`). The maps of degree
  zero between two such modules are given by bundle maps `A_(i,j,l)`, the coefficients of `y ^ l`
  (`GradedBundle.Hom`, `GradedBundle.Hom.toGradedSheafHom_bijective`).

Let `M` be finite-dimensional, Hausdorff and `σ`-compact. If a sequence of maps of degree zero is
exact in every degree as a sequence of sheaves, then the sequence of the completions over every open
subset of `M` is exact. This is proved for all modules of the type `GradedSheaf`
(`GradedSheaf.SheafExact.exact_completion`, and `GradedSheaf.exact_completion_of_complex` for finite
complexes), and it is written in terms of formal power series for graded vector bundles
(`GradedBundle.exact_onSeries` and `GradedBundle.exact_onSeries_of_complex`). This is the second
part of Lemma 2.3 of the paper. The modules need not be free, and the rank may change from one
component of `M` to another.
-/

@[expose] public section

noncomputable section

open Bundle Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {c : ℕ}

/-! ### Graded modules over the polynomials -/

/-- **A graded module over the polynomials in the normal variables**, given by sheaves of sections.
Let `𝒫` be the sheaf of the polynomials in `c` normal variables with smooth coefficients on `M`. A
`GradedSheaf` is a graded `𝒫`-module whose homogeneous components are sheaves of sections. It
consists of these components and of the products with the monomials `y ^ k`, which are linear over
the smooth functions and raise the degree by `|k|`. -/
structure GradedSheaf (c : ℕ) (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The homogeneous component of degree `D`. -/
  part : ℤ → SectionSheaf I M
  /-- The product with the monomial `y ^ k`, from degree `D` to degree `D' = |k| + D`. -/
  monomial : ∀ (k : Fin c →₀ ℕ) {D D' : ℤ}, (k.degree : ℤ) + D = D' → (part D).Hom (part D')
  /-- The product with the monomial `1` is the identity. -/
  monomial_zero : ∀ {D : ℤ} (h : ((0 : Fin c →₀ ℕ).degree : ℤ) + D = D) (s : M)
    (v : (part D).Fibre s), monomial 0 h s v = v
  /-- The product is associative. -/
  monomial_monomial : ∀ {k l : Fin c →₀ ℕ} {D D' D'' : ℤ} (h : (k.degree : ℤ) + D = D')
    (h' : (l.degree : ℤ) + D' = D'') (h'' : ((l + k).degree : ℤ) + D = D'') (s : M)
    (v : (part D).Fibre s), monomial l h' s (monomial k h s v) = monomial (l + k) h'' s v

namespace GradedSheaf

/-- A map of degree zero between graded modules that is linear over the polynomials: maps between
the homogeneous components that commute with the products with monomials. -/
@[ext]
structure Hom (G G' : GradedSheaf c I M) where
  /-- The map between the components of degree `D`. -/
  part : ∀ D, (G.part D).Hom (G'.part D)
  /-- The map commutes with the products with monomials. -/
  part_monomial : ∀ {k : Fin c →₀ ℕ} {D D' : ℤ} (h : (k.degree : ℤ) + D = D') (s : M)
    (v : (G.part D).Fibre s), part D' s (G.monomial k h s v) = G'.monomial k h s (part D s v)

/-- The completed module over an open set `U`: the product over all degrees `D` of the spaces of the
sections over `U` of the component of degree `D`. -/
abbrev Completion (G : GradedSheaf c I M) (U : Opens M) : Type :=
  ∀ D, (G.part D).sections U

/-- The action of a map of degree zero on the completed modules, degree by degree. -/
def Hom.completion {G G' : GradedSheaf c I M} (A : G.Hom G') (U : Opens M) :
    G.Completion U →ₗ[ℝ] G'.Completion U :=
  LinearMap.pi fun D ↦ (A.part D).onSections U ∘ₗ LinearMap.proj D

@[simp] theorem Hom.completion_apply {G G' : GradedSheaf c I M} (A : G.Hom G') (U : Opens M)
    (z : G.Completion U) (D : ℤ) : A.completion U z D = (A.part D).onSections U (z D) := rfl

/-- The sequence `G'' → G → G'` of graded modules is exact as a sequence of sheaves in every
degree. -/
def SheafExact {G'' G G' : GradedSheaf c I M} (B : G''.Hom G) (A : G.Hom G') : Prop :=
  ∀ D, SectionSheaf.SheafExact (B.part D) (A.part D)

section Exact

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Exactness of completed sequences of graded modules.** Let `M` be a finite-dimensional
`σ`-compact Hausdorff manifold, and let `G'' → G → G'` be maps of degree zero between graded modules
over the polynomials in the normal variables. If the sequence of the homogeneous components is exact
as a sequence of sheaves in every degree, then the sequence of the completed modules over every open
set is exact. In every degree a partition of unity glues the local preimages to a section over the
whole open set. -/
theorem SheafExact.exact_completion {G'' G G' : GradedSheaf c I M} {B : G''.Hom G} {A : G.Hom G'}
    (h : SheafExact B A) (U : Opens M) : Function.Exact (B.completion U) (A.completion U) := by
  refine fun z ↦ ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ funext fun D ↦ (h D).1 U (w D)⟩
  choose w hw using fun D ↦ ((h D).exact U (z D)).mp (congrFun hz D)
  exact ⟨w, funext hw⟩

/-- If a linear map is the second map of an exact sequence whose first term is zero, then it is
injective. -/
private theorem injective_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module ℝ X] [Module ℝ Y] [Module ℝ Z] [Subsingleton X] {f : X →ₗ[ℝ] Y}
    {g : Y →ₗ[ℝ] Z} (h : Function.Exact f g) : Function.Injective g :=
  (LinearMap.exact_zero_iff_injective X g).mp (Subsingleton.elim f 0 ▸ h)

/-- **Exactness of completed complexes of graded modules** (Lemma 2.3 of the paper, second part).
Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold, and let `0 → G_m → ⋯ → G₁ → G₀` be a
finite complex of graded modules over the polynomials in the normal variables with maps of degree
zero, for example of finite graded locally free modules. If every homogeneous component is exact at
all terms after `G₀` as a complex of sheaves, then the complex of the completed modules over every
open set is exact at these terms, and its map at the left end is injective.

The complex is indexed by all natural numbers, and the terms after `G_m` are zero. That the modules
are locally free is not used. -/
theorem exact_completion_of_complex {G : ℕ → GradedSheaf c I M} (d : ∀ i, (G (i + 1)).Hom (G i))
    {m : ℕ} (zero : ∀ i, m < i → ∀ D s, Subsingleton (((G i).part D).Fibre s))
    (ex : ∀ i, SheafExact (d (i + 1)) (d i)) (U : Opens M) :
    (∀ i, Function.Exact ((d (i + 1)).completion U) ((d i).completion U)) ∧
      ∀ i, m ≤ i + 1 → Function.Injective ((d i).completion U) := by
  refine ⟨fun i ↦ (ex i).exact_completion U, fun i hi ↦ ?_⟩
  have (D : ℤ) (s : M) := zero (i + 1 + 1) (Nat.lt_succ_of_le hi) D s
  exact injective_of_exact ((ex i).exact_completion U)

end Exact

end GradedSheaf

/-! ### Graded vector bundles -/

/-- **A graded vector bundle with finitely many slots.** It consists of finitely many vector bundles
`G_j`, given by their sheaves of sections, and of their weights `w_j`. It stands for the graded
module `⨁ j, 𝒫 ⊗ G_j` over the polynomials in `c` normal variables `y`, in which `y ^ k ⊗ s` has the
degree `|k| + w_j` for a section `s` of `G_j`.

The definition does not require that the sheaves in the slots are locally free, and the theorems on
exactness do not use it. If they are locally free, then the graded module is finite graded locally
free (`GradedBundle.isLocallyFree`). Conversely, over a finite-dimensional `σ`-compact Hausdorff
manifold every finite graded locally free module in which only finitely many weights occur is
isomorphic to a module of this form. This fact is not proved here. It is not needed, because
`GradedSheaf.exact_completion_of_complex` is a statement about all modules of the type
`GradedSheaf`. -/
structure GradedBundle (c : ℕ) (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The index set of the slots. -/
  Index : Type
  /-- There are finitely many slots. -/
  [fintype : Fintype Index]
  /-- The weight of the sections of the bundle in a slot. -/
  weight : Index → ℤ
  /-- The bundle in a slot. -/
  bundle : Index → SectionSheaf I M

namespace GradedBundle

attribute [instance] fintype

/-- The formal power series in the normal variables with coefficients in the fibres over `s`. -/
abbrev FibreSeries (G : GradedBundle c I M) (s : M) : Type :=
  ∀ j, (Fin c →₀ ℕ) → (G.bundle j).Fibre s

/-- The fibre over `s` of the homogeneous component of degree `D`: the sums `∑ y ^ k ⊗ v_(j,k)` over
the finitely many pairs `(j, k)` with `|k| + w_j = D`. They are written as power series whose other
coefficients vanish. -/
def fibrePart (G : GradedBundle c I M) (D : ℤ) (s : M) : Submodule ℝ (G.FibreSeries s) where
  carrier := {v | ∀ j k, (k.degree : ℤ) + G.weight j ≠ D → v j k = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {v v'} hv hv' j k ne := by
    rw [Pi.add_apply, Pi.add_apply, hv j k ne, hv' j k ne, add_zero]
  smul_mem' r v hv j k ne := by
    rw [Pi.smul_apply, Pi.smul_apply, hv j k ne, smul_zero]

/-- The homogeneous component of degree `D` of the module `⨁ j, 𝒫 ⊗ G_j`: the sheaf of the finite
sums `∑ y ^ k ⊗ s_(j,k)` over the pairs `(j, k)` with `|k| + w_j = D`, where `s_(j,k)` is a section
of `G_j`. -/
def part (G : GradedBundle c I M) (D : ℤ) : SectionSheaf I M where
  Fibre s := G.fibrePart D s
  SmoothAt σ s := ∀ j k, (G.bundle j).SmoothAt (fun t ↦ (σ t).1 j k) s
  smoothAt_congr h e j k :=
    (G.bundle j).smoothAt_congr (h j k) (e.mono fun _ ht ↦ by rw [ht])
  smoothAt_zero s j _ := (G.bundle j).smoothAt_zero s
  smoothAt_add h h' j k := (G.bundle j).smoothAt_add (h j k) (h' j k)
  smoothAt_smul hf h j k := (G.bundle j).smoothAt_smul hf (h j k)

/-- The product of a formal power series with the monomial `y ^ l`. -/
def shift (G : GradedBundle c I M) (l : Fin c →₀ ℕ) (s : M) :
    G.FibreSeries s →ₗ[ℝ] G.FibreSeries s where
  toFun v j k := if l ≤ k then v j (k - l) else 0
  map_add' v v' := by
    funext j k
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' r v := by
    funext j k
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · exact (smul_zero r).symm

/-- The product with `y ^ l` raises the degree by `|l|`. -/
theorem shift_mem (G : GradedBundle c I M) {l : Fin c →₀ ℕ} {D D' : ℤ}
    (h : (l.degree : ℤ) + D = D') {s : M} {v : G.FibreSeries s} (hv : v ∈ G.fibrePart D s) :
    G.shift l s v ∈ G.fibrePart D' s := by
  intro j k ne
  change (if l ≤ k then v j (k - l) else 0) = 0
  split_ifs with le
  · refine hv j (k - l) fun e ↦ ne ?_
    have sum := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
    rw [map_add] at sum
    omega
  · rfl

/-- The graded module `⨁ j, 𝒫 ⊗ G_j` over the polynomials in the normal variables. -/
def toGradedSheaf (G : GradedBundle c I M) : GradedSheaf c I M where
  part := G.part
  monomial l D D' h :=
    { toLinearMap s := (G.shift l s).restrict fun _ hv ↦ G.shift_mem h hv
      smoothAt {σ s} hσ j k := by
        change (G.bundle j).SmoothAt (fun t ↦ if l ≤ k then (σ t).1 j (k - l) else 0) s
        split_ifs
        · exact hσ j (k - l)
        · exact (G.bundle j).smoothAt_zero s }
  monomial_zero _ s v := by
    refine Subtype.ext <| funext fun j ↦ funext fun k ↦ ?_
    change (if 0 ≤ k then v.1 j (k - 0) else 0) = v.1 j k
    rw [ite_eq_left zero_le, tsub_zero]
  monomial_monomial {k l} _ _ _ _ _ _ s v := by
    refine Subtype.ext <| funext fun j ↦ funext fun a ↦ ?_
    change (if l ≤ a then if k ≤ a - l then v.1 j (a - l - k) else 0 else 0) =
      if l + k ≤ a then v.1 j (a - (l + k)) else 0
    by_cases le : l ≤ a
    · simp only [le, ite_true, le_tsub_iff_left le, tsub_tsub]
    · rw [ite_eq_right le, ite_eq_right fun le' ↦ le (le_self_add.trans le')]

/-! ### Maps of degree zero between graded vector bundles -/

/-- **A map of degree zero between graded vector bundles** that is linear over the polynomials. It
is given by bundle maps `A_(i,j,l)` from the slot `j` of `G` to the slot `i` of `G'` for all
multi-indices `l`, the coefficients of `y ^ l`. They vanish unless `|l| = w_j - w'_i`, so for given
slots only finitely many of them are not zero.

Every map of degree zero between the modules `⨁ j, 𝒫 ⊗ G_j` has this form
(`GradedBundle.Hom.toGradedSheafHom_bijective`). It is determined by the images of the sections
`1 ⊗ s`, and `A_(i,j,l)` sends a section `s` of `G_j` to the coefficient of `y ^ l` in the slot `i`
of the image of `1 ⊗ s`. -/
@[ext]
structure Hom (G G' : GradedBundle c I M) where
  /-- The coefficient of `y ^ l` of the component from the slot `j` to the slot `i`. -/
  coeff : ∀ (i : G'.Index) (j : G.Index), (Fin c →₀ ℕ) → (G.bundle j).Hom (G'.bundle i)
  /-- The map has the degree zero. -/
  coeff_eq_zero : ∀ i j (l : Fin c →₀ ℕ), (l.degree : ℤ) ≠ G.weight j - G'.weight i →
    ∀ s v, coeff i j l s v = 0

section Action

variable {G G' : GradedBundle c I M}

/-- The action of a map on the formal power series with coefficients in the fibres over `s`, by the
formula `(A v)_(i,k) = ∑ A_(i,j,l) v_(j,k-l)`, where the sum is over all slots `j` and all
`l ≤ k`. -/
def Hom.onFibre (A : G.Hom G') (s : M) : G.FibreSeries s →ₗ[ℝ] G'.FibreSeries s where
  toFun v i k := ∑ j, ∑ p ∈ Finset.antidiagonal k, A.coeff i j p.1 s (v j p.2)
  map_add' v v' := by
    funext i k
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext i k
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- A map of degree zero preserves the degree. -/
theorem Hom.onFibre_mem (A : G.Hom G') {D : ℤ} {s : M} {v : G.FibreSeries s}
    (hv : v ∈ G.fibrePart D s) : A.onFibre s v ∈ G'.fibrePart D s := by
  refine fun i k ne ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_
  by_cases h : (p.1.degree : ℤ) = G.weight j - G'.weight i
  · have sum := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
    rw [map_add] at sum
    rw [hv j p.2 (by omega), map_zero]
  · exact A.coeff_eq_zero i j p.1 h s _

/-- The sum over the decompositions of a multi-index `k` into two summands of which the second one
is at least `l` is the sum over the decompositions of `k - l`. -/
private theorem sum_antidiagonal_shift {N : Type*} [AddCommMonoid N] (k l : Fin c →₀ ℕ)
    (f : (Fin c →₀ ℕ) → (Fin c →₀ ℕ) → N) :
    ∑ p ∈ Finset.antidiagonal k, (if l ≤ p.2 then f p.1 (p.2 - l) else 0) =
      if l ≤ k then ∑ p ∈ Finset.antidiagonal (k - l), f p.1 p.2 else 0 := by
  split_ifs with le
  · rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ (p.1, p.2 - l)) (fun p ↦ (p.1, p.2 + l)) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) fun p _ ↦ rfl
    · obtain ⟨sum, le'⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_antidiagonal] at sum ⊢
      rw [← sum, add_tsub_assoc_of_le le']
    · rw [Finset.mem_antidiagonal] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, le_add_self⟩
      rw [← add_assoc, hp, tsub_add_cancel_of_le le]
    · exact Prod.ext rfl (tsub_add_cancel_of_le (Finset.mem_filter.mp hp).2)
    · exact Prod.ext rfl (add_tsub_cancel_right p.2 l)
  · refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun le' ↦ le (le'.trans ?_)
    exact le_add_self.trans (Finset.mem_antidiagonal.mp hp).le

/-- The action of a map commutes with the products with monomials. -/
theorem Hom.onFibre_shift (A : G.Hom G') (l : Fin c →₀ ℕ) (s : M) (v : G.FibreSeries s) :
    A.onFibre s (G.shift l s v) = G'.shift l s (A.onFibre s v) := by
  funext i k
  change ∑ j, ∑ p ∈ Finset.antidiagonal k,
      A.coeff i j p.1 s (if l ≤ p.2 then v j (p.2 - l) else 0) =
    if l ≤ k then ∑ j, ∑ p ∈ Finset.antidiagonal (k - l), A.coeff i j p.1 s (v j p.2) else 0
  have slot (j : G.Index) : ∑ p ∈ Finset.antidiagonal k,
      A.coeff i j p.1 s (if l ≤ p.2 then v j (p.2 - l) else 0) =
        if l ≤ k then ∑ p ∈ Finset.antidiagonal (k - l), A.coeff i j p.1 s (v j p.2) else 0 := by
    rw [← sum_antidiagonal_shift k l fun a b ↦ A.coeff i j a s (v j b)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [apply_ite (A.coeff i j p.1 s), map_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ slot j]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

/-- A map of degree zero between graded vector bundles as a map between the graded modules
`⨁ j, 𝒫 ⊗ G_j`. On the sections of every degree it acts by the formula
`(A σ)_(i,k) = ∑ A_(i,j,l) σ_(j,k-l)`. -/
def Hom.toGradedSheafHom (A : G.Hom G') : G.toGradedSheaf.Hom G'.toGradedSheaf where
  part _ :=
    { toLinearMap s := (A.onFibre s).restrict fun _ hv ↦ A.onFibre_mem hv
      smoothAt hσ i _ := (G'.bundle i).smoothAt_sum _ fun j _ ↦
        (G'.bundle i).smoothAt_sum _ fun p _ ↦ (A.coeff i j p.1).smoothAt (hσ j p.2) }
  part_monomial _ s v := Subtype.ext (A.onFibre_shift _ s v.1)

end Action

/-! ### Every map of degree zero is given by its coefficients -/

section Coefficients

variable {G G' : GradedBundle c I M}

open scoped Classical in
/-- The vector `1 ⊗ v` of degree `w_j`, for a vector `v` in the fibre of `G_j` over `s`. -/
private def oneTmul (G : GradedBundle c I M) (j : G.Index) (s : M) :
    (G.bundle j).Fibre s →ₗ[ℝ] G.fibrePart (G.weight j) s :=
  (LinearMap.single ℝ (fun i ↦ (Fin c →₀ ℕ) → (G.bundle i).Fibre s) j ∘ₗ
    LinearMap.single ℝ (fun _ ↦ (G.bundle j).Fibre s) 0).codRestrict _ fun v i k ne ↦ by
      change (Pi.single j (Pi.single 0 v) : G.FibreSeries s) i k = 0
      obtain rfl | hi := eq_or_ne i j
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne]
        rintro rfl
        exact ne (by simp)
      · rw [Pi.single_eq_of_ne hi]
        rfl

private theorem oneTmul_apply_same (j : G.Index) (s : M) (v : (G.bundle j).Fibre s)
    (k : Fin c →₀ ℕ) : (G.oneTmul j s v).1 j k = if k = 0 then v else 0 := by
  classical
  change (Pi.single j (Pi.single 0 v) : G.FibreSeries s) j k = _
  rw [Pi.single_eq_same, Pi.single_apply]

private theorem oneTmul_apply_ne {i j : G.Index} (h : i ≠ j) (s : M) (v : (G.bundle j).Fibre s)
    (k : Fin c →₀ ℕ) : (G.oneTmul j s v).1 i k = 0 := by
  classical
  change (Pi.single j (Pi.single 0 v) : G.FibreSeries s) i k = 0
  rw [Pi.single_eq_of_ne h]
  rfl

/-- The coefficients of a map are the coefficients of the images of the vectors `1 ⊗ v`. -/
private theorem Hom.onFibre_oneTmul (A : G.Hom G') (j : G.Index) (s : M) (v : (G.bundle j).Fibre s)
    (i : G'.Index) (l : Fin c →₀ ℕ) :
    A.onFibre s (G.oneTmul j s v).1 i l = A.coeff i j l s v := by
  change ∑ j', ∑ p ∈ Finset.antidiagonal l, A.coeff i j' p.1 s ((G.oneTmul j s v).1 j' p.2) = _
  rw [Finset.sum_eq_single j (fun j' _ ne ↦ Finset.sum_eq_zero fun p _ ↦ by
    rw [oneTmul_apply_ne ne, map_zero]) (by simp), Finset.sum_eq_single (l, 0)]
  · rw [oneTmul_apply_same, ite_eq_left rfl]
  · intro p hp ne
    rw [oneTmul_apply_same, ite_eq_right, map_zero]
    intro zero
    have sum := Finset.mem_antidiagonal.mp hp
    rw [zero, add_zero] at sum
    exact ne (Prod.ext sum zero)
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero l))).elim

/-- Every vector `v` of degree `D` is a finite sum of products `y ^ k (1 ⊗ v_(j,k))`. So a map of
degree zero from the module `⨁ j, 𝒫 ⊗ G_j` is determined by the images of the vectors `1 ⊗ v`. -/
private theorem hom_ext {K : GradedSheaf c I M} {A B : G.toGradedSheaf.Hom K}
    (h : ∀ j s v, A.part (G.weight j) s (G.oneTmul j s v) =
      B.part (G.weight j) s (G.oneTmul j s v)) : A = B := by
  classical
  refine GradedSheaf.Hom.ext <| funext fun D ↦ SectionSheaf.Hom.ext <| funext fun s ↦
    LinearMap.ext fun (v : G.fibrePart D s) ↦ ?_
  -- the multi-indices `k` with `|k| + w_j = D`
  let S (j : G.Index) : Set (Fin c →₀ ℕ) := {k | (k.degree : ℤ) + G.weight j = D}
  have finite (j : G.Index) : (S j).Finite :=
    (Finsupp.finite_of_degree_le (D - G.weight j).toNat).subset
      fun k (hk : (k.degree : ℤ) + G.weight j = D) ↦ by
        change k.degree ≤ _
        omega
  have (j : G.Index) : Fintype (S j) := (finite j).fintype
  let u (j : G.Index) (k : S j) : (G.toGradedSheaf.part D).Fibre s :=
    G.toGradedSheaf.monomial k.1 k.2 s (G.oneTmul j s (v.1 j k.1))
  have value (i j : G.Index) (k : S j) (m : Fin c →₀ ℕ) :
      (show G.fibrePart D s from u j k).1 i m = if i = j ∧ m = k.1 then v.1 i m else 0 := by
    change (if k.1 ≤ m then (G.oneTmul j s (v.1 j k.1)).1 i (m - k.1) else 0) = _
    obtain rfl | hi := eq_or_ne i j
    · rw [oneTmul_apply_same]
      obtain rfl | hm := eq_or_ne m k.1
      · simp
      · refine Eq.trans ?_ (ite_eq_right fun e ↦ hm e.2).symm
        split_ifs with le zero
        · exact (hm (le_antisymm (tsub_eq_zero_iff_le.mp zero) le)).elim
        · rfl
        · rfl
    · rw [oneTmul_apply_ne hi, ite_self, ite_eq_right fun e ↦ hi e.1]
  have sum : v = ∑ j, ∑ k, u j k := by
    refine Subtype.ext <| funext fun i ↦ funext fun m ↦ ?_
    let ev : (G.toGradedSheaf.part D).Fibre s →ₗ[ℝ] (G.bundle i).Fibre s :=
      LinearMap.proj m ∘ₗ LinearMap.proj i ∘ₗ (G.fibrePart D s).subtype
    have terms : ev (∑ j, ∑ k, u j k) =
        ∑ j, ∑ k : S j, if i = j ∧ m = k.1 then v.1 i m else 0 := by
      simp only [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ value i j k m
    refine Eq.trans ?_ terms.symm
    by_cases hm : m ∈ S i
    · rw [Finset.sum_eq_single i (fun j _ ne ↦ Finset.sum_eq_zero fun k _ ↦
        ite_eq_right fun e ↦ ne e.1.symm) (by simp), Finset.sum_eq_single (⟨m, hm⟩ : S i)
          (fun k _ ne ↦ ite_eq_right fun e ↦ ne (Subtype.ext e.2.symm)) (by simp)]
      exact (ite_eq_left ⟨rfl, rfl⟩).symm
    · rw [v.2 i m hm]
      simp
  have image (C : G.toGradedSheaf.Hom K) : C.part D s v = ∑ j, ∑ k, C.part D s (u j k) :=
    (congrArg (C.part D s) sum).trans (by simp only [map_sum])
  have same (j : G.Index) (k : S j) : A.part D s (u j k) = B.part D s (u j k) :=
    (A.part_monomial _ s _).trans ((congrArg _ (h j s _)).trans (B.part_monomial _ s _).symm)
  exact (image A).trans ((Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    same j k).trans (image B).symm)

/-- **Every map of degree zero between the modules `⨁ j, 𝒫 ⊗ G_j` that is linear over the
polynomials is given by bundle maps**, and the bundle maps are unique. The bundle map `A_(i,j,l)`
sends a vector `v` of `G_j` to the coefficient of `y ^ l` in the slot `i` of the image of
`1 ⊗ v`. -/
theorem Hom.toGradedSheafHom_bijective :
    Function.Bijective (Hom.toGradedSheafHom (G := G) (G' := G')) := by
  constructor
  · intro A B h
    refine Hom.ext <| funext fun i ↦ funext fun j ↦ funext fun l ↦ SectionSheaf.Hom.ext <|
      funext fun s ↦ LinearMap.ext fun v ↦ ?_
    refine (A.onFibre_oneTmul j s v i l).symm.trans (Eq.trans ?_ (B.onFibre_oneTmul j s v i l))
    exact congrArg (fun C : G.toGradedSheaf.Hom G'.toGradedSheaf ↦
      (show G'.fibrePart (G.weight j) s from C.part (G.weight j) s (G.oneTmul j s v)).1 i l) h
  · intro A
    let a (j : G.Index) (s : M) : (G.bundle j).Fibre s →ₗ[ℝ] G'.fibrePart (G.weight j) s :=
      A.part (G.weight j) s ∘ₗ G.oneTmul j s
    let coeff (i : G'.Index) (j : G.Index) (l : Fin c →₀ ℕ) : (G.bundle j).Hom (G'.bundle i) :=
      { toLinearMap s := LinearMap.proj l ∘ₗ LinearMap.proj i ∘ₗ
          (G'.fibrePart (G.weight j) s).subtype ∘ₗ a j s
        smoothAt {σ s} hσ := (A.part (G.weight j)).smoothAt (σ := fun t ↦ G.oneTmul j t (σ t))
          (s := s) (fun j' k ↦ by
            obtain rfl | ne := eq_or_ne j' j
            · simp only [oneTmul_apply_same]
              split_ifs
              · exact hσ
              · exact (G.bundle j').smoothAt_zero s
            · simp only [oneTmul_apply_ne ne]
              exact (G.bundle j').smoothAt_zero s) i l }
    let A' : G.Hom G' := ⟨coeff, fun i j l ne s v ↦ (a j s v).2 i l fun e ↦ ne (by omega)⟩
    exact ⟨A', hom_ext fun j s v ↦ Subtype.ext <| funext fun i ↦ funext fun l ↦
      A'.onFibre_oneTmul j s v i l⟩

end Coefficients

/-! ### Formal power series with coefficients in the sections -/

/-- The completed module of a graded vector bundle over an open set `U`: the formal power series in
the normal variables whose coefficients are sections of the bundles over `U`. Such a series consists
of a section `σ_(j,k)` of `G_j` for every slot `j` and every multi-index `k`. -/
abbrev Series (G : GradedBundle c I M) (U : Opens M) : Type :=
  ∀ j, (Fin c →₀ ℕ) → (G.bundle j).sections U

section Series

variable {G'' G G' : GradedBundle c I M}

/-- The action of a map of degree zero on the formal power series with coefficients in the sections
over `U`, by the formula `(A σ)_(i,k) = ∑ A_(i,j,l) σ_(j,k-l)`, where the sum is over all slots `j`
and all `l ≤ k`. -/
def Hom.onSeries (A : G.Hom G') (U : Opens M) : G.Series U →ₗ[ℝ] G'.Series U where
  toFun σ i k := ∑ j, ∑ p ∈ Finset.antidiagonal k, (A.coeff i j p.1).onSections U (σ j p.2)
  map_add' σ τ := by
    funext i k
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r σ := by
    funext i k
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- At every point the action on the formal power series with coefficients in the sections is the
action on the formal power series with coefficients in the fibres. -/
theorem Hom.onSeries_apply (A : G.Hom G') {U : Opens M} (σ : G.Series U) (i : G'.Index)
    (k : Fin c →₀ ℕ) (s : U) :
    (A.onSeries U σ i k).1 s = A.onFibre s (fun j l ↦ (σ j l).1 s) i k := by
  change (∑ j, ∑ p ∈ Finset.antidiagonal k, (A.coeff i j p.1).onSections U (σ j p.2)).1 s = _
  simp only [Submodule.coe_sum, Finset.sum_apply]
  rfl

variable (G) in
/-- The formal power series with coefficients in the sections over `U`, sorted by the total degree:
they are the elements of the product over all `D` of the spaces of sections of the homogeneous
components of degree `D`. The series `σ` corresponds to the family of the finite sums
`∑ y ^ k ⊗ σ_(j,k)` over the pairs `(j, k)` with `|k| + w_j = D`. -/
def seriesEquiv (U : Opens M) : G.Series U ≃ₗ[ℝ] G.toGradedSheaf.Completion U where
  toFun σ D := ⟨fun s ↦ ⟨fun j k ↦ if (k.degree : ℤ) + G.weight j = D then (σ j k).1 s else 0,
      fun _ _ ne ↦ ite_eq_right ne⟩, by
    choose τ hτ e using fun j k ↦ (σ j k).2
    refine ⟨fun s ↦ ⟨fun j k ↦ if (k.degree : ℤ) + G.weight j = D then τ j k s else 0,
      fun _ _ ne ↦ ite_eq_right ne⟩, fun s hs j k ↦ ?_, fun s ↦ Subtype.ext <| funext fun j ↦
        funext fun k ↦ congrArg (fun v : (G.bundle j).Fibre s ↦
          if (k.degree : ℤ) + G.weight j = D then v else 0) (e j k s)⟩
    change (G.bundle j).SmoothAt
      (fun t ↦ if (k.degree : ℤ) + G.weight j = D then τ j k t else 0) s
    split_ifs
    · exact hτ j k s hs
    · exact (G.bundle j).smoothAt_zero s⟩
  map_add' σ τ := by
    refine funext fun D ↦ Subtype.ext <| funext fun s ↦ Subtype.ext <| funext fun j ↦
      funext fun k ↦ ?_
    change (if _ then (σ j k).1 s + (τ j k).1 s else 0) =
      (if _ then (σ j k).1 s else 0) + if _ then (τ j k).1 s else 0
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' r σ := by
    refine funext fun D ↦ Subtype.ext <| funext fun s ↦ Subtype.ext <| funext fun j ↦
      funext fun k ↦ ?_
    change (if _ then r • (σ j k).1 s else 0) = r • if _ then (σ j k).1 s else 0
    split_ifs
    · rfl
    · exact (smul_zero r).symm
  invFun z j k := ⟨fun s ↦ ((z (k.degree + G.weight j)).1 s).1 j k, by
    obtain ⟨τ, hτ, e⟩ := (z (k.degree + G.weight j)).2
    exact ⟨fun s ↦ (τ s).1 j k, fun s hs ↦ hτ s hs j k,
      fun s ↦ congrArg (fun v : G.fibrePart (k.degree + G.weight j) s ↦ v.1 j k) (e s)⟩⟩
  left_inv σ := funext fun j ↦ funext fun k ↦ Subtype.ext <| funext fun s ↦ ite_eq_left rfl
  right_inv z := by
    refine funext fun D ↦ Subtype.ext <| funext fun s ↦ Subtype.ext <| funext fun j ↦
      funext fun k ↦ ?_
    change (if (k.degree : ℤ) + G.weight j = D then
      ((z (k.degree + G.weight j)).1 s).1 j k else 0) = ((z D).1 s).1 j k
    split_ifs with h
    · rw [h]
    · exact (((z D).1 s).2 j k h).symm

/-- Sorting by the total degree is compatible with the maps of degree zero. -/
theorem seriesEquiv_onSeries (A : G.Hom G') {U : Opens M} (σ : G.Series U) :
    G'.seriesEquiv U (A.onSeries U σ) =
      A.toGradedSheafHom.completion U (G.seriesEquiv U σ) := by
  refine funext fun D ↦ Subtype.ext <| funext fun s ↦ Subtype.ext <| funext fun i ↦
    funext fun k ↦ ?_
  let v : G.FibreSeries s := fun j l ↦
    if (l.degree : ℤ) + G.weight j = D then (σ j l).1 s else 0
  change (if (k.degree : ℤ) + G'.weight i = D then (A.onSeries U σ i k).1 s else 0) =
    A.onFibre s v i k
  split_ifs with h
  · rw [A.onSeries_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases h' : (p.1.degree : ℤ) = G.weight j - G'.weight i
    · have sum := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
      rw [map_add] at sum
      exact congrArg _ (ite_eq_left (by omega)).symm
    · exact (A.coeff_eq_zero i j p.1 h' s _).trans (A.coeff_eq_zero i j p.1 h' s _).symm
  · exact (A.onFibre_mem (v := v) (fun _ _ ne ↦ ite_eq_right ne) i k h).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Exactness of the completions of graded vector bundles.** Let `M` be a finite-dimensional
`σ`-compact Hausdorff manifold, and let `G'' → G → G'` be maps of degree zero between graded vector
bundles. If in every degree `D` the sequence of the homogeneous components is exact as a sequence of
sheaves, then the sequence of the completions over every open set `U` is exact: a formal power
series in the normal variables whose coefficients are sections over `U` is annihilated by `A` if and
only if it is the image under `B` of such a series. -/
theorem exact_onSeries {B : G''.Hom G} {A : G.Hom G'}
    (h : GradedSheaf.SheafExact B.toGradedSheafHom A.toGradedSheafHom) (U : Opens M) :
    Function.Exact (B.onSeries U) (A.onSeries U) := by
  have left : B.toGradedSheafHom.completion U ∘ₗ (G''.seriesEquiv U).toLinearMap =
      (G.seriesEquiv U).toLinearMap ∘ₗ B.onSeries U :=
    LinearMap.ext fun σ ↦ (seriesEquiv_onSeries B σ).symm
  have right : A.toGradedSheafHom.completion U ∘ₗ (G.seriesEquiv U).toLinearMap =
      (G'.seriesEquiv U).toLinearMap ∘ₗ A.onSeries U :=
    LinearMap.ext fun σ ↦ (seriesEquiv_onSeries A σ).symm
  exact (Function.Exact.iff_of_ladder_linearEquiv left right).mp (h.exact_completion U)

/-- **Exactness of completed complexes of graded vector bundles** (Lemma 2.3 of the paper, second
part). Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold, and let
`0 → G_m → ⋯ → G₁ → G₀` be a finite complex of graded vector bundles with maps of degree zero. If
every homogeneous component is exact at all terms after `G₀` as a complex of sheaves, then the
complex is exact at these terms on the formal power series in the normal variables whose
coefficients are sections over an open set `U`, and its map at the left end is injective. The
complex is indexed by all natural numbers, and the bundles after `G_m` are zero. -/
theorem exact_onSeries_of_complex {G : ℕ → GradedBundle c I M} (d : ∀ i, (G (i + 1)).Hom (G i))
    {m : ℕ} (zero : ∀ i, m < i → ∀ j s, Subsingleton (((G i).bundle j).Fibre s))
    (ex : ∀ i, GradedSheaf.SheafExact (d (i + 1)).toGradedSheafHom (d i).toGradedSheafHom)
    (U : Opens M) :
    (∀ i, Function.Exact ((d (i + 1)).onSeries U) ((d i).onSeries U)) ∧
      ∀ i, m ≤ i + 1 → Function.Injective ((d i).onSeries U) := by
  refine ⟨fun i ↦ exact_onSeries (ex i) U, fun i hi ↦ ?_⟩
  have (j : (G (i + 1 + 1)).Index) (s : M) := zero (i + 1 + 1) (Nat.lt_succ_of_le hi) j s
  exact GradedSheaf.injective_of_exact (exact_onSeries (ex i) U)

end Series

/-! ### Free and locally free graded modules -/

/-- The graded vector bundle whose slots are smooth vector bundles `W j` over `M` with the model
fibres `F j` and the weights `w j`. -/
def ofBundles {ι : Type} [Fintype ι] (w : ι → ℤ) (F : ι → Type) [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace ℝ (F j)] (W : ι → M → Type) [∀ j, TopologicalSpace (TotalSpace (F j) (W j))]
    [∀ j s, TopologicalSpace (W j s)] [∀ j s, AddCommGroup (W j s)] [∀ j s, Module ℝ (W j s)]
    [∀ j, FiberBundle (F j) (W j)] [∀ j, VectorBundle ℝ (F j) (W j)] : GradedBundle c I M where
  Index := ι
  weight := w
  bundle j := .ofBundle I (F j) (W j)

/-- The graded free module over the polynomials with `n` generators, of which the `j`-th one has the
weight `w j`. Its slots are trivial line bundles. -/
def free {n : ℕ} (w : Fin n → ℤ) : GradedBundle c I M :=
  ofBundles w (fun _ ↦ ℝ) fun _ ↦ Bundle.Trivial M ℝ

end GradedBundle

namespace GradedSheaf

/-- An isomorphism between two graded modules over an open set `U`: isomorphisms between the
homogeneous components over `U` that commute with the products with monomials. -/
structure IsoOn (U : Opens M) (G G' : GradedSheaf c I M) where
  /-- The isomorphism between the components of degree `D`. -/
  part : ∀ D, SectionSheaf.IsoOn U (G.part D) (G'.part D)
  /-- The isomorphism commutes with the products with monomials. -/
  part_monomial : ∀ {k : Fin c →₀ ℕ} {D D' : ℤ} (h : (k.degree : ℤ) + D = D') (s : U)
    (v : (G.part D).Fibre s), (part D').toLinearEquiv s (G.monomial k h s v) =
      G'.monomial k h s ((part D).toLinearEquiv s v)

/-- **Finite graded locally free modules.** Near every point the graded module is isomorphic to a
graded free module over the polynomials with finitely many generators. -/
def IsLocallyFree (G : GradedSheaf c I M) : Prop :=
  ∀ s₀ : M, ∃ (U : Opens M) (n : ℕ) (w : Fin n → ℤ), s₀ ∈ U ∧
    Nonempty (IsoOn U G (GradedBundle.free w).toGradedSheaf)

end GradedSheaf

namespace GradedBundle

section LocallyFree

variable {G : GradedBundle c I M} {V : Opens M} {n : G.Index → ℕ} {N : ℕ}

/-- The coordinates of the vectors in a fibre with respect to an isomorphism with a free sheaf. -/
private def coord {F : SectionSheaf I M} {n : ℕ} (e : SectionSheaf.IsoOn V F (.free I M n))
    (s : V) : F.Fibre s ≃ₗ[ℝ] (Fin n → ℝ) := e.toLinearEquiv s

/-- A section is smooth at a point if and only if its coordinates are. -/
private theorem smoothAt_iff_coord {F : SectionSheaf I M} {n : ℕ}
    (e : SectionSheaf.IsoOn V F (.free I M n)) {σ : ∀ s, F.Fibre s} {τ : M → Fin n → ℝ}
    (h : ∀ s : V, τ s = coord e s (σ s)) (s : V) :
    F.SmoothAt σ s ↔ ∀ x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t ↦ τ t x) s :=
  (e.smoothAt_iff h s).trans (SectionSheaf.smoothAt_trivial_iff.trans contMDiffAt_pi_module_iff)

/-- The coordinates of the vectors of degree `D`, if all slots are free and the pairs of a slot and
a basis vector of this slot are numbered. -/
private def coordinates (e : ∀ j, SectionSheaf.IsoOn V (G.bundle j) (.free I M (n j)))
    (a : (Σ j, Fin (n j)) ≃ Fin N) (D : ℤ) (s : V) : G.fibrePart D s ≃ₗ[ℝ]
      (free (c := c) (I := I) (M := M) fun b ↦ G.weight (a.symm b).1).fibrePart D s where
  toFun v := ⟨fun b k ↦ coord (e (a.symm b).1) s (v.1 (a.symm b).1 k) (a.symm b).2,
    fun b k ne ↦ congrFun ((congrArg (coord (e (a.symm b).1) s) (v.2 _ k ne)).trans
      (map_zero _)) (a.symm b).2⟩
  map_add' v v' := Subtype.ext <| funext fun b ↦ funext fun k ↦
    congrFun (map_add (coord (e (a.symm b).1) s) (v.1 _ k) (v'.1 _ k)) _
  map_smul' r v := Subtype.ext <| funext fun b ↦ funext fun k ↦
    congrFun (map_smul (coord (e (a.symm b).1) s) r (v.1 _ k)) _
  invFun u := ⟨fun j k ↦ (coord (e j) s).symm fun x ↦ u.1 (a ⟨j, x⟩) k, fun j k ne ↦ by
    have zero : (fun x ↦ u.1 (a ⟨j, x⟩) k) = (0 : Fin (n j) → ℝ) :=
      funext fun x ↦ u.2 (a ⟨j, x⟩) k (by
        change (k.degree : ℤ) + G.weight (a.symm (a ⟨j, x⟩)).1 ≠ D
        rwa [a.symm_apply_apply])
    exact (congrArg (coord (e j) s).symm zero).trans (map_zero _)⟩
  left_inv v := by
    refine Subtype.ext <| funext fun j ↦ funext fun k ↦ (coord (e j) s).symm_apply_eq.mpr ?_
    exact funext fun x ↦ congrArg (fun q : Σ j, Fin (n j) ↦ coord (e q.1) s (v.1 q.1 k) q.2)
      (a.symm_apply_apply ⟨j, x⟩)
  right_inv u := by
    refine Subtype.ext <| funext fun b ↦ funext fun k ↦ ?_
    refine (congrFun ((coord (e (a.symm b).1) s).apply_symm_apply _) _).trans ?_
    exact congrArg (fun b ↦ u.1 b k) (a.apply_symm_apply b)

/-- If the slots of a graded vector bundle are locally free of finite rank, for example vector
bundles of finite rank, then the graded module `⨁ j, 𝒫 ⊗ G_j` is finite graded locally free. -/
theorem isLocallyFree (h : ∀ j, (G.bundle j).IsLocallyFree) : G.toGradedSheaf.IsLocallyFree := by
  intro s₀
  choose U n mem iso using fun j ↦ h j s₀
  -- all slots are free over the intersection `V` of the neighborhoods
  let V : Opens M := ⟨⋂ j, U j, isOpen_iInter_of_finite fun j ↦ (U j).isOpen⟩
  let e (j : G.Index) : SectionSheaf.IsoOn V (G.bundle j) (.free I M (n j)) :=
    (iso j).some.mono fun _ hs ↦ Set.mem_iInter.mp hs j
  -- the generators are numbered by the pairs of a slot and a basis vector
  let a : (Σ j, Fin (n j)) ≃ Fin (Fintype.card (Σ j, Fin (n j))) := Fintype.equivFin _
  refine ⟨V, _, fun b ↦ G.weight (a.symm b).1, Set.mem_iInter.mpr mem,
    ⟨⟨fun D ↦ ⟨coordinates e a D, fun {σ τ} hτ s ↦ ?_⟩, fun {k D D'} _ s v ↦ ?_⟩⟩⟩
  · have smooth (j : G.Index) (k : Fin c →₀ ℕ) :
        (G.bundle j).SmoothAt (fun t ↦ (σ t).1 j k) s ↔
          ∀ x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun t ↦ (τ t).1 (a ⟨j, x⟩) k) s := by
      refine smoothAt_iff_coord (τ := fun t x ↦ (τ t).1 (a ⟨j, x⟩) k) (e j) (fun t ↦ ?_) s
      rw [hτ t]
      exact funext fun x ↦ congrArg
        (fun q : Σ j, Fin (n j) ↦ coord (e q.1) t ((σ t).1 q.1 k) q.2) (a.symm_apply_apply ⟨j, x⟩)
    refine ⟨fun hσ b k ↦ SectionSheaf.smoothAt_trivial_iff.mpr ?_, fun hτ' j k ↦ (smooth j k).mpr
      fun x ↦ SectionSheaf.smoothAt_trivial_iff.mp (hτ' (a ⟨j, x⟩) k)⟩
    exact a.apply_symm_apply b ▸ (smooth (a.symm b).1 k).mp (hσ _ k) (a.symm b).2
  · refine Subtype.ext <| funext fun b ↦ funext fun l ↦ ?_
    change coord (e (a.symm b).1) s (if k ≤ l then v.1 (a.symm b).1 (l - k) else 0) (a.symm b).2 =
      if k ≤ l then coord (e (a.symm b).1) s (v.1 (a.symm b).1 (l - k)) (a.symm b).2 else 0
    split_ifs
    · rfl
    · rw [map_zero]
      rfl

end LocallyFree

end GradedBundle

end Resolution
