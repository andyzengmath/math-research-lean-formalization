module

public import Resolution.Basic
public import Resolution.Analysis.Stratification

/-!
# Control data for stratifications

Control data in the sense of Thom and Mather for a stratification of a subset of a
finite-dimensional space consist of an open neighborhood `N i` of every stratum `S i`, a smooth
retraction `π i` of this neighborhood onto the stratum, and a smooth function `ρ i ≥ 0` on it whose
zero set is the stratum. The function plays the role of the squared distance from the stratum. For
two different strata the map `(π i, ρ i)` restricts to a submersion of `N i ∩ S j` to
`S i × (0, ∞)`, and the relations `π i (π j x) = π i x` and `ρ i (π j x) = ρ i x` hold wherever both
sides are defined. These are the axioms in the section on abstract prestratified sets of
J. Mather's *Notes on topological stability*, for neighborhoods that are open in the ambient space
and for smooth maps on them (`IsControlData`). The definition also requires that `N i` only meets
the strata whose closure contains `S i`, and that `N i` and `N j` are disjoint unless one of the
strata `S i`, `S j` is contained in the closure of the other one. For a locally finite
stratification with the condition of the frontier this can be achieved with smaller neighborhoods.

In the earlier section on control data of the same text, the neighborhoods are tubular
neighborhoods: images of open disc bundles in the normal bundles with an inner product, such that
`π i` is the projection of the bundle and `ρ i` is the square of the norm. The predicate `IsTube`
describes such neighborhoods in the case of a trivial normal bundle.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Control data** in the sense of Thom and Mather for the strata `S i` with the tangent spaces
`T i x`: neighborhoods `N i` of the strata, retractions `π i : N i → S i` and functions
`ρ i : N i → [0, ∞)`. The definition does not contain that the sets `S i` are a stratification with
the tangent spaces `T i x`; this is the separate predicate `IsWhitneyStratification`. -/
structure IsControlData {ι : Type} (S : ι → Set X) (T : ι → X → Submodule ℝ X) (N : ι → Set X)
    (π : ι → X → X) (ρ : ι → X → ℝ) : Prop where
  /-- The set `N i` is an open neighborhood of the stratum `S i`. -/
  isOpen : ∀ i, IsOpen (N i)
  subset : ∀ i, S i ⊆ N i
  /-- The map `π i` is a smooth retraction of `N i` onto the stratum. -/
  contDiffOn_proj : ∀ i, ContDiffOn ℝ ∞ (π i) (N i)
  mapsTo : ∀ i, Set.MapsTo (π i) (N i) (S i)
  proj_eq : ∀ i, ∀ x ∈ S i, π i x = x
  /-- The function `ρ i` is smooth and nonnegative, and the stratum is its zero set. -/
  contDiffOn_dist : ∀ i, ContDiffOn ℝ ∞ (ρ i) (N i)
  nonneg : ∀ i, ∀ x ∈ N i, 0 ≤ ρ i x
  dist_eq_zero_iff : ∀ i, ∀ x ∈ N i, ρ i x = 0 ↔ x ∈ S i
  /-- The neighborhood `N i` only meets strata whose closure contains `S i`. -/
  subset_closure : ∀ i j, (N i ∩ S j).Nonempty → S i ⊆ closure (S j)
  /-- The neighborhoods of two strata are disjoint, unless one of the strata is contained in the
  closure of the other one. -/
  comparable : ∀ i j, (N i ∩ N j).Nonempty → S i ⊆ closure (S j) ∨ S j ⊆ closure (S i)
  /-- The map `(π i, ρ i)` from `N i ∩ S j` to `S i × (0, ∞)` is a submersion: at every point its
  derivative maps the tangent space of `S j` onto the product of the tangent space of `S i` and
  of `ℝ`. -/
  submersion : ∀ i j, i ≠ j → ∀ x ∈ N i ∩ S j,
    (T j x).map ((fderiv ℝ (π i) x).prod (fderiv ℝ (ρ i) x) : X →ₗ[ℝ] X × ℝ) =
      (T i (π i x)).prod ⊤
  /-- The retraction to `S i` does not change if the retraction to another stratum is applied
  first, wherever both sides are defined. -/
  proj_proj : ∀ i j, i ≠ j → ∀ x ∈ N i ∩ N j, π j x ∈ N i → π i (π j x) = π i x
  /-- The distance from `S i` does not change under the retraction to another stratum, wherever both
  sides are defined. -/
  dist_proj : ∀ i j, i ≠ j → ∀ x ∈ N i ∩ N j, π j x ∈ N i → ρ i (π j x) = ρ i x

/-- Control data for a stratification restrict to control data for a part of the strata. -/
theorem IsControlData.comp {ι κ : Type} {S : ι → Set X} {T : ι → X → Submodule ℝ X}
    {N : ι → Set X} {π : ι → X → X} {ρ : ι → X → ℝ} (h : IsControlData S T N π ρ) {f : κ → ι}
    (hf : Function.Injective f) :
    IsControlData (fun k ↦ S (f k)) (fun k ↦ T (f k)) (fun k ↦ N (f k)) (fun k ↦ π (f k))
      fun k ↦ ρ (f k) where
  isOpen _ := h.isOpen _
  subset _ := h.subset _
  contDiffOn_proj _ := h.contDiffOn_proj _
  mapsTo _ := h.mapsTo _
  proj_eq _ := h.proj_eq _
  contDiffOn_dist _ := h.contDiffOn_dist _
  nonneg _ := h.nonneg _
  dist_eq_zero_iff _ := h.dist_eq_zero_iff _
  subset_closure _ _ := h.subset_closure _ _
  comparable _ _ := h.comparable _ _
  submersion _ _ ne := h.submersion _ _ (hf.ne ne)
  proj_proj _ _ ne := h.proj_proj _ _ (hf.ne ne)
  dist_proj _ _ ne := h.dist_proj _ _ (hf.ne ne)

/-- The set `N` is a **tubular neighborhood** of `S` with a trivial normal bundle of rank `k`, with
the retraction `π` and the squared distance `ρ`. This means that `N` is open, that `π` is a smooth
map from `N` to `S`, and that there are a smooth map `ν` from `N` to `ℝᵏ` and a smooth positive
function `ε` on `S` such that `x ↦ (π x, ν x)` is a diffeomorphism from `N` to the open disc bundle
`{(q, v) | q ∈ S, |v| ^ 2 < ε q}` that takes the points `q` of `S` to `(q, 0)`, and that
`ρ x = |ν x| ^ 2`. The inverse `ψ` is the restriction of a smooth map on an open subset `U` of the
product of the two spaces. -/
def IsTube (S N : Set X) (π : X → X) (ρ : X → ℝ) (k : ℕ) : Prop :=
  IsOpen N ∧ ContDiffOn ℝ ∞ π N ∧ Set.MapsTo π N S ∧ (∀ q ∈ S, q ∈ N ∧ π q = q ∧ ρ q = 0) ∧
    ∃ (ν : X → Coord k) (ε : X → ℝ) (U : Set (X × Coord k)) (ψ : X × Coord k → X),
      ContDiffOn ℝ ∞ ν N ∧ ContDiffOn ℝ ∞ ε N ∧ (∀ q ∈ S, 0 < ε q) ∧
        IsOpen U ∧ ContDiffOn ℝ ∞ ψ U ∧
        (∀ x ∈ N, ρ x = ∑ l, ν x l ^ 2 ∧ ∑ l, ν x l ^ 2 < ε (π x) ∧ ψ (π x, ν x) = x) ∧
        ∀ q ∈ S, ∀ v : Coord k, ∑ l, v l ^ 2 < ε q →
          (q, v) ∈ U ∧ ψ (q, v) ∈ N ∧ π (ψ (q, v)) = q ∧ ν (ψ (q, v)) = v

end Resolution
