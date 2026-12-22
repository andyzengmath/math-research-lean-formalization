module

public import Submersion.Formal.Common
public import Submersion.Formal.Kernel

/-!
# Common divisors for the base-flat ideal

A tuple of flat representatives is divided in one application of
parameterized division. The divisor is positive off zero. Density
of the punctured base gives cancellation also on joint germs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open Division

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem regular_comm {R : Type} [CommRing R] {a : R} (h : IsLeftRegular a) :
    IsRegular a :=
  ⟨h, fun x y e ↦ h ((mul_comm a x).trans (e.trans (mul_comm y a)))⟩

theorem cancel_on [NeZero d] {f g r : Coord d → ℝ} {U : Set (Coord d)}
    (hu : U ∈ 𝓝 0) (sf : Continuous f) (sg : Continuous g) (zero : ∀ x, r x = 0 ↔ x = 0)
    (h : ∀ x ∈ U, r x * f x = r x * g x) : EqOn f g U := by
  have away (x) (hx : x ∈ U) (ne : x ≠ 0) : f x = g x :=
    mul_left_cancel₀ (mt (zero x).mp ne) (h x hx)
  intro x hx
  rcases eq_or_ne x 0 with rfl | ne
  · apply tendsto_nhds_unique_of_eventuallyEq
      ((sf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:Coord d)}ᶜ)))
      ((sg.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with t nt ht
    exact away t ht nt
  exact away _ hx ne

theorem base_regular [NeZero d] (r : Smooth (Coord d)) (zero : ∀ x, r.val x = 0 ↔ x = 0) :
    IsRegular (germ (𝓝 0) r) := by
  apply regular_comm
  intro f g eq
  obtain ⟨f, rfl⟩ := germ_surjective _ f
  obtain ⟨g, rfl⟩ := germ_surjective _ g
  change germ _ r * germ _ f = germ _ r * germ _ g at eq
  rw [← map_mul, ← map_mul, germ_eq] at eq
  obtain ⟨U, h, e⟩ := eventually_iff_exists_mem.mp eq
  exact germ_eq.mpr (mem_of_superset h
    (fun x hx ↦ cancel_on h (smooth f).continuous (smooth g).continuous zero e hx))

theorem joint_regular_element [NeZero d] (r : Smooth (Coord d))
    (zero : ∀ x, r.val x = 0 ↔ x = 0) :
    IsRegular (pointProjection _ P (germ (𝓝 0) r)) := by
  apply regular_comm
  intro f g eq
  obtain ⟨f, rfl⟩ := germ_surjective _ f
  obtain ⟨g, rfl⟩ := germ_surjective _ g
  change germ (𝓝 0) (projection _ P r) * germ _ f =
    germ (𝓝 0) (projection _ P r) * germ _ g at eq
  rw [← map_mul, ← map_mul, germ_eq] at eq
  obtain ⟨U, h, V, k, e⟩ := mem_nhds_prod_iff.mp eq
  refine germ_eq.mpr (mem_nhds_prod_iff.mpr ⟨U, h, V, k, ?_⟩)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact cancel_on h (smooth (slice y f)).continuous (smooth (slice y g)).continuous zero
    (fun t ht ↦ e (show (t,y) ∈ U ×ˢ V from ⟨ht,hy⟩)) hx

variable {ι : Type} [Fintype ι]

theorem simultaneous (f : ι → Smooth (Coord d)) (flat : ∀ i, FlatAlong {0} (f i).val) :
    ∃ (r : Smooth (Coord d)) (g : ι → Smooth (Coord d)),
      FlatAlong {0} r.val ∧ (∀ x, r.val x = 0 ↔ x = 0) ∧
      (∀ i, FlatAlong {0} (g i).val) ∧ ∀ i, f i = r * g i := by
  let F (x : Coord d) (i : ι) := (f i).val x
  have sf : ContDiff ℝ ∞ F := contDiff_pi.mpr fun i ↦ smooth _
  have flatF : FlatAlong {0} F := by
    intro x hx n
    apply ContinuousMultilinearMap.ext
    intro v
    funext i
    let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have z : iteratedFDeriv ℝ n (L ∘ F) x = 0 := flat i x hx n
    rw [L.iteratedFDeriv_comp_left sf.contDiffAt (by simp)] at z
    exact DFunLike.congr_fun z v
  obtain ⟨r, G, sr, _, zero, fr, sg, fg, eq⟩ :=
    parameterized isClosed_singleton (sf.comp contDiff_fst)
      (flatF.comp_fst (P := ℝ) sf)
  let incl := ContinuousLinearMap.inl ℝ (Coord d) ℝ
  let H := G ∘ incl
  have sh := sg.comp incl.contDiff
  have fh : FlatAlong {0} H := by
    intro x hx n
    rw [show H = G ∘ incl from rfl, incl.iteratedFDeriv_comp_right sg _ (by simp),
      fg _ (show incl x ∈ Division.over ℝ {0} from hx)]
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  let L (i : ι) := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  let g (i) : Smooth (Coord d) := ⟨L i ∘ H, (L i).contDiff.comp sh⟩
  refine ⟨⟨r,sr⟩, g, fr, zero, ?_, ?_⟩
  · intro i x hx n
    change iteratedFDeriv ℝ n (L i ∘ H) x = 0
    rw [(L i).iteratedFDeriv_comp_left sh.contDiffAt (by simp), fh _ hx]
    apply ContinuousMultilinearMap.ext
    intro v
    exact (L i).map_zero
  intro i
  apply Subtype.ext
  funext x
  exact congrFun (eq x 0) i

theorem common [NeZero d] : Common (pointProjection (Coord d) P) (flatIdeal d) := by
  intro ι _ x
  choose f hf using fun i ↦ germ_surjective _ (x i).val
  have flat (i) := (mem_flatIdeal (f i)).mp ((hf i).symm ▸ (x i).property)
  obtain ⟨r, g, fr, zero, fg, e⟩ := simultaneous f flat
  refine ⟨⟨_, (mem_flatIdeal r).mpr fr⟩, base_regular r zero, joint_regular_element r zero,
    fun i ↦ ⟨_, (mem_flatIdeal _).mpr (fg i)⟩, fun i ↦ ?_⟩
  rw [← hf, e, map_mul]

end Submersion.Formal
