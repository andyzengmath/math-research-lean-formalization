import Hopf.FlagSpace
import Hopf.AreaRank
import Hopf.TorusTangent

/-!
# Dimension of the frame velocities and their flat subspace

The angular velocities form a twelve-dimensional linear space. The
differential of the inverse coordinate change embeds it into the original
ambient columns. Its restriction to the area kernel has image exactly the
velocities of paths in the flat locus.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] flags flagSpeed areaSpeed frameSpeed encode decode

def admissibleFlags (z : Frame ℝ) : Submodule ℝ Columns :=
  flagSpace z.p (flags z.p z.u) (flags z.p z.v)

def frameMap (z : Frame ℝ) : admissibleFlags z →ₗ[ℝ] Columns :=
  (fderiv ℝ decode (angularColumns z)).toLinearMap.domRestrict (admissibleFlags z)

def areaMap (z : Frame ℝ) : admissibleFlags z →ₗ[ℝ] Total :=
  (areaRateMap (flags z.p z.u) (flags z.p z.v)).domRestrict (admissibleFlags z)

def frameSpace (z : Frame ℝ) : Submodule ℝ Columns := LinearMap.range (frameMap z)

def torusSpace (z : Frame ℝ) : Submodule ℝ Columns :=
  LinearMap.range ((frameMap z).domRestrict (LinearMap.ker (areaMap z)))

theorem finrank_admissibleFlags (z : Frame ℝ) : Module.finrank ℝ (admissibleFlags z) = 12 :=
  finrank_flagSpace z.hp (flags_tangent _ _) (flags_tangent _ _)

private theorem realize {z : Frame ℝ} (q : admissibleFlags z) :
    ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ flagSpeed x = q.val ∧
      frameMap z q = frameSpeed x ∧ areaMap z q = areaSpeed x := by
  have ha : flagRate z.p (flags z.p z.u) (flags z.p z.v) q.val.1 q.val.2.1 q.val.2.2 :=
    mem_flagSpace.mp q.property
  obtain ⟨x, hx, h, e⟩ := flagSpeed_realized ha
  have he : flagSpeed x = q.val := e
  refine ⟨x, hx, h, he, ?_, ?_⟩
  · rw [frameSpeed_eq hx, he, h]
    rfl
  · rw [areaSpeed_eq hx, he, h, areaMap, LinearMap.domRestrict_apply, areaRateMap_apply]

private theorem record {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ∃ q : admissibleFlags (x 0),
      frameMap (x 0) q = frameSpeed x ∧ areaMap (x 0) q = areaSpeed x := by
  have h : flagSpeed x ∈ admissibleFlags (x 0) := mem_flagSpace.mpr (flagSpeed_valid hx)
  refine ⟨⟨flagSpeed x, h⟩, (frameSpeed_eq hx).symm, ?_⟩
  rw [areaSpeed_eq hx, areaMap, LinearMap.domRestrict_apply, areaRateMap_apply]

theorem frameMap_injective (z : Frame ℝ) : Function.Injective (frameMap z) := by
  intro u v he
  obtain ⟨x, hx, h, f, e, _⟩ := realize u
  obtain ⟨y, hy, k, g, d, _⟩ := realize v
  rw [e, d] at he
  exact Subtype.ext (f.symm.trans (((frameSpeed_iff hx hy (h.trans k.symm)).mp he).trans g))

theorem mem_frameSpace {z : Frame ℝ} {w : Columns} :
    w ∈ frameSpace z ↔ ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ frameSpeed x = w := by
  rw [frameSpace, LinearMap.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx, h, _, f, _⟩ := realize q
    exact ⟨x, hx, h, f.symm⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨q, f, _⟩ := record hx
    exact ⟨q, f⟩

theorem mem_areaRange {z : Frame ℝ} {w : Total} :
    w ∈ LinearMap.range (areaMap z) ↔
      ∃ x : ℝ → Frame ℝ, FrameCurve x ∧ x 0 = z ∧ areaSpeed x = w := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, hx, h, _, _, f⟩ := realize q
    exact ⟨x, hx, h, f.symm⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨q, _, f⟩ := record hx
    exact ⟨q, f⟩

theorem mem_torusSpace {z : Frame ℝ} (hz : OnTorus z) (w : Columns) :
    w ∈ torusSpace z ↔ torusVelocity z w := by
  rw [torusSpace, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨x, hx, h, _, f, g⟩ := realize q
    have ht : OnTorus (x 0) := h.symm ▸ hz
    have e := (areaSpeed_zero_iff_torusVelocity hx ht).mp
      (g.symm.trans (LinearMap.mem_ker.mp hq))
    rw [h] at e
    change torusVelocity z (frameMap z q)
    rwa [f]
  · rintro ⟨x, hx, rfl, rfl, ht⟩
    obtain ⟨q, f, g⟩ := record hx
    have h := (areaSpeed_zero_iff_torusVelocity hx hz).mpr ⟨x, hx, rfl, rfl, ht⟩
    exact ⟨⟨q, LinearMap.mem_ker.mpr (g.trans h)⟩, f⟩

theorem finrank_frameSpace (z : Frame ℝ) : Module.finrank ℝ (frameSpace z) = 12 :=
  (LinearMap.finrank_range_of_inj (frameMap_injective z)).trans (finrank_admissibleFlags z)

theorem finrank_areaMap {z : Frame ℝ} (hz : OnTorus z) :
    Module.finrank ℝ (LinearMap.range (areaMap z)) = 4 := by
  obtain ⟨W, hW, h⟩ := area_rank_four hz
  have e : LinearMap.range (areaMap z) = W := by
    ext w
    rw [h w, mem_areaRange]
  rwa [e]

theorem finrank_torusSpace {z : Frame ℝ} (hz : OnTorus z) :
    Module.finrank ℝ (torusSpace z) = 8 := by
  have hi : Function.Injective ((frameMap z).domRestrict (LinearMap.ker (areaMap z))) :=
    fun _ _ he ↦ Subtype.ext (frameMap_injective z he)
  have h := (areaMap z).finrank_range_add_finrank_ker
  rw [finrank_areaMap hz, finrank_admissibleFlags] at h
  rw [torusSpace, LinearMap.finrank_range_of_inj hi]
  omega

/-- The subspace of velocities in the zero set has codimension four inside the
velocities of all independent frames. Both spaces refer to the original columns. -/
theorem torus_codimension_four {z : Frame ℝ} (hz : OnTorus z) :
    torusSpace z ≤ frameSpace z ∧
      Module.finrank ℝ (torusSpace z) + 4 = Module.finrank ℝ (frameSpace z) := by
  refine ⟨fun w hw ↦ ?_, by rw [finrank_torusSpace hz, finrank_frameSpace]⟩
  obtain ⟨x, hx, h, f, _⟩ := (mem_torusSpace hz w).mp hw
  exact mem_frameSpace.mpr ⟨x, hx, h, f⟩

theorem second_zero_iff_mem_torusSpace {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 = 0 ↔ frameSpeed x ∈ torusSpace (x 0) :=
  (second_zero_iff_torusVelocity hx hz).trans (mem_torusSpace hz _).symm

end Hopf.Ambient.Cheeger
