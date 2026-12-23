import Hopf.EquatorShear

/-!
# Pointwise tests at time zero

The first spatial derivative of the linear shear coefficient is tested
on the six height velocities. Two of these dimensions come from varying
the supporting great circles. They require two further orders of vanishing.
-/

noncomputable section
open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

/-- The derivatives of orders zero through n-1 at time zero vanish. -/
def jetZero (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, k < n → iteratedDeriv k f 0 = 0

/-- Height velocities which are tangent to the family of background zero planes. -/
def tiltHeights (z : Frame ℝ) : Submodule ℝ E :=
  (torusSpace z).comap liftHeights

/-- The data to check on an equatorial frame at zero time. -/
def ShearJets (z : Frame ℝ) : Prop :=
  (∀ v : E, jetZero 2 (shearSlope z (liftHeights v))) ∧
  (∀ v ∈ tiltHeights z, jetZero 4 (shearSlope z (liftHeights v))) ∧
  jetZero 4 (fun t ↦ quadraticValue t (columns z) - 16*t^3)

def EquatorialJets : Prop :=
  ∀ z : Frame ℝ, heightSq (columns z) = 0 → ShearJets z

theorem equatorial_torus {z : Frame ℝ} (hz : heightSq (columns z) = 0) : OnTorus z :=
  ⟨eC, by norm_num [eC, dot], (heightSq_zero _).mp hz⟩

theorem equatorSpace_le_torus {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    equatorSpace z ≤ torusSpace z := by
  intro w hw
  obtain ⟨x,hx,h,e,hf⟩ := (equatorSpace_iff hz w).mp hw
  exact (mem_torusSpace (equatorial_torus hz) w).mpr
    ⟨x,hx,h,e,fun s ↦ equatorial_torus (hf s)⟩

theorem tiltHeights_range {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    LinearMap.range (heights.domRestrict (torusSpace z)) = tiltHeights z := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact lift_in_torus hz w.property
  · intro hv
    exact ⟨⟨liftHeights v,hv⟩,heights_lift v⟩

theorem finrank_tiltHeights {z : Frame ℝ} (hz : heightSq (columns z) = 0) :
    Module.finrank ℝ (tiltHeights z) = 2 := by
  let f := heights.domRestrict (torusSpace z)
  have eq : torusSpace z ⊓ LinearMap.ker heights = equatorSpace z := by
    apply le_antisymm
    · exact inf_le_inf_right _ (torus_codimension_four (equatorial_torus hz)).1
    · exact le_inf (equatorSpace_le_torus hz) inf_le_right
  have ker : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (equatorSpace z) := by
    rw [← eq]
    exact ((LinearMap.ker heights).submoduleOfEquivInf (torusSpace z)).finrank_eq
  have d := f.finrank_range_add_finrank_ker
  rw [ker, equator_dimension hz, finrank_torusSpace (equatorial_torus hz)] at d
  have e : LinearMap.range f = tiltHeights z := tiltHeights_range hz
  rw [e] at d
  omega

theorem frame_jets {z : Frame ℝ} (hz : heightSq (columns z) = 0) (h : ShearJets z)
    {w : Columns} (hw : w ∈ frameSpace z) : jetZero 2 (shearSlope z w) := by
  intro k hk
  rw [(shearSlope_heights hz hw).iteratedDeriv_eq k]
  exact h.1 _ k hk

theorem torus_jets {z : Frame ℝ} (hz : heightSq (columns z) = 0) (h : ShearJets z)
    {w : Columns} (hw : w ∈ torusSpace z) : jetZero 4 (shearSlope z w) := by
  have fw := (torus_codimension_four (equatorial_torus hz)).1 hw
  intro k hk
  rw [(shearSlope_heights hz fw).iteratedDeriv_eq k]
  exact h.2.1 _ (lift_in_torus hz hw) k hk

end Hopf.Ambient.Deformation
