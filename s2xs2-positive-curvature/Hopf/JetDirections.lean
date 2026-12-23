import Hopf.SlopeJets
import Hopf.TiltCoordinates

/-!
# Seven scalar functions at one equatorial point

Take the two rotation slopes and the residual of the quadratic
coefficient through degree three. The four complementary slopes
are needed only through degree one.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

def verticalSlope (z : Frame ℝ) (v : E) : ℝ → ℝ :=
  shearSlope z (liftHeights v)

/-- Twenty scalar equalities at the given frame. -/
def DirectionalJets (z : Frame ℝ) : Prop :=
  jetZero 4 (verticalSlope z (tiltA z.p)) ∧
  jetZero 4 (verticalSlope z (tiltB z.p)) ∧
  jetZero 2 (verticalSlope z ((0,0,1),(0,0,0))) ∧
  jetZero 2 (verticalSlope z ((0,0,0),(1,0,0))) ∧
  jetZero 2 (verticalSlope z ((0,0,0),(0,1,0))) ∧
  jetZero 2 (verticalSlope z ((0,0,0),(0,0,1))) ∧
  jetZero 4 (fun t ↦ quadraticValue t (columns z) - 16*t^3)

theorem tilt_span {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (ha : tiltA z.p ∈ tiltHeights z) (hb : tiltB z.p ∈ tiltHeights z) :
    LinearMap.range (tiltPair z.p) = tiltHeights z := by
  have hs : zs z.p = 0 := ((heightSq_zero _).mp hz).1.1
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w,rfl⟩
    exact (tiltHeights z).add_mem ((tiltHeights z).smul_mem w.1 ha)
      ((tiltHeights z).smul_mem w.2 hb)
  · rw [LinearMap.finrank_range_of_inj (tiltPair_injective z.hp hs), finrank_tiltHeights hz]
    norm_num [Module.finrank_prod]

theorem directional_jets_iff {z : Frame ℝ} (hz : heightSq (columns z) = 0)
    (hn : columns z ∈ normalFrames)
    (ha : tiltA z.p ∈ tiltHeights z) (hb : tiltB z.p ∈ tiltHeights z) :
    DirectionalJets z ↔ ShearJets z := by
  constructor
  · rintro ⟨A,B,h₁,h₂,h₃,h₄,hq⟩
    have hs : zs z.p = 0 := ((heightSq_zero _).mp hz).1.1
    refine ⟨?_,?_,hq⟩
    · intro v k hk
      have lt : k < 4 := by omega
      exact height_functional_zero z.hp hs (f := slopeJet hn k)
        (A k lt) (B k lt) (h₁ k hk) (h₂ k hk) (h₃ k hk) (h₄ k hk) v
    · intro v hv k hk
      rw [← tilt_span hz ha hb] at hv
      obtain ⟨w,rfl⟩ := hv
      exact tilt_pair_zero (f := slopeJet hn k) (A k hk) (B k hk) w
  · rintro ⟨h,f,g⟩
    exact ⟨f _ ha,f _ hb,h _,h _,h _,h _,g⟩

end Hopf.Ambient.Deformation
