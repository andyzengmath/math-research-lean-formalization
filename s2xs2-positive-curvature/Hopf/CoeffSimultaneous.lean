import Hopf.CoeffMinimum
import Hopf.CoeffEntries

/-!
# One common minimizing graph for the two bending modes
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The two pairs of variables are the columns of one and the same tangent plane. -/
def twoBlocks (c s a b : ℝ) (v : Four) : ℝ :=
  slopeBlock c s a (-v.2.2.1) v.2.2.2 + slopeBlock (-c) (-s) b (-v.1) v.2.1

theorem twoBlocks_least {c s : ℝ} (hc : |c| < 1) (hs : c^2+s^2 = 1) (a b : ℝ) :
    IsLeast (Set.range (twoBlocks c s a b))
      (a^2*wulleWeight c + b^2*wulleWeight (-c)) := by
  obtain ⟨hl,X,Y,h₁⟩ := slopeBlock_min hc hs a
  obtain ⟨hr,Z,W,h₂⟩ := slopeBlock_min (c := -c) (s := -s)
    (by simpa using hc) (by simpa using hs) b
  refine ⟨⟨(-Z,W,-X,Y),?_⟩,?_⟩
  · simp only [twoBlocks,neg_neg,h₁,h₂]
  · rintro _ ⟨v,rfl⟩
    exact add_le_add (hl _ _) (hr _ _)

theorem divided_least {f : Four → ℝ} {d : ℝ} (h : IsLeast (Set.range f) d) :
    IsLeast (Set.range (fun v ↦ f v / 3)) (d/3) := by
  obtain ⟨⟨v,hv⟩,hle⟩ := h
  refine ⟨⟨v,congrArg (· / 3) hv⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact div_le_div_of_nonneg_right (hle ⟨w,rfl⟩) (by norm_num)

end Hopf.Ambient.Reduction.Auxiliary
