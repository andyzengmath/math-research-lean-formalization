import Hopf.FlagCurves
import Hopf.FrameVelocity
import Hopf.FlatVariation

/-!
# Derivative of the area map

Differentiate the sphere and tangency equations along an arbitrary smooth frame
curve. In angular coordinates the derivative of the actual triple of lifted
areas is the algebraic map used in the range and kernel calculations.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] flags projectFlags sec areaX areaY areaRot

theorem derivCross {f g : ℝ → Vec} {u v : Vec}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun s ↦ cross (f s) (g s)) (crossRate (f 0) (g 0) u v) 0 := by
  have x := derivFst hf
  have y := derivFst (derivSnd hf)
  have z := derivSnd (derivSnd hf)
  have X := derivFst hg
  have Y := derivFst (derivSnd hg)
  have Z := derivSnd (derivSnd hg)
  have h₁ := (y.mul Z).sub (z.mul Y)
  have h₂ := (z.mul X).sub (x.mul Z)
  have h₃ := (x.mul Y).sub (y.mul X)
  have join {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℝ → F} {b : ℝ → G} {r s}
      (ha : HasDerivAt a r 0) (hb : HasDerivAt b s 0) :
      HasDerivAt (fun t ↦ (a t, b t)) (r, s) 0 := ha.prodMk hb
  apply (join h₁ (join h₂ h₃)).congr_deriv
  ext <;> simp [crossRate, cross] <;> ring

private theorem derivAreas {A B : ℝ → E} {dA dB : E}
    (hA : HasDerivAt A dA 0) (hB : HasDerivAt B dB 0) :
    HasDerivAt (fun s ↦ flagAreas (A s) (B s)) (areaRate (A 0) (B 0) dA dB) 0 := by
  have x := derivCross (derivFst hA) (derivFst hB)
  have y := derivCross (derivSnd hA) (derivSnd hB)
  have r := derivCross ((derivFst hA).fun_add (derivSnd hA))
    ((derivFst hB).fun_add (derivSnd hB))
  exact (x.prodMk y).prodMk (r.const_smul (1/4 : ℝ))

private theorem dot_constant {f g : ℝ → Vec} {u v : Vec} {c : ℝ}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) (h : ∀ s, dot (f s) (g s) = c) :
    dot u (g 0) + dot (f 0) v = 0 := by
  have hk : HasDerivAt (fun s ↦ dot (f s) (g s)) 0 0 := by
    simpa only [h] using hasDerivAt_const (0 : ℝ) c
  exact (derivDot hf hg).unique hk

private theorem tangent_rate {P U : ℝ → E} {dp du : E} (hp : HasDerivAt P dp 0)
    (hu : HasDerivAt U du 0) (h : ∀ s, tangentAt (P s) (U s)) :
    tangentRate (P 0) (U 0) dp du :=
  ⟨dot_constant (derivFst hp) (derivFst hu) (fun s ↦ (h s).1),
    dot_constant (derivSnd hp) (derivSnd hu) (fun s ↦ (h s).2)⟩

theorem flagSpeed_valid {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    flagRate (x 0).p (flags (x 0).p (x 0).u) (flags (x 0).p (x 0).v)
      (flagSpeed x).1 (flagSpeed x).2.1 (flagSpeed x).2.2 := by
  have h := ((angularColumns_smooth hx).differentiableAt (by simp)).hasDerivAt
  have hp := derivFst h
  have ht {f : ℝ → Vec} {v : Vec} (hf : HasDerivAt f v 0)
      (hu : ∀ s, dot (f s) (f s) = 1) : dot (f 0) v = 0 := by
    have he := dot_constant hf hf hu
    rw [dot_comm v] at he
    linarith
  exact ⟨⟨ht (derivFst hp) (fun s ↦ (x s).hp.1), ht (derivSnd hp) (fun s ↦ (x s).hp.2)⟩,
    tangent_rate hp (derivFst (derivSnd h)) (fun _ ↦ flags_tangent _ _),
    tangent_rate hp (derivSnd (derivSnd h)) (fun _ ↦ flags_tangent _ _)⟩

theorem areaSpeed_eq {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    areaSpeed x = areaRate (flags (x 0).p (x 0).u) (flags (x 0).p (x 0).v)
      (flagSpeed x).2.1 (flagSpeed x).2.2 := by
  have h := ((angularColumns_smooth hx).differentiableAt (by simp)).hasDerivAt
  simp only [areaSpeed, areas_eq_flags]
  exact (derivAreas (derivFst (derivSnd h)) (derivSnd (derivSnd h))).deriv

theorem areaSpeed_eq_of_frameSpeed {x y : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hy : FrameCurve y) (h : x 0 = y 0) (hv : frameSpeed x = frameSpeed y) :
    areaSpeed x = areaSpeed y := by
  rw [areaSpeed_eq hx, areaSpeed_eq hy, h, (frameSpeed_iff hx hy h).mp hv]

theorem areaSpeed_components {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    areaSpeed x = ((deriv (fun s ↦ areaX (x s)) 0, deriv (fun s ↦ areaY (x s)) 0),
      deriv (fun s ↦ areaRot (x s)) 0) := by
  obtain ⟨a, b, c⟩ := areas_smooth hx
  have u := (a.differentiableAt (by simp)).hasDerivAt
  have v := (b.differentiableAt (by simp)).hasDerivAt
  have w := (c.differentiableAt (by simp)).hasDerivAt
  have h : HasDerivAt (fun s ↦ areaTriple (x s))
      ((deriv (fun s ↦ areaX (x s)) 0, deriv (fun s ↦ areaY (x s)) 0),
        deriv (fun s ↦ areaRot (x s)) 0) 0 := (u.prodMk v).prodMk w
  exact h.deriv

theorem second_zero_iff_areaSpeed {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 = 0 ↔ areaSpeed x = 0 := by
  rw [background_second_zero_iff hx hz, areaSpeed_components hx]
  simp [Prod.ext_iff, and_assoc]

end Hopf.Ambient.Cheeger
