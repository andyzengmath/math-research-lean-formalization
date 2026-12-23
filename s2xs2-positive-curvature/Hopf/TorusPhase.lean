import Hopf.Angular

/-!
# The two angular stereographic parameters of an arbitrary torus

The anchor angles enter only through their cosine and oriented sine.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

def speed (a : ℝ) : ℝ := (1+a^2/4)⁻¹

def phase (C S a b : ℝ) : ℝ :=
  speed a * speed b * (((1-a^2/4)*(1-b^2/4) + a*b)*C +
    (a*(1-b^2/4) - b*(1-a^2/4))*S)

def mix (t μ ν C S a b : ℝ) : ℝ :=
  (-3/8 + 2*t^4*(μ^2*psi (phase C S a b) + ν^2*psi (-phase C S a b))) *
    speed a * speed b

/-- Mixed angular derivative of twice the quartic potential for one label. -/
def intrinsic (C : ℝ) : ℝ := (16*C^4 - 40*C^2 - 11*C + 14)/2

end Hopf.Ambient.Deformation
