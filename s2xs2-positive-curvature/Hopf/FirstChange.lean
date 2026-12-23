import Hopf.TimeFactor
import Hopf.Riemann

/-!
# The change of the curvature numerator under a change of the metric

In the two Christoffel pairings, lower the left symbol first and use
the old connection on the left and the new one on the right. This
keeps the change linear in the supplied perturbation and its derivatives
when both connections are treated as arguments.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

def hessianPart (H : MetricHessian) (u v : E) : ℝ :=
  (H u v v u + H v u u v - H u u v v - H v v u u)/2

def pairingChange (B : Form) (K : MetricDerivative) (R T : Connection)
    (u v x y : E) : ℝ :=
  lower K u v (T x y) + lower K x y (R u v) - B (T x y) (R u v)

def numeratorChange (B : Form) (K : MetricDerivative) (H : MetricHessian)
    (R T : Connection) (u v : E) : ℝ :=
  hessianPart H u v + pairingChange B K R T u v u v - pairingChange B K R T u u v v

/-- One normal slot in the variation of the numerator on the angular plane. -/
def alternating (K : MetricDerivative) (H : MetricHessian) (R : Connection) (u v a : E) : ℝ :=
  lower (H u) v v a - lower (H v) u v a +
    lower K u v (R v a) - lower K v v (R u a)

end Hopf.Ambient.Deformation
