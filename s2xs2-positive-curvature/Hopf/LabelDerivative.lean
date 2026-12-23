import Hopf.TorusPhase

/-!
# First variation from a single label

These are the directional derivatives with the two tensor inputs fixed.
The signed second label will be pulled back by the antipodal map on the
second sphere.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

def changeC (p d : E) : ℝ := dot d.1 p.2 + dot p.1 d.2

def changeAxis (p d : E) : V3 ℝ := cross d.1 p.2 + cross p.1 d.2

def dNuX (p d u : E) : ℝ := dot (changeAxis p d) u.1

def dNuY (p d u : E) : ℝ := dot (changeAxis p d) u.2

def dSym (a b da db : E → ℝ) (u v : E) : ℝ :=
  symProd da b u v + symProd a db u v

def dLabel (e : V3 ℝ) (p d u v : E) : ℝ :=
  let n := fun w ↦ nuX p w - nuY p w
  let dn := fun w ↦ dNuX p d w - dNuY p d w
  let r := fun w ↦ rhoX e p w - rhoY e p w
  let dr := fun w ↦ rhoX e d w - rhoY e d w
  changeC p d * symProd n r u v + (1 + dot p.1 p.2) * dSym n r dn dr u v -
    dSym (nuX p) (rhoY e p) (dNuX p d) (rhoY e d) u v -
    dSym (nuY p) (rhoX e p) (dNuY p d) (rhoX e d) u v

def shape (e : V3 ℝ) (p u v w : E) : ℝ :=
  (dLabel e p u v w + dLabel e p v u w - dLabel e p w u v) / 2

/-- The three polynomial entries in the first two columns of (3.9). -/
def shapeA (C : ℝ) : ℝ := 1-2*C-3*C^2
def shapeB (C : ℝ) : ℝ := 3*C+2*C^2
def shapeY (C : ℝ) : ℝ := C*(6+5*C)/2

end Hopf.Ambient.Deformation
