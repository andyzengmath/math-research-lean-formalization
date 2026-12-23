import Hopf.SurfaceFlux

/-!
# Normal variations in a longitude and latitude chart

The normal and angular coordinates are both ordered pairs. A lowered index
is a covector, so contraction with a normal vector is evaluation. A triple
lists the symmetric entries in the order uu, uv, vv.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

abbrev Cov := Param →L[ℝ] ℝ
abbrev Block := Param →L[ℝ] Cov
abbrev Columns := Cov × Cov × Cov
abbrev Motion := Param × Param × Param
abbrev Hessian := Motion →L[ℝ] Motion →L[ℝ] ℝ

/-- Normal metric, mixed Christoffel symbols and normal derivatives of the
tangent Christoffel symbols, all with their final index lowered. -/
structure Data where
  B : Block
  U : Param → Block
  A : Param → Param → Block

def κ : ℝ := 16 / 9

def jet (f : Param → Param) (x : Param) : Motion := (f x, d eU f x, d eV f x)

def slope (v : Param) : Motion := (0, v, 0)

def columns (D : Param → Param → Cov) : Columns := (D eU eU, D eU eV, D eV eV)

def normalD (g : Data) (i v w : Param) : Cov := g.B w + g.U i v

def jacobi (g : Param → Data) (f : Param → Param) (x i j : Param) : Cov :=
  (g x).B (d i (d j f) x) + (g x).U i (d j f x) +
    (g x).U j (d i f x) + (g x).A i j (f x)

def J (g : Param → Data) (f : Param → Param) (x : Param) : Columns :=
  columns (jacobi g f x)

/-- The part of J that uses only the first jet of a field. -/
def J₀ (g : Data) (v : Motion) : Columns :=
  (g.U eU v.2.1 + g.U eU v.2.1 + g.A eU eU v.1,
   g.U eU v.2.2 + g.U eV v.2.1 + g.A eU eV v.1,
   g.U eV v.2.2 + g.U eV v.2.2 + g.A eV eV v.1)

def G (g : Data) (D : Columns) : ℝ :=
  κ * (D.2.1 (g.B.inverse D.2.1) - D.1 (g.B.inverse D.2.2))

/-- Twice the polarization of the quadratic term in the Gauss equation. -/
def crossG (g : Data) (C D : Columns) : ℝ := G g (C + D) - G g C - G g D

def Ecol (D : Param → Columns) (x : Param) : Cov :=
  (d eV (d eV D) x).1 + (d eU (d eU D) x).2.2 - (2 : ℝ) • (d eU (d eV D) x).2.1

def firstPart (D : Param → Columns) (x : Param) (v : Motion) : ℝ :=
  (Ecol D x) v.1 +
    2 * ((d eU D x).2.2 v.2.1 - (d eV D x).2.1 v.2.1 +
      (d eV D x).1 v.2.2 - (d eU D x).2.1 v.2.2)

/-- The transverse differential, evaluated on an arbitrary velocity. -/
def L (g : Data) (D : Param → Columns) (x : Param) (v : Motion) : ℝ :=
  κ * firstPart D x v + crossG g (J₀ g v) (D x)

/-- Angular curl of the three contractions. -/
def contraction (f : Param → Param) (D : Param → Columns) : Param → ℝ :=
  angularCurl (fun x ↦ (D x).1 (f x)) (fun x ↦ (D x).2.1 (f x))
    (fun x ↦ (D x).2.2 (f x))

def Xi (f : Param → Param) (D : Param → Columns) : Param → ℝ :=
  flux2 (fun x ↦ (D x).2.1 (f x)) (fun x ↦ (D x).2.2 (f x))

def T (g : Param → Data) (f : Param → Param) (x : Param) : Columns :=
  ((2 : ℝ) • normalD (g x) eU (f x) (d eU f x),
    normalD (g x) eV (f x) (d eV f x), 0)

def comm (D : Param → Columns) (x : Param) (v : Motion) : ℝ :=
  2 * κ * ((d eU D x).2.2 v.1 - (d eV D x).2.1 v.1 +
    (D x).2.2 v.2.1 - (D x).2.1 v.2.2)

end Hopf.Ambient.Normal
