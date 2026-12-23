import Hopf.Planes
import Rotation

/-!
# Tensors of the rotation metric

All inputs are ambient vectors. The one-form products and the mixed entry
of the two-by-two shape use the unnormalized symmetric product.
The slot P in the second deformation is filled by the lowered covariant
derivative in RealMetric.lean.
-/

namespace Hopf.Ambient

open Std Lean.Grind

variable {R : Type} [Field R]

def eA : V3 R := (1, 0, 0)
def iota (p : V6 R) : V6 R := (p.1, scale3 (-1) p.2)

def rhoX (e : V3 R) (p u : V6 R) : R := dot (cross e p.1) u.1
def rhoY (e : V3 R) (p u : V6 R) : R := dot (cross e p.2) u.2
def nuX (p u : V6 R) : R := dot (cross p.1 p.2) u.1
def nuY (p u : V6 R) : R := dot (cross p.1 p.2) u.2

def symProd (f g : V6 R → R) (u v : V6 R) : R := f u * g v + g u * f v

def hLabel (e : V3 R) (p u v : V6 R) : R :=
  (1 + dot p.1 p.2) * symProd (fun w ↦ nuX p w - nuY p w)
    (fun w ↦ rhoX e p w - rhoY e p w) u v -
  symProd (nuX p) (rhoY e p) u v - symProd (nuY p) (rhoX e p) u v

def psi (c : R) : R := (c^4 - 7*c^2 - 11*c) / 4

def kLabel (e : V3 R) (p u v : V6 R) : R :=
  2 * psi (dot p.1 p.2) * symProd (rhoX e p) (rhoY e p) u v

/-- The first deformation g_τ, with both arguments of the pullback transformed. -/
def initial (t : R) (p u v : V6 R) : R :=
  star p u v + t^2 * (hLabel eA p u v + hLabel eB (iota p) (iota u) (iota v)) -
  t^3 * (rhoY eA p u * rhoY eA p v) +
  t^4 * (kLabel eA p u v + kLabel eB (iota p) (iota u) (iota v))

def Eu (p : V6 R) : V6 R := (cross eC p.1, zero3)
def Ev (p : V6 R) : V6 R := (zero3, cross eC p.2)
def zs (p : V6 R) : R := dot eC p.1
def zt (p : V6 R) : R := dot eC p.2
def Ns (p : V6 R) : V6 R := (sub3 eC (scale3 (zs p) p.1), zero3)
def Nt (p : V6 R) : V6 R := (zero3, sub3 eC (scale3 (zt p) p.2))

/-- Four times the extension of (5.8). Only the value of each jet enters the metric. -/
def correction (p : V6 R) : Rotation.Shape R :=
  Rotation.fourW (Rotation.constant (dot p.1 p.2))
    (Rotation.constant (dot eC (cross p.1 p.2)))

/-- Contract a normal column with (z_s,z_t). -/
def height (p : V6 R) (a b : R) : R := zs p * a + zt p * b

variable (t : R) (p : V6 R) (P : V6 R → V6 R → R)

def duu : R :=
  2 * height p (P (Eu p) (Ns p)) (P (Eu p) (Nt p)) +
  t^2 / 4 * height p (correction p).xs.v (correction p).xt.v

def duv : R :=
  height p (P (Ev p) (Ns p)) (P (Ev p) (Nt p)) +
  t^2 / 4 * height p (correction p).ys.v (correction p).yt.v

def dvv : R := t^2 / 4 * height p (correction p).zs.v (correction p).zt.v

/-- The sum over ordered pairs in (6.2) includes the two mixed terms. -/
def pTerm (u v : V6 R) : R :=
  -2 * (duu t p P * lam p u * lam p v +
    duv t p P * symProd (lam p) (rhoY eC p) u v +
    dvv t p * rhoY eC p u * rhoY eC p v)

def qTerm (u v : V6 R) : R :=
  (initial t p (L p) (L p) - t^3 * (dot eA p.2)^2) * lam p u * lam p v

def deformed (t r : R) (p : V6 R) (P : V6 R → V6 R → R) (u v : V6 R) : R :=
  initial t p u v + r * pTerm t p P u v + r^2 * qTerm t p u v

end Hopf.Ambient
