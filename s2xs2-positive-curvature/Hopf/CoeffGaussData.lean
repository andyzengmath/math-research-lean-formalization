import Hopf.RemarkGauss

/-!
# The second coefficient after subtracting the pure slope contribution
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Surface

/-- The first parameter is time, the second is the size of the tilt. -/
def changeCoeff (f : Param → ℝ) : ℝ :=
  d eU (d eU f) 0 / 2 + d eV (d eU f) 0

def changeCurl (I : Param → Param → Param → Param → ℝ) : ℝ :=
  curl eU eV (fun i j y ↦ changeCoeff (fun p ↦ I p i j y)) 0

/-- Here Q and T are the variations of the acceleration under the metric and
under the slope, respectively. The pure slope square has already been removed. -/
def changeBend (A : Form) (Q T : Param → Param → E) : ℝ :=
  A (Q eU eV) (Q eU eV) - A (Q eU eU) (Q eV eV) +
  2 * A (Q eU eV) (T eU eV) -
  A (Q eU eU) (T eV eV) - A (Q eV eV) (T eU eU)

structure RayGauss (F D : Param → ℝ) (A : Param → Form)
    (B : Param → Param → Param → E) (I : Param → Param → Param → Param → ℝ) : Prop where
  smoothF : ContDiffAt ℝ ∞ F 0
  zero : F 0 = 0
  time : d eU F 0 = 0
  tilt : d eV F 0 = 0
  smoothD : ContDiffAt ℝ ∞ D 0
  area : D 0 = 1/3
  smoothA : ContDiffAt ℝ ∞ A 0
  symm : Symmetric (A 0)
  smoothB : ∀ i j, ContDiffAt ℝ ∞ (fun p ↦ B p i j) 0
  zeroB : ∀ i j, B 0 i j = 0
  smoothI : ∀ i j, ContDiffAt ℝ ∞ (fun p : Param × Param ↦ I p.1 i j p.2) (0,0)
  gauss : ∀ᶠ p in 𝓝 (0 : Param), F p * D p =
    -curl eU eV (I p) 0 / 2 + bend (A p) (B p) eU eV

end Hopf.Ambient.Reduction.Auxiliary
