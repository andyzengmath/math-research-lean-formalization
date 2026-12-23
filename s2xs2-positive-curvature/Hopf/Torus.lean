import Hopf.Tensors

/-!
# Restriction of the rotation tensors to a product of great circles

At a unit pair perpendicular to a common unit axis, the angular vector with
coefficients `a, b` rotates the two sphere factors at those speeds. Evaluating
the ambient tensors on arbitrary angular vectors gives the two induced forms.
-/

namespace Hopf.Ambient

open Std Lean.Grind

variable {R : Type} [Field R]

/-- Angular vector with components `a ∂u` and `b ∂v` about the common axis `m`. -/
def torusVector (p : V6 R) (m : V3 R) (a b : R) : V6 R :=
  (scale3 a (cross m p.1), scale3 b (cross m p.2))

private theorem crossPair (a b c d : V3 R) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp only [dot, cross]
  grobner

private theorem dotScaleLeft (a : R) (u v : V3 R) : dot (scale3 a u) v = a * dot u v := by
  rw [dot_comm, dot_scale_right, dot_comm v]

private theorem dot6ScaleLeft (a : R) (u v : V6 R) : dot6 (scale6 a u) v = a * dot6 u v := by
  rw [dot6_comm, dot6_scale_right, dot6_comm v]

private theorem angularDot (p : V6 R) (m : V3 R) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b c d : R) :
    dot6 (torusVector p m a b) (torusVector p m c d) = a*c + b*d := by
  simp only [dot6, torusVector, dotScaleLeft, dot_scale_right, crossPair, hm, hp.1, hp.2,
    hx, hy]
  grobner

private theorem crossAngular (x m : V3 R) (a : R) (h : dot x x = 1) (hn : dot m x = 0) :
    cross x (scale3 a (cross m x)) = scale3 a m := by
  have triple : cross x (scale3 a (cross m x)) =
      sub3 (scale3 (a * dot x x) m) (scale3 (a * dot m x) x) := by
    apply Prod.ext <;> try apply Prod.ext
    all_goals simp only [sub3, scale3, cross, dot]; grobner
  rw [triple, h, hn]
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [sub3, scale3]; grobner

private theorem angularAdj (p : V6 R) (m : V3 R) (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b : R) :
    orbitAdj p (torusVector p m a b) = scale3 (a+b) m := by
  simp only [orbitAdj, torusVector, crossAngular _ _ _ hp.1 hx, crossAngular _ _ _ hp.2 hy]
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [add3, scale3]; grobner

private theorem solveAxis (p : V6 R) (m : V3 R) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0)
    (s : R) : solve3 p (scale3 s m) = scale3 (s/4) m := by
  simp only [solve3, dot_scale_right, dot_comm p.1 m, dot_comm p.2 m, hx, hy,
    Field.div_eq_mul_inv]
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [scale3, add3]; grobner

/-- The bilinear form with matrix (2.4) in the two angular directions. -/
theorem star_torusVector [IsCharP R 0] (p : V6 R) (m : V3 R) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b c d : R) :
    star p (torusVector p m a b) (torusVector p m c d) =
      (9*(a*c+b*d) - 3*(a*d+b*c))/8 := by
  simp only [star, starOp, dot6ScaleLeft, dot6_sub_left, orbit_adjoint,
    angularDot p m hp hm hx hy, angularAdj p m hp hx hy, solveAxis p m hx hy,
    dotScaleLeft, dot_scale_right, hm]
  grobner

private theorem nuAngular (p : V6 R) (m : V3 R) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0)
    (a b : R) : nuX p (torusVector p m a b) = 0 ∧ nuY p (torusVector p m a b) = 0 := by
  simp only [nuX, nuY, torusVector, dot_scale_right, crossPair, dot_comm p.1 m,
    dot_comm p.2 m, hx, hy]
  constructor <;> grobner

private theorem rhoAngular (p : V6 R) (m e : V3 R) (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b : R) :
    rhoX e p (torusVector p m a b) = a * dot e m ∧
    rhoY e p (torusVector p m a b) = b * dot e m := by
  simp only [rhoX, rhoY, torusVector, dot_scale_right, crossPair, dot_comm p.1 m,
    dot_comm p.2 m, hx, hy, hp.1, hp.2]
  constructor <;> grobner

private theorem labelHAngular (p : V6 R) (m e : V3 R)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b c d : R) :
    hLabel e p (torusVector p m a b) (torusVector p m c d) = 0 := by
  obtain ⟨hu₁, hu₂⟩ := nuAngular p m hx hy a b
  obtain ⟨hv₁, hv₂⟩ := nuAngular p m hx hy c d
  simp only [hLabel, symProd, hu₁, hu₂, hv₁, hv₂]
  grobner

private theorem labelKAngular (p : V6 R) (m e : V3 R) (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) (a b c d : R) :
    kLabel e p (torusVector p m a b) (torusVector p m c d) =
      2 * psi (dot p.1 p.2) * (dot e m)^2 * (a*d+b*c) := by
  obtain ⟨hu₁, hu₂⟩ := rhoAngular p m e hp hx hy a b
  obtain ⟨hv₁, hv₂⟩ := rhoAngular p m e hp hx hy c d
  simp only [kLabel, symProd, hu₁, hu₂, hv₁, hv₂]
  grobner

private theorem iotaAngular (p : V6 R) (m : V3 R) (a b : R) :
    iota (torusVector p m a b) = torusVector (iota p) m a b := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> try apply Prod.ext
    all_goals simp only [iota, torusVector, scale3, cross]; grobner

/-- The first deformation restricted to the tangent plane of the entire torus, (3.2). -/
theorem initial_torusVector [IsCharP R 0] (t : R) (p : V6 R) (m : V3 R)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0)
    (a b c d : R) :
    initial t p (torusVector p m a b) (torusVector p m c d) =
      (9*(a*c+b*d) - 3*(a*d+b*c))/8 - t^3*(dot eA m)^2*b*d +
      2*t^4*((dot eA m)^2 * psi (dot p.1 p.2) +
        (dot eB m)^2 * psi (-(dot p.1 p.2))) * (a*d+b*c) := by
  have hi : unitSphereProduct (iota p) := by
    refine ⟨hp.1, ?_⟩
    simp only [iota, dotScaleLeft, dot_scale_right, hp.2]
    grobner
  have hiy : dot m (iota p).2 = 0 := by simp only [iota, dot_scale_right, hy]; grobner
  have hix : dot m (iota p).1 = 0 := hx
  have hiC : dot (iota p).1 (iota p).2 = -(dot p.1 p.2) := by
    simp only [iota, dot_scale_right]
    grobner
  simp only [initial, iotaAngular, star_torusVector p m hp hm hx hy,
    labelHAngular p m eA hx hy, labelHAngular (iota p) m eB hix hiy,
    labelKAngular p m eA hp hx hy, labelKAngular (iota p) m eB hi hix hiy, hiC,
    (rhoAngular p m eA hp hx hy a b).2, (rhoAngular p m eA hp hx hy c d).2]
  grobner

/-- Unit-speed angular direction in the first sphere. -/
def torusU (p : V6 R) (m : V3 R) : V6 R := (cross m p.1, zero3)

/-- Unit-speed angular direction in the second sphere. -/
def torusV (p : V6 R) (m : V3 R) : V6 R := (zero3, cross m p.2)

private theorem torusVector_u (p : V6 R) (m : V3 R) : torusVector p m 1 0 = torusU p m := by
  apply Prod.ext <;> apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [torusVector, torusU, scale3, zero3]; grobner

private theorem torusVector_v (p : V6 R) (m : V3 R) : torusVector p m 0 1 = torusV p m := by
  apply Prod.ext <;> apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [torusVector, torusV, scale3, zero3]; grobner

private theorem dotZeroRight (x : V3 R) : dot x zero3 = 0 := by
  simp only [dot, zero3]
  grobner

/-- The angular columns give a tangent two-frame, even when the two points are collinear. -/
def torusFrame (p : V6 R) (m : V3 R) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) : Frame R where
  p := p
  u := torusU p m
  v := torusV p m
  hp := hp
  hu := ⟨(orbit_tangent p m).1, dotZeroRight p.2⟩
  hv := ⟨dotZeroRight p.1, (orbit_tangent p m).2⟩
  independent := by
    intro a b eqn
    rw [← torusVector_u, ← torusVector_v] at eqn
    have hu := congrArg (dot6 (torusVector p m 1 0)) eqn
    have hv := congrArg (dot6 (torusVector p m 0 1)) eqn
    have hz (w : V6 R) : dot6 w zero6 = 0 := by
      simp only [dot6, zero6, dotZeroRight]
      grobner
    simp only [dot6_add_right, dot6_scale_right, angularDot p m hp hm hx hy, hz] at hu hv
    constructor <;> grobner

/-- The diagonal and mixed entries of the background tangent block in (2.4). -/
theorem star_torus_entries [IsCharP R 0] (p : V6 R) (m : V3 R) (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    star p (torusU p m) (torusU p m) = 9/8 ∧
    star p (torusU p m) (torusV p m) = -3/8 ∧
    star p (torusV p m) (torusV p m) = 9/8 := by
  simp only [← torusVector_u, ← torusVector_v, star_torusVector p m hp hm hx hy]
  refine ⟨?_, ?_, ?_⟩ <;> grobner

/-- The diagonal and mixed entries of the induced first deformation in (3.2). -/
theorem initial_torus_entries [IsCharP R 0] (t : R) (p : V6 R) (m : V3 R)
    (hp : unitSphereProduct p) (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    initial t p (torusU p m) (torusU p m) = 9/8 ∧
    initial t p (torusU p m) (torusV p m) =
      -3/8 + 2*t^4*((dot eA m)^2 * psi (dot p.1 p.2) +
        (dot eB m)^2 * psi (-(dot p.1 p.2))) ∧
    initial t p (torusV p m) (torusV p m) = 9/8 - t^3*(dot eA m)^2 := by
  simp only [← torusVector_u, ← torusVector_v, initial_torusVector t p m hp hm hx hy]
  refine ⟨?_, ?_, ?_⟩ <;> grobner

/-- On the equatorial torus of axis `eC`, the induced first deformation is constant. -/
theorem initial_equator_entries [IsCharP R 0] (t : R) (p : V6 R) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) :
    initial t p (Eu p) (Eu p) = 9/8 ∧ initial t p (Eu p) (Ev p) = -3/8 ∧
    initial t p (Ev p) (Ev p) = 9/8 := by
  have hc : dot (eC : V3 R) eC = 1 := by simp only [dot, eC]; grobner
  have ha : dot (eA : V3 R) eC = 0 := by simp only [dot, eA, eC]; grobner
  have hb : dot (eB : V3 R) eC = 0 := by simp only [dot, eB, eC]; grobner
  obtain ⟨huu, huv, hvv⟩ := initial_torus_entries t p eC hp hc hs ht
  change initial t p (Eu p) (Ev p) = _ at huv
  change initial t p (Ev p) (Ev p) = _ at hvv
  rw [ha, hb] at huv
  rw [ha] at hvv
  exact ⟨huu, by rw [huv]; grobner, by rw [hvv]; grobner⟩

/-- On the common equator the entire `pTerm` vanishes on all ambient arguments. -/
theorem pTerm_eq_zero_of_heights (t : R) (p : V6 R) (P : V6 R → V6 R → R)
    (hs : zs p = 0) (ht : zt p = 0) (u v : V6 R) : pTerm t p P u v = 0 := by
  simp only [pTerm, duu, duv, dvv, height, hs, ht]
  grobner

end Hopf.Ambient
