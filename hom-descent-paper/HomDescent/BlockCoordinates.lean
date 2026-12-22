module

public import HomDescent.BalancedConnection
public import HomDescent.Generators
public import HomDescent.ModuleLevels
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Graded Hom coordinates from generator readings

Restrict the block regrouping to each grade and extend the resulting maps
from the generators. The transition formula on generators determines the
one on the entire completed source, by the signed pure-tensor formula.
-/

@[expose] public section

noncomputable section
namespace HomDescent

theorem CoefficientProjection.twist {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    [Ring K] [Algebra ℂ K] [TopologicalSpace K]
    {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
    (p : CoefficientProjection D D') (k : ℤ) (a : A) :
    D'.twist k (p.coeff a) = p.coeff (D.twist k a) := by
  by_cases hk : Even k
  · simp only [Curved.Coefficients.twist, ite_eq_left hk, ContinuousLinearMap.id_apply]
  · simp only [Curved.Coefficients.twist, ite_eq_right hk]
    exact p.parity a

namespace Blocks

universe uk uv ue ul

/-- Free sources with a common generator space. The square on generator maps
is the compatibility required of the regrouping of the blocks. -/
structure BlockCoordinates (B : Blocks) where
  K : ℕ → Type uk
  [ring : ∀ n, Ring (K n)]
  [algebra : ∀ n, Algebra ℂ (K n)]
  [topology : ∀ n, TopologicalSpace (K n)]
  coeff : ∀ n, Curved.Coefficients (K n)
  E : Type ue
  [eGroup : NormedAddCommGroup E]
  [eSpace : NormedSpace ℂ E]
  V : ℕ → Type uv
  [vGroup : ∀ n, NormedAddCommGroup (V n)]
  [vSpace : ∀ n, NormedSpace ℂ (V n)]
  P : ∀ n, Projective.{uv,ue,ul} (V n) E
  L : ℕ → Type ul
  [lGroup : ∀ n, NormedAddCommGroup (L n)]
  [lSpace : ∀ n, NormedSpace ℂ (L n)]
  [lComplete : ∀ n, CompleteSpace (L n)]
  X : ∀ n, Curved.Connection (coeff n) (P n).X
  Y : ∀ n, Curved.Connection (coeff n) (L n)
  curved_src : ∀ n, (X n).IsCurved
  curved_tgt : ∀ n, (Y n).IsCurved
  data : ∀ n, Curved.GeneratorData (P n) (X n) (Y n)
  op : ∀ n, B.X n ≃L[ℂ] (E →L[ℂ] L n)
  grade : ∀ n k x, op n x ∈ (data n).maps k ↔ x ∈ B.grade n k
  transition : ∀ {m n}, n ≤ m → CoefficientProjection (coeff m) (coeff n)
  p : ∀ {m n}, n ≤ m → (P m).X →L[ℂ] (P n).X
  q : ∀ {m n}, n ≤ m → L m →L[ℂ] L n
  dense : ∀ {m n} (h : n ≤ m), DenseRange (p h)
  p_chain : ∀ {m n} (h : n ≤ m) x, (X n).d (p h x) = p h ((X m).d x)
  q_chain : ∀ {m n} (h : n ≤ m) y, (Y n).d (q h y) = q h ((Y m).d y)
  p_gen : ∀ {m n} (h : n ≤ m) b,
    p h ((P m).tmul ((data m).e 1) b) = (P n).tmul ((data n).e 1) b
  p_act : ∀ {m n} (h : n ≤ m) a x,
    p h ((X m).act a x) = (X n).act ((transition h).coeff a) (p h x)
  q_act : ∀ {m n} (h : n ≤ m) a y,
    q h ((Y m).act a y) = (Y n).act ((transition h).coeff a) (q h y)
  op_down : ∀ {m n} (h : n ≤ m) x b, op n (B.down h x) b = q h (op m x b)

attribute [instance] BlockCoordinates.ring BlockCoordinates.algebra BlockCoordinates.topology
  BlockCoordinates.eGroup BlockCoordinates.eSpace BlockCoordinates.vGroup BlockCoordinates.vSpace
  BlockCoordinates.lGroup BlockCoordinates.lSpace BlockCoordinates.lComplete

namespace BlockCoordinates

variable {B : Blocks} (G : B.BlockCoordinates)

/-- The regrouping restricted to the prescribed total degree. -/
def generators (n : ℕ) (k : ℤ) : B.grade n k ≃L[ℂ] (G.data n).maps k :=
  (G.op n).ofSubmodules (B.grade n k) ((G.data n).maps k) (by
    apply Submodule.ext
    intro f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (G.grade n k x).mpr hx
    · intro hf
      obtain ⟨x, rfl⟩ := (G.op n).surjective f
      exact ⟨x, (G.grade n k x).mp hf, rfl⟩)

/-- The continuous isomorphism of the graded block space with actual module maps. -/
def coord (n : ℕ) (k : ℤ) : B.grade n k ≃L[ℂ] (G.X n).hom (G.Y n) k :=
  (G.generators n k).trans ((G.data n).equiv k).symm

theorem coord_tmul (n k) (u : B.grade n k) (a : G.K n) (b : G.E) :
    (G.coord n k u).val ((G.P n).tmul ((G.data n).e a) b) =
      (G.Y n).act ((G.coeff n).twist k a) (G.op n u.val b) :=
  (G.data n).extendL_tmul k (G.op n u.val) a b

def gen (n : ℕ) : G.E →L[ℂ] (G.P n).X := (G.P n).tmul ((G.data n).e 1)

theorem evaluate (n k) (u : B.grade n k) (b : G.E) :
    G.op n u.val b = (G.coord n k u).val (G.gen n b) := by
  rw [gen, G.coord_tmul, (G.coeff n).twist_grade k (G.coeff n).one_grade,
    mul_zero, zpow_zero, one_smul, map_one, one_apply_eq_self]

theorem p_tmul {m n} (h : n ≤ m) (a : G.K m) (b : G.E) :
    G.p h ((G.P m).tmul ((G.data m).e a) b) =
      (G.P n).tmul ((G.data n).e ((G.transition h).coeff a)) b := by
  have hp := G.p_act h a ((G.P m).tmul ((G.data m).e 1) b)
  rw [(G.data m).regular, mul_one, G.p_gen, (G.data n).regular, mul_one] at hp
  exact hp

/-- Projection commutes with the signed extension on every source vector. -/
theorem natural {m n} (h : n ≤ m) (k) (u : B.grade m k) (x : (G.P m).X) :
    (G.coord n k ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩).val (G.p h x) =
      G.q h ((G.coord m k u).val x) := by
  let v : B.grade n k := ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩
  have eq : (G.coord n k v).val.comp (G.p h) = (G.q h).comp (G.coord m k u).val := by
    apply (G.P m).hom_ext
    intro w b
    obtain ⟨a, rfl⟩ := (G.data m).e.surjective w
    have hv : G.op n v.val b = G.q h (G.op m u.val b) := G.op_down h u.val b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, G.p_tmul,
      G.coord_tmul, G.coord_tmul, G.q_act, (G.transition h).twist, hv]
  exact DFunLike.congr_fun eq x

/-- Supply the module data for the differential on the block tower. -/
def moduleLevels : B.ModuleLevels where
  K := G.K
  coeff := G.coeff
  M n := (G.P n).X
  N := G.L
  src := G.X
  tgt := G.Y
  curved_src := G.curved_src
  curved_tgt := G.curved_tgt
  coord := G.coord
  p := G.p
  q := G.q
  dense := G.dense
  p_chain := G.p_chain
  q_chain := G.q_chain
  natural := G.natural

end BlockCoordinates
end Blocks
end HomDescent
