module

public import HomDescent.FreeConnection
public import HomDescent.BalancedCorners
public import HomDescent.SmoothGenerators
public import HomDescent.CochainChart

/-!
# Free Hom operators on a shifted tower

At each Banach level the sum of the graded coordinate maps evaluates
every total cochain. Restriction to generators is the given regrouping
into one bounded operator.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe ui us uc ue ux ua ub ud uk um un uf

/-- The signed tower data and one common form bound. -/
structure FreeTower where
  A : Shifted.{ui,us,uc,ue,ux}
  L : A.blocks.ModuleLevels.{uk,um,un}
  G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower
  R : G.Regularizer
  X : GeneratorCoordinates A.factors L G R
  connection : FreeConnection.{ui,us,ux,ua,ub,ud,uf} X
  bound : R.N = A.N
  smoothers : A.Smoothing

namespace FreeTower

variable (W : FreeTower)

abbrev tower := W.L.differential.tower

/-- Total evaluation in the actual completed module pair. -/
def operator (n : ℕ) : W.tower.X n →ₗ[ℂ] (W.L.M n →L[ℂ] W.L.N n) :=
  ∑ k ∈ W.A.blocks.support,
    ((W.L.src n).hom (W.L.tgt n) k).subtype.comp
      ((W.L.coord n k).toLinearEquiv.toLinearMap.comp (W.A.blocks.part n k).toLinearMap)

theorem operator_grade (n k) (x : W.A.blocks.grade n k) :
    W.operator n x.val = (W.L.coord n k x).val := by
  erw [operator, LinearMap.sum_apply, Finset.sum_eq_single k]
  · change (W.L.coord n k (W.A.blocks.part n k x.val)).val = _
    rw [W.A.blocks.part_self]
  · intro l _ h
    change (W.L.coord n l (W.A.blocks.part n l x.val)).val = 0
    rw [W.A.blocks.part_other n h x, ContinuousLinearEquiv.map_zero]
    rfl
  · intro hk
    have hx : x = 0 := by
      apply Subtype.ext
      funext i
      exact x.property i (fun e ↦ hk (e ▸ W.A.blocks.degree_mem i))
    change (W.L.coord n k (W.A.blocks.part n k x.val)).val = 0
    rw [W.A.blocks.part_self, hx, ContinuousLinearEquiv.map_zero]
    rfl

theorem operator_generator (n) (x : W.tower.X n) (b : W.G.B) :
    W.operator n x (W.X.gen n b) = W.X.out n (W.G.op n x b) := by
  erw [← W.A.blocks.sum_parts n x, map_sum, map_sum, sum_apply, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [W.operator_grade]
  exact (W.X.evaluate n k (W.A.blocks.part n k x) b).symm

theorem operator_injective (n) : Function.Injective (W.operator n) := by
  intro x y h
  apply (W.G.op n).injective
  apply ContinuousLinearMap.ext
  intro b
  apply (W.X.out n).injective
  rw [← W.operator_generator, ← W.operator_generator, h]

theorem operator_d (n i) (x : W.tower.X n) (hx : x ∈ (W.tower.C n).grade i) :
    W.operator n ((W.tower.C n).d x) =
      (W.L.src n).homD (W.L.tgt n) i (W.operator n x) := by
  let u : W.A.blocks.grade n i := ⟨x, hx⟩
  change W.operator n (W.L.d n u.val) = (W.L.src n).homD (W.L.tgt n) i (W.operator n u.val)
  rw [W.L.d_on_grade, W.operator_grade, W.operator_grade, W.L.coord_component]
  rfl

/-- Convert a single generator reading to block coordinates. -/
def ofReading (n) : (W.G.B →L[ℂ] W.L.N n) →ₗ[ℂ] W.tower.X n where
  toFun f := (W.G.op n).symm ((W.X.out n).symm.toContinuousLinearMap.comp f)
  map_add' _ _ := by rw [ContinuousLinearMap.comp_add, map_add]
  map_smul' _ _ := by rw [ContinuousLinearMap.comp_smul, map_smul, RingHom.id_apply]

theorem ofReading_apply (n) (f : W.G.B →L[ℂ] W.L.N n) (b : W.G.B) :
    W.operator n (W.ofReading n f) (W.X.gen n b) = f b := by
  rw [W.operator_generator]
  change W.X.out n (W.G.op n ((W.G.op n).symm _) b) = _
  rw [(W.G.op n).apply_symm_apply, ContinuousLinearMap.comp_apply]
  exact (W.X.out n).apply_symm_apply _

theorem eq_of_generator (n) {x y : W.tower.X n}
    (h : ∀ b, W.operator n x (W.X.gen n b) = W.operator n y (W.X.gen n b)) : x = y := by
  apply (W.G.op n).injective
  apply ContinuousLinearMap.ext
  intro b
  apply (W.X.out n).injective
  rw [← W.operator_generator, ← W.operator_generator, h]

end FreeTower
end HomDescent
