module

public import CohesiveK.HomComplex

/-!
# Morphisms between flat connections in degree zero

Negative morphism spaces vanish. Every degree-zero right-linear map is
the extension of its coefficient map. Closedness is horizontality, and
there are no degree-zero boundaries.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F : Bounded A}

theorem RightLinear.ext {f g : E.Space →ₗ[k] F.Space}
    (hf : RightLinear E F f) (hg : RightLinear E F g)
    (pure : ∀ x, f (x, 0) = g (x, 0)) : f = g := by
  have form (z : E.V ⊗[k] A.P) : f (0, z) = g (0, z) := by
    induction z with
    | tmul x a =>
      rw [show (0, x ⊗ₜ[k] a) = E.act (x, 0) a by simp [act], hf, hg, pure]
    | add z w hz hw =>
      rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, hz, hw, map_add]
  apply LinearMap.ext
  rintro ⟨x, z⟩
  rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, pure, form, map_add]

variable [Fintype ι] {M N : A.Heart} {j : ℤ}
  {f : (stalk 0 M).Space →ₗ[k] (stalk 0 N).Space}

theorem stalk_pure (M : A.Heart) (x : M.V) : (x, 0) ∈ (stalk 0 M).piece 0 :=
  (stalk 0 M).pure_mem (Cubic.Twist.mem_axis.mpr fun h ↦ (h rfl).elim)

theorem stalk_extension (hj : j ≤ 0) (hf : f ∈ homSpace (stalk 0 M) (stalk 0 N) j) :
    f = extendMap A (constant (stalk 0 M) (stalk 0 N) f) := by
  apply hf.2.ext (extendMap_linear _ _ _)
  intro x
  rw [extendMap_apply, map_zero]
  refine Prod.ext rfl (A.ext fun a ↦ ?_)
  rw [map_zero]
  exact Cubic.Twist.mem_axis.mp ((hf.1 0 _ (stalk_pure M x)).2 a) (by omega)

/-- Concentration of the morphism complex in nonnegative degrees. -/
theorem stalk_negative (M N : A.Heart) (hj : j < 0) :
    homSpace (stalk 0 M) (stalk 0 N) j = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [Submodule.mem_bot]
  apply hf.2.ext (g := 0) (fun _ p ↦ ((stalk 0 N).act_zero p).symm)
  intro x
  have hz : (f (x, 0)).1 = 0 :=
    Cubic.Twist.mem_axis.mp (hf.1 0 _ (stalk_pure M x)).1 (by omega)
  rw [stalk_extension hj.le hf, extendMap_apply, map_zero]
  exact Prod.ext hz rfl

theorem stalk_horizontal (h : Closed (stalk 0 M) (stalk 0 N) f) :
    Rep.Hom M N (constant (stalk 0 M) (stalk 0 N) f) := by
  have e := stalk_extension le_rfl ⟨h.degree, h.linear⟩
  have st := (extendMap_closed_iff (E := stalk 0 M) (F := stalk 0 N)
    h.coefficient.degree).mpr (by rw [← e]; exact h.comm)
  intro a x
  simpa only [stalk_X] using st.X a x

/-- The space of horizontal coefficient maps. -/
def horizontalSpace (M N : A.Heart) : Submodule k (M.V →ₗ[k] N.V) where
  carrier := {g | M.Hom N g}
  zero_mem' := M.hom_zero N
  add_mem' := by
    intro f g hf hg i x
    rw [LinearMap.add_apply, map_add, hf, hg, LinearMap.add_apply]
  smul_mem' := by
    intro c f hf i x
    rw [LinearMap.smul_apply, map_smul, hf, LinearMap.smul_apply]

/-- Restriction to coefficient vectors on degree-zero cocycles. -/
def stalkCycles (M N : A.Heart) :
    homCycles (stalk 0 M) (stalk 0 N) 0 ≃ₗ[k] horizontalSpace M N where
  toFun g := ⟨constant _ _ g.val, stalk_horizontal (mem_homCycles_zero.mp g.property)⟩
  invFun g := ⟨extendMap A g.val, mem_homCycles_zero.mpr
    ((stalk_map 0 (show M.Hom N g.val from g.property)).closed)⟩
  left_inv g := Subtype.ext (stalk_extension le_rfl g.property.1).symm
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

theorem stalk_boundaries (M N : A.Heart) :
    homBoundaries (stalk 0 M) (stalk 0 N) 0 = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp hz
  rw [stalk_negative M N (show (0 : ℤ) - 1 < 0 by omega), Submodule.mem_bot] at hf
  rw [hf, map_zero] at he
  rw [Submodule.mem_bot]
  exact Subtype.ext he.symm

/-- The class map is an isomorphism when the boundary subspace vanishes. -/
def cyclesOfNoBoundaries (E F : Bounded A) (h : homBoundaries E F 0 = ⊥) :
    homCycles E F 0 ≃ₗ[k] homCohomology E F 0 := by
  let q (z : homCycles E F 0) := (mem_homCycles_zero.mp z.property).classOf
  have inj : Injective q := by
    intro x y hxy
    have e := ((mem_homCycles_zero.mp x.property).class_eq_iff
      (mem_homCycles_zero.mp y.property)).mp hxy
    have eq : x - y ∈ homBoundaries E F 0 := e
    rw [h, Submodule.mem_bot] at eq
    exact Subtype.ext (sub_eq_zero.mp (show x.val - y.val = 0 from congrArg Subtype.val eq))
  have surj : Surjective q := by
    intro y
    induction y using Quotient.inductionOn with
    | _ z => exact ⟨z, rfl⟩
  exact { toEquiv := Equiv.ofBijective q ⟨inj, surj⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

/-- The H⁰ morphism space in the dg category is linearly isomorphic to the
horizontal maps. The inverse is extension to the whole right module. -/
def stalkHZero (M N : A.Heart) :
    homCohomology (stalk 0 M) (stalk 0 N) 0 ≃ₗ[k] horizontalSpace M N :=
  (cyclesOfNoBoundaries _ _ (stalk_boundaries M N)).symm.trans (stalkCycles M N)

theorem stalkHZero_class (h : Closed (stalk 0 M) (stalk 0 N) f) :
    (stalkHZero M N h.classOf).val = constant (stalk 0 M) (stalk 0 N) f := by
  let e := cyclesOfNoBoundaries _ _ (stalk_boundaries M N)
  let z : homCycles (stalk 0 M) (stalk 0 N) 0 := ⟨f, mem_homCycles_zero.mpr h⟩
  change (stalkCycles M N (e.symm (e z))).val = _
  rw [e.symm_apply_apply]
  rfl

end CohesiveK.Bounded
