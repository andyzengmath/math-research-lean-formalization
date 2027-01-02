module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Resolution.Stalks.Modules

/-!
# The stalks of a tensor product

Let `𝓜` and `𝓝` be presheaves of modules over a presheaf `𝓡` of commutative rings on a topological
space. Their tensor product `𝓜 ⊗ 𝓝` is the presheaf that sends an open set `U` to the tensor product
of `𝓜(U)` and `𝓝(U)` over `𝓡(U)`. The stalk of `𝓜 ⊗ 𝓝` at a point `x` is the tensor product of the
stalks of `𝓜` and `𝓝` over the stalk of `𝓡` (`stalkTensorEquiv`). The tensor product of sheaves of
modules is the sheaf associated with this presheaf, and it has the same stalks. In Theorems 5.3 and
7.2 of the paper the tensor products are formed on the tube, over the inverse image of the sheaf of
polynomials. The stalk of this inverse image at `(s, y)` is the ring `PolyGerm s c`, and so the
stalks of these tensor products are tensor products over `PolyGerm s c`. The inverse image is not
constructed in this package.

The isomorphism sends the tensor product of the germs of two sections to the germ of the tensor
product of the sections (`stalkTensorEquiv_germ_tmul`). This is well defined and bilinear, because
finitely many germs at `x` come from sections over one neighborhood of `x`. Every element of the
tensor product of the stalks comes from a section `t` of `𝓜 ⊗ 𝓝` over a neighborhood of `x`. If the
germ of `t` is zero, then `t` is zero over a smaller neighborhood, and hence the given element is
zero. This proves the injectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace Resolution

variable {X : TopCat.{u}} {𝓡 : X.Presheaf CommRingCat.{u}}
  (𝓜 𝓝 : PresheafOfModulesOfCommRing.{u} 𝓡) {U V : Opens X} (x : X)

/-! ### Sections of the tensor product -/

/-- The homomorphism from the sections of the tensor product over `U` to the tensor product of the
stalks at the point `x` of `U`. -/
private def tensorGerm (hx : x ∈ U) :
    𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U) →+
      ↑(TopCat.Presheaf.stalk 𝓜.presheaf x) ⊗[𝓡.stalk x]
        ↑(TopCat.Presheaf.stalk 𝓝.presheaf x) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun n ↦
        TopCat.Presheaf.germ 𝓜.presheaf U x hx m ⊗ₜ TopCat.Presheaf.germ 𝓝.presheaf U x hx n)
          fun n n' ↦ by
            refine Eq.trans (congrArg _ ?_) (TensorProduct.tmul_add _ _ _)
            exact map_add (TopCat.Presheaf.germ 𝓝.presheaf U x hx).hom n n')
      fun m m' ↦ AddMonoidHom.ext fun n ↦ by
        refine Eq.trans (congrArg (· ⊗ₜ _) ?_) (TensorProduct.add_tmul _ _ _)
        exact map_add (TopCat.Presheaf.germ 𝓜.presheaf U x hx).hom m m')
    fun r m n ↦ by
      refine (congrArg (· ⊗ₜ _) (𝓜.germ_smul x U hx r m)).trans
        (Eq.trans ?_ (congrArg (_ ⊗ₜ ·) (𝓝.germ_smul x U hx r n).symm))
      exact TensorProduct.smul_tmul _ _ _

private theorem tensorGerm_tmul (hx : x ∈ U) (m : 𝓜.obj (op U)) (n : 𝓝.obj (op U)) :
    tensorGerm 𝓜 𝓝 x hx (m ⊗ₜ n) = TopCat.Presheaf.germ 𝓜.presheaf U x hx m ⊗ₜ[𝓡.stalk x]
      TopCat.Presheaf.germ 𝓝.presheaf U x hx n :=
  rfl

/-- The germ at `x` of a section of the tensor product over `U`. -/
private def germTensor (hx : x ∈ U) :
    𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U) →+ ↑(TopCat.Presheaf.stalk (𝓜 ⊗ 𝓝).presheaf x) :=
  (TopCat.Presheaf.germ (𝓜 ⊗ 𝓝).presheaf U x hx).hom

private theorem germTensor_smul (hx : x ∈ U) (q : 𝓡.obj (op U))
    (t : 𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U)) :
    germTensor 𝓜 𝓝 x hx (q • t) = 𝓡.germ U x hx q • germTensor 𝓜 𝓝 x hx t :=
  (𝓜 ⊗ 𝓝).germ_smul x U hx q t

/-- The restriction of the sections of the tensor product to a smaller open set. It sends `m ⊗ n` to
the tensor product of the restrictions of `m` and `n`. -/
private def resTensor (le : V ≤ U) :
    𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U) →+ 𝓜.obj (op V) ⊗[𝓡.obj (op V)] 𝓝.obj (op V) :=
  ((𝓜 ⊗ 𝓝).presheaf.map (homOfLE le).op).hom

private theorem germTensor_res (le : V ≤ U) (hx : x ∈ V)
    (t : 𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U)) :
    germTensor 𝓜 𝓝 x hx (resTensor 𝓜 𝓝 le t) = germTensor 𝓜 𝓝 x (le hx) t :=
  TopCat.Presheaf.germ_res_apply (𝓜 ⊗ 𝓝).presheaf (homOfLE le) x hx t

private theorem tensorGerm_res (le : V ≤ U) (hx : x ∈ V)
    (t : 𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U)) :
    tensorGerm 𝓜 𝓝 x hx (resTensor 𝓜 𝓝 le t) = tensorGerm 𝓜 𝓝 x (le hx) t := by
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    exact congrArg₂ (· ⊗ₜ ·) (TopCat.Presheaf.germ_res_apply 𝓜.presheaf (homOfLE le) x hx m)
      (TopCat.Presheaf.germ_res_apply 𝓝.presheaf (homOfLE le) x hx n)
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-! ### Neighborhoods -/

/-- If two sections have the same germ at `x`, then their restrictions to all small neighborhoods of
`x` are equal. -/
private theorem tensor_exists_res_eq (F : X.Presheaf Ab.{u}) (hU : x ∈ U) (hV : x ∈ V)
    {a : F.obj (op U)} {b : F.obj (op V)} (h : F.germ U x hU a = F.germ V x hV b) :
    ∃ W₀ : Opens X, x ∈ W₀ ∧ ∀ (W : Opens X) (i : W ≤ U) (j : W ≤ V), W ≤ W₀ →
      F.map (homOfLE i).op a = F.map (homOfLE j).op b := by
  obtain ⟨W₀, h₀, i₀, j₀, e⟩ := F.germ_eq x hU hV a b h
  refine ⟨W₀, h₀, fun W i j le ↦ ?_⟩
  exact (F.map_comp_apply i₀.op (homOfLE le).op a).trans
    ((congrArg _ e).trans (F.map_comp_apply j₀.op (homOfLE le).op b).symm)

/-- Elements `a`, `a'` of the stalk of `𝓜`, `b`, `b'` of the stalk of `𝓝` and `r` of the stalk of
`𝓡` come from sections over one neighborhood of `x`. -/
private theorem tensor_exists_sections (a a' : ↑(TopCat.Presheaf.stalk 𝓜.presheaf x))
    (b b' : ↑(TopCat.Presheaf.stalk 𝓝.presheaf x)) (r : 𝓡.stalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (m m' : 𝓜.obj (op U)) (n n' : 𝓝.obj (op U))
      (q : 𝓡.obj (op U)), TopCat.Presheaf.germ 𝓜.presheaf U x hx m = a ∧
        TopCat.Presheaf.germ 𝓜.presheaf U x hx m' = a' ∧
        TopCat.Presheaf.germ 𝓝.presheaf U x hx n = b ∧
        TopCat.Presheaf.germ 𝓝.presheaf U x hx n' = b' ∧ 𝓡.germ U x hx q = r := by
  obtain ⟨U₁, h₁, lift₁⟩ := exists_sections_germ_eq 𝓜.presheaf ![a, a']
  obtain ⟨U₂, h₂, lift₂⟩ := exists_sections_germ_eq 𝓝.presheaf ![b, b']
  obtain ⟨U₃, h₃, lift₃⟩ := exists_sections_germ_eq 𝓡 fun _ : Unit ↦ r
  have hx : x ∈ U₁ ⊓ (U₂ ⊓ U₃) := ⟨h₁, h₂, h₃⟩
  obtain ⟨s, hs⟩ := lift₁ _ hx inf_le_left
  obtain ⟨t, ht⟩ := lift₂ _ hx (inf_le_right.trans inf_le_left)
  obtain ⟨q, hq⟩ := lift₃ _ hx (inf_le_right.trans inf_le_right)
  exact ⟨_, hx, s 0, s 1, t 0, t 1, q (), hs 0, hs 1, ht 0, ht 1, hq ()⟩

/-- Every element of the tensor product of the stalks comes from a section of the tensor product
over a neighborhood of `x`. -/
private theorem exists_tensorGerm_eq (τ : ↑(TopCat.Presheaf.stalk 𝓜.presheaf x) ⊗[𝓡.stalk x]
    ↑(TopCat.Presheaf.stalk 𝓝.presheaf x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (t : 𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U)),
      tensorGerm 𝓜 𝓝 x hx t = τ := by
  induction τ using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨U, hx, m, -, n, -, -, rfl, -, rfl, -, -⟩ := tensor_exists_sections 𝓜 𝓝 x a 0 b 0 0
    exact ⟨U, hx, m ⊗ₜ n, tensorGerm_tmul 𝓜 𝓝 x hx m n⟩
  | add σ τ hσ hτ =>
    obtain ⟨U, hU, s, rfl⟩ := hσ
    obtain ⟨V, hV, t, rfl⟩ := hτ
    have hx : x ∈ U ⊓ V := ⟨hU, hV⟩
    refine ⟨U ⊓ V, hx, resTensor 𝓜 𝓝 inf_le_left s + resTensor 𝓜 𝓝 inf_le_right t, ?_⟩
    rw [map_add, tensorGerm_res, tensorGerm_res]

/-! ### The bilinear map on the stalks -/

/-- The germ of `m ⊗ n` is determined by the germs of the sections `m` and `n`. -/
private theorem germTensor_congr (hU : x ∈ U) (hV : x ∈ V) {m : 𝓜.obj (op U)}
    {n : 𝓝.obj (op U)} {m' : 𝓜.obj (op V)} {n' : 𝓝.obj (op V)}
    (hm : TopCat.Presheaf.germ 𝓜.presheaf U x hU m = TopCat.Presheaf.germ 𝓜.presheaf V x hV m')
    (hn : TopCat.Presheaf.germ 𝓝.presheaf U x hU n = TopCat.Presheaf.germ 𝓝.presheaf V x hV n') :
    germTensor 𝓜 𝓝 x hU (m ⊗ₜ n) = germTensor 𝓜 𝓝 x hV (m' ⊗ₜ n') := by
  obtain ⟨W₁, h₁, e₁⟩ := tensor_exists_res_eq x 𝓜.presheaf hU hV hm
  obtain ⟨W₂, h₂, e₂⟩ := tensor_exists_res_eq x 𝓝.presheaf hU hV hn
  let W := U ⊓ V ⊓ (W₁ ⊓ W₂)
  have hW : x ∈ W := ⟨⟨hU, hV⟩, h₁, h₂⟩
  have i : W ≤ U := fun _ h ↦ h.1.1
  have j : W ≤ V := fun _ h ↦ h.1.2
  refine (germTensor_res 𝓜 𝓝 x i hW _).symm.trans
    (Eq.trans ?_ (germTensor_res 𝓜 𝓝 x j hW _))
  exact congrArg (germTensor 𝓜 𝓝 x hW) (congrArg₂ (fun (a : 𝓜.obj (op W)) (b : 𝓝.obj (op W)) ↦
    a ⊗ₜ[𝓡.obj (op W)] b) (e₁ W i j fun _ h ↦ h.2.1) (e₂ W i j fun _ h ↦ h.2.2))

private theorem exists_tensorValue (a : ↑(TopCat.Presheaf.stalk 𝓜.presheaf x))
    (b : ↑(TopCat.Presheaf.stalk 𝓝.presheaf x)) :
    ∃ v : ↑(TopCat.Presheaf.stalk (𝓜 ⊗ 𝓝).presheaf x),
      ∀ (U : Opens X) (hx : x ∈ U) (m : 𝓜.obj (op U)) (n : 𝓝.obj (op U)),
        TopCat.Presheaf.germ 𝓜.presheaf U x hx m = a →
          TopCat.Presheaf.germ 𝓝.presheaf U x hx n = b →
            v = germTensor 𝓜 𝓝 x hx (m ⊗ₜ n) := by
  obtain ⟨U, hx, m, -, n, -, -, hm, -, hn, -, -⟩ := tensor_exists_sections 𝓜 𝓝 x a 0 b 0 0
  exact ⟨germTensor 𝓜 𝓝 x hx (m ⊗ₜ n), fun V hV m' n' hm' hn' ↦
    germTensor_congr 𝓜 𝓝 x hx hV (hm.trans hm'.symm) (hn.trans hn'.symm)⟩

/-- The germ of `m ⊗ n` for sections `m` and `n` with the germs `a` and `b`. -/
private def tensorValue (a : ↑(TopCat.Presheaf.stalk 𝓜.presheaf x))
    (b : ↑(TopCat.Presheaf.stalk 𝓝.presheaf x)) :
    ↑(TopCat.Presheaf.stalk (𝓜 ⊗ 𝓝).presheaf x) :=
  Classical.choose (exists_tensorValue 𝓜 𝓝 x a b)

private theorem tensorValue_germ (hx : x ∈ U) (m : 𝓜.obj (op U)) (n : 𝓝.obj (op U)) :
    tensorValue 𝓜 𝓝 x (TopCat.Presheaf.germ 𝓜.presheaf U x hx m)
      (TopCat.Presheaf.germ 𝓝.presheaf U x hx n) = germTensor 𝓜 𝓝 x hx (m ⊗ₜ n) :=
  Classical.choose_spec (exists_tensorValue 𝓜 𝓝 x _ _) U hx m n rfl rfl

/-- The bilinear map that sends the germs of two sections `m` and `n` to the germ of `m ⊗ n`. -/
private def tensorBilinear : ↑(TopCat.Presheaf.stalk 𝓜.presheaf x) →ₗ[𝓡.stalk x]
    ↑(TopCat.Presheaf.stalk 𝓝.presheaf x) →ₗ[𝓡.stalk x]
      ↑(TopCat.Presheaf.stalk (𝓜 ⊗ 𝓝).presheaf x) :=
  LinearMap.mk₂ _ (tensorValue 𝓜 𝓝 x)
    (fun a a' b ↦ by
      obtain ⟨U, hx, m, m', n, -, -, rfl, rfl, rfl, -, -⟩ :=
        tensor_exists_sections 𝓜 𝓝 x a a' b 0 0
      refine (congrArg (tensorValue 𝓜 𝓝 x · _)
        (map_add (TopCat.Presheaf.germ 𝓜.presheaf U x hx).hom m m').symm).trans ?_
      refine (tensorValue_germ 𝓜 𝓝 x hx (m + m') n).trans ?_
      rw [TensorProduct.add_tmul, map_add, tensorValue_germ, tensorValue_germ])
    (fun r a b ↦ by
      obtain ⟨U, hx, m, -, n, -, q, rfl, -, rfl, -, rfl⟩ :=
        tensor_exists_sections 𝓜 𝓝 x a 0 b 0 r
      refine (congrArg (tensorValue 𝓜 𝓝 x · _) (𝓜.germ_smul x U hx q m).symm).trans ?_
      refine (tensorValue_germ 𝓜 𝓝 x hx (q • m) n).trans ?_
      rw [← TensorProduct.smul_tmul', germTensor_smul, tensorValue_germ])
    (fun a b b' ↦ by
      obtain ⟨U, hx, m, -, n, n', -, rfl, -, rfl, rfl, -⟩ :=
        tensor_exists_sections 𝓜 𝓝 x a 0 b b' 0
      refine (congrArg (tensorValue 𝓜 𝓝 x _)
        (map_add (TopCat.Presheaf.germ 𝓝.presheaf U x hx).hom n n').symm).trans ?_
      refine (tensorValue_germ 𝓜 𝓝 x hx m (n + n')).trans ?_
      rw [TensorProduct.tmul_add, map_add, tensorValue_germ, tensorValue_germ])
    fun r a b ↦ by
      obtain ⟨U, hx, m, -, n, -, q, rfl, -, rfl, -, rfl⟩ :=
        tensor_exists_sections 𝓜 𝓝 x a 0 b 0 r
      refine (congrArg (tensorValue 𝓜 𝓝 x _) (𝓝.germ_smul x U hx q n).symm).trans ?_
      refine (tensorValue_germ 𝓜 𝓝 x hx m (q • n)).trans ?_
      rw [TensorProduct.tmul_smul, germTensor_smul, tensorValue_germ]

private theorem lift_tensorGerm (hx : x ∈ U) (t : 𝓜.obj (op U) ⊗[𝓡.obj (op U)] 𝓝.obj (op U)) :
    TensorProduct.lift (tensorBilinear 𝓜 𝓝 x) (tensorGerm 𝓜 𝓝 x hx t) =
      germTensor 𝓜 𝓝 x hx t := by
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
    rw [tensorGerm_tmul, TensorProduct.lift.tmul]
    exact tensorValue_germ 𝓜 𝓝 x hx m n
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-! ### The isomorphism -/

/-- **The stalks of a tensor product.** Let `𝓜` and `𝓝` be presheaves of modules over a presheaf `𝓡`
of commutative rings. The tensor product of their stalks at `x` over the stalk of `𝓡` is isomorphic
to the stalk at `x` of the tensor product of `𝓜` and `𝓝` over `𝓡`. -/
@[no_expose] def stalkTensorEquiv :
    ↑(TopCat.Presheaf.stalk 𝓜.presheaf x) ⊗[𝓡.stalk x] ↑(TopCat.Presheaf.stalk 𝓝.presheaf x)
      ≃ₗ[𝓡.stalk x] ↑(TopCat.Presheaf.stalk (𝓜 ⊗ 𝓝).presheaf x) :=
  .ofBijective (TensorProduct.lift (tensorBilinear 𝓜 𝓝 x)) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun τ hτ ↦ ?_
      obtain ⟨U, hx, t, rfl⟩ := exists_tensorGerm_eq 𝓜 𝓝 x τ
      have h := (lift_tensorGerm 𝓜 𝓝 x hx t).symm.trans hτ
      obtain ⟨W, hW, e⟩ := tensor_exists_res_eq x (𝓜 ⊗ 𝓝).presheaf hx hx (a := t) (b := 0)
        (h.trans (map_zero _).symm)
      have hx' : x ∈ U ⊓ W := ⟨hx, hW⟩
      have zero : resTensor 𝓜 𝓝 (inf_le_left : U ⊓ W ≤ U) t = 0 :=
        (e (U ⊓ W) inf_le_left inf_le_left inf_le_right).trans (map_zero _)
      rw [← tensorGerm_res 𝓜 𝓝 x inf_le_left hx', zero, map_zero]
    · intro τ
      obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (𝓜 ⊗ 𝓝).presheaf τ
      exact ⟨tensorGerm 𝓜 𝓝 x hx t, lift_tensorGerm 𝓜 𝓝 x hx t⟩

/-- The isomorphism `stalkTensorEquiv` sends the tensor product of the germs of two sections to the
germ of their tensor product. -/
theorem stalkTensorEquiv_germ_tmul (hx : x ∈ U) (m : 𝓜.obj (op U)) (n : 𝓝.obj (op U)) :
    stalkTensorEquiv 𝓜 𝓝 x (TopCat.Presheaf.germ 𝓜.presheaf U x hx m ⊗ₜ
      TopCat.Presheaf.germ 𝓝.presheaf U x hx n) =
        TopCat.Presheaf.germ (𝓜 ⊗ 𝓝).presheaf U x hx (m ⊗ₜ[𝓡.obj (op U)] n) :=
  lift_tensorGerm 𝓜 𝓝 x hx (m ⊗ₜ n)

end Resolution
