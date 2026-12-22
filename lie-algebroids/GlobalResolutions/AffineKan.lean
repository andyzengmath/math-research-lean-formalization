module

public import GlobalResolutions.AffineDuskinHorn
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Order.Fin.SuccAboveOrderIso

@[expose] public section

/-!
# The affine nerve as a simplicial set

We identify maps from Mathlib's standard horn with the matching space
of compatible facets, then transfer the coordinate fillers and their
uniqueness to maps from the standard simplices.
-/

open CategoryTheory SSet
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Affine

open RootData

/-- The all-orders presentation is naturally equivalent to the ordered
Duskin data by `Duskin.equivNerve` and `Duskin.extend_pull`. -/
def strictNerve : SSet.{0} where
  obj Δ := Nerve (Fin (Δ.unop.len + 1))
  map f := ↾fun S => S.pull f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Nerve

theorem pull_injective {V W : Type*} {f : W → V} (hf : Function.Surjective f) :
    Function.Injective (fun S : Nerve V => S.pull f) := by
  intro S T e
  have h := congrArg (fun A : Nerve W => A.pull (Function.surjInv hf)) e
  change (S.pull f).pull _ = (T.pull f).pull _ at h
  have right : f ∘ Function.surjInv hf = id := funext (Function.surjInv_eq hf)
  rwa [pull_comp, pull_comp, right, pull_id, pull_id] at h

variable {n : ℕ} {r : Fin (n + 2)}

def faceOrder (d : Fin (n+2)) : Fin (n+1) ≃o Other d :=
  d.succAboveOrderIso.trans
    { toFun := fun i => ⟨i.1, by simpa only [Finset.mem_compl, Finset.mem_singleton] using i.2⟩
      invFun := fun i => ⟨i.1, by simpa only [Finset.mem_compl, Finset.mem_singleton] using i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem skip (d : Fin (n+2)) (i : Other d) :
    d.succAbove ((faceOrder d).symm i) = i.1 :=
  congrArg Subtype.val ((faceOrder d).apply_symm_apply i)

/-- The simplex obtained by evaluating a horn map on an included face. -/
def piece (σ : (Λ[n+1,r] : SSet) ⟶ strictNerve) (d : Other r) : Nerve (Fin (n+1)) :=
  SSet.yonedaEquiv (SSet.horn.ι r d.1 d.2 ≫ σ)

theorem piece_agree (σ : (Λ[n+1,r] : SSet) ⟶ strictNerve) (d e : Other r)
    {k : ℕ} (f g : ⦋k⦌ ⟶ ⦋n⦌) (eq : f ≫ SimplexCategory.δ d.1 = g ≫ SimplexCategory.δ e.1) :
    (piece σ d).pull f.toOrderHom = (piece σ e).pull g.toOrderHom := by
  have he : SSet.stdSimplex.map f ≫ SSet.horn.ι r d.1 d.2 =
      SSet.stdSimplex.map g ≫ SSet.horn.ι r e.1 e.2 := by
    rw [← cancel_mono Λ[n+1,r].ι, Category.assoc, Category.assoc,
      SSet.horn.ι_ι, SSet.horn.ι_ι]
    change SSet.stdSimplex.map f ≫ SSet.stdSimplex.map (SimplexCategory.δ d.1) =
      SSet.stdSimplex.map g ≫ SSet.stdSimplex.map (SimplexCategory.δ e.1)
    rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, eq]
  change strictNerve.map f.op (SSet.yonedaEquiv _) = strictNerve.map g.op (SSet.yonedaEquiv _)
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc,
    ← Category.assoc, he]

def hornData (σ : (Λ[n+1,r] : SSet) ⟶ strictNerve) : Horn r where
  face d := (piece σ d).pull (faceOrder d.1).symm
  agree d e := by
    let _ : Nonempty (Overlap d e) := ⟨⟨r, d.2.symm, e.2.symm⟩⟩
    let k := Fintype.card (Overlap d e) - 1
    let v : Fin (k+1) ≃o Overlap d e :=
      Fintype.orderIsoFinOfCardEq _ (Nat.sub_add_cancel Fintype.card_pos).symm
    apply pull_injective v.surjective
    let a := (faceOrder d.1).symm.toOrderHom.comp ((overlapLeft d e).comp v.toOrderHom)
    let b := (faceOrder e.1).symm.toOrderHom.comp ((overlapRight d e).comp v.toOrderHom)
    apply piece_agree σ d e (k := k) (SimplexCategory.mkHom a) (SimplexCategory.mkHom b)
    ext i
    apply congrArg Fin.val
    exact (skip d.1 (overlapLeft d e (v i))).trans (skip e.1 (overlapRight d e (v i))).symm

theorem hornData_injective : Function.Injective (hornData (r := r)) := by
  intro σ τ h
  apply SSet.horn.hom_ext'
  intro j hj
  apply SSet.yonedaEquiv.injective
  exact pull_injective (faceOrder j).symm.surjective
    (congrArg (fun H : Horn r => H.face ⟨j, hj⟩) h)

theorem hornData_restrict (τ : Δ[n+1] ⟶ strictNerve) (r : Fin (n+2)) :
    hornData (Λ[n+1,r].ι ≫ τ) =
      (SSet.yonedaEquiv τ : Nerve (Fin (n+2))).horn r := by
  apply Horn.ext
  funext d
  have e : piece (Λ[n+1,r].ι ≫ τ) d =
      (SSet.yonedaEquiv τ : Nerve (Fin (n+2))).pull d.1.succAbove := by
    unfold piece
    rw [SSet.horn.ι_ι_assoc]
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ d.1) τ).symm
  change (piece _ d).pull (faceOrder d.1).symm = _
  rw [e]
  exact congrArg (Nerve.pull (SSet.yonedaEquiv τ : Nerve (Fin (n+2))))
    (show d.1.succAbove ∘ (faceOrder d.1).symm = Subtype.val from funext (skip d.1))

theorem restriction_iff (σ : (Λ[n+1,r] : SSet) ⟶ strictNerve) (τ : Δ[n+1] ⟶ strictNerve) :
    Λ[n+1,r].ι ≫ τ = σ ↔
      (SSet.yonedaEquiv τ : Nerve (Fin (n+2))).horn r = hornData σ := by
  rw [← hornData_injective.eq_iff, hornData_restrict]

/-- A map from the standard horn has exactly the compatible facet data. -/
def matchingEquiv (r : Fin (n+2)) :
    ((Λ[n+1,r] : SSet) ⟶ strictNerve) ≃ Horn r :=
  Equiv.ofBijective hornData ⟨hornData_injective, by
    intro H
    obtain ⟨S, rfl⟩ := Horn.surjective (Horn.firstFace r) H
    let x : strictNerve _⦋n+1⦌ := S
    refine ⟨Λ[n+1,r].ι ≫ SSet.yonedaEquiv.symm x, ?_⟩
    rw [hornData_restrict, Equiv.apply_symm_apply]⟩

theorem extend (σ : (Λ[n+1,r] : SSet) ⟶ strictNerve) :
    ∃ τ : Δ[n+1] ⟶ strictNerve, Λ[n+1,r].ι ≫ τ = σ := by
  obtain ⟨S, h⟩ := Horn.surjective (Horn.firstFace r) (hornData σ)
  let x : strictNerve _⦋n+1⦌ := S
  refine ⟨SSet.yonedaEquiv.symm x, (restriction_iff σ _).mpr ?_⟩
  rw [Equiv.apply_symm_apply]
  exact h

end Nerve

private theorem kan_of_fillers (K : SSet.{0})
    (fill : ∀ {n : ℕ} {r : Fin (n+2)} (σ : (Λ[n+1,r] : SSet) ⟶ K),
      ∃ τ : Δ[n+1] ⟶ K, Λ[n+1,r].ι ≫ τ = σ) : KanComplex K := by
  rw [KanComplex.iff]
  intro n r f hf
  obtain ⟨τ, hτ⟩ := fill hf.desc
  refine ⟨τ, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι_assoc r j hj, hτ, hf.ι_desc]

theorem strictNerve_kan : SSet.KanComplex strictNerve :=
  kan_of_fillers strictNerve Nerve.extend

theorem strictNerve_unique {n : ℕ} {r : Fin (n + 4)}
    (σ : (Λ[n+3,r] : SSet) ⟶ strictNerve) :
    ∃! τ : Δ[n+3] ⟶ strictNerve, Λ[n+3,r].ι ≫ τ = σ := by
  obtain ⟨τ, hτ⟩ := Nerve.extend σ
  refine ⟨τ, hτ, fun ρ hρ => ?_⟩
  apply SSet.yonedaEquiv.injective
  exact Horn.injective (Horn.firstFace r) (by simp)
    (((Nerve.restriction_iff σ ρ).mp hρ).trans ((Nerve.restriction_iff σ τ).mp hτ).symm)

/-- Evaluation on a parameter space keeps joint smoothness of each component. -/
def smoothNerve (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : SSet.{0} where
  obj Δ := {S : E → Nerve (Fin (Δ.unop.len + 1)) // Nerve.Smooth S}
  map f := ↾fun S => ⟨fun t => (S.1 t).pull f.unop.toOrderHom, S.2.pull _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace smoothNerve

def evaluate (t : E) : smoothNerve E ⟶ strictNerve where
  app _ := ↾fun S => S.1 t
  naturality _ _ _ := rfl

theorem hom_ext {X : SSet.{0}} (f g : X ⟶ smoothNerve E)
    (h : ∀ t, f ≫ evaluate t = g ≫ evaluate t) : f = g := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext t
  exact congrArg (fun a : X ⟶ strictNerve => a.app m x) (h t)

variable {n : ℕ} {r : Fin (n+2)}

theorem smooth_data (σ : (Λ[n+1,r] : SSet) ⟶ smoothNerve E) :
    Horn.Smooth (fun t => Nerve.hornData (σ ≫ evaluate t)) := by
  intro d
  let s : {S : E → Nerve (Fin (n+1)) // Nerve.Smooth S} :=
    SSet.yonedaEquiv (SSet.horn.ι r d.1 d.2 ≫ σ)
  exact s.2.pull (Nerve.faceOrder d.1).symm

theorem extend (σ : (Λ[n+1,r] : SSet) ⟶ smoothNerve E) :
    ∃ τ : Δ[n+1] ⟶ smoothNerve E, Λ[n+1,r].ι ≫ τ = σ := by
  obtain ⟨S, hS, e⟩ := smooth_horn_filler _ (smooth_data σ)
  let x : (smoothNerve E) _⦋n+1⦌ := ⟨S, hS⟩
  refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
  apply hom_ext
  intro t
  rw [Category.assoc, Nerve.restriction_iff, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact e t

end smoothNerve

theorem smoothNerve_kan (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SSet.KanComplex (smoothNerve E) :=
  kan_of_fillers (smoothNerve E) smoothNerve.extend

theorem smoothNerve_unique {n : ℕ} {r : Fin (n + 4)}
    (σ : (Λ[n+3,r] : SSet) ⟶ smoothNerve E) :
    ∃! τ : Δ[n+3] ⟶ smoothNerve E, Λ[n+3,r].ι ≫ τ = σ := by
  obtain ⟨τ, hτ⟩ := smoothNerve.extend σ
  refine ⟨τ, hτ, fun ρ hρ => ?_⟩
  apply smoothNerve.hom_ext
  intro t
  exact (strictNerve_unique (σ ≫ smoothNerve.evaluate t)).unique
    (by rw [← Category.assoc, hρ]) (by rw [← Category.assoc, hτ])

end GlobalResolutions.Affine
