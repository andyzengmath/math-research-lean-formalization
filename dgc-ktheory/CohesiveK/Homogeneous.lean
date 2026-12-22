module

public import CohesiveK.ProjectiveRetract
import Mathlib.Tactic.Abel

/-!
# Full Hom complexes for graded right modules

The two indices on a map encode its degree as their difference. A right
dg module evaluated on the target in degree i acts by such a map to land
on the source in degree j. This convention keeps the cochain indices in
composition and in the differential explicit.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]

/-- Data of a right dg module used to form the full Hom complexes.
The concrete frames below carry the gradings inherited from the free module. -/
structure Space (B : Dga k A) where
  V : Type v
  [add : AddCommGroup V]
  [mod : Module k V]
  part : ℤ → Submodule k V
  on_parts : ∀ {W : Type v} [AddCommGroup W] [Module k W] {f g : V →ₗ[k] W},
    (∀ n x, x ∈ part n → f x = g x) → f = g
  right : A → Module.End k V
  unit : ∀ x, right 1 x = x
  add_act : ∀ a b x, right (a + b) x = right a x + right b x
  mul_act : ∀ a b x, right (a * b) x = right b (right a x)
  scalars : ∀ c x, right (algebraMap k A c) x = c • x
  graded : ∀ m n x a, x ∈ part m → a ∈ B.part n → right a x ∈ part (m + n)
  D : Module.End k V
  degree : ∀ n x, x ∈ part n → D x ∈ part (n + 1)
  square : ∀ x, D (D x) = 0
  leibniz : ∀ n x, x ∈ part n → ∀ a,
    D (right a x) = right a (D x) + (-1 : k) ^ n • right (B.d a) x

attribute [instance] Space.add Space.mod

namespace Space

variable {B : Dga k A} {X Y Z T : Space B} {i j l m : ℤ}

/-- All homogeneous right-linear maps of degree j − i. -/
def hom (X Y : Space B) (i j : ℤ) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | (∀ n x, x ∈ X.part n → f x ∈ Y.part (n + (j - i))) ∧
    ∀ a x, f (X.right a x) = Y.right a (f x)}
  zero_mem' := ⟨fun _ _ _ ↦ zero_mem _, fun _ _ ↦ (map_zero _).symm⟩
  add_mem' := fun hf hg ↦ ⟨fun n x hx ↦ add_mem (hf.1 n x hx) (hg.1 n x hx),
    fun a x ↦ by simp only [LinearMap.add_apply, hf.2, hg.2, map_add]⟩
  smul_mem' := fun c _ hf ↦ ⟨fun n x hx ↦ Submodule.smul_mem _ c (hf.1 n x hx),
    fun a x ↦ by simp only [LinearMap.smul_apply, hf.2, map_smul]⟩

def ident (X : Space B) (i : ℤ) : X.hom X i i :=
  ⟨LinearMap.id, fun n x hx ↦ by simpa using hx, fun _ _ ↦ rfl⟩

/-- Diagrammatic composition. The contravariant action applies g first. -/
def comp (f : X.hom Y j l) (g : Y.hom Z i j) : X.hom Z i l := by
  refine ⟨g.val.comp f.val, ?_, fun a x ↦ ?_⟩
  · intro n x hx
    have h := g.property.1 _ _ (f.property.1 n x hx)
    rwa [show n + (l - j) + (j - i) = n + (l - i) by omega] at h
  · rw [LinearMap.comp_apply, f.property.2, g.property.2, LinearMap.comp_apply]

theorem ident_comp (f : X.hom Y i j) : comp (ident X j) f = f := rfl

theorem comp_ident (f : X.hom Y i j) : comp f (ident Y i) = f := rfl

theorem assoc (f : X.hom Y l m) (g : Y.hom Z j l) (h : Z.hom T i j) :
    comp (comp f g) h = comp f (comp g h) := rfl

def next (f : X.hom Y i j) : X.hom Y (i + 1) (j + 1) :=
  ⟨f.val, fun n x hx ↦ by rw [add_sub_add_right_eq_sub]; exact f.property.1 n x hx,
    f.property.2⟩

theorem commutator_linear (f : X.hom Y i j) (a : A) (x : X.V) :
    let t := Y.D.comp f.val - (-1 : k) ^ (j - i) • f.val.comp X.D
    t (X.right a x) = Y.right a (t x) := by
  let t := Y.D.comp f.val - (-1 : k) ^ (j - i) • f.val.comp X.D
  have e : t.comp (X.right a) = (Y.right a).comp t := by
    apply X.on_parts
    intro n y hy
    dsimp only [t, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [f.property.2, Y.leibniz _ _ (f.property.1 n y hy), X.leibniz _ _ hy, map_add,
      map_smul, f.property.2, f.property.2, smul_add, smul_smul, map_sub, map_smul,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero), mul_comm ((-1 : k) ^ n)]
    abel
  exact DFunLike.congr_fun e x

/-- The graded commutator of §2. -/
def delta (f : X.hom Y i j) : X.hom Y i (j + 1) := by
  refine ⟨Y.D.comp f.val - (-1 : k) ^ (j - i) • f.val.comp X.D, ?_, commutator_linear f⟩
  intro n x hx
  have h := Y.degree _ _ (f.property.1 n x hx)
  have g := f.property.1 _ _ (X.degree n x hx)
  rw [show n + (j - i) + 1 = n + (j + 1 - i) by omega] at h
  rw [show n + 1 + (j - i) = n + (j + 1 - i) by omega] at g
  exact sub_mem h (Submodule.smul_mem _ _ g)

theorem delta_apply (f : X.hom Y i j) (x : X.V) :
    (delta f).val x = Y.D (f.val x) - (-1 : k) ^ (j - i) • f.val (X.D x) := rfl

theorem delta_squared (f : X.hom Y i j) : delta (delta f) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [delta_apply, map_sub, map_smul, Y.square, X.square, map_zero, smul_zero,
    sub_zero, show j + 1 - i = j - i + 1 by omega,
    zpow_add₀ (show (-1 : k) ≠ 0 from neg_ne_zero.mpr one_ne_zero), zpow_one, mul_neg_one, neg_smul]
  change _ = (0 : Y.V)
  abel

theorem delta_comp (f : X.hom Y j l) (g : Y.hom Z i j) :
    delta (comp f g) = comp (next f) (delta g) +
      (-1 : k) ^ (j - i) • comp (delta f) g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change Z.D (g.val (f.val x)) - (-1 : k) ^ (l - i) • g.val (f.val (X.D x)) =
    (delta g).val (f.val x) + (-1 : k) ^ (j - i) • g.val ((delta f).val x)
  rw [delta_apply, delta_apply, map_sub, map_smul, smul_sub, smul_smul,
    show l - i = j - i + (l - j) by omega, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  abel

/-- Composition is bilinear in the two homogeneous maps. -/
def composition (X Y Z : Space B) (i j l : ℤ) :
    X.hom Y j l →ₗ[k] Y.hom Z i j →ₗ[k] X.hom Z i l where
  toFun f :=
    { toFun := comp f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    apply LinearMap.ext
    exact fun x ↦ map_add h.val (f.val x) (g.val x)
  map_smul' c f := by
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    apply LinearMap.ext
    exact fun x ↦ map_smul h.val c (f.val x)

/-- The differential as a linear operator. -/
def differential (X Y : Space B) (i j : ℤ) : X.hom Y i j →ₗ[k] X.hom Y i (j + 1) where
  toFun := delta
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (delta (f + g)).val x = (delta f).val x + (delta g).val x
    simp only [delta_apply, Submodule.coe_add, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (delta (c • f)).val x = c • (delta f).val x
    simp only [delta_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply, map_smul,
      smul_sub, smul_comm c]

end Space

end CohesiveK.Dga
