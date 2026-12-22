module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Completed projective tensors and Hom blocks

We use the Banach universal property of the completed projective tensor.
In Section 5 the first factor is a coefficient space, the second a fiber.
The tensor carriers share a universe so that each can serve as the target
of another tensor's universal property.
-/

@[expose] public section

noncomputable section
namespace HomDescent

/-- A Banach realization of the completed projective tensor of `E` and `C`.
Density gives uniqueness of the extension of a bounded bilinear map. -/
structure Projective.{u, v, w} (E : Type u) (C : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup C] [NormedSpace ℂ C] where
  X : Type w
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℂ X]
  [complete : CompleteSpace X]
  tmul : E →L[ℂ] C →L[ℂ] X
  pure_bound : ∀ x c, ‖tmul x c‖ ≤ ‖x‖ * ‖c‖
  dense : Dense (Submodule.span ℂ (Set.range fun p : E × C ↦ tmul p.1 p.2) : Set X)
  extend : ∀ {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (f : E →L[ℂ] C →L[ℂ] Z),
    ∃ g : X →L[ℂ] Z, (∀ x c, g (tmul x c) = f x c) ∧ ‖g‖ ≤ ‖f‖

attribute [instance] Projective.group Projective.space Projective.complete

namespace Projective

universe u v w a b d

variable {E : Type u} {C : Type v} {F : Type a} {G : Type b} {D : Type d}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  (P : Projective.{u, v, w} E C)

theorem hom_ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : P.X →L[ℂ] Y} (h : ∀ x c, f (P.tmul x c) = g (P.tmul x c)) : f = g := by
  apply ContinuousLinearMap.ext_on P.dense
  rintro _ ⟨⟨x, c⟩, rfl⟩
  exact h x c

theorem norm_tmul_le : ‖P.tmul‖ ≤ 1 := by
  apply P.tmul.opNorm_le_bound₂ zero_le_one
  intro x c
  rw [one_mul]
  exact P.pure_bound x c

section Extension

variable {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

def lift (f : E →L[ℂ] C →L[ℂ] Z) : P.X →L[ℂ] Z := (P.extend f).choose

theorem lift_tmul (f : E →L[ℂ] C →L[ℂ] Z) (x : E) (c : C) :
    P.lift f (P.tmul x c) = f x c := (P.extend f).choose_spec.1 x c

theorem norm_lift_le (f : E →L[ℂ] C →L[ℂ] Z) : ‖P.lift f‖ ≤ ‖f‖ :=
  (P.extend f).choose_spec.2

/-- Uniqueness on pure tensors makes extension linear in the bilinear map. -/
def liftLinear : (E →L[ℂ] C →L[ℂ] Z) →ₗ[ℂ] (P.X →L[ℂ] Z) where
  toFun := P.lift
  map_add' f g := by
    apply P.hom_ext
    intro x c
    simp only [lift_tmul, add_apply]
  map_smul' z f := by
    apply P.hom_ext
    intro x c
    simp only [lift_tmul, RingHom.id_apply, smul_apply]

variable (Z)

def liftL : (E →L[ℂ] C →L[ℂ] Z) →L[ℂ] (P.X →L[ℂ] Z) :=
  (P.liftLinear (Z := Z)).mkContinuous 1 fun f ↦
    (P.norm_lift_le (Z := Z) f).trans_eq (one_mul _).symm

end Extension

section Coefficients

variable (Q : Projective.{a, v, w} F C) (R : Projective.{b, v, w} G C)

/-- Tensor the coefficient map with the identity on the fiber. -/
def mapL : (E →L[ℂ] F) →L[ℂ] P.X →L[ℂ] Q.X :=
  (P.liftL Q.X).comp (ContinuousLinearMap.compL ℂ E F (C →L[ℂ] Q.X) Q.tmul)

def map (V : E →L[ℂ] F) : P.X →L[ℂ] Q.X := P.mapL Q V

theorem map_tmul (V : E →L[ℂ] F) (x : E) (c : C) :
    P.map Q V (P.tmul x c) = Q.tmul (V x) c :=
  P.lift_tmul (Q.tmul.comp V) x c

theorem map_eq_lift (V : E →L[ℂ] F) : P.map Q V = P.lift (Q.tmul.comp V) := rfl

theorem norm_map_le (V : E →L[ℂ] F) : ‖P.map Q V‖ ≤ ‖V‖ := by
  rw [P.map_eq_lift]
  refine (P.norm_lift_le (Q.tmul.comp V)).trans ?_
  exact (Q.tmul.opNorm_comp_le V).trans
    ((mul_le_mul_of_nonneg_right Q.norm_tmul_le (norm_nonneg V)).trans_eq (one_mul _))

theorem norm_mapL_le : ‖P.mapL Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro V
  rw [one_mul]
  exact P.norm_map_le Q V

theorem map_id : P.map P (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ P.X := by
  apply P.hom_ext
  intro x c
  exact P.map_tmul P _ x c

theorem map_comp (W : F →L[ℂ] G) (V : E →L[ℂ] F) :
    P.map R (W.comp V) = (Q.map R W).comp (P.map Q V) := by
  apply P.hom_ext
  intro x c
  simp only [ContinuousLinearMap.comp_apply, map_tmul]

theorem map_add (V W : E →L[ℂ] F) :
    P.map Q (V + W) = P.map Q V + P.map Q W := _root_.map_add (P.mapL Q) V W

theorem map_sub (V W : E →L[ℂ] F) :
    P.map Q (V - W) = P.map Q V - P.map Q W := _root_.map_sub (P.mapL Q) V W

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Postcomposition on one Hom block. -/
def post (V : E →L[ℂ] F) : (B →L[ℂ] P.X) →L[ℂ] B →L[ℂ] Q.X :=
  ContinuousLinearMap.compL ℂ B P.X Q.X (P.map Q V)

theorem post_apply (V : E →L[ℂ] F) (f : B →L[ℂ] P.X) :
    P.post Q B V f = (P.map Q V).comp f := rfl

theorem norm_post_le (V : E →L[ℂ] F) : ‖P.post Q B V‖ ≤ ‖V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V)
  intro f
  exact ((P.map Q V).opNorm_comp_le f).trans
    (mul_le_mul_of_nonneg_right (P.norm_map_le Q V) (norm_nonneg f))

theorem post_id : P.post P B (ContinuousLinearMap.id ℂ E) =
    ContinuousLinearMap.id ℂ (B →L[ℂ] P.X) := by
  ext f x
  simp only [post_apply, map_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

theorem post_comp (W : F →L[ℂ] G) (V : E →L[ℂ] F) :
    P.post R B (W.comp V) = (Q.post R B W).comp (P.post Q B V) := by
  ext f x
  simp only [post_apply, P.map_comp Q R, ContinuousLinearMap.comp_apply]

theorem post_add (V W : E →L[ℂ] F) :
    P.post Q B (V + W) = P.post Q B V + P.post Q B W := by
  unfold post
  rw [P.map_add, _root_.map_add]

theorem post_sub (V W : E →L[ℂ] F) :
    P.post Q B (V - W) = P.post Q B V - P.post Q B W := by
  unfold post
  rw [P.map_sub, _root_.map_sub]

end Coefficients

section Insertion

variable (Q : Projective.{a, d, w} F D) (R : Projective.{b, d, w} G D)
  (μ : E →L[ℂ] F →L[ℂ] G)

/-- Insert the second generator map and multiply the two coefficient factors
in order. The target and source terms fix opposite inputs of this operation. -/
def insert : (C →L[ℂ] Q.X) →L[ℂ] P.X →L[ℂ] R.X :=
  (P.liftL R.X).comp (ContinuousLinearMap.precompR C ((Q.mapL R).comp μ)).flip

theorem insert_tmul (s : C →L[ℂ] Q.X) (x : E) (c : C) :
    P.insert Q R μ s (P.tmul x c) = Q.map R (μ x) (s c) :=
  P.lift_tmul ((ContinuousLinearMap.precompR C ((Q.mapL R).comp μ)).flip s) x c

theorem norm_insert_le : ‖P.insert Q R μ‖ ≤ ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun s ↦ ?_
  let f := (ContinuousLinearMap.precompR C ((Q.mapL R).comp μ)).flip s
  change ‖P.lift f‖ ≤ _
  refine (P.norm_lift_le f).trans ?_
  refine f.opNorm_le_bound (mul_nonneg (norm_nonneg μ) (norm_nonneg s)) fun x ↦ ?_
  change ‖(Q.map R (μ x)).comp s‖ ≤ ‖μ‖ * ‖s‖ * ‖x‖
  rw [mul_right_comm]
  exact ((Q.map R (μ x)).opNorm_comp_le s).trans
    (mul_le_mul_of_nonneg_right ((Q.norm_map_le R _).trans (μ.le_opNorm x)) (norm_nonneg s))

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Fix the target connection and vary the Hom block. -/
def target (s : C →L[ℂ] Q.X) : (B →L[ℂ] P.X) →L[ℂ] B →L[ℂ] R.X :=
  ContinuousLinearMap.compL ℂ B P.X R.X (P.insert Q R μ s)

/-- Fix the source connection and vary the Hom block. -/
def source (e : B →L[ℂ] P.X) : (C →L[ℂ] Q.X) →L[ℂ] B →L[ℂ] R.X :=
  ((ContinuousLinearMap.compL ℂ B P.X R.X).flip e).comp (P.insert Q R μ)

theorem target_apply (s : C →L[ℂ] Q.X) (f : B →L[ℂ] P.X) :
    P.target Q R μ B s f = (P.insert Q R μ s).comp f := rfl

theorem source_apply (e : B →L[ℂ] P.X) (f : C →L[ℂ] Q.X) :
    P.source Q R μ B e f = (P.insert Q R μ f).comp e := rfl

theorem insert_bound {m : ℝ} (hm : ‖μ‖ ≤ m) (s : C →L[ℂ] Q.X) (e : B →L[ℂ] P.X) :
    ‖(P.insert Q R μ s).comp e‖ ≤ m * ‖s‖ * ‖e‖ := by
  have hs := (P.insert Q R μ).le_of_opNorm_le ((P.norm_insert_le Q R μ).trans hm) s
  exact ((P.insert Q R μ s).opNorm_comp_le e).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg e))

theorem target_bound {m : ℝ} (hm : 0 ≤ m) (hμ : ∀ x y, ‖μ x y‖ ≤ m * ‖x‖ * ‖y‖)
    (s : C →L[ℂ] Q.X) (f : B →L[ℂ] P.X) :
    ‖P.target Q R μ B s f‖ ≤ m * ‖s‖ * ‖f‖ :=
  P.insert_bound Q R μ B (μ.opNorm_le_bound₂ hm hμ) s f

theorem source_bound {m : ℝ} (hm : 0 ≤ m) (hμ : ∀ x y, ‖μ x y‖ ≤ m * ‖x‖ * ‖y‖)
    (e : B →L[ℂ] P.X) (f : C →L[ℂ] Q.X) :
    ‖P.source Q R μ B e f‖ ≤ m * ‖f‖ * ‖e‖ :=
  P.insert_bound Q R μ B (μ.opNorm_le_bound₂ hm hμ) f e

end Insertion

end Projective
end HomDescent
