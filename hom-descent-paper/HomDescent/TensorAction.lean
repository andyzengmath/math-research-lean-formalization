module

public import HomDescent.Projective
public import HomDescent.FormDegree

/-!
# Lifting the coefficient identity to all bounded operators

Regroup the finite generator and form blocks at each level as a single space
of maps from the total source fiber to the coefficient tensor the total target
fiber. The regularizer and coefficient differential act by postcomposition.
No approximation of a bounded operator by finite-rank operators is involved.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Projective

universe u v w u'

variable {A : Type u} {A' : Type u'} {C : Type v}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup A'] [NormedSpace ℂ A']
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  (P : Projective.{u,v,w} A C) (Q : Projective.{u',v,w} A' C)

/-- Closed span of the pure tensors selected by the two degrees or a form cutoff. -/
def piece (R : A → C → Prop) : Submodule ℂ P.X :=
  (Submodule.span ℂ {z | ∃ a c, R a c ∧ P.tmul a c = z}).topologicalClosure

theorem map_piece (V : A →L[ℂ] A') {R : A → C → Prop} {S : A' → C → Prop}
    (h : ∀ a c, R a c → S (V a) c) {x : P.X} (hx : x ∈ P.piece R) :
    P.map Q V x ∈ Q.piece S := by
  let W := (Q.piece S).comap (P.map Q V).toLinearMap
  have closed : IsClosed (W : Set P.X) :=
    (Submodule.isClosed_topologicalClosure _).preimage (P.map Q V).continuous
  suffices incl : P.piece R ≤ W from incl hx
  apply Submodule.topologicalClosure_minimal _ _ closed
  apply Submodule.span_le.mpr
  rintro _ ⟨a, c, hr, rfl⟩
  change P.map Q V (P.tmul a c) ∈ Q.piece S
  rw [P.map_tmul]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V a, c, h a c hr, rfl⟩)

theorem piece_bot : P.piece (fun a _ ↦ a ∈ (⊥ : Submodule ℂ A)) = ⊥ := by
  apply bot_unique
  apply Submodule.topologicalClosure_minimal _ _ (by
    rw [Submodule.bot_coe]
    exact isClosed_singleton)
  apply Submodule.span_le.mpr
  rintro _ ⟨a, c, ha, rfl⟩
  rw [Submodule.mem_bot] at ha
  rw [ha, map_zero, zero_apply]
  exact Submodule.zero_mem _

theorem piece_top : P.piece (fun a _ ↦ a ∈ (⊤ : Submodule ℂ A)) = ⊤ := by
  apply top_unique
  intro z _
  have incl : Submodule.span ℂ (Set.range fun t : A × C ↦ P.tmul t.1 t.2) ≤
      P.piece (fun a _ ↦ a ∈ (⊤ : Submodule ℂ A)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨a, c, Submodule.mem_top, rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ incl
    (Submodule.isClosed_topologicalClosure _)) (P.dense z)

end Projective

namespace Tower

variable (T : Tower)

/-- Total generator coordinates at the shifted Banach levels. The last field
specifies the homogeneous pieces in the given coordinates. -/
structure Coordinates.{u,v,w,x} where
  A : ℕ → Type u
  [aGroup : ∀ n, NormedAddCommGroup (A n)]
  [aSpace : ∀ n, NormedSpace ℂ (A n)]
  [aComplete : ∀ n, CompleteSpace (A n)]
  B : Type v
  [bGroup : NormedAddCommGroup B]
  [bSpace : NormedSpace ℂ B]
  [bComplete : CompleteSpace B]
  C : Type w
  [cGroup : NormedAddCommGroup C]
  [cSpace : NormedSpace ℂ C]
  [cComplete : CompleteSpace C]
  tensor : ∀ n, Projective.{u,w,x} (A n) C
  op : ∀ n, T.X n ≃L[ℂ] (B →L[ℂ] (tensor n).X)
  p : ∀ n, A (n + 1) →L[ℂ] A n
  transition : ∀ n x, op n (T.ρ n x) = (tensor (n + 1)).post (tensor n) B (p n) (op (n + 1) x)
  formDegree : ∀ n, ℤ → Submodule ℂ (A n)
  inputDegree : ℤ → Submodule ℂ B
  outputDegree : ℤ → Submodule ℂ C
  grade : ∀ n i x, x ∈ (T.C n).grade i ↔ ∀ k b, b ∈ inputDegree k →
    op n x b ∈ (tensor n).piece (fun a c ↦
      ∃ q h, a ∈ formDegree n q ∧ c ∈ outputDegree h ∧ q + h = k + i)

attribute [instance] Coordinates.aGroup Coordinates.aSpace Coordinates.aComplete
  Coordinates.bGroup Coordinates.bSpace Coordinates.bComplete
  Coordinates.cGroup Coordinates.cSpace Coordinates.cComplete

namespace Coordinates

variable {T : Tower} (G : T.Coordinates)
variable {l m n : ℕ}

/-- Apply a coefficient map to the values on all source generators. -/
def act (V : G.A m →L[ℂ] G.A n) : T.X m →L[ℂ] T.X n :=
  (G.op n).symm.toContinuousLinearMap.comp
    (((G.tensor m).post (G.tensor n) G.B V).comp (G.op m).toContinuousLinearMap)

theorem op_act (V : G.A m →L[ℂ] G.A n) (x : T.X m) :
    G.op n (G.act V x) = (G.tensor m).post (G.tensor n) G.B V (G.op m x) :=
  (G.op n).apply_symm_apply _

theorem act_comp (U : G.A m →L[ℂ] G.A n) (V : G.A l →L[ℂ] G.A m) (x : T.X l) :
    G.act (U.comp V) x = G.act U (G.act V x) := by
  apply (G.op n).injective
  rw [G.op_act, G.op_act, G.op_act, (G.tensor l).post_comp (G.tensor m)]
  rfl

theorem act_id (n : ℕ) (x : T.X n) :
    G.act (ContinuousLinearMap.id ℂ (G.A n)) x = x := by
  apply (G.op n).injective
  rw [G.op_act, Projective.post_id]
  rfl

theorem act_down (n) (x : T.X (n + 1)) : G.act (G.p n) x = T.ρ n x := by
  apply (G.op n).injective
  rw [G.op_act, G.transition]

theorem act_compatible (U : G.A (m + 1) →L[ℂ] G.A (n + 1))
    (V : G.A m →L[ℂ] G.A n) (h : (G.p n).comp U = V.comp (G.p m)) (x : T.X (m + 1)) :
    T.ρ n (G.act U x) = G.act V (T.ρ m x) := by
  rw [← G.act_down, ← G.act_down, ← G.act_comp, ← G.act_comp, h]

theorem act_degree (V : G.A m →L[ℂ] G.A n) (d : ℤ)
    (hv : ∀ q a, a ∈ G.formDegree m q → V a ∈ G.formDegree n (q + d)) :
    HasDegree (T.C m) (T.C n) (G.act V) d := by
  intro i x hx
  rw [G.grade, G.op_act]
  intro k b hb
  rw [Projective.post_apply, ContinuousLinearMap.comp_apply]
  refine (G.tensor m).map_piece (G.tensor n) V ?_ ((G.grade m i x).mp hx k b hb)
  rintro a c ⟨q, h, ha, hc, eq⟩
  exact ⟨q + d, h, hv q a ha, hc, by omega⟩

/-- Transfer the coefficient parametrix to every bounded Hom operator. -/
theorem act_parametrix (d S A : G.A n →L[ℂ] G.A n) (K : G.A n →L[ℂ] G.A (n + 1))
    (h : d.comp S + S.comp d = A - (G.p n).comp K) (x : T.X n) :
    G.act d (G.act S x) + G.act S (G.act d x) = G.act A x - T.ρ n (G.act K x) := by
  rw [← G.act_down, ← G.act_comp, ← G.act_comp, ← G.act_comp]
  apply (G.op n).injective
  simp only [map_add, map_sub, G.op_act]
  have e := congrArg (fun f ↦ (G.tensor n).post (G.tensor n) G.B f (G.op n x)) h
  rw [Projective.post_add, Projective.post_sub, add_apply, sub_apply] at e
  exact e

/-- Operators whose values on generators have coefficients in `F`. -/
def supported (F : Submodule ℂ (G.A n)) : Submodule ℂ (T.X n) where
  carrier := {x | ∀ b, G.op n x b ∈ (G.tensor n).piece (fun a _ ↦ a ∈ F)}
  zero_mem' b := by rw [map_zero, zero_apply]; exact Submodule.zero_mem _
  add_mem' {x y} hx hy b := by rw [map_add, add_apply]; exact Submodule.add_mem _ (hx b) (hy b)
  smul_mem' c x hx b := by rw [map_smul, smul_apply]; exact Submodule.smul_mem _ c (hx b)

theorem supported_bot (n) : G.supported (⊥ : Submodule ℂ (G.A n)) = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply (G.op n).injective
  rw [map_zero]
  ext b
  have h := hx b
  rw [Projective.piece_bot, Submodule.mem_bot] at h
  exact h

theorem supported_top (n) : G.supported (⊤ : Submodule ℂ (G.A n)) = ⊤ := by
  apply top_unique
  intro x _ b
  rw [Projective.piece_top]
  exact Submodule.mem_top

theorem act_supported (V : G.A m →L[ℂ] G.A n)
    {F : Submodule ℂ (G.A m)} {F' : Submodule ℂ (G.A n)}
    (hv : ∀ a, a ∈ F → V a ∈ F') {x : T.X m} (hx : x ∈ G.supported F) :
    G.act V x ∈ G.supported F' := by
  intro b
  rw [G.op_act, Projective.post_apply, ContinuousLinearMap.comp_apply]
  exact (G.tensor m).map_piece (G.tensor n) V (fun a _ ha ↦ hv a ha) (hx b)

theorem supported_mono {F F' : Submodule ℂ (G.A n)} (h : F ≤ F') :
    G.supported F ≤ G.supported F' := by
  intro x hx
  rw [← G.act_id n x]
  exact G.act_supported (ContinuousLinearMap.id ℂ _) (fun _ ha ↦ h ha) hx

end Coordinates
end Tower
end HomDescent
