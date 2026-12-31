module

public import GlobalResolutions.FrameFamily

@[expose] public section

/-!
# Graded projective presentations and evaluation
-/

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {k : ℕ} {G : Type*}

/-- One finite free presentation for each occurrence and degree, chosen before evaluation. -/
structure GradedSplit (A : Type*) [CommRing A] (M : Fin (k + 1) → G → Type*)
    [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)] where
  n : Fin (k + 1) → G → ℕ
  i : ∀ j g, M j g →ₗ[A] Fin (n j g) → A
  r : ∀ j g, (Fin (n j g) → A) →ₗ[A] M j g
  split : ∀ j g, (r j g).comp (i j g) = LinearMap.id

namespace GradedSplit

theorem exists_split (A : Type*) [CommRing A] (M : Fin (k + 1) → G → Type*)
    [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    [∀ j g, Module.Finite A (M j g)] [∀ j g, Module.Projective A (M j g)] :
    Nonempty (GradedSplit A M) := by
  choose n r i _ _ hs using fun j g => Module.Finite.exists_comp_eq_id_of_projective A (M j g)
  exact ⟨n, i, r, hs⟩

variable {A X : Type*} [CommRing A] {M : Fin (k + 1) → G → Type*}
    [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    (Q : GradedSplit A M)

/-- Evaluate the idempotent of each free presentation entry by entry. -/
def evaluated (ev : X → A →+* ℝ) (j : Fin (k + 1)) (g : G) (z : X) :
    Matrix (Fin (Q.n j g)) (Fin (Q.n j g)) ℝ :=
  (ev z).mapMatrix (projection (Q.i j g) (Q.r j g))

theorem evaluated_mul (ev : X → A →+* ℝ) (j : Fin (k + 1)) (g : G) (z : X) :
    Q.evaluated ev j g z * Q.evaluated ev j g z = Q.evaluated ev j g z := by
  rw [evaluated, ← map_mul, projection_mul (Q.split j g)]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extends_evaluated {T : Set X} {ev : X → A →+* ℝ}
    (hs : ∀ a, Extends T (fun z => ev z a)) (j : Fin (k + 1)) (g : G) :
    Extends T (Q.evaluated ev j g) :=
  extends_matrix fun s t => hs (projection (Q.i j g) (Q.r j g) s t)

theorem local_frames [Finite G] {p : ℕ} {S : Set X} {x : X} {ev : X × Times p → A →+* ℝ}
    (hs : ∀ a, Extends (S ×ˢ ordered p) (fun z => ev z a)) (hx : x ∈ S) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ d, Nonempty (GradedFrame ((S ∩ U) ×ˢ ordered p) (Q.evaluated ev) d) :=
  local_graded_frame (Q.extends_evaluated hs) (fun j g z _ => Q.evaluated_mul ev j g z) hx

end GradedSplit

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
