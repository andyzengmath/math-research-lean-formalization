module

public import CohesiveK.Schur
public import CohesiveK.StalkHom
public import CohesiveK.SimpleGeneration

/-!
# The simple generators in the morphism complexes

The nonnegative concentration and H⁰ calculations in the proof of
Theorem II. The identity classes are the actual degree-zero cocycles.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w} {A : Positive k ι J}
  {M N : A.Heart}

theorem stalk_orthogonal (hm : M.Simple) (hn : N.Simple) (hne : ¬ M.Iso N) :
    Subsingleton (homCohomology (stalk 0 M) (stalk 0 N) 0) := by
  have zero (f : horizontalSpace M N) : f.val = 0 :=
    hm.orthogonal hn hne (show M.Hom N f.val from f.property)
  constructor
  intro x y
  apply (stalkHZero M N).injective
  exact Subtype.ext ((zero _).trans (zero _).symm)

theorem generator_orthogonal {s t : Rep.Irr A.equations} (hne : s ≠ t) :
    Subsingleton (homCohomology (generator (A := A) s) (generator (A := A) t) 0) := by
  apply stalk_orthogonal (M := representative (A := A) s) (N := representative (A := A) t)
    s.out.property t.out.property
  intro h
  apply hne
  exact (representative_label (A := A) s).symm.trans
    (((Rep.label_eq_iff s.out.property t.out.property).mpr h).trans
      (representative_label (A := A) t))

variable [IsAlgClosed k]

/-- The comparison with horizontal maps takes the identity to the identity.
Consequently every degree-zero class has a unique scalar coordinate. -/
theorem stalk_scalar (hm : M.Simple)
    (z : homCohomology (stalk 0 M) (stalk 0 M) 0) :
    ∃! c : k, z = c • (Closed.id (stalk 0 M)).classOf := by
  let e := stalkHZero M M
  have id : (e (Closed.id (stalk 0 M)).classOf).val = LinearMap.id := by
    rw [show e = stalkHZero M M from rfl, stalkHZero_class]
    rfl
  have scalar (c : k) :
      (e (c • (Closed.id (stalk 0 M)).classOf)).val = c • LinearMap.id := by
    rw [map_smul]
    exact congrArg (c • ·) id
  have hf : M.Hom M (e z).val := (e z).property
  obtain ⟨a, ha, unique⟩ := hm.scalar hf
  refine ⟨a, e.injective (Subtype.ext (ha.trans (scalar a).symm)), fun b hb ↦ ?_⟩
  exact unique b ((congrArg (fun x ↦ (e x).val) hb).trans (scalar b))

theorem generator_scalar (s : Rep.Irr A.equations)
    (z : homCohomology (generator (A := A) s) (generator (A := A) s) 0) :
    ∃! c : k, z = c • (Closed.id (generator (A := A) s)).classOf :=
  stalk_scalar (M := representative (A := A) s) s.out.property z

end CohesiveK.Bounded
