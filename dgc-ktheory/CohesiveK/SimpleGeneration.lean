module

public import CohesiveK.Layer

/-!
# Generation by the simple flat connections

A replete class closed under triangles and containing zero and a single
object from each simple isomorphism class contains every bounded object.
First use the composition series, then the disks and the truncation triangles.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

theorem Strict.equiv_of_bijective {f : E.V →ₗ[k] F.V} (h : Strict E F f)
    (b : Bijective f) : HomotopyEquiv E F := by
  have q : QuasiIso E F f := by
    constructor
    · rintro x _ ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := b.surjective y
      exact ⟨z, b.injective ((h.chain.δ z).symm.trans hy)⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := b.surjective y
      exact ⟨x, b.injective ((h.chain.δ x).symm.trans (hy.trans (map_zero f).symm)),
        0, by rw [map_zero, sub_self]⟩
  obtain ⟨g, hg, hl, hr⟩ := h.closed.homotopy_iff.mpr q
  exact ⟨_, g, h.closed, hg, hl, hr⟩

/-- The closure conditions on objects of a full triangulated subcategory. -/
structure TriangleClosed (P : Bounded A → Prop) : Prop where
  zero : ∀ {X}, Contractible X → P X
  iso : ∀ {X Y}, HomotopyEquiv X Y → P X → P Y
  middle : ∀ {X Y Z}, Triangle X Y Z → P X → P Z → P Y
  ends : ∀ {X Y Z}, Triangle X Y Z → P Y → (P X ↔ P Z)

variable [Fintype ι]

/-- A representative for each isomorphism class. -/
abbrev representative (s : Rep.Irr A.equations) : A.Heart := s.out.val

theorem representative_label (s : Rep.Irr A.equations) :
    Rep.label (show (representative (A := A) s).Simple from s.out.property) = s :=
  Quotient.out_eq s

/-- The generating family, concentrated in coefficient degree zero. -/
abbrev generator (s : Rep.Irr A.equations) : Bounded A :=
  stalk 0 (representative (A := A) s)

theorem generator_class (s : Rep.Irr A.equations) :
    triangleCoords A (generator (A := A) s).triangleClass = Finsupp.single s 1 := by
  rw [generator, triangle_simple A s.out.property, representative_label (A := A)]

variable {P : Bounded A → Prop} (h : TriangleClosed P)
  (simple : ∀ s : Rep.Irr A.equations, P (generator (A := A) s))

include h simple

theorem TriangleClosed.heart (M : A.Heart) : P (stalk 0 M) := by
  obtain ⟨m, hm⟩ := M.series_exists
  induction hm with
  | nil hz =>
    have := finrank_zero_iff.mp hz
    apply h.zero
    rw [contractible_iff]
    exact fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | @step S N T m hs e _ ih =>
    apply h.middle (stalk_exact 0 e).triangle _ ih
    let s := Rep.label hs
    obtain ⟨u, hu⟩ := (Rep.label_eq_iff (A := representative (A := A) s)
      s.out.property hs).mp (representative_label (A := A) s)
    exact h.iso ((stalk_map 0 hu).equiv_of_bijective u.bijective) (simple s)

theorem TriangleClosed.shifted (M : A.Heart) (n : ℤ) : P (stalk n M) := by
  have step (i : ℤ) : P (stalk (i + 1) M) ↔ P (stalk i M) :=
    h.ends (disk_sequence i M).triangle (h.zero ((contractible_iff _).mpr
      (Cubic.Twist.disk_acyclic i (0 : Module.End k M.V))))
  induction n using Int.induction_on with
  | zero => exact h.heart simple M
  | succ i ih => exact (step _).mpr ih
  | pred i ih =>
    have eq := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at eq
    exact eq.mp ih

/-- The generation step of Theorem II for a field with finitely many basis one-forms. -/
theorem TriangleClosed.all (E : Bounded A) : P E := by
  obtain ⟨a, b, hab, ha, hb⟩ := E.cut_bounded
  have base : P (E.truncation a) := by
    apply h.zero
    rw [contractible_iff]
    intro x _
    have hx : x.val ∈ (⊥ : Submodule k E.V) := ha.le x.property
    rw [Submodule.mem_bot] at hx
    exact ⟨0, by rw [map_zero]; exact Subtype.ext hx.symm⟩
  have succ (i : ℤ) (hi : P (E.truncation (i - 1))) : P (E.truncation i) := by
    obtain ⟨f, g, hf, hg, hl, hr⟩ := E.layer_equiv i
    exact h.middle (E.layer_exact i).triangle hi
      (h.iso ⟨g, f, hg, hf, hr, hl⟩ (h.shifted simple _ i))
  have all (m : ℕ) : P (E.truncation (a + m)) := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      apply succ
      rwa [show a + (↑(m + 1) : ℤ) - 1 = a + m by omega]
  have endpt := all (b - a).toNat
  rw [show a + ((b - a).toNat : ℤ) = b by omega] at endpt
  have surj : Surjective (E.cutSpace b).subtype :=
    fun x ↦ ⟨⟨x, Submodule.eq_top_iff'.mp hb x⟩, rfl⟩
  exact h.iso ((E.truncation_strict b).equiv_of_bijective
    ⟨(E.cutSpace b).subtype_injective, surj⟩) endpt

end CohesiveK.Bounded
