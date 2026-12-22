module

public import CohesiveK.Twist

/-!
# Stalks and contractible pairs

A stalk has a single nonzero coefficient degree and a flat connection. A two-term pair
has differential the identity, arbitrary operator T and higher component T − T². These
two constructions will give subobjects of every nonzero twist.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]

/-- The i-th graded piece of a space concentrated in degree n. -/
def axis (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (n i : ℤ) :
    Submodule k V := if i = n then ⊤ else ⊥

theorem mem_axis {n i : ℤ} {v : V} : v ∈ axis k V n i ↔ (i ≠ n → v = 0) := by
  by_cases h : i = n <;> simp [axis, h]

theorem axis_map {W : Type u} [AddCommGroup W] [Module k W] {n i : ℤ} {v : V}
    (f : V →ₗ[k] W) (hv : v ∈ axis k V n i) : f v ∈ axis k W n i :=
  mem_axis.mpr fun hi ↦ by rw [mem_axis.mp hv hi, map_zero]

/-- Degree projection in a stalk. -/
def selectDegree (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (n i : ℤ) :
    Module.End k V := if n = i then 1 else 0

theorem selectDegree_on (i : ℤ) {n j : ℤ} {v : V} (h : v ∈ axis k V n j) :
    selectDegree k V n i v = if j = i then v else 0 := by
  by_cases hj : j = n
  · subst j
    by_cases hi : n = i <;> simp [selectDegree, hi]
  · simp [mem_axis.mp h hj]

theorem axis_sign {n i : ℤ} {v : V} (h : v ∈ axis k V n i) :
    (-1 : k) ^ n • v = (-1 : k) ^ i • v := by
  by_cases hi : i = n
  · rw [hi]
  · simp [mem_axis.mp h hi]

/-- The flat object A placed in coefficient degree n, with the normalized one-form X. -/
abbrev stalk (n : ℤ) (A : Flat k) : Twist k where
  V := A.V
  piece := axis k A.V n
  support := {n}
  bounded i hi := by simp [axis, show i ≠ n by simpa using hi]
  spans p hp := top_unique (by simpa [axis] using hp n)
  proj := selectDegree k A.V n
  proj_on i _ _ h := selectDegree_on i h
  sign := (-1 : k) ^ n • LinearMap.id
  sign_on _ _ h := axis_sign h
  δ := 0
  X := A.X
  Y := 0
  δ_mem _ _ _ := zero_mem _
  X_mem _ _ hv := axis_map A.X hv
  Y_mem _ _ _ := zero_mem _
  δ_sq _ := rfl
  horizontal v := (map_zero A.X).symm
  curvature v := by
    have he : A.X (A.X v) = A.X v := DFunLike.congr_fun A.flat.eq v
    simp [he]

theorem stalk_exact (n : ℤ) {A B C : Flat k} (h : Flat.ShortExact A B C) :
    ShortExact (stalk n A) (stalk n B) (stalk n C) := by
  obtain ⟨i, p, hi, hp, inj, exactness, surj⟩ := h
  exact ⟨i, p, ⟨fun _ _ hv ↦ axis_map i hv, fun _ ↦ (map_zero i).symm, hi,
    fun _ ↦ (map_zero i).symm⟩, ⟨fun _ _ hv ↦ axis_map p hv, fun _ ↦ (map_zero p).symm,
    hp, fun _ ↦ (map_zero p).symm⟩, inj, exactness, surj⟩

/-- Flat connections give classes of twists concentrated in degree zero. -/
def inclusion (k : Type u) [Field k] : Flat.K₀ k →+ K₀ k :=
  (Flat.relations k).descend (fun A ↦ cls (stalk 0 A))
    (fun _ _ _ h ↦ (stalk_exact 0 h).add) (fun _ h ↦ False.elim h)

@[simp] theorem inclusion_cls (A : Flat k) : inclusion k (Flat.cls A) = cls (stalk 0 A) :=
  (Flat.relations k).descend_cls _ _ _ A

variable [FiniteDimensional k V]

/-- A two-term module on degrees n and n + 1. Flatness forces the indicated Y term. -/
abbrev disk (n : ℤ) (T : Module.End k V) : Twist k where
  V := V × V
  piece i := (axis k V n i).prod (axis k V (n + 1) i)
  support := {n, n + 1}
  bounded i hi := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [axis, hi]
  spans p hp := by
    apply Submodule.eq_top_iff'.mpr
    rintro ⟨v, w⟩
    have h₀ : (v, (0 : V)) ∈ p := hp n ⟨mem_axis.mpr (by simp), zero_mem _⟩
    have h₁ : ((0 : V), w) ∈ p := hp (n + 1) ⟨zero_mem _, mem_axis.mpr (by simp)⟩
    simpa using add_mem h₀ h₁
  proj i := (selectDegree k V n i).prodMap (selectDegree k V (n + 1) i)
  proj_on i j v hv := by
    change (selectDegree k V n i v.1, selectDegree k V (n + 1) i v.2) = _
    rw [selectDegree_on i hv.1, selectDegree_on i hv.2]
    split <;> rfl
  sign := ((-1 : k) ^ n • (LinearMap.id : Module.End k V)).prodMap
    ((-1 : k) ^ (n + 1) • LinearMap.id)
  sign_on i v hv := by
    apply Prod.ext
    · exact axis_sign hv.1
    · exact axis_sign hv.2
  δ := (inr k V V).comp (fst k V V)
  X := T.prodMap T
  Y := (inl k V V).comp ((T - T.comp T).comp (snd k V V))
  δ_mem i v hv := by
    refine ⟨zero_mem _, ?_⟩
    exact mem_axis.mpr fun hi ↦ mem_axis.mp hv.1 (by omega)
  X_mem _ _ hv := ⟨axis_map T hv.1, axis_map T hv.2⟩
  Y_mem i v hv := by
    refine ⟨mem_axis.mpr (fun hi ↦ ?_), zero_mem _⟩
    change (T - T.comp T) v.2 = 0
    rw [mem_axis.mp hv.2 (by omega), map_zero]
  δ_sq _ := rfl
  horizontal v := by simp
  curvature v := by ext <;> simp

theorem disk_acyclic (n : ℤ) (T : Module.End k V) : (disk n T).Acyclic := by
  rintro ⟨v, w⟩ h
  have hv : v = 0 := congrArg Prod.snd h
  subst v
  exact ⟨(w, 0), rfl⟩

theorem disk_sequence (n : ℤ) (A : Flat k) :
    ShortExact (stalk (n + 1) A) (disk n A.X) (stalk n A) := by
  have he (v : A.V) : A.X (A.X v) = A.X v := DFunLike.congr_fun A.flat.eq v
  refine ⟨inr k A.V A.V, fst k A.V A.V, ?_, ?_, ?_, Exact.inr_fst, ?_⟩
  · refine ⟨fun _ _ hv ↦ ⟨zero_mem _, hv⟩, fun _ ↦ rfl, ?_, ?_⟩
    · intro v
      simp [stalk, disk]
    · intro v
      simp [stalk, disk, he]
  · refine ⟨fun _ _ hv ↦ hv.1, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    intro v
    change 0 = A.X v.2 - A.X (A.X v.2)
    rw [he, sub_self]
  · exact fun _ _ h ↦ congrArg Prod.snd h
  · exact fun v ↦ ⟨(v, 0), rfl⟩

theorem stalk_succ (n : ℤ) (A : Flat k) : cls (stalk (n + 1) A) = -cls (stalk n A) :=
  eq_neg_of_add_eq_zero_left ((disk_sequence n A).add.symm.trans (disk_acyclic n A.X).vanish)

/-- The shift gives the sign of the class, independently of the sign used to normalize X. -/
theorem stalk_class (n : ℤ) (A : Flat k) :
    cls (stalk n A) = if Even n then inclusion k (Flat.cls A) else -inclusion k (Flat.cls A) := by
  rw [inclusion_cls]
  have flip (j : ℤ) (z : K₀ k) :
      (if Even (j + 1) then z else -z) = -(if Even j then z else -z) := by
    by_cases h : Even j <;> simp [h]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [stalk_succ, ih, flip]
  | pred i ih =>
    have step := stalk_succ (-(i : ℤ) - 1) A
    have parity := flip (-(i : ℤ) - 1) (cls (stalk 0 A))
    rw [sub_add_cancel] at step parity
    exact neg_inj.mp (step.symm.trans (ih.trans parity))

end CohesiveK.Cubic.Twist
