module

public import HomDescent.FormGrade
public import HomDescent.Regroup
public import HomDescent.TensorAction

/-!
# Degrees under regrouping

Each included tensor block belongs to the closed span of pure tensors
with its two degrees. The converse uses single input vectors and output
projections, even when several fibers have the same degree.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Projective

universe ui uj ue uc ux

variable {I : Type ui} {J : Type uj} [Fintype I] [Fintype J]
  {E : I → Type ue} {C : J → Type uc}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ j, NormedAddCommGroup (C j)] [∀ j, NormedSpace ℂ (C j)]
  (U : Projective.{max ui ue,max uj uc,ux} (∀ i, E i) (∀ j, C j))
  (P : ∀ i j, Projective.{ue,uc,ux} (E i) (C j))
  (i : I) (j : J) {R : (∀ i, E i) → (∀ j, C j) → Prop}

/-- A projection vanishing on the selected pure tensors kills their closed span. -/
theorem blockProj_zero_of_piece (h : ∀ a c, R a c → a i = 0 ∨ c j = 0)
    {x : U.X} (hx : x ∈ U.piece R) : U.blockProj P i j x = 0 := by
  suffices incl : U.piece R ≤ (U.blockProj P i j).ker from LinearMap.mem_ker.mp (incl hx)
  refine Submodule.topologicalClosure_minimal _ ?_ (U.blockProj P i j).isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨a, c, hac, rfl⟩
  change U.blockProj P i j (U.tmul a c) = 0
  rw [U.blockProj_tmul]
  rcases h a c hac with ha | hc
  · rw [ha, map_zero, zero_apply]
  · rw [hc, map_zero]

/-- The pure tensors in an included block determine its support after completion. -/
theorem blockIncl_mem_piece [DecidableEq I] [DecidableEq J]
    (h : ∀ a c, R (Pi.single i a) (Pi.single j c)) (x : (P i j).X) :
    U.blockIncl P i j x ∈ U.piece R := by
  let T := (U.piece R).comap (U.blockIncl P i j).toLinearMap
  have closed : IsClosed (T : Set (P i j).X) :=
    (Submodule.isClosed_topologicalClosure _).preimage (U.blockIncl P i j).continuous
  have incl : Submodule.span ℂ (Set.range fun p : E i × C j ↦ (P i j).tmul p.1 p.2) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    change U.blockIncl P i j ((P i j).tmul a c) ∈ U.piece R
    rw [U.blockIncl_tmul]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨Pi.single i a, Pi.single j c, h a c, rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ incl closed) ((P i j).dense x)

end Projective

namespace FormScale
namespace Fibers

/-- The subspace of a product supported on the indices of degree `d`. -/
def byDegree {I : Type*} (E : I → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (degree : I → ℤ) (d : ℤ) : Submodule ℂ (∀ i, E i) where
  carrier := {x | ∀ i, degree i ≠ d → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i h := by rw [Pi.add_apply, hx i h, hy i h, add_zero]
  smul_mem' c x hx i h := by rw [Pi.smul_apply, hx i h, smul_zero]

variable (P : Fibers)

def inputGrade (d : ℤ) : Submodule ℂ (∀ s, P.B s) := byDegree P.B P.a d

def outputGrade (d : ℤ) : Submodule ℂ (∀ t, P.C t) := byDegree P.C P.h d

theorem inputGrade_single [DecidableEq P.I] (s : P.I) (v : P.B s) :
    (Pi.single s v : ∀ r, P.B r) ∈ P.inputGrade (P.a s) := by
  intro r hr
  exact Pi.single_eq_of_ne (fun h : r = s ↦ hr (congrArg P.a h)) v

theorem outputGrade_single [DecidableEq P.J] (t : P.J) (v : P.C t) :
    (Pi.single t v : ∀ r, P.C r) ∈ P.outputGrade (P.h t) := by
  intro r hr
  exact Pi.single_eq_of_ne (fun h : r = t ↦ hr (congrArg P.h h)) v

end Fibers

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

theorem grade_single (n : ℕ) (i : Fin (N + 1)) (a : (F.fiber i.val (F.index n i.val)).E) :
    (Pi.single i a : F.V n) ∈ F.grade n i.val := by
  intro r hr
  rw [Pi.single_eq_of_ne (show r ≠ i from fun h ↦ hr (by rw [h]))]

variable (P : Fibers.{u,u,u,u}) [DecidableEq P.I] [DecidableEq P.J]

/-- Block degree is exactly the shift of total degree on the generators. -/
theorem regroup_grade (n : ℕ) (k : ℤ) (x : (F.shifted P).blocks.X n) :
    x ∈ (F.shifted P).blocks.grade n k ↔
      ∀ i v, v ∈ P.inputGrade i → F.regroup P n x v ∈ (F.totalTensor P n).piece
        (fun a c ↦ ∃ q j, a ∈ F.grade n q ∧ c ∈ P.outputGrade j ∧ q + j = i + k) := by
  constructor
  · intro hx i v hv
    rw [F.regroup_apply]
    apply Submodule.sum_mem
    rintro ⟨s, q, t⟩ _
    change (F.totalTensor P n).blockIncl (F.blockTensor P n) q t (x (s, q, t) (v s)) ∈
      (F.totalTensor P n).piece _
    by_cases hs : P.a s = i
    · by_cases hd : (F.shifted P).blocks.degree (s, q, t) = k
      · change (q.val : ℤ) + P.h t - P.a s = k at hd
        apply Projective.blockIncl_mem_piece
        intro a c
        exact ⟨q.val, P.h t, F.grade_single n q a, P.outputGrade_single t c, by omega⟩
      · erw [hx (s, q, t) hd, zero_apply, map_zero]
        exact Submodule.zero_mem _
    · let L : P.B s →L[ℂ] (F.blockTensor P n q t).X := x (s, q, t)
      have hz : L (v s) = 0 := by rw [hv s hs, map_zero]
      change (F.totalTensor P n).blockIncl (F.blockTensor P n) q t (L (v s)) ∈ _
      rw [hz, map_zero]
      exact Submodule.zero_mem _
  · intro h
    rintro ⟨s, q, t⟩ hd
    change (q.val : ℤ) + P.h t - P.a s ≠ k at hd
    let L : P.B s →L[ℂ] (F.blockTensor P n q t).X := x (s, q, t)
    change L = 0
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    dsimp only [L]
    erw [← F.blockProj_regroup_single P n x s v q t]
    refine (F.totalTensor P n).blockProj_zero_of_piece (F.blockTensor P n) q t ?_
      (h (P.a s) (Pi.single s v) (P.inputGrade_single s v))
    rintro a c ⟨r, j, ha, hc, he⟩
    by_cases hr : (q.val : ℤ) = r
    · exact Or.inr (hc t (by omega))
    · exact Or.inl (ha q hr)

end FormScale
end HomDescent
