module

public import GlobalResolutions.BarFaces

@[expose] public section

/-!
# The two simplex faces at an upper height

Index the coordinates of the two consecutive faces in the ambient
simplex of dimension a+b+2. The common vertex has index a+1.
-/

namespace GlobalResolutions.Kernel.Upper

variable {a b : ℕ}

/-- Transport a face along an equality of ambient dimensions. -/
def castTarget {p p' q : ℕ} (h : p = p') (e : Bar.Face p q) : Bar.Face p' q := h ▸ e

@[simp] theorem castTarget_vertices_val {p p' q : ℕ} (h : p = p') (e : Bar.Face p q)
    (i : Fin (q + 1)) : ((castTarget h e).vertices i).val = (e.vertices i).val := by
  subst p'
  rfl

def frontFace (a b : ℕ) : Bar.Face (a + b + 2) (a + 1) :=
  castTarget (by omega) (Bar.Face.front (a + 1) (b + 1))

def backFace (a b : ℕ) : Bar.Face (a + b + 2) (b + 1) :=
  castTarget (by omega) (Bar.Face.back (a + 1) (b + 1))

@[simp] theorem frontFace_vertices_val (i : Fin (a + 2)) :
    ((frontFace a b).vertices i).val = i.val := by simp [frontFace]

@[simp] theorem backFace_vertices_val (i : Fin (b + 2)) :
    ((backFace a b).vertices i).val = a + 1 + i.val := by simp [backFace]

theorem shared_vertex (a b : ℕ) :
    (frontFace a b).vertices (Fin.last (a + 1)) = (backFace a b).vertices 0 := by
  apply Fin.ext
  simp

def frontPos (b : ℕ) (i : Fin (a + 1)) : Fin (a + b + 2) := ⟨i.val, by omega⟩

def backPos (a : ℕ) (j : Fin (b + 1)) : Fin (a + b + 2) := ⟨a + 1 + j.val, by omega⟩

theorem pos_cases (k : Fin (a + b + 2)) :
    (∃ i : Fin (a + 1), k = frontPos b i) ∨ ∃ j : Fin (b + 1), k = backPos a j := by
  by_cases h : k.val < a + 1
  · exact Or.inl ⟨⟨k.val, h⟩, rfl⟩
  · refine Or.inr ⟨⟨k.val - (a + 1), by omega⟩, Fin.ext ?_⟩
    simp only [backPos]
    omega

theorem front_lt_back (i : Fin (a + 1)) (j : Fin (b + 1)) :
    frontPos b i < backPos a j := i.isLt.trans_le (Nat.le_add_right _ _)

theorem backPos_le_iff {i j : Fin (b + 1)} :
    backPos a i ≤ backPos a j ↔ i ≤ j := Nat.add_le_add_iff_left

theorem map_front_front (x : Times (a + 1)) (i : Fin (a + 1)) :
    (frontFace a b).map x (frontPos b i) = x i := by
  apply Bar.Face.map_between <;> simp [Fin.le_def, Fin.lt_def, frontPos]

theorem map_front_back (x : Times (a + 1)) (j : Fin (b + 1)) :
    (frontFace a b).map x (backPos a j) = 0 := by
  apply Bar.Face.map_after
  simp [Fin.le_def, backPos]

theorem map_back_front (y : Times (b + 1)) (i : Fin (a + 1)) :
    (backFace a b).map y (frontPos b i) = 1 := by
  apply Bar.Face.map_before
  simpa [Fin.lt_def, frontPos] using i.isLt

theorem map_back_back (y : Times (b + 1)) (j : Fin (b + 1)) :
    (backFace a b).map y (backPos a j) = y j := by
  apply Bar.Face.map_between <;> simp [Fin.le_def, Fin.lt_def, backPos]

end GlobalResolutions.Kernel.Upper
