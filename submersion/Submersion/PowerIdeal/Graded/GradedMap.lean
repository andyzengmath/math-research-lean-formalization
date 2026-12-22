module

public import Submersion.PowerIdeal.Graded.Injective

/-!
# The finite homogeneous pieces of the three-variable quotient

Each homogeneous piece consists of coefficients on a finite slice of
the cube. The power of the raising map between two pieces reads only
the corresponding input slice.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

open Module

structure Mono (N d : ℕ) where
  t : Exponent
  inside : Inside N t
  deg : t.degree = d

variable {N d : ℕ}

theorem mono_ext {x y : Mono N d} (h : x.t = y.t) : x = y := by
  cases x
  cases y
  congr

instance (N d : ℕ) : Fintype (Mono N d) :=
  let e (x : Mono N d) : Fin N × Fin N × Fin N :=
    (⟨x.t.a, x.inside.1⟩, ⟨x.t.b, x.inside.2.1⟩, ⟨x.t.c, x.inside.2.2⟩)
  have inj : Function.Injective e := by
    rintro ⟨⟨a,b,c⟩,h,l⟩ ⟨⟨x,y,z⟩,g,u⟩ eq
    simp only [e, Prod.mk.injEq, Fin.mk.injEq] at eq
    exact mono_ext (by simp [eq.1,eq.2.1,eq.2.2])
  let _ : Finite (Mono N d) := Finite.of_injective e inj
  Fintype.ofFinite _

abbrev Piece (N d : ℕ) := Mono N d → ℝ

def readPiece (N d : ℕ) (v : Coeff) : Piece N d := fun m ↦ v m.t

def extend (v : Piece N d) (t : Exponent) : ℝ := by
  classical
  exact if h : Inside N t ∧ t.degree = d then v ⟨t, h.1, h.2⟩ else 0

theorem extend_at (v : Piece N d) (m : Mono N d) : extend v m.t = v m := by
  simp [extend, m.inside, m.deg]

theorem read_extend (v : Piece N d) : readPiece N d (extend v) = v :=
  funext (extend_at v)

theorem agree_extend (N d : ℕ) (v : Coeff) : Agree N d (extend (readPiece N d v)) v :=
  fun t ht eq ↦ extend_at _ ⟨t, ht, eq⟩

theorem extend_add (u v : Piece N d) : extend (u + v) = extend u + extend v := by
  funext t
  by_cases h : Inside N t ∧ t.degree = d <;> simp [extend, h]

theorem extend_smul (c : ℝ) (u : Piece N d) : extend (c • u) = c • extend u := by
  funext t
  by_cases h : Inside N t ∧ t.degree = d <;> simp [extend, h]

/-- Multiplication by the k-th power of the sum of the three variables. -/
def lefschetz (N d k : ℕ) : Piece N d →ₗ[ℝ] Piece N (d+k) where
  toFun v := readPiece N (d+k) (times k (extend v))
  map_add' u v := by rw [extend_add, times_add]; rfl
  map_smul' c u := by rw [extend_smul, times_smul]; rfl

theorem lefschetz_read (N d k : ℕ) (v : Coeff) :
    lefschetz N d k (readPiece N d v) = readPiece N (d+k) (times k v) :=
  funext fun m ↦ (agree_extend N d v).lift k _ m.inside m.deg

theorem lefschetz_injective (N d k : ℕ) (small : 2*d+k ≤ 3*(N-1)) :
    Function.Injective (lefschetz N d k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v h
  have zero : Zero N (d+k) (times k (extend v)) :=
    fun t ht e ↦ congrFun h ⟨t, ht, e⟩
  funext m
  rw [← extend_at v m]
  exact injective_degree N d k _ small zero _ m.inside m.deg

theorem piece_dim (N d : ℕ) : finrank ℝ (Piece N d) = Fintype.card (Mono N d) :=
  finrank_fintype_fun_eq_card ℝ

end Submersion.PowerIdeal.Graded
