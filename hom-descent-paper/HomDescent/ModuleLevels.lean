module

public import HomDescent.Blocks
public import HomDescent.CurvedHom
public import Mathlib.Topology.DenseEmbedding

/-!
# The differential on the Banach blocks

The coordinates at a fixed degree identify the blocks with the actual
graded maps of two curved modules. Transport the signed differential and
sum the finitely many components. To prove compatibility we use density
on the source module of a map, even when the Hom transition is not dense.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Blocks

variable (B : Blocks)

def support : Finset ℤ := Finset.univ.image B.degree

theorem degree_mem (i : B.I) : B.degree i ∈ B.support :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Restrict the block matrix to a single total degree. -/
def part (n : ℕ) (k : ℤ) : B.X n →L[ℂ] B.grade n k :=
  let f : B.X n →L[ℂ] B.X n := ContinuousLinearMap.pi fun i ↦
    if B.degree i = k then ContinuousLinearMap.proj i else 0
  f.codRestrict (B.grade n k) fun x i hi ↦ by
    change (if B.degree i = k then (ContinuousLinearMap.proj i :
      B.X n →L[ℂ] (B.B i →L[ℂ] B.Y i n)) else 0) x = 0
    rw [ite_eq_right hi, zero_apply]

theorem part_apply (n k) (x : B.X n) (i : B.I) :
    (B.part n k x).val i = if B.degree i = k then x i else 0 := by
  change (if B.degree i = k then (ContinuousLinearMap.proj i :
    B.X n →L[ℂ] (B.B i →L[ℂ] B.Y i n)) else 0) x = _
  split <;> rfl

theorem part_self (n k) (x : B.grade n k) : B.part n k x.val = x := by
  apply Subtype.ext
  funext i
  rw [part_apply]
  split
  · rfl
  · rename_i h
    exact (x.property i h).symm

theorem part_other (n : ℕ) {k l : ℤ} (h : l ≠ k) (x : B.grade n k) :
    B.part n l x.val = 0 := by
  apply Subtype.ext
  funext i
  rw [part_apply]
  split
  · exact x.property i (by omega)
  · rfl

theorem sum_parts (n) (x : B.X n) : ∑ k ∈ B.support, (B.part n k x).val = x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (B.degree i) (B.degree_mem i)]
  · rw [part_apply, ite_eq_left rfl]
  · intro k _ h
    rw [part_apply, ite_eq_right (Ne.symm h)]

/-- Coordinates on the individual Banach levels as in (3.2). The restriction of a
map to smooth vectors commutes with projection. This condition only asks for
the naturality of the graded coordinates, before taking any differentials. -/
structure ModuleLevels where
  K : ℕ → Type*
  [ring : ∀ n, Ring (K n)]
  [algebra : ∀ n, Algebra ℂ (K n)]
  [topology : ∀ n, TopologicalSpace (K n)]
  coeff : ∀ n, Curved.Coefficients (K n)
  M : ℕ → Type*
  [mGroup : ∀ n, NormedAddCommGroup (M n)]
  [mSpace : ∀ n, NormedSpace ℂ (M n)]
  N : ℕ → Type*
  [nGroup : ∀ n, NormedAddCommGroup (N n)]
  [nSpace : ∀ n, NormedSpace ℂ (N n)]
  src : ∀ n, Curved.Connection (coeff n) (M n)
  tgt : ∀ n, Curved.Connection (coeff n) (N n)
  curved_src : ∀ n, (src n).IsCurved
  curved_tgt : ∀ n, (tgt n).IsCurved
  coord : ∀ n k, B.grade n k ≃L[ℂ] (src n).hom (tgt n) k
  p : ∀ {m n}, n ≤ m → M m →L[ℂ] M n
  q : ∀ {m n}, n ≤ m → N m →L[ℂ] N n
  dense : ∀ {m n} (h : n ≤ m), DenseRange (p h)
  p_chain : ∀ {m n} (h : n ≤ m) x, (src n).d (p h x) = p h ((src m).d x)
  q_chain : ∀ {m n} (h : n ≤ m) y, (tgt n).d (q h y) = q h ((tgt m).d y)
  natural : ∀ {m n} (h : n ≤ m) k (u : B.grade m k) x,
    (coord n k ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩).val (p h x) =
      q h ((coord m k u).val x)

attribute [instance] ModuleLevels.ring ModuleLevels.algebra ModuleLevels.topology
  ModuleLevels.mGroup ModuleLevels.mSpace ModuleLevels.nGroup ModuleLevels.nSpace

namespace ModuleLevels

variable {B} (L : B.ModuleLevels)

def component (n k) : B.grade n k →L[ℂ] B.grade n (k + 1) :=
  (L.coord n (k + 1)).symm.toContinuousLinearMap.comp
    (((L.src n).differential (L.tgt n) k).comp (L.coord n k).toContinuousLinearMap)

theorem coord_component (n k) (u : B.grade n k) :
    L.coord n (k + 1) (L.component n k u) =
      (L.src n).differential (L.tgt n) k (L.coord n k u) :=
  (L.coord n (k + 1)).apply_symm_apply _

theorem component_square (n k) (u : B.grade n k) :
    L.component n (k + 1) (L.component n k u) = 0 := by
  apply (L.coord n (k + 1 + 1)).injective
  rw [coord_component, coord_component, ContinuousLinearEquiv.map_zero]
  exact (L.src n).differential_square (L.tgt n) (L.curved_src n) (L.curved_tgt n) k _

theorem component_down {m n} (h : n ≤ m) (k) (u : B.grade m k) :
    L.component n k ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩ =
      ⟨B.down h (L.component m k u).val,
        B.post_grade (fun i ↦ B.p i h) (L.component m k u).property⟩ := by
  apply (L.coord n (k + 1)).injective
  rw [coord_component]
  apply Subtype.ext
  apply DFunLike.coe_injective
  refine (L.dense h).equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) ?_
  funext x
  simp only [Function.comp_apply, L.natural, L.coord_component]
  let v : B.grade n k := ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩
  have hv (y) : (L.coord n k v).val (L.p h y) = L.q h ((L.coord m k u).val y) :=
    L.natural h k u y
  change (L.src n).homD (L.tgt n) k (L.coord n k v).val (L.p h x) =
    L.q h ((L.src m).homD (L.tgt m) k (L.coord m k u).val x)
  rw [Curved.Connection.homD_apply, Curved.Connection.homD_apply,
    hv, L.q_chain, L.p_chain, hv, map_sub, map_smul]

/-- The total continuous differential given by the finite block decomposition. -/
def d (n : ℕ) : B.X n →L[ℂ] B.X n :=
  ∑ k ∈ B.support, (B.grade n (k + 1)).subtypeL.comp ((L.component n k).comp (B.part n k))

theorem d_on_grade (n k) (u : B.grade n k) :
    L.d n u.val = (L.component n k u).val := by
  rw [d, sum_apply, Finset.sum_eq_single k]
  · simp only [ContinuousLinearMap.comp_apply, B.part_self]
    rfl
  · intro l _ h
    simp only [ContinuousLinearMap.comp_apply, B.part_other n h u, ContinuousLinearMap.map_zero]
  · intro h
    have hu : u = 0 := by
      apply Subtype.ext
      funext i
      exact u.property i (fun eq ↦ h (eq ▸ B.degree_mem i))
    rw [hu]
    exact ContinuousLinearMap.map_zero _

/-- Curvature gives the square-zero identity on every block. -/
def differential : B.Differential where
  d := L.d
  square n x := by
    rw [← B.sum_parts n x, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [L.d_on_grade, L.d_on_grade, L.component_square]
    rfl
  degree n k x hx := by
    rw [L.d_on_grade n k ⟨x, hx⟩]
    exact (L.component n k ⟨x, hx⟩).property
  compat {m n} h x := by
    rw [← B.sum_parts m x, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    let u := B.part m k x
    rw [L.d_on_grade n k ⟨B.down h u.val, B.post_grade (fun i ↦ B.p i h) u.property⟩,
      L.component_down h k u, L.d_on_grade]

end ModuleLevels
end HomDescent.Blocks
