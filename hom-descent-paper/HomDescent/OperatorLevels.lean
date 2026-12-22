module

public import HomDescent.FreeTower

/-!
# Evaluation of total cochains at Banach levels

The graded coordinates determine the operator range in each degree.
Since the homogeneous blocks span every level, their naturality also
holds for inhomogeneous cochains.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

variable (W : FreeTower)

theorem level_spans (n : ℕ) : (⨆ i, (W.tower.C n).grade i) = ⊤ :=
  W.L.differential.spans n

/-- Evaluation on projected vectors commutes with every tower transition. -/
theorem operator_down {m n : ℕ} (h : n ≤ m) (x : W.tower.X m) (z : W.L.M m) :
    W.operator n (W.A.blocks.down h x) (W.L.p h z) = W.L.q h (W.operator m x z) := by
  have hx : x ∈ ⨆ i, (W.tower.C m).grade i := by
    rw [W.level_spans]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (W.tower.C m).grade (motive := fun y ↦
    W.operator n (W.A.blocks.down h y) (W.L.p h z) = W.L.q h (W.operator m y z)) hx ?_ ?_ ?_
  · intro i y hy
    let u : W.A.blocks.grade m i := ⟨y, hy⟩
    let v : W.A.blocks.grade n i :=
      ⟨W.A.blocks.down h u.val, W.A.blocks.post_grade (fun j ↦ W.A.blocks.p j h) u.property⟩
    change W.operator n v.val (W.L.p h z) = W.L.q h (W.operator m u.val z)
    rw [W.operator_grade n i v, W.operator_grade m i u]
    exact W.L.natural h i u z
  · erw [map_zero (W.A.blocks.down h), map_zero (W.operator n)]
    simp only [map_zero, zero_apply]
  · intro y w hy hw
    erw [map_add (W.A.blocks.down h), map_add (W.operator n)]
    simp only [map_add, add_apply, hy, hw]

/-- Every homogeneous module map occurs as the value of a cochain of its degree. -/
theorem operator_range (n : ℕ) (i : ℤ) :
    ((W.tower.C n).grade i).map (W.operator n) = (W.L.src n).hom (W.L.tgt n) i := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u : W.A.blocks.grade n i := ⟨x, hx⟩
    change W.operator n u.val ∈ (W.L.src n).hom (W.L.tgt n) i
    rw [W.operator_grade n i u]
    exact (W.L.coord n i u).property
  · intro hf
    obtain ⟨x, hx⟩ := (W.L.coord n i).surjective ⟨f, hf⟩
    exact ⟨x.val, x.property, (W.operator_grade n i x).trans (congrArg Subtype.val hx)⟩

theorem operator_mem_iff {n : ℕ} {i : ℤ} {x : W.tower.X n} :
    W.operator n x ∈ (W.L.src n).hom (W.L.tgt n) i ↔ x ∈ (W.tower.C n).grade i := by
  rw [← W.operator_range, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, eq⟩
    rwa [← W.operator_injective n eq]
  · exact fun hx ↦ ⟨x, hx, rfl⟩

end HomDescent.FreeTower
