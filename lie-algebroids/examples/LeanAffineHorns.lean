import GlobalResolutions

/-!
# Singular examples for the affine nerve

Check that the translation on y = 0 has the required sign, that a
2-horn has distinct fillers even with identical edges at the origin,
and that the tetrahedron equation still constrains these labels.
-/

noncomputable section

namespace GlobalResolutions.Affine.Examples

open RootData

private abbrev root : Fin 3 := 0

private def edges (g : PosAff) (i : Other root) : PosAff :=
  if i.1 = 1 then 1 else g

def triangle (m : Plane) (g : PosAff) (z : ℝ) : Nerve (Fin 3) :=
  (ofParameters (r := root) (m, edges g, fun _ => z)).simplex

private theorem triangle_parameters (m : Plane) (g : PosAff) (z : ℝ) :
    ((triangle m g z).root root).independent = (m, edges g, fun _ => z) := by
  rw [triangle, root_simplex, independent_of]

theorem triangle_label (m : Plane) (g : PosAff) (z : ℝ) :
    (triangle m g z).label 0 1 2 = z := by
  let p : Pairs root := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
  exact congrArg (fun u : Parameters root => u.2.2 p) (triangle_parameters m g z)

theorem remaining_edge (m : Plane) (g : PosAff) (z : ℝ) :
    (triangle m g z).edge 1 2 = g * boundary m (-z) := by
  have he := triangle_parameters m g z
  have h0 : (triangle m g z).vertex 0 = m := congrArg Prod.fst he
  have h1 : (triangle m g z).edge 0 1 = 1 :=
    congrArg (fun u : Parameters root => u.2.1 ⟨1, by decide⟩) he
  have h2 : (triangle m g z).edge 0 2 = g :=
    congrArg (fun u : Parameters root => u.2.1 ⟨2, by decide⟩) he
  rw [← Nerve.recover_edge (triangle m g z) 0 1 2, triangle_label, h0, h1, h2, inv_one, mul_one]

theorem axis_translation (g : PosAff) (z : ℝ) :
    ((triangle (1, 0) g z).edge 1 2).b = g.b - g.a * z := by
  rw [remaining_edge, PosAff.mul_b]
  simp [boundary, sub_eq_add_neg, add_comm]

theorem singular_edge (z : ℝ) : (triangle 0 1 z).edge 1 2 = 1 := by
  rw [remaining_edge, one_mul]
  exact (boundary_eq_one_iff _ _).mpr (Or.inr rfl)

private theorem invisible (p : Horn.Labels root) : False := by
  rcases p with ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hlt⟩, ⟨d, hd⟩, hid, hjd⟩
  change i < j at hlt
  change i ≠ d at hid
  change j ≠ d at hjd
  unfold root at hi hj hd
  omega

theorem same_horn (m : Plane) (g : PosAff) (z w : ℝ) :
    (triangle m g z).horn 0 = (triangle m g w).horn 0 := by
  apply Horn.read_injective (Horn.firstFace root)
  rw [Horn.read_horn, Horn.read_horn]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg Prod.fst (triangle_parameters m g z)).trans
      (congrArg Prod.fst (triangle_parameters m g w)).symm
  · funext i
    let readEdge := fun u : Parameters root => PosAff.coordinates (u.2.1 i.1)
    exact (congrArg readEdge (triangle_parameters m g z)).trans
      (congrArg readEdge (triangle_parameters m g w)).symm
  · funext p
    exact (invisible p).elim

theorem distinct_fillers : ¬ Function.Injective (Duskin.horn (0 : Fin 3)) := by
  intro hinj
  have e : (triangle 0 1 0).ordered = (triangle 0 1 1).ordered :=
    hinj (congrArg Horn.ordered (same_horn 0 1 0 1))
  have labels := congrArg (fun s : Nerve (Fin 3) => s.label 0 1 2)
    (Nerve.ordered_bijective.1 e)
  rw [triangle_label, triangle_label] at labels
  exact zero_ne_one labels

theorem tetrahedron_constraint (S : Nerve (Fin 4)) (a : S.label 0 1 2 = 0)
    (b : S.label 0 2 3 = 0) (c : S.label 0 1 3 = 0) : S.label 1 2 3 = 0 := by
  rw [S.tetra 0 1 2 3, a, b, c, zero_add, sub_zero]

#print axioms triangle_label
#print axioms remaining_edge
#print axioms axis_translation
#print axioms singular_edge
#print axioms same_horn
#print axioms distinct_fillers
#print axioms tetrahedron_constraint

end GlobalResolutions.Affine.Examples
