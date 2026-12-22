module

public import GlobalResolutions.BarForms

@[expose] public section

/-!
# Affine faces of the ordered simplex

The vertex with index j has j initial ones. A face inserts an initial
string of ones, repeats coordinates between successive chosen vertices,
and appends zeros. The tangent map has zeros at both ends. The same
formulas apply to the two faces at a cut and to vertex restrictions.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q a : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A face of dimension q in the ordered p-simplex. -/
structure Face (p q : ℕ) where
  vertices : Fin (q + 1) ↪o Fin (p + 1)

/-- In ordered coordinates the jump from one to zero occurs at j. -/
def vertex (j : Fin (p + 1)) : Times p := fun i => if i.castSucc < j then 1 else 0

theorem vertex_mem_ordered (j : Fin (p + 1)) : vertex j ∈ ordered p := by
  constructor
  · intro i _
    unfold vertex
    split <;> simp
  · intro i k h
    by_cases hk : k.castSucc < j
    · simp [vertex, hk, (Fin.castSucc_le_castSucc_iff.mpr h).trans_lt hk]
    · simp only [vertex, ite_eq_right hk]
      split <;> simp

namespace Face

variable (e : Face p q)

theorem dim_le (e : Face p q) : q ≤ p := by
  simpa using Fintype.card_le_of_injective e.vertices e.vertices.injective

/-- Number of chosen vertices at or below ambient index i.
This selects an entry of the extended tuple (1,x₁,…,x_q,0). -/
def cut (i : Fin p) : Fin (q + 2) :=
  Finset.univ.sup fun j => if e.vertices j ≤ i.castSucc then j.succ else 0

theorem cut_le_iff (i : Fin p) (j : Fin (q + 1)) :
    e.cut i ≤ j.castSucc ↔ i.castSucc < e.vertices j := by
  rw [cut, Finset.sup_le_iff]
  constructor
  · intro h
    by_contra! hj
    simpa [hj] using h j (Finset.mem_univ _)
  · intro h k _
    split
    · rename_i hk
      exact Fin.succ_le_castSucc_iff.mpr (e.vertices.lt_iff_lt.mp (hk.trans_lt h))
    · exact Fin.zero_le _

theorem monotone_cut : Monotone e.cut := by
  intro i j hij
  apply Finset.sup_mono_fun
  intro k _
  by_cases h : e.vertices k ≤ i.castSucc
  · simp [h, h.trans (Fin.castSucc_le_castSucc_iff.mpr hij)]
  · simp [h]

/-- The constant endpoint coordinates complete an ordered tuple. -/
def pad (x : Times q) : Times (q + 2) := Fin.cons 1 (Fin.snoc x 0)

private theorem pad_mem {x : Times q} (hx : x ∈ ordered q) : pad x ∈ ordered (q + 2) := by
  have hs : Fin.snoc x (0 : ℝ) ∈ cube (q + 1) := by
    intro i _
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simpa only [Fin.snoc_castSucc] using hx.1 i (mem_univ _)
  have ha : Antitone (Fin.snoc x (0 : ℝ)) := by
    intro i j hij
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact (hs i (mem_univ _)).1
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_le_of_gt j.castSucc_lt_last hij).elim
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hx.2 (Fin.castSucc_le_castSucc_iff.mp hij)
  constructor
  · intro i _
    cases i using Fin.cases with
    | zero => simp [pad]
    | succ i => simpa only [pad, Fin.cons_succ] using hs i (mem_univ _)
  · apply Fin.antitone_iff_succ_le.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [pad] using (hs 0 (mem_univ _)).2
    | succ i => simpa [pad, Fin.castSucc_succ] using ha (Fin.castSucc_lt_succ (i := i)).le

/-- The affine extension to all ambient simplex coordinates. -/
def map (x : Times q) : Times p := pad x ∘ e.cut

theorem mapsTo_ordered : MapsTo e.map (ordered q) (ordered p) := by
  intro x hx
  have h := pad_mem hx
  exact ⟨fun i _ => h.1 (e.cut i) (mem_univ _), h.2.comp_monotone e.monotone_cut⟩

private theorem pad_vertex (j : Fin (q + 1)) (k : Fin (q + 2)) :
    pad (vertex j) k = if k ≤ j.castSucc then 1 else 0 := by
  cases k using Fin.cases with
  | zero => simp [pad]
  | succ k =>
    simp only [pad, Fin.cons_succ, Fin.succ_le_castSucc_iff]
    cases k using Fin.lastCases with
    | last => simp [not_lt.mpr (Fin.le_last j)]
    | cast k => rw [Fin.snoc_castSucc]; rfl

@[simp] theorem map_vertex (j : Fin (q + 1)) : e.map (vertex j) = vertex (e.vertices j) := by
  funext i
  simp only [map, Function.comp_apply, pad_vertex, cut_le_iff, vertex]

theorem map_before (x : Times q) {i : Fin p} (h : i.castSucc < e.vertices 0) :
    e.map x i = 1 := by
  have hc : e.cut i = 0 := Fin.le_zero_iff.mp ((e.cut_le_iff i 0).mpr h)
  simp [map, hc, pad]

theorem map_after (x : Times q) {i : Fin p} (h : e.vertices (Fin.last q) ≤ i.castSucc) :
    e.map x i = 0 := by
  have hc : e.cut i = (Fin.last q).succ :=
    Fin.last_le_iff.mp (not_le.mp (mt (e.cut_le_iff i _).mp (not_lt.mpr h)))
  simp only [map, Function.comp_apply, hc, pad, Fin.cons_succ, Fin.snoc_last]

theorem map_between (x : Times q) {i : Fin p} {j : Fin q}
    (hl : e.vertices j.castSucc ≤ i.castSucc) (hr : i.castSucc < e.vertices j.succ) :
    e.map x i = x j := by
  have h : e.cut i = j.castSucc.succ := by
    refine le_antisymm ((e.cut_le_iff _ _).mpr hr) ?_
    have hlt : j.castSucc.castSucc < e.cut i :=
      not_le.mp fun hc => (not_lt.mpr hl) ((e.cut_le_iff _ _).mp hc)
    exact hlt
  simp [map, h, pad]

theorem map_injective : Function.Injective e.map := by
  intro x y h
  funext j
  have hj := e.vertices.strictMono (Fin.castSucc_lt_succ (i := j))
  let i : Fin p := ⟨(e.vertices j.castSucc).val, hj.trans_le (Fin.le_last _)⟩
  exact (e.map_between x (i := i) le_rfl hj).symm.trans
    ((congrFun h i).trans (e.map_between y le_rfl hj))

/-- Coordinate repetitions act on every tangent vector. Constant coordinates vanish. -/
def linear : Times q →L[ℝ] Times p :=
  let D : Fin q → Times q →L[ℝ] ℝ := ContinuousLinearMap.proj
  let T : Fin (q + 2) → Times q →L[ℝ] ℝ := Fin.cons 0 (Fin.snoc D 0)
  ContinuousLinearMap.pi fun i => T (e.cut i)

theorem map_eq_linear_add (x : Times q) :
    e.map x = e.linear x + vertex (e.vertices 0) := by
  rw [← e.map_vertex]
  funext i
  simp only [map, Function.comp_apply, Pi.add_apply, linear, ContinuousLinearMap.pi_apply]
  cases e.cut i using Fin.cases with
  | zero => simp [pad]
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp [pad]
    | cast j => simp [pad, vertex]

theorem hasFDerivAt (x : Times q) : HasFDerivAt e.map e.linear x := by
  rw [show e.map = fun y => e.linear y + vertex (e.vertices 0) from funext e.map_eq_linear_add]
  exact e.linear.hasFDerivAt.add_const _

theorem contDiff : ContDiff ℝ ∞ e.map := by
  rw [show e.map = fun y => e.linear y + vertex (e.vertices 0) from funext e.map_eq_linear_add]
  exact e.linear.contDiff.add contDiff_const

theorem linear_injective : Function.Injective e.linear := by
  intro x y h
  apply e.map_injective
  rw [e.map_eq_linear_add, e.map_eq_linear_add, h]

/-- The first p+1 vertices, ending at the cut. -/
def front (p q : ℕ) : Face (p + q) p := ⟨Fin.castLEOrderEmb (by omega)⟩

/-- The last q+1 vertices, starting at the cut. -/
def back (p q : ℕ) : Face (p + q) q := ⟨Fin.natAddOrderEmb p⟩

@[simp] theorem front_vertices_val (j : Fin (p + 1)) :
    ((front p q).vertices j).val = j.val := rfl

@[simp] theorem back_vertices_val (j : Fin (q + 1)) :
    ((back p q).vertices j).val = p + j.val := rfl

theorem shared_vertex (p q : ℕ) :
    (front p q).vertices (Fin.last p) = (back p q).vertices 0 := by
  apply Fin.ext
  simp

theorem map_front (x : Times p) : (front p q).map x = Fin.append x 0 := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact map_between _ x le_rfl (Nat.lt_succ_self i.val)
  | right i =>
    rw [Fin.append_right]
    exact map_after _ x (Nat.le_add_right p i.val)

theorem map_back (x : Times q) : (back p q).map x = Fin.append 1 x := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact map_before _ x i.isLt
  | right i =>
    rw [Fin.append_right]
    exact map_between _ x le_rfl (Nat.lt_succ_self (p + i.val))

/-- The codimension-one face omitting vertex i, including both outer faces. -/
def omitVertex (i : Fin (p + 2)) : Face (p + 1) p := ⟨i.succAboveOrderEmb⟩

@[simp] theorem omitVertex_vertices (i : Fin (p + 2)) (j : Fin (p + 1)) :
    (omitVertex i).vertices j = i.succAbove j := rfl

theorem range_omitVertex (i : Fin (p + 2)) : range (omitVertex i).vertices = {i}ᶜ :=
  Fin.range_succAboveOrderEmb i

/-- At an inner omission two adjacent coordinates agree. At either end
the new coordinate is the corresponding constant, one or zero. -/
theorem map_omitVertex (i : Fin (p + 2)) (x : Times p) (j : Fin (p + 1)) :
    (omitVertex i).map x j =
      if j.castSucc < i then (Fin.snoc x 0 : Times (p + 1)) j
      else (Fin.cons 1 x : Times (p + 1)) j := by
  have hc : (omitVertex i).cut j = if j.castSucc < i then j.succ else j.castSucc := by
    refine eq_of_forall_ge_iff fun k => ?_
    cases k using Fin.lastCases with
    | last => exact iff_of_true (Fin.le_last _) (Fin.le_last _)
    | cast k =>
      rw [cut_le_iff, omitVertex_vertices]
      unfold Fin.succAbove
      split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;>
        omega
  simp only [map, Function.comp_apply, hc, pad]
  split
  · exact Fin.cons_succ _ _ _
  · cases j using Fin.cases <;> simp [Fin.castSucc_succ]

/-- Pull back the relative form along the affine simplex map, keeping the parameter fixed. -/
def pullForm (f : Form E A p a) : Form E A q a :=
  fun y => (f (y.1, e.map y.2)).compContinuousLinearMap e.linear

/-- A form above the dimension of the face vanishes on every tuple of tangent vectors. -/
theorem pullForm_eq_zero (f : Form E A p a) (h : q < a) : e.pullForm f = 0 := by
  funext y
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ (Fin q)).ext_alternating
  intro v hv
  exact (not_le.mpr h (by simpa using Fintype.card_le_of_injective v hv)).elim

/-- Restriction retains the components of degree zero through q. -/
def pull (f : Forms E A p) : Forms E A q :=
  fun a => e.pullForm (f (a.castLE (Nat.succ_le_succ e.dim_le)))

theorem pull_apply (f : Forms E A p) (a : Fin (q + 1)) (u : E) (x : Times q)
    (v : Fin a.val → Times q) :
    e.pull f a (u, x) v =
      f (a.castLE (Nat.succ_le_succ e.dim_le)) (u, e.map x) (fun i => e.linear (v i)) := rfl

theorem pull_zero (f : Forms E A p) (u : E) (x : Times q) :
    e.pull f 0 (u, x) ![] = f 0 (u, e.map x) ![] := by
  exact congrArg (fun v => f 0 (u, e.map x) v)
    (Subsingleton.elim (e.linear ∘ (![] : Fin 0 → Times q)) ![])

theorem pull_vertex (e : Face p 0) (f : Forms E A p) (u : E) :
    e.pull f 0 (u, 0) ![] = f 0 (u, vertex (e.vertices 0)) ![] := by
  rw [pull_zero, map_eq_linear_add, map_zero, zero_add]

end Face

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- Pull the local extension back on the inverse image of its open domain.
Precomposition on alternating maps is continuous linear in the coefficient. -/
theorem SmoothForm.pull {f : Form E A p a} (hf : SmoothForm P f) (e : Face p q) :
    SmoothForm P (e.pullForm f) := by
  let φ := fun y : E × Times q => (y.1, e.map y.2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hmap : MapsTo φ (P ×ˢ ordered q) (P ×ˢ ordered p) :=
    fun _ hy => ⟨hy.1, e.mapsTo_ordered hy.2⟩
  intro y hy
  obtain ⟨U, g, hU, hyU, hg, he⟩ := hf _ (hmap hy)
  refine ⟨φ ⁻¹' U, e.pullForm g, hU.preimage hφ.continuous, hyU, ?_, ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM e.linear).contDiff.comp_contDiffOn
      (hg.comp (s := φ ⁻¹' U) hφ.contDiffOn fun _ h => h)
  · intro z hz
    exact congrArg (fun L => L.compContinuousLinearMap e.linear) (he ⟨hmap hz.1, hz.2⟩)

theorem SmoothForms.pull {f : Forms E A p} (hf : SmoothForms P f) (e : Face p q) :
    SmoothForms P (e.pull f) :=
  fun _ => (hf _).pull e

/-- The unary function at a vertex is smooth up to parameter corners. -/
theorem SmoothForms.vertex {f : Forms E A p} (hf : SmoothForms P f) (j : Fin (p + 1)) :
    ContDiffOn ℝ ∞ (fun u => f 0 (u, vertex j) ![]) P := by
  have h0 : ContDiffOn ℝ ∞ (f 0) (P ×ˢ ordered p) := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨U, g, hU, hyU, hg, he⟩ := hf 0 y hy
    exact ⟨U, hU, hyU, (hg.mono inter_subset_right).congr he⟩
  have h : ContDiffOn ℝ ∞ (fun u => f 0 (u, Bar.vertex j)) P :=
    h0.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hu => ⟨hu, vertex_mem_ordered j⟩)
  exact (ContinuousAlternatingMap.apply ℝ (Times p) A
    (![] : Fin 0 → Times p)).contDiff.comp_contDiffOn h

theorem SmoothForms.at_zero {f : Forms E A 0} (hf : SmoothForms P f) :
    ContDiffOn ℝ ∞ (fun u => f 0 (u, 0) ![]) P := by
  simpa only [show Bar.vertex (0 : Fin 1) = 0 from Subsingleton.elim _ _] using hf.vertex 0

end GlobalResolutions.Kernel.Bar
