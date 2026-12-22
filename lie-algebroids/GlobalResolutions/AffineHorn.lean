module

public import GlobalResolutions.AffineCoordinates

@[expose] public section

/-!
# Compatible facets in the affine nerve

Every included facet of a horn contains its distinguished vertex. In
coordinates at that root, each restriction forgets exactly the entries
whose vertices are absent. We retain only entries visible in some facet
and prove that this identifies the actual compatible families.
-/

noncomputable section

namespace GlobalResolutions.Affine

open RootData

variable {V : Type*} {r : V}

abbrev Overlap (d e : Other r) := {i : V // i ≠ d.1 ∧ i ≠ e.1}

/-- A horn is a family of all the faces except the one opposite r,
with the two restrictions to each intersection equal. -/
@[ext] structure Horn {V : Type*} (r : V) where
  face : ∀ d : Other r, Nerve (Other d.1)
  agree : ∀ d e, (face d).pull (fun i : Overlap d e => ⟨i.1, i.2.1⟩) =
    (face e).pull (fun i : Overlap d e => ⟨i.1, i.2.2⟩)

def Nerve.horn (r : V) (S : Nerve V) : Horn r where
  face d := S.pull (fun i : Other d.1 => i.1)
  agree _ _ := rfl

namespace Horn

def rootIn (d : Other r) : Other d.1 := ⟨r, d.2.symm⟩

theorem common_vertex (H : Horn r) (d e : Other r) :
    (H.face d).vertex (rootIn d) = (H.face e).vertex (rootIn e) :=
  congrArg (fun S => S.vertex ⟨r, d.2.symm, e.2.symm⟩) (H.agree d e)

theorem common_edge (H : Horn r) (d e : Other r) (i : V) (hd : i ≠ d.1) (he : i ≠ e.1) :
    (H.face d).edge (rootIn d) ⟨i, hd⟩ = (H.face e).edge (rootIn e) ⟨i, he⟩ :=
  congrArg (fun S => S.edge ⟨r, d.2.symm, e.2.symm⟩ ⟨i, hd, he⟩) (H.agree d e)

theorem common_label (H : Horn r) (d e : Other r) (i j : V)
    (hd : i ≠ d.1 ∧ j ≠ d.1) (he : i ≠ e.1 ∧ j ≠ e.1) :
    (H.face d).label (rootIn d) ⟨i, hd.1⟩ ⟨j, hd.2⟩ =
      (H.face e).label (rootIn e) ⟨i, he.1⟩ ⟨j, he.2⟩ :=
  congrArg (fun S => S.label ⟨r, d.2.symm, e.2.symm⟩ ⟨i, hd.1, he.1⟩ ⟨j, hd.2, he.2⟩)
    (H.agree d e)

variable [LinearOrder V]

abbrev hasEdge (i : Other r) : Prop := ∃ d : Other r, i.1 ≠ d.1
abbrev hasPair (p : Pairs r) : Prop := ∃ d : Other r, p.1.1.1 ≠ d.1 ∧ p.1.2.1 ≠ d.1

abbrev Edges (r : V) := {i : Other r // hasEdge i}
abbrev Labels (r : V) := {p : Pairs r // hasPair p}

abbrev Space (r : V) := Plane × (Edges r → Plane) × (Labels r → ℝ)

/-- Choose one occurrence for each visible coordinate. -/
def read (d₀ : Other r) (H : Horn r) : Space r :=
  ((H.face d₀).vertex (rootIn d₀),
    fun i => PosAff.coordinates ((H.face i.2.choose).edge (rootIn i.2.choose)
      ⟨i.1.1, i.2.choose_spec⟩),
    fun p => (H.face p.2.choose).label (rootIn p.2.choose)
      ⟨p.1.1.1.1, p.2.choose_spec.1⟩ ⟨p.1.1.2.1, p.2.choose_spec.2⟩)

theorem read_edge (d₀ : Other r) (H : Horn r) (i : Edges r)
    (d : Other r) (h : i.1.1 ≠ d.1) :
    (read d₀ H).2.1 i = PosAff.coordinates ((H.face d).edge (rootIn d) ⟨i.1.1, h⟩) :=
  congrArg PosAff.coordinates (H.common_edge i.2.choose d _ i.2.choose_spec h)

theorem read_label (d₀ : Other r) (H : Horn r) (p : Labels r)
    (d : Other r) (h : p.1.1.1.1 ≠ d.1 ∧ p.1.1.2.1 ≠ d.1) :
    (read d₀ H).2.2 p =
      (H.face d).label (rootIn d) ⟨p.1.1.1.1, h.1⟩ ⟨p.1.1.2.1, h.2⟩ :=
  H.common_label p.2.choose d _ _ p.2.choose_spec h

def otherVertex {d : Other r} (i : Other (rootIn d)) : Other r :=
  ⟨i.1.1, fun h => i.2 (Subtype.ext h)⟩

theorem read_injective (d₀ : Other r) : Function.Injective (read d₀) := by
  intro H K h
  apply Horn.ext
  funext d
  apply (Nerve.chart (rootIn d)).injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (H.common_vertex d d₀).trans ((congrArg Prod.fst h).trans (K.common_vertex d₀ d))
  · funext i
    let j : Edges r := ⟨otherVertex i, d, i.1.2⟩
    have e := congrArg (fun v : Space r => v.2.1 j) h
    exact (read_edge d₀ H j d i.1.2).symm.trans (e.trans (read_edge d₀ K j d i.1.2))
  · funext p
    let q : Labels r := ⟨⟨(otherVertex p.1.1, otherVertex p.1.2), p.2⟩, d,
      p.1.1.1.2, p.1.2.1.2⟩
    have hd : q.1.1.1.1 ≠ d.1 ∧ q.1.1.2.1 ≠ d.1 := ⟨p.1.1.1.2, p.1.2.1.2⟩
    have e := congrArg (fun v : Space r => v.2.2 q) h
    exact (read_label d₀ H q d hd).symm.trans (e.trans (read_label d₀ K q d hd))

/-- Forget the coordinates invisible in all included facets. -/
def project (r : V) : Coordinates r →ₗ[ℝ] Space r where
  toFun x := (x.1, fun i => x.2.1 i.1, fun p => x.2.2 p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_horn (d₀ : Other r) (S : Nerve V) :
    read d₀ (S.horn r) = project r (Nerve.chart r S) := rfl

open scoped Classical in
/-- Fill an invisible entry by zero in the global Euclidean chart. -/
def pad {I F : Type*} [AddCommGroup F] [Module ℝ F] (p : I → Prop) :
    ({i // p i} → F) →ₗ[ℝ] (I → F) where
  toFun f i := if h : p i then f ⟨i, h⟩ else 0
  map_add' f g := by funext i; by_cases h : p i <;> simp [h]
  map_smul' c f := by funext i; by_cases h : p i <;> simp [h]

theorem pad_apply {I F : Type*} [AddCommGroup F] [Module ℝ F] (p : I → Prop)
    (f : {i // p i} → F) (i : {i // p i}) : pad p f i.1 = f i := by
  simp [pad, i.property]

def includeData (r : V) : Space r →ₗ[ℝ] Coordinates r where
  toFun x := (x.1, pad hasEdge x.2.1, pad hasPair x.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

theorem project_include (r : V) (x : Space r) : project r (includeData r x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact funext fun i => pad_apply hasEdge x.2.1 i
  · exact funext fun i => pad_apply hasPair x.2.2 i

/-- A compatible family has precisely the independent visible coordinates. -/
def chart (d₀ : Other r) : Horn r ≃ Space r where
  toFun := read d₀
  invFun x := ((Nerve.chart r).symm (includeData r x)).horn r
  left_inv H := by
    apply read_injective d₀
    rw [read_horn, Equiv.apply_symm_apply, project_include]
  right_inv x := by rw [read_horn, Equiv.apply_symm_apply, project_include]

def fill (d₀ : Other r) (H : Horn r) : Nerve V :=
  (Nerve.chart r).symm (includeData r (chart d₀ H))

@[simp] theorem horn_fill (d₀ : Other r) (H : Horn r) : (fill d₀ H).horn r = H :=
  (chart d₀).symm_apply_apply H

theorem surjective (d₀ : Other r) : Function.Surjective (Nerve.horn r) :=
  fun H => ⟨fill d₀ H, horn_fill _ _⟩

end Horn
end GlobalResolutions.Affine
