module

public import GlobalResolutions.AffineCells

@[expose] public section

/-!
# Smooth structure of the strict action 2-groupoid

An arrow is freely parametrized by its source and an affine group
element. A cell has the additional real parameter. These descriptions
give global charts, and composition is smooth on composable families.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Arrow

def parameters : (Σ m n : Plane, Arrow m n) ≃ Plane × PosAff where
  toFun s := (s.1, s.2.2.group)
  invFun p := ⟨p.1, p.2 • p.1, p.2, rfl⟩
  left_inv := by
    rintro ⟨m, n, g, h⟩
    subst n
    rfl
  right_inv _ := rfl

variable {m n p : E → Plane}

def Smooth (f : ∀ t, Arrow (m t) (n t)) : Prop :=
  ContDiff ℝ ∞ m ∧ PosAff.Smooth (fun t => (f t).group)

theorem smooth_unit (hm : ContDiff ℝ ∞ m) : Smooth (fun t => unit (m t)) :=
  ⟨hm, PosAff.smooth_const 1⟩

variable {f : ∀ t, Arrow (m t) (n t)} {g : ∀ t, Arrow (n t) (p t)}

theorem Smooth.target (hf : Smooth f) : ContDiff ℝ ∞ n := by
  have eq : (fun t => (f t).group • m t) = n := funext fun t => (f t).target
  exact eq ▸ hf.2.act hf.1

theorem Smooth.comp (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun t => (f t).comp (g t)) := ⟨hf.1, hg.2.mul hf.2⟩

theorem Smooth.inv (hf : Smooth f) : Smooth (fun t => (f t).inv) :=
  ⟨hf.target, hf.2.inv⟩

theorem Smooth.shift (hf : Smooth f) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    Smooth (fun t => (f t).shift (a t)) := ⟨hf.1, hf.2.mul (smooth_boundary hf.1 ha)⟩

end Arrow

namespace Cell

def parameters : (Σ m n : Plane, Σ f g : Arrow m n, Cell f g) ≃ Plane × PosAff × ℝ where
  toFun s := (s.1, s.2.2.1.group, s.2.2.2.2.label)
  invFun p :=
    let f : Arrow p.1 (p.2.1 • p.1) := ⟨p.2.1, rfl⟩
    ⟨p.1, p.2.1 • p.1, f, f.shift p.2.2, ofLabel f p.2.2⟩
  left_inv := by
    rintro ⟨m, n, ⟨g, hg⟩, ⟨f, hf⟩, a, ha⟩
    change g * boundary m a = f at ha
    subst f n
    rfl
  right_inv _ := rfl

variable {m n p : E → Plane}
  {f g h : ∀ t, Arrow (m t) (n t)} {u v : ∀ t, Arrow (n t) (p t)}

def Smooth (a : ∀ t, Cell (f t) (g t)) : Prop :=
  Arrow.Smooth f ∧ ContDiff ℝ ∞ (fun t => (a t).label)

theorem smooth_unit (hf : Arrow.Smooth f) : Smooth (fun t => unit (f t)) :=
  ⟨hf, contDiff_const⟩

variable {a : ∀ t, Cell (f t) (g t)}

theorem Smooth.target (ha : Smooth a) : Arrow.Smooth g := by
  have eq : (fun t => (f t).shift (a t).label) = g :=
    funext fun t => Arrow.ext (a t).target
  exact eq ▸ ha.1.shift ha.2

theorem Smooth.vertical (ha : Smooth a) {b : ∀ t, Cell (g t) (h t)} (hb : Smooth b) :
    Smooth (fun t => (a t).vertical (b t)) := ⟨ha.1, ha.2.add hb.2⟩

theorem Smooth.horizontal (ha : Smooth a) {b : ∀ t, Cell (u t) (v t)} (hb : Smooth b) :
    Smooth (fun t => (a t).horizontal (b t)) := ⟨ha.1.comp hb.1, hb.2.add ha.2⟩

theorem Smooth.inv (ha : Smooth a) : Smooth (fun t => (a t).inv) :=
  ⟨ha.target, ha.2.neg⟩

/-- The identification with the additive kernel preserves and detects
smooth parameter dependence, including at the origin. -/
theorem smooth_isotropy (x : Plane) (z : E → Cell (Arrow.unit x) (Arrow.unit x)) :
    Smooth z ↔ ContDiff ℝ ∞ (fun t => (isotropyEquiv x (z t)).1) :=
  ⟨fun h => h.2, fun h => ⟨Arrow.smooth_unit contDiff_const, h⟩⟩

end Cell
end GlobalResolutions.Affine
