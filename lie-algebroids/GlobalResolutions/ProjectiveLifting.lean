module

public import GlobalResolutions.ResolvedMapping
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

/-!
# Projective lifting for the underlying chain complex

The linear cofibrancy criterion of Section 3. A lower bound is imposed only
on the source of the lifting problem. The other complexes may be unbounded.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace GlobalResolutions

variable {V : Type*} [Category* V] [Abelian V]
  {Q X Y : ChainComplex V ℤ}

namespace ProjectiveLifting

private theorem exactAt_chain (X : ChainComplex V ℤ) (i : ℤ) :
    X.ExactAt i ↔ (X.sc' (i + 1) i (i - 1)).Exact :=
  X.exactAt_iff' _ _ _ ((ComplexShape.down ℤ).prev_eq' rfl)
    ((ComplexShape.down ℤ).next_eq' (ComplexShape.down_mk _ _ (by omega)))

/-- A component that lifts the prescribed map and sends boundaries to cycles.
The second condition is just what the next correction will need. -/
private structure Component (p : X ⟶ Y) (a : Q ⟶ Y) (i : ℤ) where
  lift : Q.X i ⟶ X.X i
  fac : lift ≫ p.f i = a.f i
  cycle : Q.d (i + 1) i ≫ lift ≫ X.d i (i - 1) = 0

variable {S : ShortComplex (ChainComplex V ℤ)}

/-- Lift the differential error through the acyclic kernel and subtract its lift. -/
private theorem step (hS : S.ShortExact)
    (hK : S.X₁.Acyclic) (a : Q ⟶ S.X₃) (i : ℤ) (hP : Projective (Q.X (i + 1)))
    (old : Component S.g a i) :
    ∃ next : Component S.g a (i + 1),
      next.lift ≫ S.X₂.d (i + 1) i = Q.d (i + 1) i ≫ old.lift := by
  have := hS.mono_f
  have := hS.epi_g
  have hi := (hS.map_of_exact (eval V _ i)).exact
  let ℓ := Projective.factorThru (a.f (i + 1)) (S.g.f (i + 1))
  have hℓ : ℓ ≫ S.g.f (i + 1) = a.f (i + 1) := Projective.factorThru_comp _ _
  let error := ℓ ≫ S.X₂.d (i + 1) i - Q.d (i + 1) i ≫ old.lift
  have herror : error ≫ S.g.f i = 0 := by
    dsimp only [error]
    rw [Preadditive.sub_comp, Category.assoc, ← S.g.comm, ← Category.assoc, hℓ,
      Category.assoc, old.fac, a.comm, sub_self]
  -- The error factors through the kernel and is a cycle there.
  let z : Q.X (i + 1) ⟶ S.X₁.X i := hi.liftFromProjective error herror
  have hz : z ≫ S.f.f i = error := hi.liftFromProjective_comp error herror
  have hcycle : z ≫ S.X₁.d i (i - 1) = 0 := by
    rw [← cancel_mono (S.f.f (i - 1)), Category.assoc, ← S.f.comm, ← Category.assoc, hz,
      zero_comp]
    dsimp only [error]
    rw [Preadditive.sub_comp, Category.assoc, d_comp_d, comp_zero, Category.assoc,
      old.cycle, sub_self]
  -- Exactness at degree i lets us lift this cycle to degree i+1.
  have exactK := (exactAt_chain S.X₁ i).mp (hK i)
  let b : Q.X (i + 1) ⟶ S.X₁.X (i + 1) := exactK.liftFromProjective z hcycle
  have hb : b ≫ S.X₁.d (i + 1) i = z := exactK.liftFromProjective_comp z hcycle
  let f := ℓ - b ≫ S.f.f (i + 1)
  have hf : f ≫ S.X₂.d (i + 1) i = Q.d (i + 1) i ≫ old.lift := by
    dsimp only [f]
    rw [Preadditive.sub_comp, Category.assoc, S.f.comm, ← Category.assoc, hb, hz]
    exact sub_sub_cancel _ _
  refine ⟨⟨f, ?_, ?_⟩, hf⟩
  · have hzero : S.f.f (i + 1) ≫ S.g.f (i + 1) = 0 := by
      rw [← comp_f, S.zero, zero_f]
    dsimp only [f]
    rw [Preadditive.sub_comp, Category.assoc, hzero, comp_zero, sub_zero, hℓ]
  · rw [add_sub_cancel_right, hf, ← Category.assoc, d_comp_d, zero_comp]

/-- Lift a map into the quotient by an acyclic subcomplex. Start one degree
below the lower bound on the source so that the first step also kills the
error in the differential into the degree immediately below the bound. -/
theorem lift (hS : S.ShortExact) (hK : S.X₁.Acyclic) (d : ℤ)
    (hQ : ∀ i, i < d → IsZero (Q.X i)) (hP : ∀ i, Projective (Q.X i))
    (a : Q ⟶ S.X₃) : ∃ f : Q ⟶ S.X₂, f ≫ S.g = a := by
  let start (i : ℤ) (hi : i < d) : Component S.g a i :=
    ⟨0, (hQ i hi).eq_of_src _ _, by simp⟩
  let next (i : ℤ) (_ : d - 1 ≤ i) (g : Component S.g a i) :=
    (step hS hK a i (hP (i + 1)) g).choose
  let components (i : ℤ) : Component S.g a i :=
    Int.inductionOn' (motive := Component S.g a) i (d - 1) (start _ (by omega)) next
      (fun j hj _ => start (j - 1) (by omega))
  have comm (i : ℤ) :
      (components (i + 1)).lift ≫ S.X₂.d (i + 1) i = Q.d (i + 1) i ≫ (components i).lift := by
    by_cases hi : d - 1 ≤ i
    · dsimp only [components]
      rw [Int.inductionOn'_add_one hi]
      exact (step hS hK a i (hP (i + 1)) _).choose_spec
    · exact (hQ (i + 1) (by omega)).eq_of_src _ _
  let f : Q ⟶ S.X₂ :=
    { f := fun i => (components i).lift
      comm' := by
        intro i j hij
        change j + 1 = i at hij
        subst i
        exact comm j }
  refine ⟨f, ?_⟩
  ext i
  exact (components i).fac

/-- Bounded-below degreewise projective complexes lift against all degreewise
epic quasi-isomorphisms, even between unbounded complexes. -/
theorem liftsAgainst_of_projective {d : ℤ} (hQ : ∀ i, i < d → IsZero (Q.X i))
    (hP : ∀ i, Projective (Q.X i)) :
    LiftsAgainst Q (trivialFibrations (𝟭 (ChainComplex V ℤ))) := by
  intro X Y p hp a
  change QuasiIso p ∧ ∀ i, Epi (p.f i) at hp
  have hS : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance
      (epi_of_epi_f p hp.2)
  exact lift hS (hS.acyclic_X₁ hp.1) d hQ hP a

/-! ## Two-term disks test projectivity in each degree -/

variable (i : ℤ) (A : V)

/-- The disk with identity differential from degree `i+1` to degree `i`. -/
abbrev disk : ChainComplex V ℤ :=
  double (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl)

abbrev upper : (disk i A).X (i + 1) ≅ A :=
  doubleXIso₀ (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl)

abbrev lower : (disk i A).X i ≅ A :=
  doubleXIso₁ (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl) (by omega)

theorem disk_d : (disk i A).d (i + 1) i = (upper i A).hom ≫ (lower i A).inv := by
  simpa only [Category.id_comp] using
    double_d (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl) (by omega)

theorem disk_zero (j : ℤ) (hj : j ≠ i) (hj' : j ≠ i + 1) : IsZero ((disk i A).X j) :=
  isZero_double_X _ _ _ hj' hj

theorem disk_acyclic : (disk i A).Acyclic := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [exactAt_chain, ShortComplex.exact_iff_epi]
    · change Epi ((disk i A).d (i + 1) i)
      rw [disk_d]
      infer_instance
    · exact double_d_eq_zero₀ (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl) _ _ (by omega)
  by_cases hj' : j = i + 1
  · subst j
    rw [exactAt_chain, ShortComplex.exact_iff_mono]
    · change Mono ((disk i A).d (i + 1) (i + 1 - 1))
      rw [add_sub_cancel_right, disk_d]
      infer_instance
    · exact double_d_eq_zero₀ (𝟙 A) (ComplexShape.down_mk (i + 1) i rfl) _ _ (by omega)
  exact ExactAt.of_isZero (disk_zero i A j hj hj')

variable {A} {B : V}

def diskComponent (a : Q.X i ⟶ A) (j : ℤ) : Q.X j ⟶ (disk i A).X j :=
  if h : j = i then h.symm ▸ (a ≫ (lower i A).inv)
  else if h : j = i + 1 then h.symm ▸ (Q.d (i + 1) i ≫ a ≫ (upper i A).inv)
  else 0

private theorem diskComponent_low (a : Q.X i ⟶ A) :
    diskComponent i a i = a ≫ (lower i A).inv := by
  simp [diskComponent]

private theorem diskComponent_high (a : Q.X i ⟶ A) :
    diskComponent i a (i + 1) = Q.d (i + 1) i ≫ a ≫ (upper i A).inv := by
  simp [diskComponent]

/-- A component in degree `i` determines a chain map to the disk. -/
def toDisk (a : Q.X i ⟶ A) : Q ⟶ disk i A where
  f := diskComponent i a
  comm' := by
    intro j k hjk
    change k + 1 = j at hjk
    subst j
    by_cases hk : k = i
    · subst k
      rw [diskComponent_high, diskComponent_low, disk_d]
      simp
    by_cases hk' : k = i + 1
    · subst k
      rw [diskComponent_high, ← Category.assoc, d_comp_d, zero_comp]
      have hzero : diskComponent i a (i + 1 + 1) = 0 :=
        (disk_zero i A _ (by omega) (by omega)).eq_of_tgt _ _
      rw [hzero, zero_comp]
    exact (disk_zero i A k hk hk').eq_of_tgt _ _

theorem toDisk_low (a : Q.X i ⟶ A) : (toDisk i a).f i = a ≫ (lower i A).inv :=
  diskComponent_low i a

/-- The disk represents evaluation at the lower degree. -/
def diskEquiv : (Q ⟶ disk i A) ≃ (Q.X i ⟶ A) where
  toFun f := f.f i ≫ (lower i A).hom
  invFun := toDisk i
  left_inv f := by
    have h : (toDisk i (f.f i ≫ (lower i A).hom)).f i = f.f i := by
      rw [toDisk_low]
      simp
    refine to_double_hom_ext ?_ h
    have : Mono ((disk i A).d (i + 1) i) := by
      rw [disk_d]
      infer_instance
    rw [← cancel_mono ((disk i A).d (i + 1) i), Hom.comm, Hom.comm, h]
  right_inv a := by simp [toDisk_low]

/-- Apply an arrow to both degrees of the disk. -/
def diskMap (e : A ⟶ B) : disk i A ⟶ disk i B :=
  toDisk i ((lower i A).hom ≫ e)

theorem diskMap_low (e : A ⟶ B) :
    (diskMap i e).f i = (lower i A).hom ≫ e ≫ (lower i B).inv := by
  rw [diskMap, toDisk_low, Category.assoc]

theorem diskMap_high (e : A ⟶ B) :
    (diskMap i e).f (i + 1) = (upper i A).hom ≫ e ≫ (upper i B).inv := by
  change diskComponent i ((lower i A).hom ≫ e) (i + 1) = _
  rw [diskComponent_high, disk_d]
  simp

theorem diskEquiv_natural (f : Q ⟶ disk i A) (e : A ⟶ B) :
    diskEquiv i (f ≫ diskMap i e) = diskEquiv i f ≫ e := by
  change (f ≫ diskMap i e).f i ≫ (lower i B).hom = (f.f i ≫ (lower i A).hom) ≫ e
  rw [comp_f, diskMap_low]
  simp

theorem diskMap_trivial (e : A ⟶ B) [Epi e] :
    trivialFibrations (𝟭 (ChainComplex V ℤ)) (diskMap i e) := by
  change QuasiIso (diskMap i e) ∧ ∀ j, Epi ((diskMap i e).f j)
  constructor
  · rw [quasiIso_iff]
    exact fun j => (quasiIsoAt_iff_exactAt _ j (disk_acyclic i A j)).mpr (disk_acyclic i B j)
  · intro j
    by_cases hj : j = i
    · subst j
      rw [diskMap_low]
      infer_instance
    by_cases hj' : j = i + 1
    · subst j
      rw [diskMap_high]
      infer_instance
    exact ⟨fun g h _ => (disk_zero i B j hj hj').eq_of_src g h⟩

/-- Lifting against maps of disks forces each component to be projective.
This implication holds for arbitrary unbounded complexes. -/
theorem projective_of_liftsAgainst
    (h : LiftsAgainst Q (trivialFibrations (𝟭 (ChainComplex V ℤ)))) (j : ℤ) :
    Projective (Q.X j) where
  factors {E N} a e _ := by
    obtain ⟨g, hg⟩ := h (diskMap j e) (diskMap_trivial j e) ((diskEquiv j).symm a)
    refine ⟨diskEquiv j g, ?_⟩
    rw [← diskEquiv_natural, hg, Equiv.apply_symm_apply]

/-- The underlying cofibrancy criterion, in particular for connective complexes
by taking `d = 0`. -/
theorem liftsAgainst_iff_projective {d : ℤ} (hQ : ∀ j, j < d → IsZero (Q.X j)) :
    LiftsAgainst Q (trivialFibrations (𝟭 (ChainComplex V ℤ))) ↔ ∀ j, Projective (Q.X j) :=
  ⟨projective_of_liftsAgainst, liftsAgainst_of_projective hQ⟩

end ProjectiveLifting

end GlobalResolutions
