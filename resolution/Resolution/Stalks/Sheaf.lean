module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Stalks
public import Resolution.Stalks.Basic
public import Resolution.Stalks.Modules
import Mathlib.Topology.Sheaves.Sheafify

/-!
# The sheaf of polynomials in the normal variables

The rings `Poly V c` of the polynomials in `c` normal variables with smooth coefficients on the open
subsets `V` of the parameter space `E` form a presheaf `polyPresheaf E c` of commutative rings. If
`c ≥ 1` and `E ≠ 0`, this is not a sheaf. For example, let `φₖ`, `k ∈ ℕ`, be a locally finite family
of nonzero smooth functions on an open set `V`. Then `∑ₖ φₖ(s) y₁ᵏ` is polynomial in the normal
variables near every parameter, but its degree is not bounded on `V`. The sheaf `𝒫` of the
polynomials in the normal variables is the associated sheaf `polySheaf E c`.

The stalks at `s` of the presheaf and of the sheaf are isomorphic to the ring `PolyGerm s c` of the
polynomials whose coefficients are germs of smooth functions at `s` (`polyStalkIso`,
`polySheafStalkIso`). The isomorphisms send the germ of a polynomial over `V` to its image under the
homomorphism `toPolyGerm` (`germ_polyStalkIso_hom`, `germ_polySheafStalkIso_hom`).

A matrix `A` of polynomials over `V` defines a homomorphism from `𝒫ⁿ` to `𝒫ᵐ` on `V`, and
`polySheafStalkMap A s` is the homomorphism between the stalks at `s`. Under the isomorphisms of the
stalks it is given by the matrix over `PolyGerm s c` (`polySheafStalkIso_stalkMap`), and its image
is `polyImageAt A s` (`mem_range_polySheafStalkMap_iff`). Hence a graded complex is exact over the
polynomials on all open subsets of `V` if and only if the corresponding sequence of free modules
over `𝒫` on `V` is exact on all stalks at the terms after `F₀`
(`GradedComplex.polynomialExact_iff_exact_polySheafStalkMap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c l m n : ℕ}

/-! ### The sheaf and its stalks -/

/-- The presheaf of the polynomials in `c` normal variables with smooth coefficients on the open
subsets of the parameter space `E`. -/
def polyPresheaf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ) :
    TopCat.Presheaf CommRingCat (TopCat.of E) where
  obj V := CommRingCat.of (Poly (V.unop : Opens E) c)
  map i := CommRingCat.ofHom (shrink (leOfHom i.unop))
  map_id _ := CommRingCat.hom_ext <| RingHom.ext fun P ↦ fibre_ext fun s ↦ fibre_shrink _ s P
  map_comp i j := CommRingCat.hom_ext <| RingHom.ext fun P ↦
    (shrink_shrink (leOfHom i.unop) (leOfHom j.unop) P).symm

/-- The homomorphism from the stalk at `s` of the presheaf of polynomials to the ring of the
polynomials whose coefficients are germs at `s`. -/
def polyStalkHom (s : E) (c : ℕ) :
    (polyPresheaf E c).stalk (X := TopCat.of E) s ⟶ CommRingCat.of (PolyGerm s c) :=
  Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of E) s).op ⋙ polyPresheaf E c)
    { pt := CommRingCat.of (PolyGerm s c)
      ι :=
        { app U := CommRingCat.ofHom (toPolyGerm (⟨s, U.unop.2⟩ : (U.unop.1 : Opens E)))
          naturality _ V i := CommRingCat.hom_ext <| RingHom.ext fun P ↦
            toPolyGerm_shrink (leOfHom ((OpenNhds.inclusion (X := TopCat.of E) s).op.map i).unop)
              ⟨s, V.unop.2⟩ P } }

theorem germ_polyStalkHom (V : Opens E) (s : E) (hs : s ∈ V) :
    (polyPresheaf E c).germ (X := TopCat.of E) V s hs ≫ polyStalkHom s c =
      CommRingCat.ofHom (toPolyGerm (⟨s, hs⟩ : V)) :=
  Limits.colimit.ι_desc _ _

theorem polyStalkHom_bijective (s : E) (c : ℕ) : Function.Bijective (polyStalkHom s c).hom := by
  have germ {V : Opens E} (hs : s ∈ V) (P : Poly V c) :
      (polyStalkHom s c).hom ((polyPresheaf E c).germ (X := TopCat.of E) V s hs P) =
        toPolyGerm (⟨s, hs⟩ : V) P :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (germ_polyStalkHom V s hs)) P
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
    obtain ⟨V, hs, P, rfl⟩ := (polyPresheaf E c).exists_germ_eq (X := TopCat.of E) t
    obtain ⟨V', le, hs', e⟩ := (toPolyGerm_eq_iff (s := (⟨s, hs⟩ : V)) (P := fun _ : Unit ↦ P)
      (Q := fun _ ↦ 0)).mp fun _ ↦ (germ hs P).symm.trans (ht.trans (map_zero _).symm)
    have restricted := (polyPresheaf E c).germ_res_apply (X := TopCat.of E)
      (homOfLE le : V' ⟶ V) s hs' P
    refine restricted.symm.trans ?_
    have zero : (polyPresheaf E c).map (homOfLE le : V' ⟶ V).op P = 0 :=
      (e ()).trans (map_zero _)
    rw [zero, map_zero]
  · intro p
    obtain ⟨V, -, hs, P, hP⟩ := exists_toPolyGerm_eq (⟨s, trivial⟩ : (⊤ : Opens E))
      fun _ : Unit ↦ p
    exact ⟨(polyPresheaf E c).germ (X := TopCat.of E) V s hs (P ()), (germ hs _).trans (hP ())⟩

/-- The stalk at `s` of the presheaf of polynomials is the ring of the polynomials whose
coefficients are germs of smooth functions at `s`. -/
def polyStalkIso (s : E) (c : ℕ) :
    (polyPresheaf E c).stalk (X := TopCat.of E) s ≅ CommRingCat.of (PolyGerm s c) :=
  (RingEquiv.ofBijective (polyStalkHom s c).hom (polyStalkHom_bijective s c)).toCommRingCatIso

/-- The isomorphism `polyStalkIso` sends the germ of a polynomial over `V` to the polynomial of the
germs of its coefficients. -/
theorem germ_polyStalkIso_hom (V : Opens E) (s : E) (hs : s ∈ V) :
    (polyPresheaf E c).germ (X := TopCat.of E) V s hs ≫ (polyStalkIso s c).hom =
      CommRingCat.ofHom (toPolyGerm (⟨s, hs⟩ : V)) :=
  germ_polyStalkHom V s hs

/-- The sheaf `𝒫` of the polynomials in `c` normal variables with smooth coefficients on the
parameter space `E`: the sheaf associated with the presheaf `polyPresheaf E c`. -/
def polySheaf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ) :
    TopCat.Sheaf CommRingCat (TopCat.of E) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of E)) CommRingCat).obj (polyPresheaf E c)

/-- The morphism from the presheaf of polynomials to the associated sheaf. -/
def toPolySheaf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ) :
    polyPresheaf E c ⟶ (polySheaf E c).obj :=
  toSheafify (Opens.grothendieckTopology (TopCat.of E)) (polyPresheaf E c)

private theorem isIso_stalk_toPolySheaf (s : E) (c : ℕ) :
    IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat (X := TopCat.of E) s).map (toPolySheaf E c)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := TopCat.of E) s CommRingCat
    (polyPresheaf E c)

/-- The stalk at `s` of the sheaf `𝒫` of the polynomials in `c` normal variables. -/
abbrev polySheafStalk (s : E) (c : ℕ) : CommRingCat :=
  TopCat.Presheaf.stalk (X := TopCat.of E) (polySheaf E c).obj s

/-- **The stalks of the sheaf of polynomials.** The stalk at `s` of the sheaf `𝒫` of the polynomials
in the normal variables with smooth coefficients is the ring of the polynomials whose coefficients
are germs of smooth functions at `s`. -/
def polySheafStalkIso (s : E) (c : ℕ) : polySheafStalk s c ≅ CommRingCat.of (PolyGerm s c) :=
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat (X := TopCat.of E) s).map
    (toPolySheaf E c)) := by exact isIso_stalk_toPolySheaf s c
  (asIso ((TopCat.Presheaf.stalkFunctor CommRingCat (X := TopCat.of E) s).map
    (toPolySheaf E c))).symm ≪≫ polyStalkIso s c

/-- The isomorphism `polySheafStalkIso` sends the germ of the section of the sheaf that is defined
by a polynomial over `V` to the polynomial of the germs of its coefficients. -/
theorem germ_polySheafStalkIso_hom (V : Opens E) (s : E) (hs : s ∈ V) :
    (toPolySheaf E c).app (op V) ≫
      TopCat.Presheaf.germ (X := TopCat.of E) (polySheaf E c).obj V s hs ≫
        (polySheafStalkIso s c).hom = CommRingCat.ofHom (toPolyGerm (⟨s, hs⟩ : V)) := by
  have := isIso_stalk_toPolySheaf s c
  have germ := TopCat.Presheaf.stalkFunctor_map_germ (X := TopCat.of E) V s hs (toPolySheaf E c)
  rw [← Category.assoc, ← germ]
  change (_ ≫ _) ≫ inv _ ≫ (polyStalkIso s c).hom = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact germ_polyStalkIso_hom V s hs

/-! ### Homomorphisms of free modules over the sheaf -/

/-- A matrix `A` of polynomials over `V` defines a homomorphism from `𝒫ⁿ` to `𝒫ᵐ` on `V`, where `𝒫`
is the sheaf of polynomials. This is the homomorphism between the stalks at the point `s` of `V`. -/
def polySheafStalkMap (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) :
    (Fin n → polySheafStalk (s : E) c) →ₗ[polySheafStalk (s : E) c]
      (Fin m → polySheafStalk (s : E) c) :=
  matrixStalkMap (X := TopCat.of E) (𝓡 := (polySheaf E c).obj)
    (A.map ((toPolySheaf E c).app (op V)).hom) s

private theorem polySheafStalkIso_germ (s : V) (P : Poly V c) :
    (polySheafStalkIso (s : E) c).hom (TopCat.Presheaf.germ (X := TopCat.of E) (polySheaf E c).obj V
      (s : E) s.2 ((toPolySheaf E c).app (op V) P)) = toPolyGerm s P :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (germ_polySheafStalkIso_hom V (s : E) s.2)) P

/-- Under the isomorphisms of the stalks with the ring `PolyGerm s c`, the homomorphism between the
stalks that is defined by the matrix `A` is given by the matrix of the germs of the coefficients. -/
theorem polySheafStalkIso_stalkMap (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V)
    (v : Fin n → polySheafStalk (s : E) c) :
    (fun a ↦ (polySheafStalkIso (s : E) c).hom (polySheafStalkMap A s v a)) =
      A.map (toPolyGerm s) *ᵥ fun b ↦ (polySheafStalkIso (s : E) c).hom (v b) := by
  funext a
  refine (RingHom.map_mulVec (polySheafStalkIso (s : E) c).hom.hom _ v a).trans ?_
  refine congrFun (congrArg (· *ᵥ _) (Matrix.ext fun a b ↦ ?_)) a
  exact polySheafStalkIso_germ s (A a b)

/-- The isomorphism of the stalks at `s` for the free modules of rank `n`. -/
private def polySheafStalkEquiv (s : E) (c n : ℕ) :
    (Fin n → polySheafStalk s c) ≃+ (Fin n → PolyGerm s c) :=
  AddEquiv.piCongrRight fun _ ↦ (polySheafStalkIso s c).commRingCatIsoToRingEquiv.toAddEquiv

/-- **The stalk of the sheaf image.** Under the isomorphisms of the stalks with the ring
`PolyGerm s c`, the image of the homomorphism between the stalks that is defined by the matrix `A`
is `polyImageAt A s`. -/
theorem mem_range_polySheafStalkMap_iff {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V}
    {v : Fin m → polySheafStalk (s : E) c} :
    v ∈ LinearMap.range (polySheafStalkMap A s) ↔
      (fun a ↦ (polySheafStalkIso (s : E) c).hom (v a)) ∈ polyImageAt A s := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (polySheafStalkIso_stalkMap A s w).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (polySheafStalkEquiv (s : E) c n).surjective w
    exact ⟨w, (polySheafStalkEquiv (s : E) c m).injective
      ((polySheafStalkIso_stalkMap A s w).trans hw)⟩

/-- Two consecutive homomorphisms of free modules over the sheaf of polynomials are exact on the
stalks at `s` if and only if their matrices are exact over the ring `PolyGerm s c`. -/
theorem exact_polySheafStalkMap_iff {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} :
    Function.Exact (polySheafStalkMap B s) (polySheafStalkMap A s) ↔
      Function.Exact (B.map (toPolyGerm s)).mulVec (A.map (toPolyGerm s)).mulVec := by
  refine (Function.Exact.iff_of_ladder_addEquiv
    (f₁₂ := (polySheafStalkMap B s).toAddMonoidHom) (f₂₃ := (polySheafStalkMap A s).toAddMonoidHom)
    (g₁₂ := (B.map (toPolyGerm s)).mulVecLin.toAddMonoidHom)
    (g₂₃ := (A.map (toPolyGerm s)).mulVecLin.toAddMonoidHom)
    (e₁ := polySheafStalkEquiv (s : E) c n) (e₂ := polySheafStalkEquiv (s : E) c m)
    (e₃ := polySheafStalkEquiv (s : E) c l) ?_ ?_).symm
  · exact AddMonoidHom.ext fun v ↦ (polySheafStalkIso_stalkMap B s v).symm
  · exact AddMonoidHom.ext fun v ↦ (polySheafStalkIso_stalkMap A s v).symm

/-- **Exact complexes of sheaves of modules over the sheaf of polynomials.** The matrices of a
graded complex define a sequence of homomorphisms of free modules over the sheaf `𝒫` on `V`. This
sequence is exact on the stalks at all points of `V`, at all terms after `F₀`, if and only if the
complex is exact over the polynomials on all open subsets of `V`. -/
theorem GradedComplex.polynomialExact_iff_exact_polySheafStalkMap [FiniteDimensional ℝ E]
    {K : GradedComplex V c} :
    K.PolynomialExact ↔ ∀ (i : ℕ) (s : V),
      Function.Exact (polySheafStalkMap (K.d (i + 1)) s) (polySheafStalkMap (K.d i) s) := by
  rw [polynomialExact_iff_stalkExact]
  exact ⟨fun h i s ↦ exact_polySheafStalkMap_iff.mpr (h s i),
    fun h s i ↦ exact_polySheafStalkMap_iff.mp (h i s)⟩

end Resolution
