module

public import HolFol.Comparison
public import HolFol.Concentrated

/-!
# The pullback of an `L∞`-algebroid along a strict morphism

Let `F : 𝓧 → 𝓨` be an `L∞`-morphism of `L∞`-algebroids over a dg algebra `𝓐` with the first Taylor
coefficient `F₁`, and let `e : 𝓥 → 𝓨` be a strict morphism. Let `Ψ` be a lift of the higher Taylor
coefficients of `F` along `e`: a multilinear map of degree zero from the words of `𝓧` to `𝓥` which
vanishes on the words of length at most one, with `e (Ψ c) = F c - F₁ (letter c)`. The pullback

`𝓧 ×_𝓨 𝓥 = {(x, v) | e v = F₁ x}`, with the differential `d (x, v) = (d x, d v)`,

is a dg module over `𝓐`. Let `π` and `v` be its projections to `𝓧` and to `𝓥`. We prove that the
pullback has the structure of an `L∞`-algebroid with this differential for which `π` is a strict
morphism and

`Φ c = v (letter c) + Ψ (π c)`

is an `L∞`-morphism to `𝓥`. This morphism satisfies `e ∘ Φ = F ∘ π`. The brackets are

`q c = (q (π c), q (expo Φ c) - Ψ (coder q (π c)))`,

and the anchors are those of `𝓧` at the words `π c`. If `F` is a strict morphism, one can take
`Ψ = 0`, and this is the pullback of two strict morphisms. If `𝓥` consists of paths in `𝓨` and `e`
is the value at the start of a path, then the pullback is the mapping path object of `F`: its
elements are the pairs of an element `x` of `𝓧` and a path which starts at `F₁ x`.

* `HolFol.pullbackSub`, `HolFol.DGModule.pullback`: the pullback of modules and of dg modules;
* `HolFol.pullbackFst`, `HolFol.pullbackSnd`: its projections. The projection to `𝓧` is surjective
  if `e` is surjective (`HolFol.pullbackFst_surjective`), and its kernel is acyclic if the kernel of
  `e` is acyclic (`HolFol.exists_d_eq_of_pullbackFst_eq_zero`);
* `HolFol.PreLInfAlgebroid.apply_coder_smul_ι_mul`,
  `HolFol.PreLInfAlgebroid.q_expo_smul_ι_mul`: the Leibniz rules for a multilinear map after the
  coderivation of the brackets, and for the brackets after a map of coalgebras. The terms with the
  anchor are written with `HolFol.anchorSum`;
* `HolFol.LInfHom.linearPart`: the first Taylor coefficient of an `L∞`-morphism as a linear map over
  the graded algebra;
* `HolFol.LInfAlgebroid.exists_pullback`: the theorem on the pullback.

The last part contains three facts on morphisms and complexes:

* `HolFol.IsStrictHom.of_letter`: an `L∞`-morphism without higher Taylor coefficients is a strict
  morphism;
* `HolFol.IsQuasiIso.comp`: the composition of two quasi-isomorphisms is a quasi-isomorphism;
* `HolFol.exists_isAcyclicKernel_of_map_d`: a criterion for the kernel of a map of dg modules over
  an algebra in degree zero to be acyclic.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

/-! ### The pullback of dg modules -/

section Module

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {X : Type*} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
variable {Y : Type*} [AddCommGroup Y] [Module k Y] [Module A Y]

/-- The pullback `X ×_Y V` of two linear maps `f : X → Y` and `e : V → Y`. Its elements are the
pairs `(x, v)` with `e v = f x`. -/
def pullbackSub (f : X →ₗ[A] Y) (e : V →ₗ[A] Y) : Submodule A (X × V) :=
  LinearMap.eqLocus (e ∘ₗ LinearMap.snd A X V) (f ∘ₗ LinearMap.fst A X V)

variable (f : X →ₗ[A] Y) (e : V →ₗ[A] Y)

/-- The projection of the pullback `X ×_Y V` to `X`. -/
def pullbackFst : pullbackSub f e →ₗ[A] X := LinearMap.fst A X V ∘ₗ (pullbackSub f e).subtype

/-- The projection of the pullback `X ×_Y V` to `V`. -/
def pullbackSnd : pullbackSub f e →ₗ[A] V := LinearMap.snd A X V ∘ₗ (pullbackSub f e).subtype

variable {f e}

omit [Module k X] [IsScalarTower k A X] [Module k V] [IsScalarTower k A V] [Module k Y] in
theorem mem_pullbackSub {z : X × V} : z ∈ pullbackSub f e ↔ e z.2 = f z.1 := Iff.rfl

theorem pullbackFst_apply (z : pullbackSub f e) : pullbackFst f e z = z.1.1 := rfl

theorem pullbackSnd_apply (z : pullbackSub f e) : pullbackSnd f e z = z.1.2 := rfl

/-- The square of the pullback commutes. -/
theorem apply_pullbackSnd (z : pullbackSub f e) : e (pullbackSnd f e z) = f (pullbackFst f e z) :=
  z.2

/-- An element of the pullback is determined by its two components. -/
theorem pullback_ext {z z' : pullbackSub f e} (h₁ : pullbackFst f e z = pullbackFst f e z')
    (h₂ : pullbackSnd f e z = pullbackSnd f e z') : z = z' := Subtype.ext (Prod.ext h₁ h₂)

/-- If `e` is surjective, then the projection of the pullback to `X` is surjective. -/
theorem pullbackFst_surjective (he : Function.Surjective e) :
    Function.Surjective (pullbackFst f e) := fun x ↦
  let ⟨v, hv⟩ := he (f x)
  ⟨⟨(x, v), hv⟩, rfl⟩

/-- The pullback `𝓧 ×_𝓨 𝓥` of two maps of dg modules `f : 𝓧 → 𝓨` and `e : 𝓥 → 𝓨`. The degrees and
the differential are those of the two components, `d (x, v) = (d x, d v)`. -/
noncomputable def DGModule.pullback (𝓧 : DGModule 𝓐 X) (𝓥 : DGModule 𝓐 V) (𝓨 : DGModule 𝓐 Y)
    (hf : ∀ i, ∀ x ∈ 𝓧.gr i, f x ∈ 𝓨.gr i) (hfd : ∀ x, f (𝓧.d x) = 𝓨.d (f x))
    (he : ∀ i, ∀ v ∈ 𝓥.gr i, e v ∈ 𝓨.gr i) (hed : ∀ v, e (𝓥.d v) = 𝓨.d (e v)) :
    DGModule 𝓐 (pullbackSub f e) where
  gr i := ((𝓧.gr i).prod (𝓥.gr i)).comap ((pullbackSub f e).subtype.restrictScalars k)
  decomposition :=
    letI := prodDecomposition 𝓧.gr 𝓥.gr
    decompositionComap (fun i ↦ (𝓧.gr i).prod (𝓥.gr i))
      (j := (pullbackSub f e).subtype.restrictScalars k) Subtype.val_injective fun i z ↦
        ⟨⟨(decompose 𝓧.gr z.1.1 i, decompose 𝓥.gr z.1.2 i), by
          rw [mem_pullbackSub, map_decompose_of_homog (𝒴 := 𝓨.gr) he,
            map_decompose_of_homog (𝒴 := 𝓨.gr) hf, mem_pullbackSub.1 z.2]⟩,
          Prod.ext
            (map_decompose_of_homog (𝒳 := fun i ↦ (𝓧.gr i).prod (𝓥.gr i)) (𝒴 := 𝓧.gr)
              (f := LinearMap.fst k X V) (fun _ _ h ↦ h.1) z.1 i).symm
            (map_decompose_of_homog (𝒳 := fun i ↦ (𝓧.gr i).prod (𝓥.gr i)) (𝒴 := 𝓥.gr)
              (f := LinearMap.snd k X V) (fun _ _ h ↦ h.2) z.1 i).symm⟩
  smul_mem ha hz := ⟨𝓧.smul_mem ha hz.1, 𝓥.smul_mem ha hz.2⟩
  d :=
    { toFun z := ⟨(𝓧.d z.1.1, 𝓥.d z.1.2), by
        rw [mem_pullbackSub, hed, hfd, mem_pullbackSub.1 z.2]⟩
      map_add' _ _ := pullback_ext (map_add 𝓧.d _ _) (map_add 𝓥.d _ _)
      map_smul' _ _ := pullback_ext (map_smul 𝓧.d _ _) (map_smul 𝓥.d _ _) }
  d_mem hz := ⟨𝓧.d_mem hz.1, 𝓥.d_mem hz.2⟩
  d_smul ha z := pullback_ext (𝓧.d_smul ha z.1.1) (𝓥.d_smul ha z.1.2)
  d_d z := pullback_ext (𝓧.d_d z.1.1) (𝓥.d_d z.1.2)

section Projections

variable {𝓧 : DGModule 𝓐 X} {𝓥 : DGModule 𝓐 V} {𝓨 : DGModule 𝓐 Y}
  {hf : ∀ i, ∀ x ∈ 𝓧.gr i, f x ∈ 𝓨.gr i} {hfd : ∀ x, f (𝓧.d x) = 𝓨.d (f x)}
  {he : ∀ i, ∀ v ∈ 𝓥.gr i, e v ∈ 𝓨.gr i} {hed : ∀ v, e (𝓥.d v) = 𝓨.d (e v)}

theorem DGModule.mem_pullback_gr {i : ℤ} {z : pullbackSub f e} :
    z ∈ (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).gr i ↔
      pullbackFst f e z ∈ 𝓧.gr i ∧ pullbackSnd f e z ∈ 𝓥.gr i := Iff.rfl

/-- The projection to `𝓧` has degree zero. -/
theorem pullbackFst_mem (i : ℤ) (z : pullbackSub f e)
    (hz : z ∈ (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).gr i) :
    (pullbackFst f e).restrictScalars k z ∈ 𝓧.gr i := hz.1

/-- The projection to `𝓥` has degree zero. -/
theorem pullbackSnd_mem (i : ℤ) (z : pullbackSub f e)
    (hz : z ∈ (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).gr i) :
    (pullbackSnd f e).restrictScalars k z ∈ 𝓥.gr i := hz.2

/-- The projection to `𝓧` commutes with the differentials. -/
theorem pullbackFst_d (z : pullbackSub f e) :
    pullbackFst f e ((DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).d z) = 𝓧.d (pullbackFst f e z) := rfl

/-- The projection to `𝓥` commutes with the differentials. -/
theorem pullbackSnd_d (z : pullbackSub f e) :
    pullbackSnd f e ((DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).d z) = 𝓥.d (pullbackSnd f e z) := rfl

/-- Suppose that each cycle of degree `m` in the kernel of `e` is the boundary of an element of
degree `m - 1` in the kernel of `e`. Then the projection of the pullback to `𝓧` has the same
property. -/
theorem exists_d_eq_of_pullbackFst_eq_zero {m : ℤ}
    (exact : ∀ v ∈ 𝓥.gr m, e v = 0 → 𝓥.d v = 0 → ∃ w ∈ 𝓥.gr (m - 1), e w = 0 ∧ 𝓥.d w = v)
    {z : pullbackSub f e} (hz : z ∈ (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).gr m)
    (hz₀ : pullbackFst f e z = 0) (hdz : (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).d z = 0) :
    ∃ w ∈ (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).gr (m - 1), pullbackFst f e w = 0 ∧
      (DGModule.pullback 𝓧 𝓥 𝓨 hf hfd he hed).d w = z := by
  obtain ⟨w, hw, hew, hdw⟩ := exact (pullbackSnd f e z) hz.2
    (by rw [apply_pullbackSnd, hz₀, map_zero]) (congrArg (pullbackSnd f e) hdz)
  exact ⟨⟨(0, w), by rw [mem_pullbackSub, hew, map_zero]⟩, ⟨zero_mem _, hw⟩, rfl,
    pullback_ext ((map_zero 𝓧.d).trans hz₀.symm) hdw⟩

end Projections

end Module

/-! ### The Leibniz rules of compositions -/

section Sums

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W]
variable {M : Type*} [AddCommGroup M] [Module k M]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

section

variable {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲] {ℳ : ℤ → Submodule k M} [Decomposition ℳ]

/-- The sum of `(-1) ^ (j |c'|) Q c' • g c''` over the terms `c' ⊗ c''` of the coproduct of `c`. The
terms with the anchors in the Leibniz rule for a composition have this form. -/
noncomputable def anchorSum (Q : GSym 𝒲 →ₗ[k] A) (j : ℤ) (g : GSym 𝒲 →ₗ[k] N) : GSym 𝒲 →ₗ[k] N :=
  ins (Q ∘ₗ sg (GSym.gr 𝒲) j) ((Algebra.lsmul k k N).toLinearMap.compl₂ g)

/-- Let `g c = ε c • y + g' c`, where `ε` is the counit. By the counit law the first summand
contributes only the term `(-1) ^ (j |c|) Q c • y` to the sum for `g`. -/
theorem anchorSum_counit_add (Q : GSym 𝒲 →ₗ[k] A) (j : ℤ) {g g' : GSym 𝒲 →ₗ[k] N} {y : N}
    (hg : ∀ c, g c = counit 𝒲 c • y + g' c) (c : GSym 𝒲) :
    anchorSum Q j g c = Q (sg (GSym.gr 𝒲) j c) • y + anchorSum Q j g' c := by
  let L : A →ₗ[k] N →ₗ[k] N := (Algebra.lsmul k k N).toLinearMap
  have h : TensorProduct.lift (L.compl₂ g ∘ₗ Q ∘ₗ sg (GSym.gr 𝒲) j) =
      L.flip y ∘ₗ Q ∘ₗ sg (GSym.gr 𝒲) j ∘ₗ (TensorProduct.rid k _).toLinearMap ∘ₗ
        LinearMap.lTensor (GSym 𝒲) (counit 𝒲) +
          TensorProduct.lift (L.compl₂ g' ∘ₗ Q ∘ₗ sg (GSym.gr 𝒲) j) :=
    TensorProduct.ext' fun u v ↦ by
      change Q (sg (GSym.gr 𝒲) j u) • g v = Q (sg (GSym.gr 𝒲) j (TensorProduct.rid k _
        (u ⊗ₜ[k] counit 𝒲 v))) • y + Q (sg (GSym.gr 𝒲) j u) • g' v
      rw [hg, TensorProduct.rid_tmul, map_smul, map_smul, smul_assoc, smul_add, smul_comm]
  refine (LinearMap.congr_fun h (comul c)).trans ?_
  change Q (sg (GSym.gr 𝒲) j (TensorProduct.rid k _ (LinearMap.lTensor (GSym 𝒲) (counit 𝒲)
    (comul c)))) • y + _ = _
  rw [rid_comul]
  rfl

/-- The sum for the image of a word under the map of words of a linear map of degree zero. -/
theorem anchorSum_map {p : W →ₗ[k] M} (hp : ∀ i, ∀ x ∈ 𝒲 i, p x ∈ ℳ i) (Q : GSym ℳ →ₗ[k] A)
    (j : ℤ) (g : GSym ℳ →ₗ[k] N) (c : GSym 𝒲) :
    anchorSum Q j g (GSym.map p hp c) = anchorSum (Q ∘ₗ (GSym.map p hp).toLinearMap) j
      (g ∘ₗ (GSym.map p hp).toLinearMap) c :=
  (ins_map p hp .id .id (fun u ↦ congrArg Q (map_sg p hp j u)) (fun _ _ ↦ rfl) c).symm

end

variable [Module A W] [Module A M] [IsScalarTower k A M]
variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {i j : ℤ} {a : A} {x : W}

/-- **The Leibniz rule after a coderivation.** Let `Ψ` be a multilinear map of degree zero on the
words of `𝓦`, and let `D` be the coderivation of the brackets of `s`. For homogeneous `a` and `x`
the value of `Ψ ∘ D` at `(a x) c` is the product of `(-1) ^ |a| a` with its value at `x c`, plus the
sum of the terms `± Q a c' • Ψ (x c'')` over the coproduct of `c`, where `Q` is the anchor of
`s`. -/
theorem PreLInfAlgebroid.apply_coder_smul_ι_mul (s : PreLInfAlgebroid 𝓦) {Ψ : GSym 𝓦.gr →ₗ[k] N}
    (hΨ : IsLin 𝓦 0 Ψ) (ha : a ∈ 𝓐.gr i) (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    Ψ (coder s.q (ι 𝓦.gr (a • x) * c)) = i.negOnePow • a • Ψ (coder s.q (ι 𝓦.gr x * c)) +
      anchorSum (s.Q a) j (GSym.curry Ψ x) c := by
  have h : TensorProduct.lift (GSym.curry Ψ ∘ₗ GSym.curry s.q (a • x)) =
      i.negOnePow • a • TensorProduct.lift (GSym.curry Ψ ∘ₗ GSym.curry s.q x) +
        TensorProduct.lift ((Algebra.lsmul k k N).toLinearMap.compl₂ (GSym.curry Ψ x) ∘ₗ s.Q a ∘ₗ
          sg (GSym.gr 𝓦.gr) j) :=
    TensorProduct.ext' fun u v ↦ by
      change Ψ (ι 𝓦.gr (s.q (ι 𝓦.gr (a • x) * u)) * v) =
        i.negOnePow • a • Ψ (ι 𝓦.gr (s.q (ι 𝓦.gr x * u)) * v) +
          s.Q a (sg (GSym.gr 𝓦.gr) j u) • Ψ (ι 𝓦.gr x * v)
      rw [s.leibniz ha hx, map_add, add_mul, map_add, map_units_smul, smul_mul_assoc,
        map_units_smul, hΨ.map_smul_mul, hΨ.map_smul_mul]
  have h' := LinearMap.congr_fun h (comul c)
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ← apply_coder_eq_lift,
    ← apply_coder_eq_lift] at h'
  rw [coder_ι_mul s.isHomog_q (𝓦.smul_mem ha hx), coder_ι_mul s.isHomog_q hx, map_add, map_add,
    map_units_smul, map_units_smul, hΨ.map_smul_mul, h', smul_add, smul_add, smul_comm a,
    negOnePow_smul_smul, one_mul, one_mul]
  change _ + anchorSum (s.Q a) j (GSym.curry Ψ x) c + _ = _
  abel

variable [Algebra ℚ k]

/-- **The Leibniz rule after a map of coalgebras.** Let `Φ` be a multilinear map of degree zero from
the words of `𝓦` to `𝓜` with `Φ 1 = 0`, and let `Q c` be the anchor of `t` for the element `a` and
the word `expo Φ c`. For homogeneous `a` and `x` the value of `q ∘ expo Φ` at `(a x) c` is the
product of `(-1) ^ |a| a` with its value at `x c`, plus the sum of the terms `± Q c' • Φ (x c'')`
over the coproduct of `c`. -/
theorem PreLInfAlgebroid.q_expo_smul_ι_mul (t : PreLInfAlgebroid 𝓜) {Φ : GSym 𝓦.gr →ₗ[k] M}
    (hΦ : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 Φ) (hΦ1 : Φ 1 = 0) (hΦ' : IsLin 𝓦 0 Φ)
    {Q : GSym 𝓦.gr →ₗ[k] A} (hQ : ∀ c, Q c = t.Q a (expo Φ c)) (ha : a ∈ 𝓐.gr i)
    (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    t.q (expo Φ (ι 𝓦.gr (a • x) * c)) = i.negOnePow • a • t.q (expo Φ (ι 𝓦.gr x * c)) +
      anchorSum Q j (GSym.curry Φ x) c := by
  -- the brackets of `t` as sums over the coproduct
  let B : M →ₗ[k] GSym 𝓦.gr →ₗ[k] M := ((mulι (𝒲 := 𝓜.gr)).compl₂ (expo Φ)).compr₂ t.q
  have h₁ (y : W) : t.q (expo Φ (ι 𝓦.gr y * c)) =
      TensorProduct.lift (B ∘ₗ GSym.curry Φ y) (comul c) := by
    rw [expo_ι_mul hΦ hΦ1]
    exact LinearMap.congr_fun
      (f := t.q ∘ₗ TensorProduct.lift ((mulι (𝒲 := 𝓜.gr)).compl₂ (expo Φ) ∘ₗ GSym.curry Φ y))
      (g := TensorProduct.lift (B ∘ₗ GSym.curry Φ y)) (TensorProduct.ext' fun _ _ ↦ rfl) (comul c)
  -- the terms with the anchor
  let T : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] M :=
    B ∘ₗ GSym.curry Φ (a • x) - i.negOnePow • a • (B ∘ₗ GSym.curry Φ x)
  have h₂ : TensorProduct.lift (B ∘ₗ GSym.curry Φ (a • x)) =
      i.negOnePow • a • TensorProduct.lift (B ∘ₗ GSym.curry Φ x) + TensorProduct.lift T :=
    TensorProduct.ext' fun u v ↦ by
      simp only [T, TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply]
      abel
  have h₃ : anchorSum Q j (GSym.curry Φ x) c = TensorProduct.lift T (comul c) := by
    refine comul_comm c T ((Algebra.lsmul k k M).toLinearMap.compl₂ (GSym.curry Φ x) ∘ₗ Q ∘ₗ
      sg (GSym.gr 𝓦.gr) j) fun l m u hu v hv ↦ ?_
    have hy : Φ (ι 𝓦.gr x * v) ∈ 𝓜.gr (j + m) := by
      simpa only [add_zero] using hΦ _ _ (ι_mul_mem_gr hx hv)
    have hE : expo (ℳ := 𝓜.gr) Φ u ∈ GSym.gr 𝓜.gr l := by
      simpa only [add_zero] using isHomog_expo hΦ hΦ1 _ _ hu
    have e : T v u = t.Q a (sg (GSym.gr 𝓜.gr) (j + m) (expo Φ u)) • Φ (ι 𝓦.gr x * v) := by
      change t.q (ι 𝓜.gr (Φ (ι 𝓦.gr (a • x) * v)) * expo Φ u) -
        i.negOnePow • a • t.q (ι 𝓜.gr (Φ (ι 𝓦.gr x * v)) * expo Φ u) = _
      rw [hΦ'.map_smul_mul, t.leibniz ha hy]
      abel
    change Q (sg (GSym.gr 𝓦.gr) j u) • Φ (ι 𝓦.gr x * v) = _
    rw [e, sg_apply hu, sg_apply hE, map_units_smul, map_units_smul, hQ, smul_assoc, smul_assoc,
      negOnePow_smul_smul]
    congr 1
    sign
  rw [h₁, h₁, h₂, h₃, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]

end Sums

/-! ### The pullback of `L∞`-algebroids -/

section Algebroid

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {X : Type*} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
variable {Y : Type*} [AddCommGroup Y] [Module k Y] [Module A Y] [IsScalarTower k A Y]

variable [Algebra ℚ k]

section Linear

omit [IsScalarTower k A X] [IsScalarTower k A Y]

/-- The first Taylor coefficient of an `L∞`-morphism, as a linear map over the graded algebra. -/
noncomputable def LInfHom.linearPart {𝓧 : GrModule 𝓐 X} {𝓨 : GrModule 𝓐 Y} {s : PreLInfAlgebroid 𝓧}
    {t : PreLInfAlgebroid 𝓨} (F : LInfHom s t) : X →ₗ[A] Y where
  toFun x := F.F (ι 𝓧.gr x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    have h := F.isLin_F.map_smul_mul a x 1
    rwa [mul_one, mul_one] at h

theorem LInfHom.linearPart_apply {𝓧 : GrModule 𝓐 X} {𝓨 : GrModule 𝓐 Y} {s : PreLInfAlgebroid 𝓧}
    {t : PreLInfAlgebroid 𝓨} (F : LInfHom s t) (x : X) : F.linearPart x = F.F (ι 𝓧.gr x) := rfl

/-- The first Taylor coefficient has degree zero. -/
theorem LInfHom.linearPart_mem {𝓧 : GrModule 𝓐 X} {𝓨 : GrModule 𝓐 Y} {s : PreLInfAlgebroid 𝓧}
    {t : PreLInfAlgebroid 𝓨} (F : LInfHom s t) (i : ℤ) (x : X) (hx : x ∈ 𝓧.gr i) :
    F.linearPart x ∈ 𝓨.gr i := by
  have h := F.isHomog_F i _ (ι_mem_gr hx)
  rwa [add_zero] at h

/-- The first Taylor coefficient commutes with the differentials. -/
theorem LInfHom.linearPart_d {𝓧 : DGModule 𝓐 X} {𝓨 : DGModule 𝓐 Y} {s : LInfAlgebroid 𝓧.toGrModule}
    (hs : ∀ x, s.q (ι 𝓧.gr x) = 𝓧.d x) {t : LInfAlgebroid 𝓨.toGrModule}
    (ht : ∀ x, t.q (ι 𝓨.gr x) = 𝓨.d x) (F : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid)
    (x : X) : F.linearPart (𝓧.d x) = 𝓨.d (F.linearPart x) :=
  F.map_d_letter hs ht x

end Linear

/-- **The pullback of an `L∞`-algebroid along a strict morphism.** Let `F : 𝓧 → 𝓨` be an
`L∞`-morphism with the first Taylor coefficient `F₁`, and let `e : 𝓥 → 𝓨` be a strict morphism. Let
`Ψ` be a multilinear map of degree zero on the words of `𝓧` with values in `𝓥` which vanishes on the
words of length at most one and satisfies `e (Ψ c) = F c - F₁ (letter c)`. Then the dg module
`𝓧 ×_𝓨 𝓥` of the pairs `(x, v)` with `e v = F₁ x` has the structure of an `L∞`-algebroid with the
following properties: the unary bracket is the differential `d (x, v) = (d x, d v)`, the projection
`π` to `𝓧` is a strict morphism, and there is an `L∞`-morphism `Φ` to `𝓥` with
`Φ c = v (letter c) + Ψ (π c)`, where `v` is the projection to `𝓥`. This morphism satisfies
`e ∘ Φ = F ∘ π`. -/
theorem LInfAlgebroid.exists_pullback {𝓧 : DGModule 𝓐 X} {𝓥 : DGModule 𝓐 V} {𝓨 : DGModule 𝓐 Y}
    {sX : LInfAlgebroid 𝓧.toGrModule} (hsX : ∀ x, sX.q (ι 𝓧.gr x) = 𝓧.d x)
    {sV : LInfAlgebroid 𝓥.toGrModule} (hsV : ∀ v, sV.q (ι 𝓥.gr v) = 𝓥.d v)
    {sY : LInfAlgebroid 𝓨.toGrModule} (hsY : ∀ y, sY.q (ι 𝓨.gr y) = 𝓨.d y)
    (F : LInfHom sX.toPreLInfAlgebroid sY.toPreLInfAlgebroid) {e : V →ₗ[A] Y}
    (he : IsStrictHom sV.toPreLInfAlgebroid sY.toPreLInfAlgebroid e) {Ψ : GSym 𝓧.gr →ₗ[k] V}
    (hΨ1 : Ψ 1 = 0) (hΨ : IsHomog (GSym.gr 𝓧.gr) 𝓥.gr 0 Ψ) (hΨ' : IsLin 𝓧.toGrModule 0 Ψ)
    (hΨι : ∀ x, Ψ (ι 𝓧.gr x) = 0)
    (heΨ : ∀ c, e (Ψ c) = F.F c - F.F (ι 𝓧.gr (letter 𝓧.gr c))) :
    ∃ s : LInfAlgebroid (DGModule.pullback 𝓧 𝓥 𝓨 F.linearPart_mem (F.linearPart_d hsX hsY)
        he.map_mem (he.map_d hsV hsY)).toGrModule,
      (∀ p, s.q (ι _ p) = (DGModule.pullback 𝓧 𝓥 𝓨 F.linearPart_mem (F.linearPart_d hsX hsY)
        he.map_mem (he.map_d hsV hsY)).d p) ∧
      IsStrictHom s.toPreLInfAlgebroid sX.toPreLInfAlgebroid (pullbackFst F.linearPart e) ∧
      ∃ Φ : LInfHom s.toPreLInfAlgebroid sV.toPreLInfAlgebroid,
        (∀ c, Φ.F c = pullbackSnd F.linearPart e (letter _ c) +
          Ψ (GSym.map ((pullbackFst F.linearPart e).restrictScalars k) pullbackFst_mem c)) ∧
        ∀ c, e (Φ.F c) =
          F.F (GSym.map ((pullbackFst F.linearPart e).restrictScalars k) pullbackFst_mem c) := by
  let 𝓟 := DGModule.pullback 𝓧 𝓥 𝓨 F.linearPart_mem (F.linearPart_d hsX hsY) he.map_mem
    (he.map_d hsV hsY)
  let π := pullbackFst F.linearPart e
  let v := pullbackSnd F.linearPart e
  have hπ : ∀ i, ∀ p ∈ 𝓟.gr i, π.restrictScalars k p ∈ 𝓧.gr i := pullbackFst_mem
  have hv : ∀ i, ∀ p ∈ 𝓟.gr i, v.restrictScalars k p ∈ 𝓥.gr i := pullbackSnd_mem
  let P : GSym 𝓟.gr →ₐ[k] GSym 𝓧.gr := GSym.map (π.restrictScalars k) hπ
  have hPι (p c) : P (ι 𝓟.gr p * c) = ι 𝓧.gr (π p) * P c := GSym.map_ι_mul _ hπ p c
  have hPι₁ (p) : P (ι 𝓟.gr p) = ι 𝓧.gr (π p) := GSym.map_ι _ hπ p
  have hPgr {i c} (hc : c ∈ GSym.gr 𝓟.gr i) : P c ∈ GSym.gr 𝓧.gr i := map_mem_wt _ hπ _ hc
  -- the morphism to `𝓥`
  let Φ : GSym 𝓟.gr →ₗ[k] V := v.restrictScalars k ∘ₗ letter 𝓟.gr + Ψ ∘ₗ P.toLinearMap
  have hΦ (c) : Φ c = v (letter 𝓟.gr c) + Ψ (P c) := rfl
  have hΦ1 : Φ 1 = 0 := by rw [hΦ, letter_one, map_zero, map_one, hΨ1, add_zero]
  have hΦh : IsHomog (GSym.gr 𝓟.gr) 𝓥.gr 0 Φ := fun i c hc ↦
    add_mem (hv _ _ (isHomog_letter i c hc)) (hΨ i _ (hPgr hc))
  have hΦl : IsLin 𝓟.toGrModule 0 Φ := (isLin_comp_letter v).add fun i a ha p c ↦ by
    change Ψ (P _) = (0 * i).negOnePow • a • Ψ (P _)
    rw [hPι, hPι, map_smul π]
    exact hΨ' ha _ _
  have heΦ (c) : e (Φ c) = F.F (P c) := by
    rw [hΦ, map_add, heΨ, letter_map, apply_pullbackSnd]
    exact add_sub_cancel _ _
  have hE (c) : GSym.map (e.restrictScalars k) he.map_mem (expo (ℳ := 𝓥.gr) Φ c) =
      expo (ℳ := 𝓨.gr) F.F (P c) := by
    rw [GSym.map_expo hΦh hΦ1, expo_map]
    exact congrArg (fun f ↦ expo (ℳ := 𝓨.gr) f c) (LinearMap.ext heΦ)
  have hQ (a c) : sX.Q a (P c) = sV.Q a (expo Φ c) := by rw [he.map_Q, hE, F.map_Q]
  -- the component of the brackets in `𝓥`
  let R : GSym 𝓟.gr →ₗ[k] V := sV.q ∘ₗ expo Φ - Ψ ∘ₗ coder sX.q ∘ₗ P.toLinearMap
  have hR (c) : R c = sV.q (expo Φ c) - Ψ (coder sX.q (P c)) := rfl
  have heR (c) : e (R c) = F.linearPart (sX.q (P c)) := by
    rw [hR, map_sub, he.map_q, hE, F.map_q, heΨ, letter_coder, sub_sub_cancel, F.linearPart_apply]
  -- the brackets
  let q : GSym 𝓟.gr →ₗ[k] pullbackSub F.linearPart e :=
    ((sX.q ∘ₗ P.toLinearMap).prod R).codRestrict
      ((pullbackSub F.linearPart e).restrictScalars k) heR
  have hqπ (c) : π (q c) = sX.q (P c) := rfl
  have hqv (c) : v (q c) = R c := rfl
  have hq : IsHomog (GSym.gr 𝓟.gr) 𝓟.gr 1 q := fun i c hc ↦ by
    have h₁ := sV.isHomog_q _ _ (isHomog_expo hΦh hΦ1 i c hc)
    have h₂ := hΨ _ _ (isHomog_coder sX.isHomog_q i _ (hPgr hc))
    rw [add_zero] at h₁ h₂
    exact ⟨sX.isHomog_q i _ (hPgr hc), sub_mem h₁ h₂⟩
  have hq1 : q 1 = 0 := pullback_ext
    (by change π (q 1) = π 0; rw [hqπ, map_one, sX.q_one, map_zero])
    (by
      change v (q 1) = v 0
      rw [hqv, hR, expo_one hΦ1, sV.q_one, map_one, coder_one, sX.q_one, map_zero, map_zero,
        map_zero, sub_zero])
  -- the Leibniz rule: the terms with the anchor in the two summands of `R` cancel, except for one
  have hπu (u : ℤˣ) (p) : π (u • p) = u • π p := map_units_smul (π.restrictScalars k) u p
  have hvu (u : ℤˣ) (p) : v (u • p) = u • v p := map_units_smul (v.restrictScalars k) u p
  have hΦp (p c) : GSym.curry Φ p c =
      counit 𝓟.gr c • v p + (GSym.curry Ψ (π p) ∘ₗ P.toLinearMap) c := by
    change Φ (ι 𝓟.gr p * c) = counit 𝓟.gr c • v p + Ψ (ι 𝓧.gr (π p) * P c)
    rw [hΦ, letter_ι_mul, hPι]
    exact congrArg (· + Ψ (ι 𝓧.gr (π p) * P c)) (map_smul (v.restrictScalars k) _ p)
  obtain ⟨s, hsq, hsQ⟩ := sX.exists_of_pullQ π hπ hq hq1 hqπ fun {i j a p} ha hp c ↦ pullback_ext
    (by
      change π (q _) = π (_ + _)
      rw [map_add, hπu, map_smul π, map_smul π, hqπ, hqπ, hPι, hPι, map_smul π,
        sX.leibniz (x := π p) ha hp.1, PreLInfAlgebroid.pullQ_apply, map_sg])
    (by
      change v (q _) = v (_ + _)
      rw [map_add, hvu, map_smul v, map_smul v, hqv, hqv, hR, hR,
        sV.q_expo_smul_ι_mul hΦh hΦ1 hΦl (Q := sX.Q a ∘ₗ P.toLinearMap) (hQ a) ha hp c,
        anchorSum_counit_add _ j (hΦp p), hPι, hPι, map_smul π,
        sX.apply_coder_smul_ι_mul (x := π p) hΨ' ha hp.1 (P c), anchorSum_map hπ, smul_sub,
        smul_sub]
      change _ + (sX.pullQ π hπ a (sg (GSym.gr 𝓟.gr) j c) • v p + _) - (_ + _) = _
      abel)
  -- the map `Φ` commutes with the coderivations
  have hcP (c) : P (coder q c) = coder sX.q (P c) := map_coder _ hπ hqπ c
  have hΦq (c) : Φ (coder q c) = sV.q (expo Φ c) := by
    rw [hΦ, letter_coder, hqv, hR, hcP, sub_add_cancel]
  have hEq (c) : expo (ℳ := 𝓥.gr) Φ (coder q c) = coder sV.q (expo Φ c) := by
    rw [expo_coder hΦh hΦ1 hq hq1, coder_expo hΦh hΦ1]
    exact congrArg (ins · _ c) (LinearMap.ext hΦq)
  have hjac (c) : q (coder q c) = 0 := pullback_ext
    (by
      change π (q _) = π 0
      rw [hqπ, hcP, sX.jacobi, map_zero])
    (by
      change v (q _) = v 0
      rw [hqv, hR, hEq, sV.jacobi, hcP, sX.coder_coder, map_zero, map_zero, sub_zero])
  refine ⟨⟨s, fun c ↦ by rw [hsq]; exact hjac c⟩, fun p ↦ ?_, ⟨hπ, fun c ↦ ?_, fun a c ↦ ?_⟩,
    ⟨Φ, hΦ1, hΦh, hΦl, fun c ↦ ?_, fun a c ↦ ?_⟩, hΦ, heΦ⟩
  · refine (congrArg (· (ι 𝓟.gr p)) hsq).trans (pullback_ext ?_ ?_)
    · change π (q (ι 𝓟.gr p)) = 𝓧.d (π p)
      rw [hqπ, hPι₁, hsX]
    · change v (q (ι 𝓟.gr p)) = 𝓥.d (v p)
      rw [hqv, hR, expo_ι hΦh hΦ1, hΦ, letter_ι, hPι₁, hΨι, add_zero, hsV,
        coder_ι sX.isHomog_q sX.q_one, hΨι, sub_zero]
  · change π (s.q c) = _
    rw [hsq]
    exact hqπ c
  · change s.Q a c = _
    rw [hsQ]
    rfl
  · change sV.q (expo Φ c) = Φ (coder s.q c)
    rw [hsq, hΦq]
  · change s.Q a c = sV.Q a (expo Φ c)
    rw [hsQ]
    exact hQ a c

end Algebroid

/-! ### Strict morphisms, quasi-isomorphisms and acyclic kernels -/

section Strict

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- An `L∞`-morphism whose Taylor coefficients of arity at least two are zero is a strict
morphism. -/
theorem IsStrictHom.of_letter {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {s : PreLInfAlgebroid 𝓦}
    {t : PreLInfAlgebroid 𝓜} (G : LInfHom s t) {p : W →ₗ[A] M}
    (h : ∀ c, G.F c = p (letter 𝓦.gr c)) : IsStrictHom s t p := by
  have hG : G.F = p.restrictScalars k ∘ₗ letter 𝓦.gr := LinearMap.ext h
  have hp : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i := fun i x hx ↦ by
    have := G.isHomog_F i _ (ι_mem_gr hx)
    rwa [add_zero, h, letter_ι] at this
  have hE (c) : expo (ℳ := 𝓜.gr) G.F c = GSym.map (p.restrictScalars k) hp c := by
    rw [hG]
    exact expo_comp_letter _ hp c
  exact ⟨hp, fun c ↦ by rw [← hE, G.map_q, h, letter_coder], fun a c ↦ by rw [← hE, G.map_Q]⟩

end Strict

section QuasiIso

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]

/-- The composition of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem IsQuasiIso.comp {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    {g : W' →ₗ[k] M} {f : W →ₗ[k] W'} (hg : IsQuasiIso 𝓦' 𝓜 g) (hf : IsQuasiIso 𝓦 𝓦' f) :
    IsQuasiIso 𝓦 𝓜 (g ∘ₗ f) := by
  refine ⟨fun i x hx ↦ hg.map_mem i _ (hf.map_mem i x hx), fun x ↦ ?_,
    fun i x hx hdx z hz hxz ↦ ?_, fun i z hz hdz ↦ ?_⟩
  · rw [LinearMap.comp_apply, hf.map_d, hg.map_d, LinearMap.comp_apply]
  · obtain ⟨y, hy, hdy⟩ := hg.injective i (f x) (hf.map_mem i x hx)
      (by rw [← hf.map_d, hdx, map_zero]) z hz hxz
    exact hf.injective i x hx hdx y hy hdy.symm
  · obtain ⟨y, hy, hdy, m, hm, rfl⟩ := hg.surjective i z hz hdz
    obtain ⟨x, hx, hdx, n, hn, rfl⟩ := hf.surjective i y hy hdy
    refine ⟨x, hx, hdx, g n + m, add_mem (hg.map_mem _ n hn) hm, ?_⟩
    rw [map_add, map_add, hg.map_d, LinearMap.comp_apply, add_assoc]

end QuasiIso

section Acyclic

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Let `p` be a linear map on a dg module over an algebra in degree zero whose kernel is closed
under the differential, for example a map of dg modules. If each homogeneous cycle in the kernel of
`p` is the boundary of a homogeneous element in the kernel of `p`, then the kernel of `p` is acyclic
for the filtration with one step. -/
theorem exists_isAcyclicKernel_of_map_d (𝓦 : DGModule (Cdga.ofComm k A) W) {p : W →ₗ[A] M}
    (hd : ∀ x, p x = 0 → p (𝓦.d x) = 0)
    (exact : ∀ m, ∀ x ∈ 𝓦.gr m, p x = 0 → 𝓦.d x = 0 → ∃ y ∈ 𝓦.gr (m - 1), p y = 0 ∧ 𝓦.d y = x) :
    ∃ 𝓝 : FilModule (Cdga.ofComm k A) W, IsAcyclicKernel 𝓦 p 𝓝 := by
  refine ⟨{ gr := fun m ↦ 𝓦.gr m ⊓ LinearMap.ker (p.restrictScalars k)
            fil := fun q ↦ if q = 0 then ⊤ else ⊥
            d := 𝓦.d
            sgn := sg 𝓦.gr 1
            gr_le := fun m x _ ↦ by simp
            fil_succ_le := fun q ↦ by simp
            smul_gr := fun {i j a x} ha hx ↦ ⟨𝓦.smul_mem ha hx.1, ?_⟩
            smul_fil := fun {i q a x} ha hx ↦ ?_
            smul_fil_succ := fun {i q a x} hi ha hx ↦ ?_
            d_gr := fun {m x} hx ↦ ⟨𝓦.d_mem hx.1, hd x hx.2⟩
            d_fil := fun {m q x} hx hx' ↦ ?_
            sgn_apply := fun {m x} hx ↦ by rw [sg_apply hx.1, one_mul]
            d_smul := fun ha _ ↦ 𝓦.d_smul ha _
            d_d := fun _ ↦ 𝓦.d_d _ }, rfl, Iff.rfl, ?_, ⟨1, by simp⟩⟩
  · have : p x = 0 := hx.2
    change p (a • x) = 0
    rw [map_smul, this, smul_zero]
  · split_ifs at hx ⊢ with h
    · trivial
    · rw [(Submodule.mem_bot k).1 hx, smul_zero]; exact zero_mem _
  · rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · exact absurd hi (lt_irrefl 0)
    · rw [zero_smul]; exact zero_mem _
  · split_ifs at hx' ⊢ with h
    · trivial
    · rw [(Submodule.mem_bot k).1 hx', map_zero]; exact zero_mem _
  · intro m q x hx hxq hdx
    by_cases hq : q = 0
    · subst hq
      obtain ⟨y, hy, py, dy⟩ := exact m x hx.1 hx.2 (by simpa using hdx)
      exact ⟨y, ⟨hy, py⟩, by simp, by rw [dy, sub_self]; exact zero_mem _⟩
    · have : x = 0 := by simpa [hq] using hxq
      subst this
      exact ⟨0, zero_mem _, zero_mem _, by simp⟩

end Acyclic

end HolFol
