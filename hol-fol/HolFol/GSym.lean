module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

/-!
# The graded-symmetric algebra

Let `W` be a `ℤ`-graded vector space over `k`, given by a family of submodules `𝒲 i`. The algebra
`GSym 𝒲` is the quotient of the tensor algebra of `W` by the relations
`x y = (-1) ^ (i * j) y x` for `x` of degree `i` and `y` of degree `j`. A linear map out of
`GSym 𝒲` is the same as a family of graded-symmetric multilinear maps, one for each arity.

* `HolFol.sg 𝒲 m`: the sign operator, which multiplies `x` of degree `i` by `(-1) ^ (m * i)`;
* `HolFol.GSym.lift`: the universal property;
* `HolFol.GSym.induction`: induction on words, where the letters are homogeneous;
* `HolFol.GSym.wt`: for a function `w : ℤ → Γ`, the grading for which a letter of degree `i` has
  weight `w i`. The two cases used are the internal degree `GSym.gr` and the arity `GSym.ar`.
-/

@[expose] public section

namespace HolFol

open DirectSum

variable {k : Type*} [CommRing k]

section Sign

variable {M : Type*} [AddCommGroup M] [Module k M]

theorem negOnePow_smul_smul (a b : ℤ) (x : M) :
    a.negOnePow • b.negOnePow • x = (a + b).negOnePow • x := by
  rw [smul_smul, Int.negOnePow_add]

theorem negOnePow_congr {a b : ℤ} (h : Even (a - b)) : a.negOnePow = b.negOnePow :=
  (Int.negOnePow_eq_iff a b).2 h

theorem neg_one_smul_ring {B : Type*} [Ring B] (b : B) : (-1 : ℤˣ) • b = -b := by
  rw [Units.neg_smul, one_smul]

end Sign

/-- Decide an equality `a.negOnePow = b.negOnePow` of signs by the parity of the variables. -/
macro "sign" : tactic =>
  `(tactic| (refine HolFol.negOnePow_congr ?_
             simp only [Int.even_add, Int.even_sub, Int.even_mul, even_neg, Int.not_even_one,
               Even.zero, even_two]
             try tauto))

/-- Decide an equality `a.negOnePow = b.negOnePow` of signs by the parity of the variables. In
contrast to `sign` this is fast for many variables. -/
macro (name := koszulSign) "koszul_sign" : tactic =>
  `(tactic| (refine HolFol.negOnePow_congr ?_
             simp only [Int.even_add, Int.even_sub, Int.even_mul, even_neg, Int.not_even_one,
               Even.zero, even_two]
             try grind))

/-- A statement about signs holds for every sign if it holds for `1` and for `-1`. -/
theorem units_cases {P : ℤˣ → Prop} (u : ℤˣ) (h : P 1)
    (h' : P (-1)) : P u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> assumption

section SignOperator

variable {W : Type*} [AddCommGroup W] [Module k W] (𝒲 : ℤ → Submodule k W)

/-- The sign operator of a graded module: `x` of degree `i` is multiplied by `(-1) ^ (m * i)`. -/
noncomputable def sg [Decomposition 𝒲] (m : ℤ) : W →ₗ[k] W :=
  (DirectSum.toModule k ℤ W fun i ↦ (m * i).negOnePow • (𝒲 i).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒲).toLinearMap

variable [Decomposition 𝒲] {𝒲}

theorem sg_apply {x : W} {i : ℤ} (hx : x ∈ 𝒲 i) (m : ℤ) :
    sg 𝒲 m x = (m * i).negOnePow • x := by
  simp only [sg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒲 hx, ← lof_eq_of k, toModule_lof]
  rfl

/-- Two linear maps agree if they agree on homogeneous elements. -/
theorem hom_ext_of_mem {X : Type*} [AddCommGroup X] [Module k X] {f g : W →ₗ[k] X}
    (h : ∀ i, ∀ x ∈ 𝒲 i, f x = g x) : f = g := by
  ext x
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | homogeneous x => exact h _ _ x.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem sg_mem {x : W} {i : ℤ} (hx : x ∈ 𝒲 i) (m : ℤ) : sg 𝒲 m x ∈ 𝒲 i := by
  rw [sg_apply hx, Units.smul_def]
  exact (𝒲 i).toAddSubgroup.zsmul_mem hx _

variable (𝒲) in
theorem sg_comp_sg (m n : ℤ) : sg 𝒲 m ∘ₗ sg 𝒲 n = sg 𝒲 (m + n) := by
  refine hom_ext_of_mem (𝒲 := 𝒲) fun i x hx ↦ ?_
  rw [LinearMap.comp_apply, sg_apply (sg_mem hx n), sg_apply hx, sg_apply hx, negOnePow_smul_smul,
    add_mul]

@[simp]
theorem sg_sg (m n : ℤ) (x : W) : sg 𝒲 m (sg 𝒲 n x) = sg 𝒲 (m + n) x :=
  LinearMap.congr_fun (sg_comp_sg 𝒲 m n) x

variable (𝒲) in
@[simp]
theorem sg_zero : sg 𝒲 0 = LinearMap.id :=
  hom_ext_of_mem (𝒲 := 𝒲) fun i x hx ↦ by simp [sg_apply hx]

end SignOperator

section Homogeneous

variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
variable {𝒳 : ℤ → Submodule k X} {𝒴 : ℤ → Submodule k Y} [Decomposition 𝒳] [Decomposition 𝒴]

/-- An additive map of degree zero commutes with the projections to the homogeneous parts. This
applies to linear maps over `k` and to linear maps over a graded algebra. -/
theorem map_decompose_of_homog {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y] {f : F}
    (hf : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i) (x : X) (j : ℤ) :
    f (decompose 𝒳 x j) = decompose 𝒴 (f x) j := by
  induction x using Decomposition.inductionOn 𝒳 with
  | zero => simp
  | @homogeneous i x =>
    by_cases h : i = j
    · subst h
      rw [decompose_of_mem_same _ x.2, decompose_of_mem_same _ (hf i _ x.2)]
    · rw [decompose_of_mem_ne _ x.2 h, decompose_of_mem_ne _ (hf i _ x.2) h, map_zero]
  | add x x' h h' =>
    simp only [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, h, h']

/-- An injective additive map of degree zero reflects the degree of an element. -/
theorem mem_gr_of_map_mem {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y] {f : F}
    (hf : Function.Injective f) (hf' : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ 𝒴 i) {i : ℤ} {x : X}
    (hx : f x ∈ 𝒴 i) : x ∈ 𝒳 i := by
  have e : (decompose 𝒳 x i : X) = x :=
    hf (by rw [map_decompose_of_homog hf', decompose_of_mem_same _ hx])
  rw [← e]
  exact (decompose 𝒳 x i).2

/-- The decomposition which an injective map `j : Y → X` induces on `Y`, if the image of `j`
contains the homogeneous parts of its elements. -/
@[instance_reducible]
noncomputable def decompositionComap (𝒳 : ℤ → Submodule k X) [Decomposition 𝒳] {j : Y →ₗ[k] X}
    (hj : Function.Injective j) (h : ∀ i y, ∃ y', j y' = decompose 𝒳 (j y) i) :
    Decomposition fun i ↦ (𝒳 i).comap j :=
  IsInternal.chooseDecomposition _ <| by
    classical
    have key (z : ⨁ i, (𝒳 i).comap j) (i : ℤ) :
        (decompose 𝒳 (j (DirectSum.coeAddMonoidHom _ z)) i : X) = j (z i) := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of l y =>
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hl : l = i
        · subst hl
          rw [decompose_of_mem_same 𝒳 y.2, of_eq_same]
        · rw [decompose_of_mem_ne 𝒳 y.2 hl, of_eq_of_ne _ _ _ (Ne.symm hl)]
          exact (map_zero j).symm
      | add z z' hz hz' =>
        simp only [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hz, hz']
    refine ⟨fun z z' e ↦ DFinsupp.ext fun i ↦ Subtype.ext (hj ?_), fun y ↦ ?_⟩
    · rw [← key, ← key, e]
    · choose y' hy' using fun i ↦ h i y
      refine ⟨∑ i ∈ (decompose 𝒳 (j y)).support, of (fun i ↦ (𝒳 i).comap j) i
        ⟨y' i, Submodule.mem_comap.2 (by rw [hy']; exact SetLike.coe_mem _)⟩, hj ?_⟩
      rw [map_sum, map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_support_decompose 𝒳 (j y))
      rw [DirectSum.coeAddMonoidHom_of]
      exact hy' i

end Homogeneous

section GSym

variable {W : Type*} [AddCommGroup W] [Module k W] (𝒲 : ℤ → Submodule k W)

/-- The relations of the graded-symmetric algebra. -/
inductive GSym.Rel : TensorAlgebra k W → TensorAlgebra k W → Prop
  | swap {i j : ℤ} {x y : W} (hx : x ∈ 𝒲 i) (hy : y ∈ 𝒲 j) :
    GSym.Rel (TensorAlgebra.ι k x * TensorAlgebra.ι k y)
      ((i * j).negOnePow • (TensorAlgebra.ι k y * TensorAlgebra.ι k x))

/-- The graded-symmetric algebra of a graded module: the quotient of the tensor algebra by the
relations `x y = (-1) ^ (i * j) y x` for `x` of degree `i` and `y` of degree `j`. -/
def GSym : Type _ := RingQuot (GSym.Rel 𝒲)

namespace GSym

noncomputable section

instance : Ring (GSym 𝒲) := inferInstanceAs (Ring (RingQuot (GSym.Rel 𝒲)))

instance : Algebra k (GSym 𝒲) :=
  inferInstanceAs (Algebra k (RingQuot (GSym.Rel 𝒲)))

/-- The inclusion of the letters. -/
def ι : W →ₗ[k] GSym 𝒲 :=
  (RingQuot.mkAlgHom k (GSym.Rel 𝒲)).toLinearMap ∘ₗ TensorAlgebra.ι k

/-- The quotient map from the tensor algebra. -/
def mk : TensorAlgebra k W →ₐ[k] GSym 𝒲 := RingQuot.mkAlgHom k (GSym.Rel 𝒲)

variable {𝒲}

theorem mk_surjective : Function.Surjective (mk 𝒲) := RingQuot.mkAlgHom_surjective k _

theorem ι_mul_ι {i j : ℤ} {x y : W} (hx : x ∈ 𝒲 i) (hy : y ∈ 𝒲 j) :
    ι 𝒲 x * ι 𝒲 y = (i * j).negOnePow • (ι 𝒲 y * ι 𝒲 x) := by
  have h := RingQuot.mkAlgHom_rel k (Rel.swap (k := k) hx hy)
  rw [Units.smul_def, map_zsmul, map_mul, map_mul] at h
  exact h

/-- The universal property of `GSym 𝒲`. -/
def lift {B : Type*} [Ring B] [Algebra k B] (f : W →ₗ[k] B)
    (hf : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, f x * f y = (i * j).negOnePow • (f y * f x)) :
    GSym 𝒲 →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k f, by
    rintro _ _ ⟨hx, hy⟩
    rw [Units.smul_def, map_zsmul]
    simpa [Units.smul_def] using hf _ _ _ hx _ hy⟩

@[simp]
theorem lift_ι {B : Type*} [Ring B] [Algebra k B] (f : W →ₗ[k] B)
    (hf : ∀ i j, ∀ x ∈ 𝒲 i, ∀ y ∈ 𝒲 j, f x * f y = (i * j).negOnePow • (f y * f x)) (x : W) :
    lift f hf (ι 𝒲 x) = f x := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ _) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

section Induction

variable [Decomposition 𝒲]

/-- Induction on words: a property of elements of `GSym 𝒲` holds if it is linear, holds for `1`,
and passes from `c` to `x c` for homogeneous letters `x`. -/
theorem induction {P : GSym 𝒲 → Prop} (one : P 1) (add : ∀ c c', P c → P c' → P (c + c'))
    (smul : ∀ (r : k) c, P c → P (r • c))
    (mul : ∀ i, ∀ x ∈ 𝒲 i, ∀ c, P c → P (ι 𝒲 x * c)) (c : GSym 𝒲) : P c := by
  have h0 : P 0 := by simpa using smul 0 1 one
  have hι : ∀ x c, P c → P (ι 𝒲 x * c) := by
    intro x c hc
    induction x using Decomposition.inductionOn 𝒲 with
    | zero => simpa using h0
    | homogeneous x => exact mul _ _ x.2 _ hc
    | add x y hx hy => rw [map_add, add_mul]; exact add _ _ hx hy
  have key : ∀ (a : TensorAlgebra k W) c, P c → P (mk 𝒲 a * c) := by
    intro a
    induction a using TensorAlgebra.induction with
    | algebraMap r => intro c hc; rw [AlgHom.commutes, ← Algebra.smul_def]; exact smul r c hc
    | ι x => exact hι x
    | mul a b ha hb => intro c hc; rw [map_mul, mul_assoc]; exact ha _ (hb _ hc)
    | add a b ha hb => intro c hc; rw [map_add, add_mul]; exact add _ _ (ha _ hc) (hb _ hc)
  obtain ⟨a, rfl⟩ := mk_surjective c
  simpa using key a 1 one

/-- Two linear maps on `GSym 𝒲` agree if they agree on `1` and agree on `x c` whenever they agree
on `c`, for homogeneous letters `x`. -/
theorem hom_ext {X : Type*} [AddCommGroup X] [Module k X] {f g : GSym 𝒲 →ₗ[k] X} (one : f 1 = g 1)
    (mul : ∀ i, ∀ x ∈ 𝒲 i, ∀ c, f c = g c → f (ι 𝒲 x * c) = g (ι 𝒲 x * c)) : f = g :=
  LinearMap.ext fun c ↦ induction one (fun c c' h h' ↦ by rw [map_add, map_add, h, h'])
    (fun r c h ↦ by rw [map_smul, map_smul, h]) mul c

end Induction

/-- `Word l c` says that `c` is a product of homogeneous letters whose degrees form the list `l`. -/
inductive Word : List ℤ → GSym 𝒲 → Prop
  | one : Word [] 1
  | cons {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) {l : List ℤ} {c : GSym 𝒲} (hc : Word l c) :
    Word (i :: l) (ι 𝒲 x * c)

theorem Word.mul {l l' : List ℤ} {c c' : GSym 𝒲} (h : Word l c) (h' : Word l' c') :
    Word (l ++ l') (c * c') := by
  induction h with
  | one => simpa using h'
  | cons hx _ ih => rw [mul_assoc]; exact .cons hx ih

section Weight

variable {Γ : Type*} [AddCommMonoid Γ] (w : ℤ → Γ)

variable (𝒲) in
/-- The part of weight `γ`, when a letter of degree `i` has weight `w i`. -/
def wt (γ : Γ) : Submodule k (GSym 𝒲) :=
  Submodule.span k {c | ∃ l, Word l c ∧ (l.map w).sum = γ}

theorem Word.mem_wt {l : List ℤ} {c : GSym 𝒲} (h : Word l c) : c ∈ wt 𝒲 w (l.map w).sum :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem one_mem_wt : (1 : GSym 𝒲) ∈ wt 𝒲 w 0 := Word.one.mem_wt w

theorem ι_mem_wt {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) : ι 𝒲 x ∈ wt 𝒲 w (w i) := by
  simpa using (Word.cons hx Word.one).mem_wt w

theorem mul_mem_wt {γ γ' : Γ} {c c' : GSym 𝒲} (h : c ∈ wt 𝒲 w γ) (h' : c' ∈ wt 𝒲 w γ') :
    c * c' ∈ wt 𝒲 w (γ + γ') := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    induction h' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | mem c' hc' =>
      obtain ⟨l', hl', rfl⟩ := hc'
      exact Submodule.subset_span ⟨l ++ l', hl.mul hl', by simp⟩

instance : SetLike.GradedMonoid (wt 𝒲 w) where
  one_mem := one_mem_wt w
  mul_mem _ _ _ _ := mul_mem_wt w

variable [DecidableEq Γ]

theorem of_congr {γ γ' : Γ} (h : γ = γ') {a : wt 𝒲 w γ} {b : wt 𝒲 w γ'}
    (hab : (a : GSym 𝒲) = b) :
    DirectSum.of (fun γ ↦ wt 𝒲 w γ) γ a = DirectSum.of (fun γ ↦ wt 𝒲 w γ) γ' b := by
  subst h
  rw [Subtype.ext hab]

variable (𝒲) in
/-- The inclusion of the letters of degree `i` in the part of weight `w i`. -/
def ιwt (i : ℤ) : 𝒲 i →ₗ[k] wt 𝒲 w (w i) where
  toFun x := ⟨ι 𝒲 x, ι_mem_wt w x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

variable [Decomposition 𝒲]

variable (𝒲) in
/-- The inclusion of the letters in the direct sum of the parts of given weight. -/
def ιSum : W →ₗ[k] ⨁ γ, wt 𝒲 w γ :=
  (DirectSum.toModule k ℤ (⨁ γ, wt 𝒲 w γ) fun i ↦ lof k Γ (fun γ ↦ wt 𝒲 w γ) (w i) ∘ₗ
    ιwt 𝒲 w i) ∘ₗ (decomposeLinearEquiv 𝒲).toLinearMap

theorem ιSum_apply {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) :
    ιSum 𝒲 w x = DirectSum.of (fun γ ↦ wt 𝒲 w γ) (w i) ⟨ι 𝒲 x, ι_mem_wt w hx⟩ := by
  simp only [ιSum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒲 hx, ← lof_eq_of k, toModule_lof]
  rfl

/-- The map from `GSym 𝒲` to the direct sum of its parts of given weight. -/
def toDirectSum : GSym 𝒲 →ₐ[k] ⨁ γ, wt 𝒲 w γ :=
  lift (B := ⨁ γ, wt 𝒲 w γ) (ιSum 𝒲 w) (by
    intro i j x hx y hy
    have key := ι_mul_ι hx hy
    rw [ιSum_apply w hx, ιSum_apply w hy, DirectSum.of_mul_of, DirectSum.of_mul_of]
    rcases Int.units_eq_one_or (i * j).negOnePow with h | h <;> rw [h] at key ⊢
    · rw [one_smul] at key ⊢
      exact of_congr w (add_comm _ _) key
    · rw [Units.neg_smul, one_smul] at key
      refine Eq.trans ?_ (neg_one_smul_ring _).symm
      rw [← map_neg]
      exact of_congr w (add_comm _ _) key)

theorem toDirectSum_word {l : List ℤ} {c : GSym 𝒲} (h : Word l c) :
    toDirectSum w c = DirectSum.of (fun γ ↦ wt 𝒲 w γ) (l.map w).sum ⟨c, h.mem_wt w⟩ := by
  induction h with
  | one => rw [map_one]; rfl
  | cons hx hc ih =>
    rw [map_mul, ih, toDirectSum, lift_ι, ιSum_apply w hx, DirectSum.of_mul_of]
    exact of_congr w (by simp) rfl

instance : GradedAlgebra (wt 𝒲 w) :=
  GradedAlgebra.ofAlgHom _ (toDirectSum w)
    (by
      refine AlgHom.toLinearMap_injective (hom_ext (by simp) fun i x hx c hc ↦ ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.id_apply, AlgHom.comp_apply, map_mul] at hc ⊢
      rw [hc, toDirectSum, lift_ι, ιSum_apply w hx, DirectSum.coeAlgHom_of])
    (by
      rintro γ ⟨c, hc⟩
      induction hc using Submodule.span_induction with
      | zero => simp only [map_zero]; exact (map_zero (DirectSum.of (fun γ ↦ wt 𝒲 w γ) γ)).symm
      | add a b ha hb iha ihb =>
        simp only [map_add] at iha ihb ⊢
        rw [iha, ihb, ← map_add]; rfl
      | smul r a ha iha =>
        simp only [map_smul] at iha ⊢
        rw [iha, ← lof_eq_of k, ← map_smul]; rfl
      | mem c h =>
        obtain ⟨l, hl, rfl⟩ := h
        exact toDirectSum_word w hl)

end Weight

variable (𝒲) in
/-- The part of internal degree `i`: a product of homogeneous letters has the sum of their
degrees as its degree. -/
abbrev gr : ℤ → Submodule k (GSym 𝒲) := wt 𝒲 (fun i : ℤ ↦ i)

variable (𝒲) in
/-- The part of arity `n`, spanned by the products of `n` letters. -/
abbrev ar : ℕ → Submodule k (GSym 𝒲) := wt 𝒲 (fun _ ↦ 1)

theorem ι_mem_gr {i : ℤ} {x : W} (hx : x ∈ 𝒲 i) : ι 𝒲 x ∈ gr 𝒲 i := ι_mem_wt _ hx

theorem ι_mul_mem_gr {i j : ℤ} {x : W} (hx : x ∈ 𝒲 i) {c : GSym 𝒲} (hc : c ∈ gr 𝒲 j) :
    ι 𝒲 x * c ∈ gr 𝒲 (i + j) := mul_mem_wt _ (ι_mem_gr hx) hc

/-- A letter commutes with a word up to the Koszul sign. -/
private theorem Word.ι_mul_comm {l : List ℤ} {c : GSym 𝒲} (hc : Word l c) {i : ℤ} {x : W}
    (hx : x ∈ 𝒲 i) : ι 𝒲 x * c = (i * l.sum).negOnePow • (c * ι 𝒲 x) := by
  induction hc with
  | one => simp
  | @cons j y hy l c _ ih =>
    rw [← mul_assoc, ι_mul_ι hx hy, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      negOnePow_smul_smul, mul_assoc, List.sum_cons, mul_add]

/-- The graded-symmetric algebra is graded commutative for the internal degree. -/
theorem gr_mul_comm {i j : ℤ} {a b : GSym 𝒲} (ha : a ∈ gr 𝒲 i) (hb : b ∈ gr 𝒲 j) :
    a * b = (i * j).negOnePow • (b * a) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, mul_add, smul_add, hx, hy]
  | smul r x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_comm]
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, mul_add, smul_add, hx, hy]
    | smul r x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_comm]
    | mem b h' =>
      obtain ⟨l', hl', rfl⟩ := h'
      simp only [List.map_id']
      induction hl with
      | one => simp
      | @cons i x hx l c _ ih =>
        rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, hl'.ι_mul_comm hx, smul_mul_assoc,
          negOnePow_smul_smul, mul_assoc, List.sum_cons, add_mul, add_comm]

end

end GSym

end GSym

section Prod

variable {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  (𝒱 : ℤ → Submodule k V) (𝒱' : ℤ → Submodule k V') [Decomposition 𝒱] [Decomposition 𝒱']

/-- The product of two graded modules is graded. -/
@[instance_reducible]
noncomputable def prodDecomposition : Decomposition fun i ↦ (𝒱 i).prod (𝒱' i) :=
  .ofLinearMap _
    (toModule k ℤ (⨁ i, (𝒱 i).prod (𝒱' i)) (fun i ↦ lof k ℤ (fun i ↦ (𝒱 i).prod (𝒱' i)) i ∘ₗ
        LinearMap.codRestrict _ (LinearMap.inl k V V' ∘ₗ (𝒱 i).subtype)
          fun x ↦ ⟨x.2, zero_mem _⟩) ∘ₗ (decomposeLinearEquiv 𝒱).toLinearMap ∘ₗ
          LinearMap.fst k V V' +
      toModule k ℤ (⨁ i, (𝒱 i).prod (𝒱' i)) (fun i ↦ lof k ℤ (fun i ↦ (𝒱 i).prod (𝒱' i)) i ∘ₗ
        LinearMap.codRestrict _ (LinearMap.inr k V V' ∘ₗ (𝒱' i).subtype)
          fun x ↦ ⟨zero_mem _, x.2⟩) ∘ₗ (decomposeLinearEquiv 𝒱').toLinearMap ∘ₗ
            LinearMap.snd k V V')
    (LinearMap.prod_ext
      (hom_ext_of_mem (𝒲 := 𝒱) fun i x hx ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, map_zero, add_zero,
          LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply, LinearMap.id_apply]
        rw [decompose_of_mem 𝒱 hx, ← lof_eq_of k, toModule_lof, LinearMap.comp_apply,
          coeLinearMap_lof]
        rfl)
      (hom_ext_of_mem (𝒲 := 𝒱') fun i x hx ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inr_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, map_zero, zero_add,
          LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply, LinearMap.id_apply]
        rw [decompose_of_mem 𝒱' hx, ← lof_eq_of k, toModule_lof, LinearMap.comp_apply,
          coeLinearMap_lof]
        rfl))
    (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
      obtain ⟨⟨x, y⟩, hx, hy⟩ := x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, coeLinearMap_lof, LinearMap.fst_apply,
        LinearMap.snd_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
        LinearMap.id_apply]
      rw [decompose_of_mem 𝒱 hx, decompose_of_mem 𝒱' hy, ← lof_eq_of k, ← lof_eq_of k, toModule_lof,
        toModule_lof, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      congr 1
      exact Subtype.ext (Prod.ext (add_zero x) (zero_add y)))

end Prod

end HolFol
