module

public import HolFol.Adapted

/-!
# Second gradings on graded symmetric algebras

Let a graded module have a second grading by integers, its weights, that is compatible with the
degrees. The products of letters that are homogeneous for both gradings have a total weight, and the
words of given total weight form a grading of the graded symmetric algebra. A linear map on words
has the weight `e` if it raises the total weight by `e`. Every linear map from the words to the
module has a component of weight zero. If the map has a degree, or if it vanishes on the words with
at most `n` letters, then the same holds for this component.

The weights do not contribute signs.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym

namespace Resolution

section Gradings

variable {k : Type*} [CommRing k]

/-- Submodules that span the module form a grading if there are linear projections to them that are
the identity on their own submodule and zero on the others. -/
theorem isInternal_of_projections {W : Type*} [AddCommGroup W] [Module k W] {𝒰 : ℤ → Submodule k W}
    (π : ℤ → W →ₗ[k] W) (self : ∀ d, ∀ x ∈ 𝒰 d, π d x = x)
    (other : ∀ d, ∀ x ∈ 𝒰 d, ∀ e ≠ d, π e x = 0) (top : ∀ x, x ∈ ⨆ d, 𝒰 d) : IsInternal 𝒰 := by
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒰).2
    ⟨iSupIndep_def.2 fun d ↦ disjoint_iff_inf_le.2 ?_, eq_top_iff.2 fun x _ ↦ top x⟩
  rintro x ⟨hx, hx'⟩
  have zero : (⨆ e, ⨆ (_ : e ≠ d), 𝒰 e) ≤ LinearMap.ker (π d) :=
    iSup₂_le fun e he y hy ↦ other e y hy d he.symm
  exact (self d x hx).symm.trans (zero hx')

/-- A grading remains one if its degrees are shifted. -/
theorem isInternal_shift {W : Type*} [AddCommGroup W] [Module k W] {𝒰 : ℤ → Submodule k W}
    (h : IsInternal 𝒰) (a : ℤ) : IsInternal fun d ↦ 𝒰 (d - a) :=
  (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨h.submodule_iSupIndep.comp (Equiv.subRight a).injective,
      ((Equiv.subRight a).iSup_comp (g := 𝒰)).trans h.submodule_iSup_eq_top⟩

/-- A product of graded modules is graded by the products of the parts of the same degree, if all
but finitely many factors are zero. -/
theorem isInternal_pi {I : Type*} {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {𝒱 : ∀ i, ℤ → Submodule k (M i)} (h : ∀ i, IsInternal (𝒱 i)) (s : Finset I)
    (hs : ∀ i ∉ s, ∀ x : M i, x = 0) :
    IsInternal fun d ↦ Submodule.pi Set.univ fun i ↦ 𝒱 i d := by
  classical
  let _ i := (h i).chooseDecomposition
  refine isInternal_of_projections
    (fun d ↦ LinearMap.pi fun i ↦ degCut (𝒱 i) (· = d) ∘ₗ LinearMap.proj i)
    (fun d x hx ↦ funext fun i ↦ degCut_self (hx i trivial))
    (fun d x hx e he ↦ funext fun i ↦ degCut_ne (hx i trivial) he.symm) fun x ↦ ?_
  have single (i : I) (y : M i) : Pi.single i y ∈ ⨆ d, Submodule.pi Set.univ fun i ↦ 𝒱 i d := by
    induction y using Decomposition.inductionOn (𝒱 i) with
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | @homogeneous d y =>
      refine Submodule.mem_iSup_of_mem d fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]; exact y.2
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
    | add y z hy hz => rw [Pi.single_add]; exact add_mem hy hz
  have sum : ∑ i ∈ s, Pi.single i (x i) = x := funext fun j ↦ by
    by_cases hj : j ∈ s
    · rw [Finset.sum_apply, Finset.sum_pi_single, ite_eq_left hj]
    · exact (hs j hj _).trans (hs j hj _).symm
  exact sum ▸ sum_mem fun i _ ↦ single i (x i)

end Gradings

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {N : Type*} [AddCommGroup N] [Module k N] {𝒩 : ℤ → Submodule k N}

variable (𝒲 𝒰) in
/-- The components of a homogeneous element with respect to the second grading are homogeneous of
the same degree with respect to the first one. -/
def Compatible : Prop := ∀ i, ∀ x ∈ 𝒲 i, ∀ d, (decompose 𝒰 x d : W) ∈ 𝒲 i

/-- An additive property holds for all elements of degree `i` if it holds for those that are also
homogeneous for the second grading. -/
theorem Compatible.induction (h : Compatible 𝒲 𝒰) {i : ℤ} {P : ∀ x, x ∈ 𝒲 i → Prop}
    (zero : P 0 (zero_mem _)) (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    (homogeneous : ∀ d x hx, x ∈ 𝒰 d → P x hx) {x : W} (hx : x ∈ 𝒲 i) : P x hx := by
  classical
  have key : ∃ hx, P (∑ d ∈ (decompose 𝒰 x).support, (decompose 𝒰 x d : W)) hx :=
    Finset.sum_induction _ (fun x ↦ ∃ hx, P x hx) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, add _ _ _ _ h h'⟩)
      ⟨_, zero⟩ fun d _ ↦ ⟨h i x hx d, homogeneous d _ _ (decompose 𝒰 x d).2⟩
  simpa only [sum_support_decompose, exists_prop_of_true hx] using key

/-- The relation between the two gradings is symmetric: the projections to their parts commute. -/
theorem Compatible.symm [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) : Compatible 𝒰 𝒲 := by
  intro d x hx i
  have := map_decompose_of_homog (𝒳 := 𝒲) (𝒴 := 𝒲) (f := degCut 𝒰 (· = d))
    (fun i y hy ↦ by rw [degCut_eq]; exact h i y hy d) x i
  rw [degCut_self hx, degCut_eq] at this
  exact this ▸ (decompose 𝒰 _ d).2

variable (𝒲 𝒰) in
/-- `WeightedWord 𝒲 𝒰 D c` says that `c` is a product of letters that are homogeneous for both
gradings and whose weights for the second grading have the sum `D`. -/
inductive WeightedWord : ℤ → GSym 𝒲 → Prop
  | one : WeightedWord 0 1
  | cons {i d D : ℤ} {x : W} {c : GSym 𝒲} (hx : x ∈ 𝒲 i) (hx' : x ∈ 𝒰 d)
    (hc : WeightedWord D c) : WeightedWord (d + D) (ι 𝒲 x * c)

variable (𝒲 𝒰) in
/-- The words of total weight `D`. -/
def wordWeight (D : ℤ) : Submodule k (GSym 𝒲) := Submodule.span k {c | WeightedWord 𝒲 𝒰 D c}

omit [Decomposition 𝒰] in
theorem one_mem_wordWeight : (1 : GSym 𝒲) ∈ wordWeight 𝒲 𝒰 0 := Submodule.subset_span .one

omit [Decomposition 𝒰] in
theorem ι_mul_mem_wordWeight_of_mem {i d D : ℤ} {x : W} (hx : x ∈ 𝒲 i) (hx' : x ∈ 𝒰 d)
    {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) : ι 𝒲 x * c ∈ wordWeight 𝒲 𝒰 (d + D) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | mem c h => exact Submodule.subset_span (.cons hx hx' h)

/-- The part `wt 𝒲 w γ` of `GSym 𝒲`, for example the words of given degree or the words with a given
number of letters, is the sum of its intersections with the parts of given total weight. -/
theorem mem_iSup_wordWeight (h : Compatible 𝒲 𝒰) {Γ : Type*} [AddCommMonoid Γ] (w : ℤ → Γ) {γ : Γ}
    {c : GSym 𝒲} (hc : c ∈ wt 𝒲 w γ) : c ∈ ⨆ D, wordWeight 𝒲 𝒰 D ⊓ wt 𝒲 w γ := by
  induction hc using Submodule.span_induction with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ r ha
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    induction hl with
    | one => exact Submodule.mem_iSup_of_mem 0 ⟨one_mem_wordWeight, one_mem_wt w⟩
    | @cons i x hx l c hc ih =>
      induction hx using h.induction with
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | homogeneous d x hx hx' =>
        have key : (⨆ D, wordWeight 𝒲 𝒰 D ⊓ wt 𝒲 w (l.map w).sum) ≤
            (⨆ D, wordWeight 𝒲 𝒰 D ⊓ wt 𝒲 w ((i :: l).map w).sum).comap
              (LinearMap.mulLeft k (ι 𝒲 x)) :=
          iSup_le fun D b hb ↦ Submodule.mem_iSup_of_mem (d + D)
            ⟨ι_mul_mem_wordWeight_of_mem hx hx' hb.1, mul_mem_wt w (ι_mem_wt w hx) hb.2⟩
        exact key ih

/-! ### The decomposition by the total weight -/

section Parts

variable (𝒲) in
/-- The action of a letter on families of words that are indexed by their weights. -/
private def partsStep : W →ₗ[k] AddMonoidAlgebra (GSym 𝒲) ℤ :=
  (DirectSum.toModule k ℤ _ fun d ↦ AddMonoidAlgebra.lsingle d ∘ₗ ι 𝒲 ∘ₗ (𝒰 d).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒰).toLinearMap

private theorem partsStep_of_mem {d : ℤ} {x : W} (hx : x ∈ 𝒰 d) :
    partsStep 𝒲 (𝒰 := 𝒰) x = AddMonoidAlgebra.single d (ι 𝒲 x) := by
  simp only [partsStep, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply]
  rw [decompose_of_mem 𝒰 hx, ← lof_eq_of k, toModule_lof]
  rfl

private theorem partsStep_comm (h : Compatible 𝒲 𝒰) (i j : ℤ) (x : W) (hx : x ∈ 𝒲 i) (y : W)
    (hy : y ∈ 𝒲 j) : partsStep 𝒲 (𝒰 := 𝒰) x * partsStep 𝒲 (𝒰 := 𝒰) y =
      (i * j).negOnePow • (partsStep 𝒲 (𝒰 := 𝒰) y * partsStep 𝒲 (𝒰 := 𝒰) x) := by
  induction hx using h.induction with
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, add_mul, mul_add, smul_add, h, h']
  | homogeneous d x hx hx' =>
    induction hy using h.induction with
    | zero => simp
    | add y y' _ _ h h' => rw [map_add, add_mul, mul_add, smul_add, h, h']
    | homogeneous e y hy hy' =>
      rw [partsStep_of_mem hx', partsStep_of_mem hy', AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, ι_mul_ι hx hy, add_comm d e]
      rcases Int.units_eq_one_or (i * j).negOnePow with h | h <;> simp [h]

/-- There is a linear map to the families of words, indexed by the weights, that sends a word `c` of
total weight `D` to the family with the entry `c` at `D` and zero elsewhere. -/
private theorem exists_wordParts (h : Compatible 𝒲 𝒰) :
    ∃ Θ : GSym 𝒲 →ₗ[k] ℤ → GSym 𝒲, ∀ D, ∀ c ∈ wordWeight 𝒲 𝒰 D, Θ c = Pi.single D c := by
  let F := lift (partsStep 𝒲 (𝒰 := 𝒰)) (partsStep_comm h)
  have key : ∀ D, ∀ c ∈ wordWeight 𝒲 𝒰 D, F c = AddMonoidAlgebra.single D c := by
    intro D c hc
    induction hc using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
    | smul r a _ ha => rw [map_smul, ha, AddMonoidAlgebra.smul_single]
    | mem c h =>
      induction h with
      | one => rw [map_one]; rfl
      | @cons i d D x c hx hx' hc ih =>
        rw [map_mul, ih, lift_ι, partsStep_of_mem hx', AddMonoidAlgebra.single_mul_single]
  refine ⟨LinearMap.pi fun D ↦ (FunLike.evalLinearMap k (ℤ →₀ GSym 𝒲) D) ∘ₗ
    ((AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ F.toLinearMap), fun D c hc ↦ ?_⟩
  funext e
  have := key D c hc
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, this]
  exact (Finsupp.single_apply ..).trans (by rw [Pi.single_apply, eq_comm])

end Parts

/-- The words of given total weight form a grading of `GSym 𝒲`. -/
theorem isInternal_wordWeight [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) :
    IsInternal (wordWeight 𝒲 𝒰) := by
  obtain ⟨Θ, hΘ⟩ := exists_wordParts h
  refine isInternal_of_projections (fun D ↦ LinearMap.proj D ∘ₗ Θ)
    (fun D c hc ↦ by simp [hΘ D c hc]) (fun D c hc e he ↦ by simp [hΘ D c hc, he]) fun c ↦ ?_
  induction c using Decomposition.inductionOn (gr 𝒲) with
  | zero => exact zero_mem _
  | @homogeneous i c =>
    have le : (⨆ D, wordWeight 𝒲 𝒰 D ⊓ gr 𝒲 i) ≤ ⨆ D, wordWeight 𝒲 𝒰 D :=
      iSup_mono fun D ↦ inf_le_left
    exact le (mem_iSup_wordWeight h _ c.2)
  | add a b ha hb => exact add_mem ha hb

/-- The grading of `GSym 𝒲` by the total weight. -/
@[instance_reducible]
def wordDecomposition [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) : Decomposition (wordWeight 𝒲 𝒰) :=
  (isInternal_wordWeight h).chooseDecomposition

/-- Two linear maps are equal if they agree on the words of every total weight. -/
theorem hom_ext_wordWeight [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) {f g : GSym 𝒲 →ₗ[k] N}
    (eq : ∀ D, ∀ c ∈ wordWeight 𝒲 𝒰 D, f c = g c) : f = g :=
  letI := wordDecomposition h
  hom_ext_of_mem (𝒲 := wordWeight 𝒲 𝒰) eq

theorem ι_mul_mem_wordWeight [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) {d D : ℤ} {x : W}
    (hx : x ∈ 𝒰 d) {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    ι 𝒲 x * c ∈ wordWeight 𝒲 𝒰 (d + D) := by
  induction hx using h.symm.induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | homogeneous i x hx hx' => exact ι_mul_mem_wordWeight_of_mem hx' hx hc

omit [Decomposition 𝒰] in
/-- The sign operator of `GSym 𝒲` preserves the total weight. -/
theorem sg_mem_wordWeight [Decomposition 𝒲] (m : ℤ) {D : ℤ} {c : GSym 𝒲}
    (hc : c ∈ wordWeight 𝒲 𝒰 D) : sg (gr 𝒲) m c ∈ wordWeight 𝒲 𝒰 D := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    induction h with
    | one => rw [sg_one]; exact one_mem_wordWeight
    | @cons i d D x c hx hx' hc ih =>
      rw [sg_ι_mul hx]
      exact units_smul_mem _ _ (ι_mul_mem_wordWeight_of_mem hx hx' ih)

omit [Decomposition 𝒰] in
/-- The part of arity one of a word of weight `D` has weight `D`. -/
theorem letter_mem_of_mem_wordWeight {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    letter 𝒲 c ∈ 𝒰 D := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    cases h with
    | one => simp
    | cons hx hx' hc =>
      rw [letter_ι_mul]
      cases hc with
      | one => simpa using hx'
      | cons => simp

/-! ### Maps that shift the weight -/

variable (𝒲 𝒰 𝒩) in
/-- The map `f` raises the total weight by `e`. -/
def HasWeight (e : ℤ) (f : GSym 𝒲 →ₗ[k] N) : Prop :=
  ∀ D, ∀ c ∈ wordWeight 𝒲 𝒰 D, f c ∈ 𝒩 (D + e)

omit [Decomposition 𝒰] in
theorem HasWeight.curry {e d : ℤ} {f : GSym 𝒲 →ₗ[k] N} (hf : HasWeight 𝒲 𝒰 𝒩 e f) {i : ℤ} {x : W}
    (hx : x ∈ 𝒲 i) (hx' : x ∈ 𝒰 d) : HasWeight 𝒲 𝒰 𝒩 (e + d) (curry f x) := fun D c hc ↦ by
  have := hf _ _ (ι_mul_mem_wordWeight_of_mem hx hx' hc)
  rwa [curry_apply, show D + (e + d) = d + D + e by ring]

/-- The coderivation of a homogeneous map raises the total weight by the same number as the map. -/
theorem HasWeight.coder [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) {m e : ℤ} {f : GSym 𝒲 →ₗ[k] W}
    (hf : IsHomog (gr 𝒲) 𝒲 m f) (hf' : HasWeight 𝒲 𝒰 𝒰 e f) :
    HasWeight 𝒲 𝒰 (wordWeight 𝒲 𝒰) e (GSym.coder f) := by
  intro D c hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c hc =>
    induction hc generalizing m e f with
    | one =>
      rw [coder_one, ← mul_one (ι 𝒲 _), add_comm]
      exact ι_mul_mem_wordWeight h (by simpa using hf' 0 1 one_mem_wordWeight) one_mem_wordWeight
    | @cons i d D x c hx hx' hc ih =>
      rw [coder_ι_mul hf hx]
      refine add_mem ?_ (units_smul_mem _ _ ?_)
      · have := ih (isHomog_curry hf hx) (hf'.curry hx hx')
        rwa [show d + D + e = D + (e + d) by ring]
      · rw [add_assoc]
        exact ι_mul_mem_wordWeight_of_mem hx hx' (ih hf hf')

/-- The component of weight zero of a linear map: on words of weight `D` it is the component of
weight `D` of the value. -/
def weightZero [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) (f : GSym 𝒲 →ₗ[k] W) : GSym 𝒲 →ₗ[k] W :=
  letI := wordDecomposition h
  DirectSum.toModule k ℤ W (fun D ↦ degCut 𝒰 (· = D) ∘ₗ f ∘ₗ (wordWeight 𝒲 𝒰 D).subtype) ∘ₗ
    (decomposeLinearEquiv (wordWeight 𝒲 𝒰)).toLinearMap

section Zero

variable [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) {f g : GSym 𝒲 →ₗ[k] W}

theorem weightZero_apply {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    weightZero h f c = decompose 𝒰 (f c) D := by
  let := wordDecomposition h
  rw [weightZero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem _ hc, ← lof_eq_of k, toModule_lof, ← degCut_eq]
  rfl

theorem hasWeight_weightZero : HasWeight 𝒲 𝒰 𝒰 0 (weightZero h f) := fun D c hc ↦ by
  rw [weightZero_apply h hc, add_zero]
  exact (decompose 𝒰 (f c) D).2

theorem weightZero_add : weightZero h (f + g) = weightZero h f + weightZero h g :=
  hom_ext_wordWeight h fun D c hc ↦ by
    simp only [LinearMap.add_apply, weightZero_apply h hc, decompose_add, DirectSum.add_apply,
      Submodule.coe_add]

theorem weightZero_eq_self (hf : HasWeight 𝒲 𝒰 𝒰 0 f) : weightZero h f = f :=
  hom_ext_wordWeight h fun D c hc ↦ by
    rw [weightZero_apply h hc]
    exact decompose_of_mem_same _ (by simpa using hf D c hc)

theorem weightZero_mem {Γ : Type*} [AddCommMonoid Γ] (w : ℤ → Γ) {γ : Γ} {S : Submodule k W}
    (hf : ∀ c ∈ wt 𝒲 w γ, f c ∈ S) (hS : ∀ x ∈ S, ∀ D, (decompose 𝒰 x D : W) ∈ S) {c : GSym 𝒲}
    (hc : c ∈ wt 𝒲 w γ) : weightZero h f c ∈ S := by
  have key : (⨆ D, wordWeight 𝒲 𝒰 D ⊓ wt 𝒲 w γ) ≤ S.comap (weightZero h f) :=
    iSup_le fun D b hb ↦ by
      rw [Submodule.mem_comap, weightZero_apply h hb.1]
      exact hS _ (hf b hb.2) D
  exact key (mem_iSup_wordWeight h w hc)

theorem isHomog_weightZero {m : ℤ} (hf : IsHomog (gr 𝒲) 𝒲 m f) :
    IsHomog (gr 𝒲) 𝒲 m (weightZero h f) := fun i _ hc ↦
  weightZero_mem h _ (hf i) (h (i + m)) hc

theorem vanishLE_weightZero {n : ℕ} (hf : VanishLE n f) : VanishLE n (weightZero h f) :=
  fun s hs _ hc ↦ (Submodule.mem_bot k).mp <|
    weightZero_mem h _ (S := ⊥) (fun c hc ↦ (Submodule.mem_bot k).mpr (hf s hs c hc))
      (fun x hx D ↦ by rw [(Submodule.mem_bot k).mp hx]; simp) hc

end Zero

/-! ### The operations with a given number of inputs -/

variable (𝒲) in
/-- The operation with `n` inputs that is given by `f`: the value of `f` on their product. -/
def nary (f : GSym 𝒲 →ₗ[k] N) {n : ℕ} (x : Fin n → W) : N :=
  f (List.ofFn fun j ↦ ι 𝒲 (x j)).prod

/-- The weight of the value of an operation is the sum of the weights of the inputs and the weight
of the operation. -/
theorem HasWeight.nary_mem [Decomposition 𝒲] (h : Compatible 𝒲 𝒰) {e : ℤ} {f : GSym 𝒲 →ₗ[k] N}
    (hf : HasWeight 𝒲 𝒰 𝒩 e f) {n : ℕ} {x : Fin n → W} {D : Fin n → ℤ} (hx : ∀ j, x j ∈ 𝒰 (D j)) :
    nary 𝒲 f x ∈ 𝒩 (∑ j, D j + e) := by
  refine hf _ _ ?_
  induction n with
  | zero => simpa using one_mem_wordWeight
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact ι_mul_mem_wordWeight h (hx 0) (ih fun j ↦ hx j.succ)

omit [Decomposition 𝒰] in
theorem prod_ι_mem_ar [Decomposition 𝒲] {n : ℕ} (x : Fin n → W) :
    (List.ofFn fun j ↦ ι 𝒲 (x j)).prod ∈ ar 𝒲 n := by
  induction n with
  | zero => simpa using one_mem_wt (𝒲 := 𝒲) fun _ ↦ (1 : ℕ)
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact ι_mul_mem_ar_succ _ (ih fun j ↦ x j.succ)

omit [Decomposition 𝒰] in
/-- A linear map that vanishes on all products of `n` homogeneous letters vanishes on all words with
`n` letters. -/
theorem eq_zero_of_nary {f : GSym 𝒲 →ₗ[k] N} {n : ℕ}
    (hf : ∀ x : Fin n → W, (∀ j, ∃ i, x j ∈ 𝒲 i) → nary 𝒲 f x = 0) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 n) : f c = 0 := by
  have words : ∀ {l : List ℤ} {c : GSym 𝒲}, Word l c →
      ∃ x : Fin l.length → W, (∀ j, ∃ i, x j ∈ 𝒲 i) ∧ c = (List.ofFn fun j ↦ ι 𝒲 (x j)).prod := by
    intro l c hl
    induction hl with
    | one => exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
    | @cons i x hx l c hc ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      refine ⟨Fin.cons x y, Fin.cases ⟨i, hx⟩ hy, ?_⟩
      simp [List.ofFn_succ]
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c hc =>
    obtain ⟨l, hl, rfl⟩ := hc
    obtain ⟨x, hx, rfl⟩ := words hl
    have : (l.map fun _ ↦ 1).sum = l.length := by simp
    rw [this] at hf
    exact hf x hx

end Resolution
