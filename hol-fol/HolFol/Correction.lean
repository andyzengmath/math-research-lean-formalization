module

public import HolFol.HomComplex

/-!
# Correction of the higher Jacobi identities

Let `s` be the data of an `L∞`-algebroid without the higher Jacobi identities, whose unary bracket
is the differential of a dg module `𝓦`. Let `𝓝` be a filtered dg submodule with acyclic graded
pieces on which the anchors vanish and which is an ideal for the brackets, and suppose that the
Jacobiator has values in `𝓝`. Suppose also that `k` contains the rational numbers, that `𝓐` has no
nonzero elements of negative degree, that `𝓦` is graded projective with generators in degrees which
are bounded above, and that the filtration of `𝓝` is finite. Then the brackets with at least two
inputs can be changed by multilinear maps with values in `𝓝` so that all higher Jacobi identities
hold. This is the inductive part of the proof of Theorem `thm:adapted-transfer`: the obstruction in
each arity is closed by the Bianchi identity, and therefore exact by relative acyclicity.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

namespace PreLInfAlgebroid

section Update

variable {𝓦 : GrModule 𝓐 W}

omit [IsScalarTower k A W] in
/-- A letter is a word with one letter. -/
theorem ι_mem_ar_one (x : W) : ι 𝓦.gr x ∈ ar 𝓦.gr 1 := by
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => rw [map_zero]; exact zero_mem _
  | homogeneous x => exact ι_mem_wt (w := fun _ ↦ 1) x.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The data `s` with the bracket `s.q` replaced by `s.q + t`, where `t` is multilinear over the
graded algebra and the anchors vanish on the values of the coderivation `coder t`. -/
noncomputable def update (s : PreLInfAlgebroid 𝓦) (t : GSym 𝓦.gr →ₗ[k] W)
    (ht : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 t) (ht1 : t 1 = 0) (ht' : IsLin 𝓦 1 t)
    (htQ : ∀ a c, s.Q a (coder t c) = 0) : PreLInfAlgebroid 𝓦 where
  q := s.q + t
  Q := s.Q
  isHomog_q := s.isHomog_q.add ht
  q_one := by rw [LinearMap.add_apply, s.q_one, ht1, add_zero]
  isHomog_Q := s.isHomog_Q
  Q_one := s.Q_one
  Q_mul := s.Q_mul
  isLin_Q := s.isLin_Q
  leibniz := fun ha hx c ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, s.leibniz ha hx, ht' ha, one_mul, smul_add,
      smul_add, add_right_comm]
  Q_Q := fun {i a} ha c ↦ by
    rw [coder_add, LinearMap.add_apply, map_add, htQ, add_zero]
    exact s.Q_Q ha c

/-- The brackets with at most `n` inputs satisfy the higher Jacobi identities with at most `n`
inputs. -/
def JacobiLE (s : PreLInfAlgebroid 𝓦) (n : ℕ) : Prop := VanishLE n (s.q ∘ₗ coder s.q)

omit [IsScalarTower k A W] in
/-- The Bianchi identity `q ∘ coder R = R ∘ coder q` for the Jacobiator `R = q ∘ coder q`. -/
theorem bianchi (s : PreLInfAlgebroid 𝓦) (c : GSym 𝓦.gr) :
    s.q (coder (s.q ∘ₗ coder s.q) c) = s.q (coder s.q (coder s.q c)) := by
  rw [← coder_comp_coder s.isHomog_q s.q_one, LinearMap.comp_apply]

omit [IsScalarTower k A W] in
/-- The part of lowest arity of the Jacobiator is closed. -/
theorem jacobiator_closed (s : PreLInfAlgebroid 𝓦) {δ : W →ₗ[k] W} (hs : ∀ x, s.q (ι 𝓦.gr x) = δ x)
    {n : ℕ} (hn : s.JacobiLE n) {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr (n + 1)) :
    δ (s.q (coder s.q c)) = s.q (coder s.q (der δ c)) := by
  have h := s.bianchi c
  rw [coder_apply_of_vanishLE hn hc, LinearMap.comp_apply, hs] at h
  rw [h]
  exact VanishLE.comp_coder hn s.q_one hs le_rfl hc

omit [IsScalarTower k A W] in
/-- The change of the Jacobiator in the lowest arity in which the brackets are changed. -/
theorem jacobiator_add (s : PreLInfAlgebroid 𝓦) {δ : W →ₗ[k] W} (hs : ∀ x, s.q (ι 𝓦.gr x) = δ x)
    {n : ℕ} (hn : 1 ≤ n) {t : GSym 𝓦.gr →ₗ[k] W} (ht : VanishLE n t) {r : ℕ} (hr : r ≤ n + 1)
    {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr r) :
    (s.q + t) (coder (s.q + t) c) = s.q (coder s.q c) + δ (t c) + t (der δ c) := by
  have h1 : coder t c = ι 𝓦.gr (t c) := by
    rcases Nat.lt_or_ge n r with h | h
    · obtain rfl : r = n + 1 := by omega
      exact coder_apply_of_vanishLE ht hc
    · rw [ht.coder r h c hc, ht r h c hc, map_zero]
  rw [coder_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, h1, hs,
    ht 1 hn _ (ι_mem_ar_one _), add_zero, ht.comp_coder s.q_one hs hr hc]

end Update

section Correction

variable {𝓦 : DGModule 𝓐 W}

/-- The hypotheses under which the Jacobiator of `s` can be corrected by maps with values in `𝓝`. -/
structure Correctable (s : PreLInfAlgebroid 𝓦.toGrModule) (𝓝 : FilModule 𝓐 W) : Prop where
  /-- The unary bracket is the differential. -/
  q_ι : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x
  d_eq : 𝓝.d = 𝓦.d
  gr_le : ∀ m, 𝓝.gr m ≤ 𝓦.gr m
  /-- `𝓝` is an ideal for the brackets. -/
  q_mem : ∀ {i j x c}, x ∈ 𝓝.gr i → c ∈ GSym.gr 𝓦.gr j → s.q (ι 𝓦.gr x * c) ∈ 𝓝.gr (i + j + 1)
  /-- The anchors vanish on `𝓝`. -/
  Q_eq_zero : ∀ {i x}, x ∈ 𝓝.gr i → ∀ a c, s.Q a (ι 𝓦.gr x * c) = 0
  /-- The Jacobiator has values in `𝓝`. -/
  jacobiator_mem : IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 2 (s.q ∘ₗ coder s.q)

omit [IsScalarTower k A W] in
/-- Let `t` be a homogeneous map with values in `𝓝`. A linear map sends the values of `coder t` to a
submodule if it sends all words with a letter in `𝓝` to this submodule. -/
theorem map_coder_mem {X : Type*} [AddCommGroup X] [Module k X] {𝓝 : FilModule 𝓐 W} {m : ℤ}
    {t : GSym 𝓦.gr →ₗ[k] W} (ht : IsHomog (GSym.gr 𝓦.gr) 𝓝.gr m t) (g : GSym 𝓦.gr →ₗ[k] X)
    (S : Submodule k X) {i : ℤ}
    (hg : ∀ j l, j + l = i + m → ∀ x ∈ 𝓝.gr j, ∀ c ∈ GSym.gr 𝓦.gr l, g (ι 𝓦.gr x * c) ∈ S)
    {c : GSym 𝓦.gr} (hc : c ∈ GSym.gr 𝓦.gr i) : g (coder t c) ∈ S :=
  lift_comul_mem_gr hc (mulι ∘ₗ t) (S.comap g) fun j l hjl a ha b hb ↦
    hg (j + m) l (by omega) _ (ht j a ha) b hb

omit [IsScalarTower k A W] in
/-- If `s` is correctable, then the anchors vanish on the values of `coder t`, for a homogeneous map
`t` with values in `𝓝`. -/
theorem Correctable.Q_coder {s : PreLInfAlgebroid 𝓦.toGrModule} {𝓝 : FilModule 𝓐 W}
    (hs : s.Correctable 𝓝) {m : ℤ} {t : GSym 𝓦.gr →ₗ[k] W}
    (ht : IsHomog (GSym.gr 𝓦.gr) 𝓝.gr m t) (a : A) (c : GSym 𝓦.gr) : s.Q a (coder t c) = 0 := by
  induction c using Decomposition.inductionOn (GSym.gr 𝓦.gr) with
  | zero => rw [map_zero, map_zero]
  | homogeneous c =>
    refine (Submodule.mem_bot k).1 (map_coder_mem ht (s.Q a) ⊥ (fun j l _ x hx c _ ↦ ?_) c.2)
    rw [hs.Q_eq_zero hx, Submodule.mem_bot]
  | add c c' h h' => rw [map_add, map_add, h, h', add_zero]

/-- The part of the Jacobiator on words with `n` letters is an element of degree two of the complex
of multilinear maps. -/
theorem Correctable.glue_jacobiator_mem {s : PreLInfAlgebroid 𝓦.toGrModule} {𝓝 : FilModule 𝓐 W}
    (hs : s.Correctable 𝓝) (n : ℕ) :
    GSym.glue (fun r ↦ if r = n then s.q ∘ₗ coder s.q else 0) ∈ (funModule 𝓦 𝓝 n).gr 2 := by
  refine ⟨isHomog_glue (𝓦 := 𝓦.toGrModule) fun r ↦ ?_, IsLin.glue fun r ↦ ?_, fun r hr c hc ↦ ?_⟩
  · split_ifs
    · exact hs.jacobiator_mem
    · exact isHomog_zero _
  · split_ifs
    · exact s.isLin_jacobiator
    · exact IsLin.zero
  · rw [glue_apply _ hc, ite_eq_right hr, LinearMap.zero_apply]

/-- One step of the correction. -/
theorem exists_correction_step [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule)
    (h𝓑 : 𝓑.BoundedAbove) {𝓝 : FilModule 𝓐 W} (h𝓝 : 𝓝.Acyclic) {K : ℕ} (hK : 𝓝.fil K = ⊥)
    {s : PreLInfAlgebroid 𝓦.toGrModule} (hs : s.Correctable 𝓝) {n : ℕ} (hn : 1 ≤ n)
    (hJ : s.JacobiLE n) :
    ∃ s' : PreLInfAlgebroid 𝓦.toGrModule, s'.Correctable 𝓝 ∧ s'.JacobiLE (n + 1) ∧ s'.Q = s.Q ∧
      VanishLE n (s'.q - s.q) ∧ IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 (s'.q - s.q) := by
  -- the part `R` of lowest arity of the Jacobiator is closed, and therefore exact
  have hR := hs.glue_jacobiator_mem (n + 1)
  set R := GSym.glue (fun r ↦ if r = n + 1 then s.q ∘ₗ coder s.q else 0) with hRdef
  have hR1 : ∀ c ∈ ar 𝓦.gr (n + 1), R c = s.q (coder s.q c) := fun c hc ↦ by
    rw [hRdef, glue_apply _ hc, ite_eq_left rfl, LinearMap.comp_apply]
  have hdR : (funModule 𝓦 𝓝 (n + 1)).d R = 0 := by
    refine hom_ext_ar fun r c hc ↦ ?_
    rw [funModule_d_apply 𝓦 𝓝 hR, LinearMap.zero_apply]
    by_cases hr : r = n + 1
    · subst hr
      rw [hR1 c hc, hR1 _ (der_mem_ar _ hc), hs.d_eq, s.jacobiator_closed hs.q_ι hJ hc,
        Int.negOnePow_even 2 even_two, one_smul, sub_self]
    · rw [hR.2.2 r hr c hc, hR.2.2 r hr _ (der_mem_ar _ hc), map_zero, smul_zero, sub_zero]
  have hK' : (funModule 𝓦 𝓝 (n + 1)).fil K = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ LinearMap.ext fun c ↦ ?_
    have h : f c ∈ 𝓝.fil K := hf c
    rwa [hK, Submodule.mem_bot] at h
  obtain ⟨y, hy, hdy⟩ := (acyclic_funModule h𝓐 𝓑 h𝓑 h𝓝 (n + 1)).exists_d_eq hK' hR hdR
  rw [show (2 : ℤ) - 1 = 1 by norm_num] at hy
  have hdt := funModule_d_apply 𝓦 𝓝 ((funModule 𝓦 𝓝 (n + 1)).gr 1 |>.neg_mem hy)
  obtain ⟨ht, ht', ht0⟩ := (funModule 𝓦 𝓝 (n + 1)).gr 1 |>.neg_mem hy
  rw [map_neg, hdy] at hdt
  generalize -y = t at ht ht' ht0 hdt
  have htn : VanishLE n t := fun r hr c hc ↦ ht0 r (by omega) c hc
  have htW : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 t := fun i c hc ↦ hs.gr_le _ (ht i c hc)
  let s' := s.update t htW (htn 0 (Nat.zero_le n) 1 (one_mem_wt _)) ht' (hs.Q_coder ht)
  have hq : s'.q = s.q + t := rfl
  have hQ : s'.Q = s.Q := rfl
  have hsub : s'.q - s.q = t := by rw [hq, add_sub_cancel_left]
  refine ⟨s', ⟨fun x ↦ ?_, hs.d_eq, hs.gr_le, fun {i j x c} hx hc ↦ ?_, fun hx a c ↦ ?_,
    fun i c hc ↦ ?_⟩, fun r hr c hc ↦ ?_, hQ, by rwa [hsub], by rwa [hsub]⟩
  · rw [hq, LinearMap.add_apply, htn 1 hn _ (ι_mem_ar_one (𝓦 := 𝓦.toGrModule) x), add_zero, hs.q_ι]
  · rw [hq, LinearMap.add_apply]
    exact add_mem (hs.q_mem hx hc) (ht _ _ (ι_mul_mem_gr (hs.gr_le _ hx) hc))
  · rw [hQ, hs.Q_eq_zero hx]
  · have h1 := hs.jacobiator_mem i c hc
    have h2 := map_coder_mem ht s.q (𝓝.gr (i + 2)) (fun j l hjl x hx b hb ↦ by
      have := hs.q_mem hx hb
      rwa [show j + l + 1 = i + 2 by omega] at this) hc
    have h3 := ht _ _ (isHomog_coder s'.isHomog_q i c hc)
    rw [add_assoc, one_add_one_eq_two] at h3
    have e : (s'.q ∘ₗ coder s'.q) c =
        (s.q ∘ₗ coder s.q) c + s.q (coder t c) + t (coder s'.q c) := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hq, LinearMap.add_apply, ← map_add,
        ← LinearMap.add_apply (coder s.q), ← coder_add]
    rw [e]
    exact add_mem (add_mem h1 h2) h3
  · rw [LinearMap.comp_apply, hq, s.jacobiator_add hs.q_ι hn htn hr hc]
    by_cases h : r = n + 1
    · subst h
      have := hdt c
      rw [LinearMap.neg_apply, hR1 c hc, hs.d_eq, Int.negOnePow_one, Units.neg_smul, one_smul,
        sub_neg_eq_add] at this
      rw [add_assoc, ← this, add_neg_cancel]
    · have h0 : s.q (coder s.q c) = 0 := hJ r (by omega) c hc
      rw [h0, ht0 r h c hc, ht0 r h _ (der_mem_ar _ hc), map_zero, add_zero, add_zero]

omit [IsScalarTower k A W] in
/-- The brackets of `s` satisfy the higher Jacobi identities with at most one input. -/
theorem Correctable.jacobiLE_one {s : PreLInfAlgebroid 𝓦.toGrModule} {𝓝 : FilModule 𝓐 W}
    (hs : s.Correctable 𝓝) : s.JacobiLE 1 := by
  intro r hr c hc
  have h0 : VanishLE 0 s.q := vanishLE_zero_of_map_one s.q_one
  rw [LinearMap.comp_apply]
  rcases Nat.lt_or_ge 0 r with h | h
  · obtain rfl : r = 1 := by omega
    obtain ⟨x, rfl⟩ : ∃ x, ι 𝓦.gr x = c := ⟨_, (eq_ι_letter_of_mem_ar_one hc).symm⟩
    rw [coder_apply_of_vanishLE h0 hc, hs.q_ι, hs.q_ι, 𝓦.d_d]
  · rw [h0.coder r h c hc, map_zero]

/-- The sequence of corrections. -/
theorem Correctable.exists_seq [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg)
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) {𝓝 : FilModule 𝓐 W} (h𝓝 : 𝓝.Acyclic) {K : ℕ}
    (hK : 𝓝.fil K = ⊥) {s : PreLInfAlgebroid 𝓦.toGrModule} (hs : s.Correctable 𝓝) :
    ∃ u : ℕ → PreLInfAlgebroid 𝓦.toGrModule, (∀ n, (u n).Correctable 𝓝) ∧
      (∀ n, (u n).JacobiLE (n + 1)) ∧ (∀ n, (u n).Q = s.Q) ∧
      (∀ n, IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 ((u n).q - s.q)) ∧
      ∀ n, VanishLE (n + 1) ((u (n + 1)).q - (u n).q) := by
  let P : ℕ → PreLInfAlgebroid 𝓦.toGrModule → Prop := fun n s' ↦
    s'.Correctable 𝓝 ∧ s'.JacobiLE (n + 1) ∧ s'.Q = s.Q ∧
      IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 (s'.q - s.q)
  have step : ∀ n (s₁ : {s' // P n s'}),
      ∃ s₂ : {s' // P (n + 1) s'}, VanishLE (n + 1) (s₂.1.q - s₁.1.q) := by
    rintro n ⟨s₁, h1, h2, h3, h4⟩
    obtain ⟨s₂, h1', h2', h3', h5, h4'⟩ :=
      exists_correction_step h𝓐 𝓑 h𝓑 h𝓝 hK h1 (Nat.le_add_left 1 n) h2
    refine ⟨⟨s₂, h1', h2', h3'.trans h3, ?_⟩, h5⟩
    rw [← sub_add_sub_cancel s₂.q s₁.q s.q]
    exact h4'.add h4
  choose f hf using step
  have h0 : P 0 s := ⟨hs, hs.jacobiLE_one, rfl, by rw [sub_self]; exact isHomog_zero _⟩
  let u : ∀ n, {s' // P n s'} := fun n ↦ Nat.rec ⟨s, h0⟩ f n
  exact ⟨fun n ↦ (u n).1, fun n ↦ (u n).2.1, fun n ↦ (u n).2.2.1, fun n ↦ (u n).2.2.2.1,
    fun n ↦ (u n).2.2.2.2, fun n ↦ hf n (u n)⟩

/-- **Correction of the higher Jacobi identities.** -/
theorem Correctable.exists_lInfAlgebroid [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg)
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) {𝓝 : FilModule 𝓐 W} (h𝓝 : 𝓝.Acyclic) {K : ℕ}
    (hK : 𝓝.fil K = ⊥) {s : PreLInfAlgebroid 𝓦.toGrModule} (hs : s.Correctable 𝓝) :
    ∃ t : LInfAlgebroid 𝓦.toGrModule, t.Q = s.Q ∧ (∀ x, t.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 (t.q - s.q) := by
  obtain ⟨u, hu, hJ, hQ, hN, hV⟩ := hs.exists_seq h𝓐 𝓑 h𝓑 h𝓝 hK
  -- on words with `r` letters, the brackets `(u n).q` do not depend on `n ≥ r`
  set q : GSym 𝓦.gr →ₗ[k] W := GSym.glue fun r ↦ (u r).q with hq
  have hstab : ∀ r, ∀ c ∈ ar 𝓦.gr r, ∀ n, (u (r + n)).q c = (u r).q c := by
    intro r c hc n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← sub_eq_zero, ← LinearMap.sub_apply]
      exact hV (r + n) r (by omega) c hc
  have hqV : ∀ n, VanishLE n (q - (u n).q) := by
    intro n r hr c hc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [LinearMap.sub_apply, hq, glue_apply _ hc, hstab r c hc m, sub_self]
  have hqeq : ∀ {n : ℕ} {c}, c ∈ arLE 𝓦.gr n → q c = (u n).q c := fun {n c} hc ↦
    sub_eq_zero.1 ((hqV n).apply_eq_zero hc)
  have hcoder : ∀ {n : ℕ} {c}, c ∈ ar 𝓦.gr n → coder q c = coder (u n).q c := fun {n c} hc ↦ by
    have := (hqV n).coder n le_rfl c hc
    rwa [coder_sub, LinearMap.sub_apply, sub_eq_zero] at this
  have hleib : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → ∀ c, q (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • q (ι 𝓦.gr x * c) + s.Q a (sg (GSym.gr 𝓦.gr) j c) • x := by
    intro i j a x ha hx c
    induction c using Decomposition.inductionOn (ar 𝓦.gr) with
    | zero => simp only [mul_zero, map_zero, smul_zero, zero_smul, add_zero]
    | @homogeneous r c =>
      rw [hqeq (ar_le_arLE le_rfl (ι_mul_mem_ar (𝓦.smul_mem ha hx) c.2)),
        hqeq (ar_le_arLE le_rfl (ι_mul_mem_ar hx c.2)), (u (r + 1)).leibniz ha hx, hQ]
    | add c c' h h' =>
      rw [mul_add, mul_add, map_add, map_add, map_add, map_add, h, h', smul_add, smul_add, add_smul,
        add_add_add_comm]
  have hQQ : ∀ {i a}, a ∈ 𝓐.gr i → ∀ c,
      ins (s.Q a) s.Q c + i.negOnePow • s.Q a (coder q c) = 0 := by
    intro i a ha c
    induction c using Decomposition.inductionOn (ar 𝓦.gr) with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | @homogeneous r c =>
      have := (u r).Q_Q ha (c : GSym 𝓦.gr)
      rwa [hQ, ← hcoder c.2] at this
    | add c c' h h' =>
      rw [map_add, map_add, map_add, smul_add, add_add_add_comm, h, h', add_zero]
  have hjac : ∀ c, q (coder q c) = 0 := by
    intro c
    induction c using Decomposition.inductionOn (ar 𝓦.gr) with
    | zero => rw [map_zero, map_zero]
    | @homogeneous r c =>
      rw [hcoder c.2, hqeq (coder_mem_arLE_self (u r).q_one c.2)]
      exact hJ r r (Nat.le_succ r) c c.2
    | add c c' h h' => rw [map_add, map_add, h, h', add_zero]
  refine ⟨{ q := q
            Q := s.Q
            isHomog_q := isHomog_glue (𝓦 := 𝓦.toGrModule) fun r ↦ (u r).isHomog_q
            q_one := by rw [hq, glue_apply _ (one_mem_wt _), (u 0).q_one]
            isHomog_Q := s.isHomog_Q
            Q_one := s.Q_one
            Q_mul := s.Q_mul
            isLin_Q := s.isLin_Q
            leibniz := hleib
            Q_Q := hQQ
            jacobi := hjac }, rfl, fun x ↦ ?_, ?_⟩
  · change q (ι 𝓦.gr x) = _
    rw [hq, glue_apply _ (ι_mem_ar_one (𝓦 := 𝓦.toGrModule) x), (hu 1).q_ι]
  · change IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 (q - s.q)
    have e : q - s.q = GSym.glue fun r ↦ (u r).q - s.q := hom_ext_ar fun r c hc ↦ by
      rw [LinearMap.sub_apply, hq, glue_apply _ hc, glue_apply _ hc, LinearMap.sub_apply]
    rw [e]
    exact isHomog_glue (𝓦 := 𝓦.toGrModule) hN

end Correction

end PreLInfAlgebroid

end HolFol
