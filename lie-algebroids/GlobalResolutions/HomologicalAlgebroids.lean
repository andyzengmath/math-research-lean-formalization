module

public import GlobalResolutions.CochainBrackets
public import GlobalResolutions.CochainComparison
public import HolFol.SymmetricBrackets

/-!
# `L∞`-algebroids in homological degrees

Let `A` be a commutative algebra over `ℝ`, for example the algebra `C^∞(M)`, and let `G i` be a
module over `A` for every `i ≥ 0`. Section 2 of the paper describes an `L∞`-algebroid on the complex
of the modules `G i` by operations `l_n` with `n ≥ 1` inputs on the sum of the modules `G i` and by
an `A`-linear anchor `ρ` from `G 0` to the derivations of `A`. The laws are the following.

* The operation `l_n` is linear over `ℝ` in each input, it is graded antisymmetric and it has degree
  `n - 2`.
* The differential is `∂ = -l_1`. It satisfies `∂² = 0`, and the operations satisfy the Jacobi
  identities.
* The anchor vanishes on the image of `∂`, and `ρ (l_2(x, y)) = [ρ x, ρ y]`. The anchor of a value
  of `l_n` with `n ≥ 3` is zero, because this value has positive degree.
* `l_2(x, a y) = a l_2(x, y) + ρ(x)(a) y`, and the operations `l_n` with `n ≠ 2` are linear over
  `A`.

The structure `AlgebroidLaw l ρ` consists of these laws. Here all operations are one function `l` on
the lists of elements of the sum of the modules, as in the file on the Jacobi identities.

The package `HolFol` has another notion of an `L∞`-algebroid. There all brackets are one map from
the words of a graded module `𝓦` in cohomological degrees to this module, and the anchor is a part
of the Chevalley–Eilenberg differential of the functions. Let `𝓦` be zero in all degrees `n ≥ 0`,
and let its part of degree `-(i + 1)` be identified with `G i`. We show that the two notions agree:
for all operations `l_n` with an anchor `ρ` which satisfy the laws there is exactly one
`L∞`-algebroid on `𝓦` with the operations `l_n` and the anchor `ρ`. So the `L∞`-algebroids on `𝓦`
correspond to the pairs `(l, ρ)` with the laws. The modules `G i` do not need to be finitely
generated or projective.

A module `𝓦` is not needed for the construction. The sum of the modules `G i`, where `G i` has the
degree `-(i + 1)`, is such a module. So the pair `(l, ρ)` defines an object of the category of
`L∞`-algebroids of `HolFol`. Its dg module is the suspension `E[1]` of the complex `E` of the
modules `G i`. The suspension changes the sign of the differential: `∂_{E[1]} (σ x) = -σ (∂ x)`.
Hence this is the dg module of the complex `⋯ → G 1 → G 0` with the differential `-∂ = l_1`.

## Main definitions

* `AlgebroidLaw l ρ`: the laws of an `L∞`-algebroid in the sense of Section 2.
* `AlgebroidLaw.toLInfAlgebroid`: the `L∞`-algebroid on `𝓦` which is given by `(l, ρ)`.
* `algebroidEquiv`: the bijection between the `L∞`-algebroids on `𝓦` and the pairs `(l, ρ)`.
* `AlgebroidLaw.boundary`: the components `G (i + 1) → G i` of the differential `∂`.
* `AlgebroidLaw.toLInfAlgebroidCat`: the object of the category of `L∞`-algebroids for `(l, ρ)`.

## Main results

* `AlgebroidLaw.smul_any`: the operations `l_n` with `n ≠ 2` are linear over `A` in each input.
* `AlgebroidLaw.pair_smul_right`, `AlgebroidLaw.pair_smul_left`: the Leibniz rules of `l_2` in both
  inputs.
* `algebroidLaw_homologicalBrackets`: the operations and the anchor of an `L∞`-algebroid on `𝓦`
  satisfy the laws.
* `existsUnique_homologicalBrackets_partAnchor`: operations and an anchor with the laws come from
  exactly one `L∞`-algebroid on `𝓦`.
* `AlgebroidLaw.homologicalBrackets_toLInfAlgebroidCat`,
  `AlgebroidLaw.partAnchor_toLInfAlgebroidCat`: the operations and the anchor of the object of the
  category are the given ones.
-/

@[expose] public section

open DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### Reduction to homogeneous inputs -/

section Slots

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)]

/-- Two functions on the lists of elements of the sum which are additive in each entry agree on the
lists of length `n` if they agree on the lists of `n` homogeneous elements. -/
theorem eq_of_slotInputs {M : Type*} [AddCommGroup M] {F H : List (⨁ i, G i) → M}
    (hF : ∀ v w x y, F (v ++ (x + y) :: w) = F (v ++ x :: w) + F (v ++ y :: w))
    (hH : ∀ v w x y, H (v ++ (x + y) :: w) = H (v ++ x :: w) + H (v ++ y :: w)) {n : ℕ}
    (h : ∀ w : List (Σ i, G i), w.length = n → F (slotInputs G w) = H (slotInputs G w))
    (w : List (⨁ i, G i)) (hw : w.length = n) : F w = H w := by
  have zero {F : List (⨁ i, G i) → M}
      (hF : ∀ v w x y, F (v ++ (x + y) :: w) = F (v ++ x :: w) + F (v ++ y :: w))
      (v w : List (⨁ i, G i)) : F (v ++ 0 :: w) = 0 := by
    have h₀ := hF v w 0 0
    rwa [add_zero, left_eq_add] at h₀
  suffices aux : ∀ v : List (Σ i, G i), v.length + w.length = n →
      F (slotInputs G v ++ w) = H (slotInputs G v ++ w) from
    aux [] (by rw [List.length_nil, zero_add, hw])
  clear hw
  induction w with
  | nil =>
    intro v hv
    rw [List.append_nil]
    exact h v hv
  | cons x w ih =>
    intro v hv
    induction x using DirectSum.induction_on with
    | zero => rw [zero hF, zero hH]
    | add x y hx hy => rw [hF, hH, hx hv, hy hv]
    | of i x =>
      have h₁ := ih (v ++ [⟨i, x⟩]) (by
        rw [List.length_append, List.length_singleton, ← hv, List.length_cons]
        omega)
      rwa [slotInputs, List.map_append, List.append_assoc] at h₁

end Slots

/-! ### The laws of Section 2 -/

section Laws

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)]

/-- **The laws of an `L∞`-algebroid in the sense of Section 2.** The value of `l` on a list of `n`
elements of the sum of the modules `G i` is the bracket `l_n`. The anchor `ρ` is defined on `G 0`,
and it is linear over `A` by its type. By the structure `BracketLaw` the brackets are linear over
`ℝ` in each input, they are graded antisymmetric, they have degree `n - 2`, and the value on the
empty list is zero.

In the geometric case `A` is the algebra `C^∞(M)`, and its derivations are the vector fields. The
formulation differs from the paper in the following points.

* In the general definition of the paper `A` is a commutative dg algebra over a field of
  characteristic zero. Here `A` is a commutative algebra over `ℝ` without grading and without
  differential.
* The general definition in the paper allows elements of negative degree. Here the modules are
  concentrated in the degrees `i ≥ 0`, as in the geometric part of Section 2. For modules in all
  degrees `HolFol.LInfAlgebroid.equivSymmetricOfHigher` describes the same structures by symmetric
  operations on the suspension.
* The paper also requires that the anchor vanishes on the values of `l_n` for `n ≥ 3`. This follows
  from the degrees (`BracketLaw.anchor_higher`).
* The two laws on the multiplication with functions are stated for homogeneous elements and for the
  last input. They imply the laws for the other inputs by antisymmetry (`AlgebroidLaw.smul_any`,
  `AlgebroidLaw.pair_smul_left`).
* In the paper the Leibniz rules contain the sign `(-1) ^ (n |a| + |a| ∑ |x_i|)`. It is `1` here,
  because all elements of `A` have degree zero. -/
structure AlgebroidLaw (l : List (⨁ i, G i) → ⨁ i, G i) (ρ : G 0 →ₗ[A] Derivation ℝ A A) : Prop
    extends BracketLaw G l where
  /-- The differential `∂ = -l_1` has square zero. -/
  differential_sq : toBracketLaw.differential ^ 2 = 0
  /-- The Jacobi identities in all arities. -/
  jacobi : JacobiIdentities G l
  /-- The anchor vanishes on the image of `∂`, and it maps the bracket `l_2` to the commutator of
  derivations. Here the anchor is extended by zero to the sum of the modules `G i`. -/
  anchor : AnchorIdentities G (ρ.restrictScalars ℝ) toBracketLaw.differential l
  /-- The Leibniz rule `l_2(x, a y) = a l_2(x, y) + ρ(x)(a) y`. -/
  pair_smul : ∀ (i j : ℕ) (x : G i) (a : A) (y : G j),
    l [DirectSum.of G i x, DirectSum.of G j (a • y)] =
      a • l [DirectSum.of G i x, DirectSum.of G j y] +
        anchorEnd G (ρ.restrictScalars ℝ) (DirectSum.of G i x) a • DirectSum.of G j y
  /-- The brackets with `n ≠ 2` inputs are linear over `A`. For `n = 1` this says that the
  differential is linear over `A`. -/
  smul_last : ∀ w : List (Σ i, G i), w.length ≠ 1 → ∀ (j : ℕ) (a : A) (y : G j),
    l (slotInputs G (w ++ [⟨j, a • y⟩])) = a • l (slotInputs G (w ++ [⟨j, y⟩]))

namespace AlgebroidLaw

variable {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}

/-- The anchor maps the bracket `l_2` to the commutator of derivations, for all elements of the sum
of the modules. -/
theorem anchor_pair (h : AlgebroidLaw l ρ) (x y : ⨁ i, G i) :
    ρ (l [x, y] 0) = ⁅ρ (x 0), ρ (y 0)⁆ :=
  Derivation.ext fun a => (LinearMap.congr_fun (h.anchor.2 x y) a).trans
    (Derivation.commutator_apply (D1 := ρ (x 0)) (D2 := ρ (y 0)) a).symm

/-- The brackets with `n ≠ 2` inputs are linear over `A` in each input, for homogeneous elements. -/
private theorem smul_slotInputs (h : AlgebroidLaw l ρ) (v w : List (Σ i, G i))
    (hn : v.length + w.length ≠ 1) (i : ℕ) (a : A) (x : G i) :
    l (slotInputs G (v ++ ⟨i, a • x⟩ :: w)) = a • l (slotInputs G (v ++ ⟨i, x⟩ :: w)) := by
  induction w generalizing v with
  | nil => exact h.smul_last v (by simpa using hn) i a x
  | cons y w ih =>
    obtain ⟨j, y⟩ := y
    have hs (z : G i) : l (slotInputs G (v ++ ⟨i, z⟩ :: ⟨j, y⟩ :: w)) =
        -koszul ((i : ℤ) * j) • l (slotInputs G ((v ++ [⟨j, y⟩]) ++ ⟨i, z⟩ :: w)) := by
      simpa [slotInputs] using h.swap (slotInputs G v) (slotInputs G w) i j z y
    have hi := ih (v ++ [(⟨j, y⟩ : Σ i, G i)]) (by
      rw [List.length_cons] at hn
      rw [List.length_append, List.length_singleton]
      omega)
    rw [hs, hs, hi, smul_comm]

/-- **The brackets with `n ≠ 2` inputs are linear over `A` in each input.** -/
theorem smul_any (h : AlgebroidLaw l ρ) (v w : List (⨁ i, G i)) (hn : v.length + w.length ≠ 1)
    (a : A) (x : ⨁ i, G i) : l (v ++ (a • x) :: w) = a • l (v ++ x :: w) := by
  refine eq_of_slotInputs (F := fun v => l (v ++ (a • x) :: w))
    (H := fun v => a • l (v ++ x :: w)) (fun v v' y z => ?_) (fun v v' y z => ?_)
    (fun v hv => ?_) v rfl
  · simpa using h.add v (v' ++ (a • x) :: w) y z
  · simpa using congrArg (a • ·) (h.add v (v' ++ x :: w) y z)
  rw [← hv] at hn
  refine eq_of_slotInputs (F := fun w => l (slotInputs G v ++ (a • x) :: w))
    (H := fun w => a • l (slotInputs G v ++ x :: w)) (fun w w' y z => ?_) (fun w w' y z => ?_)
    (fun w hw => ?_) w rfl
  · simpa using h.add (slotInputs G v ++ (a • x) :: w) w' y z
  · simpa using congrArg (a • ·) (h.add (slotInputs G v ++ x :: w) w' y z)
  rw [← hw] at hn
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, h.zero, smul_zero]
  | add x y hx hy => rw [smul_add, h.add, hx, hy, h.add, smul_add]
  | of i x =>
    have hs : a • DirectSum.of G i x = DirectSum.of G i (a • x) :=
      ((DirectSum.lof A ℕ G i).map_smul a x).symm
    rw [hs]
    simpa [slotInputs] using h.smul_slotInputs v w hn i a x

/-- The Leibniz rule `l_2(x, a y) = a l_2(x, y) + ρ(x)(a) y` for all elements of the sum of the
modules. -/
theorem pair_smul_right (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) (a : A) (y : ⨁ i, G i) :
    l [x, a • y] = a • l [x, y] + anchorEnd G (ρ.restrictScalars ℝ) x a • y := by
  have hl (x x' y : ⨁ i, G i) : l [x + x', y] = l [x, y] + l [x', y] := h.add [] [y] x x'
  have hr (x y y' : ⨁ i, G i) : l [x, y + y'] = l [x, y] + l [x, y'] := h.add [x] [] y y'
  have hl₀ (y : ⨁ i, G i) : l [0, y] = 0 := h.zero [] [y]
  have hr₀ (x : ⨁ i, G i) : l [x, 0] = 0 := h.zero [x] []
  induction x using DirectSum.induction_on with
  | zero => rw [hl₀, hl₀, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, add_zero]
  | add x x' hx hx' =>
    rw [hl, hl, hx, hx', map_add, LinearMap.add_apply, add_smul, smul_add]
    abel
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [smul_zero, hr₀, smul_zero, smul_zero, add_zero]
    | add y y' hy hy' =>
      rw [smul_add, hr, hr, hy, hy', smul_add, smul_add]
      abel
    | of j y =>
      have hs : a • DirectSum.of G j y = DirectSum.of G j (a • y) :=
        ((DirectSum.lof A ℕ G j).map_smul a y).symm
      rw [hs, h.pair_smul]

/-- The Leibniz rule in the first input: `l_2(a x, y) = a l_2(x, y) - ρ(y)(a) x`. The sign of the
exchange of `x` and `y` does not occur, because the anchor is zero on the elements of positive
degree. -/
theorem pair_smul_left (h : AlgebroidLaw l ρ) (a : A) (x y : ⨁ i, G i) :
    l [a • x, y] = a • l [x, y] - anchorEnd G (ρ.restrictScalars ℝ) y a • x := by
  have hl (x x' y : ⨁ i, G i) : l [x + x', y] = l [x, y] + l [x', y] := h.add [] [y] x x'
  have hr (x y y' : ⨁ i, G i) : l [x, y + y'] = l [x, y] + l [x, y'] := h.add [x] [] y y'
  have hl₀ (y : ⨁ i, G i) : l [0, y] = 0 := h.zero [] [y]
  have hr₀ (x : ⨁ i, G i) : l [x, 0] = 0 := h.zero [x] []
  induction y using DirectSum.induction_on with
  | zero => rw [hr₀, hr₀, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, sub_zero]
  | add y y' hy hy' =>
    rw [hr, hr, hy, hy', map_add, LinearMap.add_apply, add_smul, smul_add]
    abel
  | of j y =>
    induction x using DirectSum.induction_on with
    | zero => rw [smul_zero, hl₀, smul_zero, smul_zero, sub_zero]
    | add x x' hx hx' =>
      rw [smul_add, hl, hl, hx, hx', smul_add, smul_add]
      abel
    | of i x =>
      have hs : a • DirectSum.of G i x = DirectSum.of G i (a • x) :=
        ((DirectSum.lof A ℕ G i).map_smul a x).symm
      have h₁ := h.swap [] [] i j (a • x) y
      have h₂ := h.swap [] [] i j x y
      simp only [List.nil_append] at h₁ h₂
      rw [hs, h₁, h₂, h.pair_smul, smul_add, smul_comm, neg_smul, neg_smul, sub_eq_add_neg]
      congr 2
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Nat.cast_zero, mul_zero, koszul_zero, one_smul]
      · rw [anchorEnd_of_pos G _ hj, LinearMap.zero_apply, zero_smul, smul_zero]

/-- The differential `∂` is linear over `A`. -/
theorem differential_smul (h : AlgebroidLaw l ρ) (a : A) (x : ⨁ i, G i) :
    h.differential (a • x) = a • h.differential x := by
  have h₁ : l [a • x] = a • l [x] := h.smul_any [] [] (by simp) a x
  rw [h.unary, h.unary, smul_neg] at h₁
  exact neg_injective h₁

/-- The component `G (i + 1) → G i` of the differential `∂ = -l_1`. -/
def boundary (h : AlgebroidLaw l ρ) (i : ℕ) : G (i + 1) →ₗ[A] G i where
  toFun x := h.differential (DirectSum.of G (i + 1) x) i
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' a x := by
    have hs : DirectSum.of G (i + 1) (a • x) = a • DirectSum.of G (i + 1) x :=
      (DirectSum.lof A ℕ G (i + 1)).map_smul a x
    rw [hs, h.differential_smul]
    rfl

/-- The differential `∂` is the differential of the complex `⋯ → G 1 → G 0` of its components. -/
theorem complexD_boundary (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    complexD h.boundary x = h.differential x := by
  refine DFinsupp.ext fun i => ?_
  rw [complexD_apply]
  change h.differential (DirectSum.of G (i + 1) (x (i + 1))) i = h.differential x i
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [DirectSum.add_apply, map_add, map_add, map_add, DirectSum.add_apply,
      DirectSum.add_apply, hx, hy]
  | of j x =>
    rcases eq_or_ne (i + 1) j with rfl | hj
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hj, map_zero, map_zero,
        h.differential_slot j i x hj]
      rfl

/-- The components of the differential `∂` are a complex. -/
theorem boundary_boundary (h : AlgebroidLaw l ρ) (i : ℕ) (x : G (i + 2)) :
    h.boundary i (h.boundary (i + 1) x) = 0 := by
  have h₁ := LinearMap.congr_fun h.differential_sq (DirectSum.of G (i + 2) x)
  rw [pow_two] at h₁
  change h.differential (h.differential (DirectSum.of G (i + 2) x)) = 0 at h₁
  have h₂ := DFunLike.congr_fun h₁ i
  rwa [← h.complexD_boundary, complexD_apply] at h₂

end AlgebroidLaw

end Laws

/-! ### The operations of an `L∞`-algebroid satisfy the laws -/

variable {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W] [Module ℝ W] [Module A W]
  [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1)))
  (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)

/-- **The operations and the anchor of an `L∞`-algebroid on `𝓦` satisfy the laws of Section 2.** -/
theorem algebroidLaw_homologicalBrackets (s : LInfAlgebroid 𝓦) :
    AlgebroidLaw (homologicalBrackets e neg s) (partAnchor e s) where
  toBracketLaw := bracketLaw_homologicalBrackets e neg s
  differential_sq := (jacobi_homologicalBrackets e neg s).1
  jacobi := (jacobi_homologicalBrackets e neg s).2
  anchor := anchorIdentities_homologicalBrackets e neg s
  pair_smul := homologicalBrackets_pair_smul e neg s
  smul_last := homologicalBrackets_smul e neg s

/-! ### Symmetric brackets on the suspension -/

/-- The isomorphism of the words sends the letter of an element to the letter of its suspension. -/
theorem wordsEquiv_linearPart (v : ⨁ i, G i) :
    wordsEquiv e neg (linearPart ℝ G v) = GSym.ι 𝓦.gr (suspension e v) := by
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x => rw [suspension_of, linearPart_of, wordsEquiv_symbol]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The suspension as an isomorphism of modules over `A`. -/
def suspensionEquiv : (⨁ i, G i) ≃ₗ[A] W :=
  LinearEquiv.ofBijective (suspension e) (suspension_bijective e neg)

/-- The isomorphism is the suspension. -/
theorem suspensionEquiv_apply (x : ⨁ i, G i) : suspensionEquiv e neg x = suspension e x := rfl

section SuspendedMap

variable {W' : Type*} [AddCommGroup W'] [Module ℝ W'] [Module A W'] [IsScalarTower ℝ A W']
  {𝓦' : GrModule (Cdga.ofComm ℝ A) W'} {G' : ℕ → Type*} [∀ i, AddCommGroup (G' i)]
  [∀ i, Module A (G' i)] [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)]
  (e' : ∀ i : ℕ, G' i ≃ₗ[A] 𝓦'.baseGr (-(i + 1)))

/-- A map `F` from the words of the modules `G i` to the sum of the modules `G' i` gives a map from
the words of `𝓦` to `𝓦'`. Its value on a word is the suspension of the value of `F` on the
corresponding word. -/
def suspendedMap (F : Split ℝ G →ₗ[ℝ] ⨁ i, G' i) : GSym 𝓦.gr →ₗ[ℝ] W' :=
  (suspension e').restrictScalars ℝ ∘ₗ F ∘ₗ (wordsEquiv e neg).symm.toLinearMap

/-- The corresponding map on the words of `𝓦` is `σ x₁ ⋯ σ xₙ ↦ σ (F (x₁ ⋯ xₙ))`. -/
theorem suspendedMap_wordsEquiv (F : Split ℝ G →ₗ[ℝ] ⨁ i, G' i) (z : Split ℝ G) :
    suspendedMap e neg e' F (wordsEquiv e neg z) = suspension e' (F z) :=
  congrArg (fun z => suspension e' (F z)) ((wordsEquiv e neg).symm_apply_apply z)

end SuspendedMap

/-- The coderivations of a map `F` and of the corresponding map on the words of `𝓦` correspond to
each other. -/
theorem coder_suspendedMap (F : Split ℝ G →ₗ[ℝ] ⨁ i, G i) (z : Split ℝ G) :
    GSym.coder (suspendedMap e neg e F) (wordsEquiv e neg z) =
      wordsEquiv e neg (coderivationLift G F z) := by
  rw [GSym.coder, GSym.ins, LinearMap.comp_apply, comul_wordsEquiv, coderivationLift,
    LinearMap.comp_apply]
  refine LinearMap.congr_fun (f := TensorProduct.lift (GSym.mulι ∘ₗ suspendedMap e neg e F) ∘ₗ
    TensorProduct.map (wordsEquiv e neg).toLinearMap (wordsEquiv e neg).toLinearMap)
    (g := (wordsEquiv e neg).toLinearMap ∘ₗ insertComponent G F)
    (TensorProduct.ext' fun u v => ?_) (coproduct G z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, insertComponent_tmul, LinearMap.comp_apply, GSym.mulι_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    suspendedMap_wordsEquiv, map_mul (wordsEquiv e neg), wordsEquiv_linearPart]

/-- The anchor on the module `𝓦`. It is the given anchor on the elements of degree `-1`, which are
the suspensions of the elements of `G 0`, and it is zero in the other degrees. -/
def extendedAnchor (ρ : G 0 →ₗ[A] Derivation ℝ A A) : W →ₗ[A] Derivation ℝ A A :=
  ρ ∘ₗ DirectSum.component A ℕ G 0 ∘ₗ (suspensionEquiv e neg).symm.toLinearMap

/-- The extended anchor on `σ x` is the anchor of the component of `x` in degree zero. -/
theorem extendedAnchor_suspension (ρ : G 0 →ₗ[A] Derivation ℝ A A) (x : ⨁ i, G i) :
    extendedAnchor e neg ρ (suspension e x) = ρ (x 0) :=
  congrArg (fun x : ⨁ i, G i => ρ (x 0)) ((suspensionEquiv e neg).symm_apply_apply x)

/-- The derivation of a function `a` by the extended anchor of `σ x`. -/
theorem extendedAnchor_suspension_apply (ρ : G 0 →ₗ[A] Derivation ℝ A A) (x : ⨁ i, G i) (a : A) :
    extendedAnchor e neg ρ (suspension e x) a = anchorEnd G (ρ.restrictScalars ℝ) x a :=
  congrArg (fun D : Derivation ℝ A A => D a) (extendedAnchor_suspension e neg ρ x)

/-- A product of homogeneous letters of `𝓦` is zero or the product of the letters of a word of the
modules `G i` of the same length. -/
theorem eq_zero_or_exists_wordValue {l : List ℤ} {c : GSym 𝓦.gr} (hc : GSym.Word l c) :
    c = 0 ∨ ∃ w : List (Σ i, G i), w.length = l.length ∧ wordsEquiv e neg (wordValue ℝ w) = c := by
  induction hc with
  | one => exact .inr ⟨[], rfl, map_one (wordsEquiv e neg)⟩
  | @cons i x hx l c _ ih =>
    rcases eq_zero_or_exists_gradedLetter e neg hx with rfl | ⟨j, -, y, rfl⟩
    · exact .inl (by rw [map_zero, zero_mul])
    rcases ih with rfl | ⟨w, hw, rfl⟩
    · exact .inl (mul_zero _)
    · refine .inr ⟨⟨j, y⟩ :: w, by rw [List.length_cons, List.length_cons, hw], ?_⟩
      rw [wordValue_cons, map_mul (wordsEquiv e neg), wordsEquiv_symbol]

/-! ### The `L∞`-algebroid of operations with the laws -/

section Construction

variable {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}

/-- The component of the brackets on a word with a letter in the first place. -/
private theorem BracketLaw.component_symbol_mul (h : BracketLaw G l) (w : List (Σ i, G i)) (j : ℕ)
    (y : G j) :
    h.component (symbol ℝ G j y * wordValue ℝ w) =
      (koszul (degree j * inputWeight w) * koszul (decalage (slotDegrees (w ++ [⟨j, y⟩])))) •
        l (slotInputs G (w ++ [⟨j, y⟩])) := by
  have h' : symbol ℝ G j y * wordValue ℝ w =
      koszul (degree j * inputWeight w) • wordValue ℝ (w ++ [⟨j, y⟩]) := by
    rw [wordValue_insert, wordValue_nil, mul_one, smul_smul, koszul_sq, one_smul]
  rw [h', map_zsmul, h.component_slots, smul_smul]

/-- The component of the brackets with `n ≠ 2` inputs is linear over `A` in the first letter. -/
private theorem AlgebroidLaw.component_smul_mul (h : AlgebroidLaw l ρ) {w : List (Σ i, G i)}
    (hw : w.length ≠ 1) (j : ℕ) (a : A) (y : G j) :
    h.component (symbol ℝ G j (a • y) * wordValue ℝ w) =
      a • h.component (symbol ℝ G j y * wordValue ℝ w) := by
  have hd (z : G j) : slotDegrees (w ++ [⟨j, z⟩]) = slotDegrees w ++ [(j : ℤ)] := by
    simp [slotDegrees]
  rw [h.component_symbol_mul, h.component_symbol_mul, h.smul_last w hw, hd, hd, smul_comm a]

/-- The symmetric bracket of two homogeneous letters is the suspension of `(-1) ^ i l_2(x, y)`,
where `i` is the degree of `x`. -/
theorem BracketLaw.suspendedMap_pair (h : BracketLaw G l) (i j : ℕ) (x : G i) (y : G j) :
    suspendedMap e neg e h.component (GSym.ι 𝓦.gr (suspension e (DirectSum.of G i x)) *
      GSym.ι 𝓦.gr (suspension e (DirectSum.of G j y))) =
        koszul i • suspension e (l [DirectSum.of G i x, DirectSum.of G j y]) := by
  have hw : wordsEquiv e neg (wordValue ℝ [⟨i, x⟩, ⟨j, y⟩]) =
      GSym.ι 𝓦.gr (suspension e (DirectSum.of G i x)) *
        GSym.ι 𝓦.gr (suspension e (DirectSum.of G j y)) := by
    rw [wordValue_cons, wordValue_cons, wordValue_nil, mul_one, map_mul (wordsEquiv e neg),
      wordsEquiv_symbol, wordsEquiv_symbol, suspension_of, suspension_of]
  have hd : decalage (slotDegrees ([⟨i, x⟩, ⟨j, y⟩] : List (Σ i, G i))) = i := by
    simp [slotDegrees, decalage]
  rw [← hw, suspendedMap_wordsEquiv, h.component_slots, hd, map_zsmul]
  rfl

/-- **The laws in the symmetric notation.** Let the operations `l_n` with the anchor `ρ` satisfy the
laws of Section 2. Then the symmetric brackets
`q (σ x_1 ⋯ σ x_n) = (-1) ^ (∑ (n - k) |x_k|) σ l_n(x_1, …, x_n)` with the anchor `ρ`, which is
extended by zero, satisfy the laws of symmetric brackets with an anchor. The sign of the anchor term
in the Leibniz rule does not change, because the anchor is zero on the elements of positive
degree. -/
theorem AlgebroidLaw.symmetricAlgebroidLaw (h : AlgebroidLaw l ρ) :
    SymmetricAlgebroidLaw (suspendedMap e neg e h.component) (extendedAnchor e neg ρ) where
  isHomog_q n c hc := by
    have h₁ := wordsEquiv_mem e neg (h.component_degree (homogeneous_wordsEquiv_symm e neg hc))
    rw [LinearMap.comp_apply, wordsEquiv_linearPart] at h₁
    have h₂ := GSym.isHomog_letter _ _ h₁
    rw [GSym.letter_ι] at h₂
    have hn : -(-n + -1) + 0 = n + 1 := by ring
    rw [hn] at h₂
    exact h₂
  q_one := by
    have h₁ := suspendedMap_wordsEquiv e neg e h.component 1
    rwa [map_one (wordsEquiv e neg), h.component_one, map_zero] at h₁
  coder_coder c := by
    obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
    have h₁ : h.coderivation ^ 2 = 0 :=
      (h.square_iff.trans (jacobiator_eq_zero_iff G l _ h.unary)).2 ⟨h.differential_sq, h.jacobi⟩
    have h₂ : h.coderivation (h.coderivation z) = 0 := by
      have := LinearMap.congr_fun h₁ z
      rwa [pow_two] at this
    rw [coder_suspendedMap, coder_suspendedMap]
    exact (congrArg (wordsEquiv e neg) h₂).trans (map_zero (wordsEquiv e neg))
  anchor_eq_zero i hi x hx := by
    rcases eq_zero_or_exists_gradedLetter e neg hx with rfl | ⟨j, hj, y, rfl⟩
    · exact map_zero _
    · rw [← suspension_of, extendedAnchor_suspension, DirectSum.of_eq_of_ne _ _ _ (by lia),
        map_zero]
  anchor_q_ι x := by
    obtain ⟨v, rfl⟩ := (suspension_bijective e neg).2 x
    refine Derivation.ext fun a => ?_
    rw [← wordsEquiv_linearPart e neg, suspendedMap_wordsEquiv, h.component_letter, h.unary,
      map_neg, map_neg, _root_.neg_apply, extendedAnchor_suspension_apply, h.anchor.1]
    simp
  anchor_bracket x y := by
    obtain ⟨u, rfl⟩ := (suspension_bijective e neg).2 x
    obtain ⟨v, rfl⟩ := (suspension_bijective e neg).2 y
    induction u using DirectSum.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, add_mul, add_lie, hu, hu']
    | of i x =>
      induction v using DirectSum.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, mul_add, lie_add, hv, hv']
      | of j y =>
        rw [h.suspendedMap_pair, map_zsmul, extendedAnchor_suspension, extendedAnchor_suspension,
          extendedAnchor_suspension, h.anchor_pair]
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Nat.cast_zero, koszul_zero, one_smul]
        · rw [DirectSum.of_eq_of_ne _ _ _ hi.symm, map_zero, zero_lie, smul_zero]
  bracket_smul a x y := by
    obtain ⟨u, rfl⟩ := (suspension_bijective e neg).2 x
    obtain ⟨v, rfl⟩ := (suspension_bijective e neg).2 y
    induction u using DirectSum.induction_on with
    | zero => simp
    | add u u' hu hu' =>
      simp only [map_add, add_mul, _root_.add_apply, add_smul, smul_add, hu, hu']
      abel
    | of i x =>
      induction v using DirectSum.induction_on with
      | zero => simp
      | add v v' hv hv' =>
        simp only [map_add, mul_add, smul_add, hv, hv']
        abel
      | of j y =>
        have hs : a • DirectSum.of G j y = DirectSum.of G j (a • y) :=
          ((DirectSum.lof A ℕ G j).map_smul a y).symm
        rw [← map_smul (suspension e), hs, h.suspendedMap_pair, h.suspendedMap_pair, h.pair_smul,
          map_add, map_smul, map_smul, smul_add, smul_comm a, extendedAnchor_suspension_apply]
        congr 1
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Nat.cast_zero, koszul_zero, one_smul]
        · rw [anchorEnd_of_pos G _ hi, LinearMap.zero_apply, zero_smul, smul_zero]
  smul n hn c hc a x := by
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, add_mul, smul_add, hx, hx']
    | @homogeneous j x =>
      rcases eq_zero_or_exists_gradedLetter e neg x.2 with h₀ | ⟨i, -, y, hy⟩
      · rw [h₀, smul_zero, map_zero, zero_mul, map_zero, smul_zero]
      induction hc using Submodule.span_induction with
      | zero => simp
      | add c c' _ _ hc hc' => simp only [mul_add, map_add, smul_add, hc, hc']
      | smul r c _ hc =>
        rw [mul_smul_comm, mul_smul_comm, map_smul (suspendedMap e neg e h.component) r,
          map_smul (suspendedMap e neg e h.component) r, hc, smul_comm a]
      | mem c hc =>
        obtain ⟨l, hl, hl'⟩ := hc
        rcases eq_zero_or_exists_wordValue e neg hl with rfl | ⟨w, hw, rfl⟩
        · simp
        · have hw : w.length ≠ 1 := by
            rw [hw]
            simpa using hl'.trans_ne hn
          rw [← hy, ← gradedLetter_smul, ← wordsEquiv_symbol e neg, ← wordsEquiv_symbol e neg,
            ← map_mul (wordsEquiv e neg), ← map_mul (wordsEquiv e neg), suspendedMap_wordsEquiv,
            suspendedMap_wordsEquiv, h.component_smul_mul hw, map_smul]

/-- The anchor of the `L∞`-algebroid of `HolFol` which is given by symmetric operations. -/
theorem partAnchor_symmetricAlgebroidLaw {β : GSym 𝓦.gr →ₗ[ℝ] W}
    (h : SymmetricAlgebroidLaw β (extendedAnchor e neg ρ)) :
    partAnchor e (h.toLInfAlgebroid neg) = ρ := LinearMap.ext fun x => by
  rw [partAnchor_apply, h.anchor_toLInfAlgebroid, ← suspension_of, extendedAnchor_suspension,
    DirectSum.of_eq_same]

/-- **The `L∞`-algebroid of operations with an anchor.** Operations `l_n` with an anchor `ρ` which
satisfy the laws of Section 2 define an `L∞`-algebroid on `𝓦`. -/
def AlgebroidLaw.toLInfAlgebroid (h : AlgebroidLaw l ρ) : LInfAlgebroid 𝓦 :=
  (h.symmetricAlgebroidLaw e neg).toLInfAlgebroid neg

/-- All brackets of the `L∞`-algebroid together are the suspended component of the operations. -/
theorem AlgebroidLaw.toLInfAlgebroid_q (h : AlgebroidLaw l ρ) :
    (h.toLInfAlgebroid e neg).q = suspendedMap e neg e h.component := rfl

/-- The coderivation of the `L∞`-algebroid is the coderivation of the operations. -/
theorem AlgebroidLaw.bracketCoderivation_toLInfAlgebroid (h : AlgebroidLaw l ρ) :
    bracketCoderivation e neg (h.toLInfAlgebroid e neg) = h.coderivation :=
  LinearMap.ext fun z => (wordsEquiv e neg).injective
    ((wordsEquiv_bracketCoderivation e neg _ z).trans (coder_suspendedMap e neg h.component z))

/-- The unary bracket of the `L∞`-algebroid is the negative of the differential `∂`. -/
theorem AlgebroidLaw.toLInfAlgebroid_q_ι (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    (h.toLInfAlgebroid e neg).q (GSym.ι 𝓦.gr (suspension e x)) =
      -suspension e (h.differential x) := by
  rw [h.toLInfAlgebroid_q, ← wordsEquiv_linearPart e neg, suspendedMap_wordsEquiv,
    h.component_letter, h.unary, map_neg]

/-- The operations of the `L∞`-algebroid are the given ones. -/
theorem AlgebroidLaw.homologicalBrackets_toLInfAlgebroid (h : AlgebroidLaw l ρ) :
    homologicalBrackets e neg (h.toLInfAlgebroid e neg) = l := by
  rw [homologicalBrackets, h.bracketCoderivation_toLInfAlgebroid]
  exact h.toBracketLaw.bracketsOf_coderivation

/-- The anchor of the `L∞`-algebroid is the given one. -/
theorem AlgebroidLaw.partAnchor_toLInfAlgebroid (h : AlgebroidLaw l ρ) :
    partAnchor e (h.toLInfAlgebroid e neg) = ρ :=
  partAnchor_symmetricAlgebroidLaw e neg (h.symmetricAlgebroidLaw e neg)

/-- **The operations of Section 2 come from exactly one `L∞`-algebroid.** Let `𝓦` be a graded module
which is zero in all degrees `n ≥ 0` and whose part of degree `-(i + 1)` is identified with `G i`.
For operations `l` and an anchor `ρ` with the laws of Section 2 there is exactly one `L∞`-algebroid
on `𝓦` with the operations `l` and the anchor `ρ`. -/
theorem existsUnique_homologicalBrackets_partAnchor (h : AlgebroidLaw l ρ) :
    ∃! s : LInfAlgebroid 𝓦, homologicalBrackets e neg s = l ∧ partAnchor e s = ρ :=
  ⟨h.toLInfAlgebroid e neg, ⟨h.homologicalBrackets_toLInfAlgebroid e neg,
    h.partAnchor_toLInfAlgebroid e neg⟩, fun _ ht =>
      eq_of_homologicalBrackets_of_partAnchor e neg
        (ht.1.trans (h.homologicalBrackets_toLInfAlgebroid e neg).symm)
        (ht.2.trans (h.partAnchor_toLInfAlgebroid e neg).symm)⟩

/-- **The two notions of an `L∞`-algebroid agree.** The `L∞`-algebroids on `𝓦` correspond to the
operations `l` with an anchor `ρ` which satisfy the laws of Section 2. -/
@[simps apply symm_apply]
def algebroidEquiv : LInfAlgebroid 𝓦 ≃
    {p : (List (⨁ i, G i) → ⨁ i, G i) × (G 0 →ₗ[A] Derivation ℝ A A) //
      AlgebroidLaw p.1 p.2} where
  toFun s := ⟨(homologicalBrackets e neg s, partAnchor e s),
    algebroidLaw_homologicalBrackets e neg s⟩
  invFun p := p.2.toLInfAlgebroid e neg
  left_inv s := eq_of_homologicalBrackets_of_partAnchor e neg
    ((algebroidLaw_homologicalBrackets e neg s).homologicalBrackets_toLInfAlgebroid e neg)
    ((algebroidLaw_homologicalBrackets e neg s).partAnchor_toLInfAlgebroid e neg)
  right_inv p := Subtype.ext (Prod.ext (p.2.homologicalBrackets_toLInfAlgebroid e neg)
    (p.2.partAnchor_toLInfAlgebroid e neg))

end Construction

/-! ### The object of the category of `L∞`-algebroids -/

section Category

variable {A : Type} [CommRing A] [Algebra ℝ A]
  {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}

/-- The suspension for the sum of the modules `G i` is the identity. -/
theorem suspension_ofComplexPart {d : ∀ i, G (i + 1) →ₗ[A] G i}
    (hd : ∀ i x, d i (d (i + 1) x) = 0) (x : ⨁ i, G i) :
    suspension (ofComplexPart (k := ℝ) hd) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | of i x => exact suspension_of (ofComplexPart (k := ℝ) hd) i x

namespace AlgebroidLaw

/-- The differentials `-∂` of the suspension are a complex. -/
theorem neg_boundary_neg_boundary (h : AlgebroidLaw l ρ) (i : ℕ) (x : G (i + 2)) :
    (-h.boundary i) ((-h.boundary (i + 1)) x) = 0 := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, h.boundary_boundary, neg_zero, neg_zero]

/-- The differential of the complex with the opposite sign. -/
theorem complexD_neg_boundary (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    complexD (fun i => -h.boundary i) x = -complexD h.boundary x := DFinsupp.ext fun _ => rfl

/-- **The object of the category of `L∞`-algebroids for operations with an anchor.** Let `E` be the
complex of the modules `G i` with the differential `∂ = -l_1`. The dg module of the object is the
suspension `E[1]`: this is the sum of the modules `G i`, where `G i` has the degree `-(i + 1)`, with
the differential `-∂ = l_1`. -/
def toLInfAlgebroidCat (h : AlgebroidLaw l ρ) : LInfAlgebroidCat (Cdga.ofComm ℝ A) where
  carrier := ⨁ i, G i
  dg := DGModule.ofComplex (fun i => -h.boundary i) h.neg_boundary_neg_boundary
  str := h.toLInfAlgebroid (ofComplexPart h.neg_boundary_neg_boundary)
    fun _ => DGModule.ofComplex_gr_eq_bot _ _
  str_ι x := by
    have h₁ := h.toLInfAlgebroid_q_ι (ofComplexPart (k := ℝ) h.neg_boundary_neg_boundary)
      (fun _ => DGModule.ofComplex_gr_eq_bot _ _) x
    rw [suspension_ofComplexPart, suspension_ofComplexPart, ← h.complexD_boundary] at h₁
    exact h₁.trans (h.complexD_neg_boundary x).symm

/-- The dg module of the object is the sum of the modules `G i` with the differential `-∂`. -/
theorem toLInfAlgebroidCat_dg (h : AlgebroidLaw l ρ) :
    h.toLInfAlgebroidCat.dg =
      DGModule.ofComplex (fun i => -h.boundary i) h.neg_boundary_neg_boundary := rfl

/-- The differential of the dg module of the object is `-∂`. -/
theorem toLInfAlgebroidCat_d (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    h.toLInfAlgebroidCat.dg.d x = -h.differential x :=
  (h.complexD_neg_boundary x).trans (congrArg Neg.neg (h.complexD_boundary x))

/-- The object lies in negative degrees. -/
theorem toLInfAlgebroidCat_gr_eq_bot (h : AlgebroidLaw l ρ) (n : ℤ) (hn : 0 ≤ n) :
    h.toLInfAlgebroidCat.dg.gr n = ⊥ :=
  DGModule.ofComplex_gr_eq_bot _ h.neg_boundary_neg_boundary hn

/-- The module `G i` is the part of degree `-(i + 1)` of the object. -/
def part (h : AlgebroidLaw l ρ) (i : ℕ) :
    G i ≃ₗ[A] h.toLInfAlgebroidCat.dg.toGrModule.baseGr (-(i + 1)) :=
  ofComplexPart h.neg_boundary_neg_boundary i

/-- The operations `l_n` of the object are the given ones. -/
theorem homologicalBrackets_toLInfAlgebroidCat (h : AlgebroidLaw l ρ) :
    homologicalBrackets h.part h.toLInfAlgebroidCat_gr_eq_bot h.toLInfAlgebroidCat.str = l :=
  h.homologicalBrackets_toLInfAlgebroid _ _

/-- The anchor of the object is the given one. -/
theorem partAnchor_toLInfAlgebroidCat (h : AlgebroidLaw l ρ) :
    partAnchor h.part h.toLInfAlgebroidCat.str = ρ :=
  h.partAnchor_toLInfAlgebroid _ _

end AlgebroidLaw

end Category

end GlobalResolutions.Kernel.CE
