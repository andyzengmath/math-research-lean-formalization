module

public import HolFol.HomotopyInverse

import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# Projective replacements of connective `L∞`-algebroids

Let `A` be a commutative algebra over a field of characteristic zero. Every connective
`L∞`-algebroid `Y` over `A` is weakly equivalent to a connective `L∞`-algebroid `X` whose module is
free over `A`, and so projective in every degree. More precisely there is a strict morphism
`p : X → Y` which is surjective with an acyclic kernel
(`HolFol.LInfAlgebroidCat.exists_projectiveReplacement`). There is no condition on the module of
`Y`.

For the proof one first constructs a surjective quasi-isomorphism `p : P → Y` of complexes of
modules, where `P` is a complex of free modules in negative degrees
(`HolFol.DGModule.exists_free_replacement`). The terms are constructed by induction. The generators
of a new term are the pairs of an element `y` of `Y` and a cycle of the part which is already
constructed, whose image is the boundary of `y`. Such a generator is mapped to `y`, and its boundary
is the given cycle. Then the structure of an `L∞`-algebroid on `P` for which `p` is a strict
morphism exists by the transfer theorem (`HolFol.exists_transfer`).
-/

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct

/-! ### The steps of the construction of a free resolution -/

section Stages

variable {k A M : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M] (𝓜 : DGModule (Cdga.ofComm k A) M)

/-- The module of the cycles which has to be covered in a step of the construction of a free
resolution of a dg module `𝓜`: a module `Z` with a linear map `c` onto the cycles of degree `-i` of
`𝓜`. -/
structure Stage (i : ℕ) where
  /-- The module. -/
  Z : Type u
  [addCommGroup : AddCommGroup Z]
  [module : Module A Z]
  /-- The map to the cycles. -/
  c : Z →ₗ[A] M
  c_mem : ∀ z, c z ∈ 𝓜.gr (-i)
  d_c : ∀ z, 𝓜.d (c z) = 0
  exists_eq : ∀ y ∈ 𝓜.gr (-i), 𝓜.d y = 0 → ∃ z, c z = y

attribute [local instance] Stage.addCommGroup Stage.module

namespace Stage

variable {𝓜} {i : ℕ} (S : Stage 𝓜 i)

/-- The generators of degree `-(i + 1)`: an element of `𝓜` with a lift of its boundary. -/
def Gen : Type u := {g : S.Z × M // g.2 ∈ 𝓜.gr (-(i + 1)) ∧ S.c g.1 = 𝓜.d g.2}

/-- The boundary of a linear combination of generators. -/
noncomputable def bd : (S.Gen →₀ A) →ₗ[A] S.Z :=
  Finsupp.linearCombination A fun g ↦ g.1.1

/-- The map from the linear combinations of generators to `𝓜`. -/
noncomputable def ev : (S.Gen →₀ A) →ₗ[A] M :=
  Finsupp.linearCombination A fun g ↦ g.1.2

omit [IsScalarTower k A M] in
theorem bd_single (g : S.Gen) : S.bd (Finsupp.single g 1) = g.1.1 := by
  simp [bd]

omit [IsScalarTower k A M] in
theorem ev_single (g : S.Gen) : S.ev (Finsupp.single g 1) = g.1.2 := by
  simp [ev]

omit [IsScalarTower k A M] in
theorem c_bd (x : S.Gen →₀ A) : S.c (S.bd x) = 𝓜.d (S.ev x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single g a =>
    have : Finsupp.single g a = a • Finsupp.single g (1 : A) := by simp
    rw [this, map_smul, map_smul, map_smul, 𝓜.d_smul_ofComm, bd_single, ev_single, g.2.2]

omit [IsScalarTower k A M] in
theorem ev_mem (x : S.Gen →₀ A) : S.ev x ∈ 𝓜.gr (-(i + 1)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single g a =>
    have : Finsupp.single g a = a • Finsupp.single g (1 : A) := by simp
    rw [this, map_smul, ev_single]
    have h := 𝓜.smul_mem (i := 0) (a := a) (Cdga.mem_ofComm_gr.2 (.inl rfl)) g.2.1
    rwa [zero_add] at h

/-- The next step: the kernel of the boundary. -/
noncomputable def next : Stage 𝓜 (i + 1) where
  Z := LinearMap.ker S.bd
  c := S.ev ∘ₗ (LinearMap.ker S.bd).subtype
  c_mem z := by
    have := S.ev_mem z.1
    rwa [← Nat.cast_succ] at this
  d_c z := by
    change 𝓜.d (S.ev z.1) = 0
    rw [← c_bd, LinearMap.mem_ker.1 z.2, map_zero]
  exists_eq y hy hd := by
    let g : S.Gen := ⟨(0, y), by rwa [Nat.cast_succ] at hy, by rw [map_zero]; exact hd.symm⟩
    exact ⟨⟨Finsupp.single g 1, LinearMap.mem_ker.2 (S.bd_single g)⟩, S.ev_single g⟩

/-- The steps of the construction. -/
noncomputable def stage (h : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) : ∀ i, Stage 𝓜 i
  | 0 =>
    { Z := PUnit
      c := 0
      c_mem := fun _ ↦ zero_mem _
      d_c := fun _ ↦ map_zero _
      exists_eq := fun y hy _ ↦ ⟨0, by
        rw [h _ (by simp), Submodule.mem_bot] at hy
        rw [hy, map_zero]⟩ }
  | i + 1 => (stage h i).next

end Stage

end Stages

end HolFol

@[expose] public section

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct

/-! ### Free resolutions of dg modules -/

section Free

variable {k A M : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M] (𝓜 : DGModule (Cdga.ofComm k A) M)

attribute [local instance] Stage.addCommGroup Stage.module in
/-- **Free replacements of dg modules.** Let `𝓜` be a dg module over an algebra `A` in degree zero
which is zero in all degrees `i ≥ 0`. Then there are a dg module `𝓦` with the same property whose
module is free over `A`, and a surjective map `p : 𝓦 → 𝓜` of dg modules with an acyclic kernel. -/
theorem DGModule.exists_free_replacement (h : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module k W) (_ : Module A W) (_ : IsScalarTower k A W)
      (𝓦 : DGModule (Cdga.ofComm k A) W) (p : W →ₗ[A] M) (𝓝 : FilModule (Cdga.ofComm k A) W),
      Module.Free A W ∧ (∀ i, 0 ≤ i → 𝓦.gr i = ⊥) ∧ (∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) ∧
      Function.Surjective p ∧ (∀ x, p (𝓦.d x) = 𝓜.d (p x)) ∧ IsAcyclicKernel 𝓦 p 𝓝 := by
  classical
  let S (i : ℕ) : Stage 𝓜 i := Stage.stage h i
  let P (i : ℕ) : Type u := (S i).Gen →₀ A
  let π (i : ℕ) : P (i + 1) →ₗ[A] LinearMap.ker (S i).bd := (S (i + 1)).bd
  let d (i : ℕ) : P (i + 1) →ₗ[A] P i := (LinearMap.ker (S i).bd).subtype ∘ₗ π i
  have hd (i : ℕ) (x : P (i + 1 + 1)) : d i (d (i + 1) x) = 0 := by
    have hx : π i (π (i + 1) x).1 = 0 := (π (i + 1) x).2
    change ((π i (π (i + 1) x).1 : LinearMap.ker (S i).bd) : P i) = 0
    rw [hx, ZeroMemClass.coe_zero]
  let p : (⨁ i, P i) →ₗ[A] M := DirectSum.toModule A ℕ M fun i ↦ (S i).ev
  have hp (i : ℕ) (x : P i) : p (lof A ℕ P i x) = (S i).ev x := DirectSum.toModule_lof _ _ _
  let 𝓦 : DGModule (Cdga.ofComm k A) (⨁ i, P i) := DGModule.ofComplex d hd
  -- an element of degree `-(i + 1)` lies in the term `P i`
  have hgr {n : ℤ} {x : ⨁ i, P i} (hx : x ∈ 𝓦.gr n) :
      x = 0 ∨ ∃ (i : ℕ) (y : P i), n = -(i + 1) ∧ lof A ℕ P i y = x := by
    by_cases hn : ∃ i : ℕ, n = -(i + 1)
    · obtain ⟨i, rfl⟩ := hn
      exact .inr ⟨i, x i, rfl, lof_apply_of_mem_complexGr (k := k) hx⟩
    · exact .inl (DFinsupp.ext fun i ↦ hx i fun e ↦ hn ⟨i, e⟩)
  have hd₀ (y : P 0) : 𝓦.d (lof A ℕ P 0 y) = 0 := DFinsupp.ext fun j ↦ by
    change d j (lof A ℕ P 0 y (j + 1)) = 0
    rw [show lof A ℕ P 0 y (j + 1) = 0 from of_eq_of_ne 0 (j + 1) y (by lia), map_zero]
  have hdₛ (i : ℕ) (y : P (i + 1)) : 𝓦.d (lof A ℕ P (i + 1) y) = lof A ℕ P i (d i y) :=
    DFinsupp.ext fun j ↦ by
      change d j (lof A ℕ P (i + 1) y (j + 1)) = _
      rcases eq_or_ne j i with rfl | h
      · rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · exact (congrArg (d j) (of_eq_of_ne (i + 1) (j + 1) y (by lia))).trans
          ((map_zero (d j)).trans (of_eq_of_ne i j _ h).symm)
  have hpd (x : ⨁ i, P i) : p (𝓦.d x) = 𝓜.d (p x) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | of i y =>
      change p (𝓦.d (lof A ℕ P i y)) = 𝓜.d (p (lof A ℕ P i y))
      rw [hp, ← Stage.c_bd]
      cases i with
      | zero => exact (congrArg p (hd₀ y)).trans (map_zero p)
      | succ i => exact (congrArg p (hdₛ i y)).trans (hp i _)
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel_of_map_d 𝓦 (p := p)
    (fun x hx ↦ by rw [hpd, hx, map_zero]) fun m x hx hpx hdx ↦ by
      obtain rfl | ⟨i, y, rfl, rfl⟩ := hgr hx
      · exact ⟨0, zero_mem _, map_zero _, map_zero _⟩
      have hy : (S i).bd y = 0 := by
        cases i with
        | zero => rfl
        | succ i =>
          have e := DFunLike.congr_fun ((hdₛ i y).symm.trans hdx) i
          rw [DirectSum.lof_apply] at e
          exact Subtype.ext e
      have hy' : (S i).ev y = 0 := (hp i y).symm.trans hpx
      let g : (S (i + 1)).Gen := ⟨(⟨y, hy⟩, 0), zero_mem _, hy'.trans (map_zero _).symm⟩
      refine ⟨lof A ℕ P (i + 1) (Finsupp.single g 1), ?_, ?_, ?_⟩
      · have e := lof_mem_complexGr (k := k) (P := P) (i + 1) (Finsupp.single g 1)
        rwa [show (-(((i + 1 : ℕ) : ℤ) + 1)) = -((i : ℤ) + 1) - 1 by push_cast; ring] at e
      · exact (hp _ _).trans (Stage.ev_single _ g)
      · refine (hdₛ i _).trans (congrArg (lof A ℕ P i) ?_)
        exact congrArg Subtype.val (Stage.bd_single _ g)
  have hfree (i : ℕ) : Module.Free A (P i) := inferInstanceAs (Module.Free A ((S i).Gen →₀ A))
  refine ⟨⨁ i, P i, inferInstance, inferInstance, inferInstance, inferInstance, 𝓦, p, 𝓝,
    inferInstance, fun i hi ↦ DGModule.ofComplex_gr_eq_bot d hd hi, fun n x hx ↦ ?_, fun y ↦ ?_,
    hpd, h𝓝⟩
  · obtain rfl | ⟨i, y, rfl, rfl⟩ := hgr hx
    · rw [map_zero]
      exact zero_mem _
    · rw [hp]
      exact (S i).ev_mem y
  · induction y using Decomposition.inductionOn 𝓜.gr with
    | zero => exact ⟨0, map_zero _⟩
    | add y y' hy hy' =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hy'
      exact ⟨x + x', map_add _ _ _⟩
    | @homogeneous n y =>
      by_cases hn : ∃ i : ℕ, n = -(i + 1)
      · obtain ⟨i, rfl⟩ := hn
        obtain ⟨z, hz⟩ := (S i).exists_eq (𝓜.d y) (by
          have e := 𝓜.d_mem y.2
          rwa [show -((i : ℤ) + 1) + 1 = -i by ring] at e) (𝓜.d_d _)
        let g : (S i).Gen := ⟨(z, y), y.2, hz⟩
        exact ⟨lof A ℕ P i (Finsupp.single g 1), (hp _ _).trans (Stage.ev_single _ g)⟩
      · have hy : (y : M) = 0 := by
          have hn' : 0 ≤ n := by
            by_contra hn'
            exact hn ⟨(-n - 1).toNat, by omega⟩
          exact (Submodule.mem_bot k).1 ((h n hn').le y.2)
        exact ⟨0, by rw [hy, map_zero]⟩

end Free

namespace LInfAlgebroidCat

/-! ### Replacements of `L∞`-algebroids -/

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **Projective replacements.** Let `Y` be a connective `L∞`-algebroid over a commutative algebra
`A` over a field of characteristic zero. Then there are a connective `L∞`-algebroid `X` over `A`
whose module is free over `A` and a strict morphism `p : X → Y` which is surjective with an acyclic
kernel. So `p` is a weak equivalence. There is no condition on the module of `Y`. -/
theorem exists_projectiveReplacement (Y : LInfAlgebroidCat (Cdga.ofComm k A))
    (hY : Y.IsConnective) :
    ∃ (X : LInfAlgebroidCat (Cdga.ofComm k A)) (p : X.carrier →ₗ[A] Y.carrier)
      (hp : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid p),
      X.IsConnective ∧ Module.Free A X.carrier ∧ Function.Surjective p ∧
      (∃ 𝓝 : FilModule (Cdga.ofComm k A) X.carrier, IsAcyclicKernel X.dg p 𝓝) ∧
      IsWeakEquiv (hp.toLInfHom : X ⟶ Y) := by
  obtain ⟨W, _, _, _, _, 𝓦, p, 𝓝, hW, hW₀, hp, hp', hpd, h𝓝⟩ := Y.dg.exists_free_replacement hY
  obtain ⟨𝓑, h𝓑⟩ := exists_dualBasis_of_projective 𝓦.toGrModule (b := -1) fun i hi ↦
    hW₀ i (by lia)
  obtain ⟨s, hs, hsp⟩ := exists_transfer (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓑 ⟨_, h𝓑⟩ Y.str p
    hp hp' (fun x ↦ by rw [hpd, Y.str_ι]) h𝓝
  exact ⟨⟨W, 𝓦, s, hs⟩, p, hsp, hW₀, hW, hp', ⟨𝓝, h𝓝⟩,
    isWeakEquiv_toLInfHom hsp (h𝓝.isQuasiIso hp hp' hpd)⟩

end LInfAlgebroidCat

end HolFol
