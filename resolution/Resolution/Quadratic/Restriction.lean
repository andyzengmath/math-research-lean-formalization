module

public import Resolution.Quadratic.Maps

/-!
# Strict dg Lie algebroids and restriction maps

Let a module have restriction maps to the modules of strict dg Lie algebroids, which together are
injective. If the operations take restrictions of elements of the module to restrictions of elements
of the module, then the module is a strict dg Lie algebroid, because all identities can be checked
after the restrictions. This is used for the dg Lie algebroids over the smooth functions on a
manifold.
-/

@[expose] public section

noncomputable section

namespace Resolution

namespace StrictDGLieAlgebroid

variable {𝕜 R L : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] [AddCommGroup L] [Module R L]

/-- Let `Φ i : L → Lᵢ` be maps to strict dg Lie algebroids over homomorphisms `φ i : R → Rᵢ`, and
let the `φ i` and the `Φ i` be jointly injective. Let `L` be the sum of submodules `part p` such
that an element belongs to `part p` if and only if all its images have the degree `-p`. If the
differential of every element, the bracket of any two elements and the derivative of every function
along the anchor of every element come from `L` and `R`, then `L` is a strict dg Lie algebroid with
these operations and with `part p` in degree `-p`. -/
theorem exists_isMap {ι : Type} {Rᵢ Lᵢ : ι → Type} [∀ i, CommRing (Rᵢ i)] [∀ i, Algebra 𝕜 (Rᵢ i)]
    [∀ i, AddCommGroup (Lᵢ i)] [∀ i, Module (Rᵢ i) (Lᵢ i)]
    (A : ∀ i, StrictDGLieAlgebroid 𝕜 (Rᵢ i) (Lᵢ i)) (φ : ∀ i, R →ₐ[𝕜] Rᵢ i)
    (Φ : ∀ i, L →ₛₗ[(φ i : R →+* Rᵢ i)] Lᵢ i) (injR : ∀ r s, (∀ i, φ i r = φ i s) → r = s)
    (injL : ∀ a b, (∀ i, Φ i a = Φ i b) → a = b) {part : ℕ → Submodule R L} (top : ⨆ p, part p = ⊤)
    (mem_part : ∀ p a, a ∈ part p ↔ ∀ i, Φ i a ∈ (A i).part p)
    (d : ∀ a, ∃ b, ∀ i, Φ i b = (A i).d (Φ i a))
    (bracket : ∀ a b, ∃ c, ∀ i, Φ i c = (A i).bracket (Φ i a) (Φ i b))
    (anchor : ∀ a r, ∃ s, ∀ i, φ i s = (A i).anchor (Φ i a) (φ i r)) :
    ∃ A' : StrictDGLieAlgebroid 𝕜 R L, A'.part = part ∧ ∀ i, A'.IsMap (A i) (Φ i) := by
  choose d hd using d
  choose br hbr using bracket
  choose an han using anchor
  have smul (i) (r : R) (a : L) : Φ i (r • a) = φ i r • Φ i a := map_smulₛₗ (Φ i) r a
  have sign (i) (k : ℕ) (a : L) : Φ i ((-1 : R) ^ k • a) = (-1 : Rᵢ i) ^ k • Φ i a := by
    rw [smul, map_pow, map_neg, map_one]
  have independent : iSupIndep part := fun p ↦ Submodule.disjoint_def.mpr fun a ha ha' ↦ by
    refine injL _ _ fun i ↦ ?_
    rw [map_zero]
    refine Submodule.disjoint_def.mp ((A i).isInternal.submodule_iSupIndep p) _
      ((mem_part p a).mp ha i) ?_
    have le : ⨆ q, ⨆ (_ : q ≠ p), part q ≤ (⨆ q, ⨆ (_ : q ≠ p), (A i).part q).comap (Φ i) :=
      iSup₂_le fun q hq b hb ↦
        Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq ((mem_part q b).mp hb i))
    exact le ha'
  let anc (a : L) : Derivation 𝕜 R R := Derivation.mk'
    { toFun := an a
      map_add' r s := injR _ _ fun i ↦ by simp only [han, map_add]
      map_smul' c r := injR _ _ fun i ↦ by
        simp only [han, map_smul, RingHom.id_apply]
        exact ((A i).anchor (Φ i a)).map_smul c _ }
    fun r s ↦ injR _ _ fun i ↦ by
      change φ i (an a (r * s)) = φ i (r • an a s + s • an a r)
      simp only [han, map_mul, map_add, smul_eq_mul, Derivation.leibniz]
  let A' : StrictDGLieAlgebroid 𝕜 R L :=
    { part := part
      isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top independent top
      d :=
        { toFun := d
          map_add' a b := injL _ _ fun i ↦ by simp only [hd, map_add]
          map_smul' r a := injL _ _ fun i ↦ by simp only [hd, smul, map_smul, RingHom.id_apply] }
      bracket := AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (br a) fun b c ↦ injL _ _ fun i ↦ by
          simp only [hbr, map_add]) fun a b ↦ by
        ext c
        refine injL _ _ fun i ↦ ?_
        change Φ i (br (a + b) c) = Φ i (br a c + br b c)
        simp only [hbr, map_add, AddMonoidHom.add_apply]
      anchor :=
        { toFun := anc
          map_add' a b := Derivation.ext fun r ↦ injR _ _ fun i ↦ by
            change φ i (an (a + b) r) = φ i (an a r + an b r)
            simp only [han, map_add, _root_.add_apply]
          map_smul' s a := Derivation.ext fun r ↦ injR _ _ fun i ↦ by
            change φ i (an (s • a) r) = φ i (s * an a r)
            simp only [han, smul, map_smul, map_mul, _root_.smul_apply, smul_eq_mul] }
      d_mem {p a} ha := (mem_part _ _).mpr fun i ↦ by
        change Φ i (d a) ∈ _
        rw [hd]
        exact (A i).d_mem ((mem_part _ _).mp ha i)
      d_zero {a} ha := injL _ _ fun i ↦ by
        change Φ i (d a) = _
        rw [hd, map_zero, (A i).d_zero ((mem_part _ _).mp ha i)]
      d_d a := injL _ _ fun i ↦ by
        change Φ i (d (d a)) = _
        rw [hd, hd, map_zero, (A i).d_d]
      bracket_mem {p q a b} ha hb := (mem_part _ _).mpr fun i ↦ by
        change Φ i (br a b) ∈ _
        rw [hbr]
        exact (A i).bracket_mem ((mem_part _ _).mp ha i) ((mem_part _ _).mp hb i)
      anchor_zero {p a} ha := Derivation.ext fun r ↦ injR _ _ fun i ↦ by
        change φ i (an a r) = φ i 0
        rw [han, map_zero, (A i).anchor_zero ((mem_part _ _).mp ha i), _root_.zero_apply]
      skew {p q a b} ha hb := injL _ _ fun i ↦ by
        change Φ i (br b a) = Φ i (-((-1 : R) ^ (p * q) • br a b))
        rw [map_neg, sign, hbr, hbr,
          (A i).skew ((mem_part _ _).mp ha i) ((mem_part _ _).mp hb i)]
      jacobi {p q a b} ha hb c := injL _ _ fun i ↦ by
        change Φ i (br a (br b c)) = Φ i (br (br a b) c + (-1 : R) ^ (p * q) • br b (br a c))
        rw [map_add, sign]
        simp only [hbr]
        exact (A i).jacobi ((mem_part _ _).mp ha i) ((mem_part _ _).mp hb i) _
      leibniz a r b := injL _ _ fun i ↦ by
        change Φ i (br a (r • b)) = Φ i (r • br a b + an a r • b)
        simp only [map_add, smul, hbr, han, (A i).leibniz]
      d_bracket {p a} ha b := injL _ _ fun i ↦ by
        change Φ i (d (br a b)) = Φ i (br (d a) b + (-1 : R) ^ p • br a (d b))
        rw [map_add, sign]
        simp only [hd, hbr]
        exact (A i).d_bracket ((mem_part _ _).mp ha i) _
      anchor_bracket a b := Derivation.ext fun r ↦ injR _ _ fun i ↦ by
        rw [Derivation.commutator_apply]
        change φ i (an (br a b) r) = φ i (an a (an b r) - an b (an a r))
        simp only [map_sub, han, hbr, (A i).anchor_bracket, Derivation.commutator_apply]
      anchor_d a := Derivation.ext fun r ↦ injR _ _ fun i ↦ by
        change φ i (an (d a) r) = φ i 0
        rw [han, hd, map_zero, (A i).anchor_d, _root_.zero_apply] }
  exact ⟨A', rfl, fun i ↦
    { mem_part := fun ha ↦ (mem_part _ _).mp ha i
      map_d := fun a ↦ hd a i
      map_bracket := fun a b ↦ hbr a b i
      map_anchor := fun a r ↦ han a r i }⟩

end StrictDGLieAlgebroid

end Resolution
