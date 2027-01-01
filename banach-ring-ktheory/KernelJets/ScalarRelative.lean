module

public import EndpointMatrices.FlatIdeal
public import EndpointMatrices.Idempotent

/-!
# The functor `K_{ℂ,0}` and idempotents modulo an ideal

For a complex algebra `D`, possibly without unit, the group `K_{ℂ,0}(D)` is the kernel of the map
`K₀(ℂ ⊕ D) → K₀(ℂ)` (`EndpointMatrices.scalarRelKZero`). A homomorphism `f : D → E` extends to the
unital homomorphism `(c, x) ↦ (c, f x)` from `ℂ ⊕ D` to `ℂ ⊕ E` (`unitizationMap f`), and this
induces a homomorphism from `K_{ℂ,0}(D)` to `K_{ℂ,0}(E)` (`scalarRelMap f`).

The file also contains the argument for idempotents in the proof of Proposition A.6 of the paper
*Negative algebraic K-theory of smooth kernel algebras*, for rings `R` and `S` and homomorphisms
`f : R → S` and `s : S → R` with `f (s x) = x`. If `1 + M` is invertible for every square matrix `M`
over the kernel of `f`, then the composition `K₀(R) → K₀(S) → K₀(R)` of the maps which are induced
by `f` and `s` is the identity (`kZero_map_map_eq_self`). The composition in the other order is the
identity because `f (s x) = x`.
-/

@[expose] public section

open BanachK EndpointMatrices

namespace KernelJets

section Functor

universe u v

variable {D : Type u} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
variable {E : Type v} [NonUnitalRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

/-- The homomorphism `ℂ ⊕ D → ℂ ⊕ E`, `(c, x) ↦ (c, f x)`, for a homomorphism `f : D → E` of complex
algebras. -/
noncomputable def unitizationMap (f : D →ₙₐ[ℂ] E) : Unitization ℂ D →+* Unitization ℂ E :=
  (Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ E).comp f)).toRingHom

theorem unitizationMap_apply (f : D →ₙₐ[ℂ] E) (x : Unitization ℂ D) :
    unitizationMap f x = Unitization.inl x.fst + Unitization.inr (f x.snd) := rfl

theorem fst_unitizationMap (f : D →ₙₐ[ℂ] E) (x : Unitization ℂ D) :
    (unitizationMap f x).fst = x.fst := by
  simp [unitizationMap_apply]

theorem snd_unitizationMap (f : D →ₙₐ[ℂ] E) (x : Unitization ℂ D) :
    (unitizationMap f x).snd = f x.snd := by
  simp [unitizationMap_apply]

/-- The homomorphism `K_{ℂ,0}(D) → K_{ℂ,0}(E)` which is induced by a homomorphism `f : D → E` of
complex algebras. -/
noncomputable def scalarRelMap (f : D →ₙₐ[ℂ] E) : scalarRelKZero D →+ scalarRelKZero E :=
  ((KZero.map (unitizationMap f)).comp (scalarRelKZero D).subtype).codRestrict (scalarRelKZero E)
    fun x ↦ (KZero.map_map_of_eq (k := (Unitization.fstHom ℂ D).toRingHom)
      (fst_unitizationMap f) x.1).trans x.2

theorem coe_scalarRelMap (f : D →ₙₐ[ℂ] E) (x : scalarRelKZero D) :
    (scalarRelMap f x).1 = KZero.map (unitizationMap f) x.1 := rfl

end Functor

/-- Let `f : R → S` and `s : S → R` be homomorphisms of rings with `f (s x) = x`, and suppose that
`1 + M` is invertible for every square matrix `M` over the kernel of `f`. Then the composition
`K₀(R) → K₀(S) → K₀(R)` of the induced maps is the identity. Indeed, let `P` be an idempotent matrix
over `R` and `Q` its image under `s ∘ f`. Then `Q P + (1 - Q) (1 - P) = 1 + (Q - P) (2 P - 1)` is
invertible, and it conjugates `P` to `Q`. -/
theorem kZero_map_map_eq_self {R S : Type*} [Ring R] [Ring S] {f : R →+* S} {s : S →+* R}
    (hfs : ∀ x, f (s x) = x)
    (h : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R), M.map f = 0 → IsUnit (1 + M)) (x : KZero R) :
    KZero.map s (KZero.map f x) = x := by
  obtain ⟨n, P, hP, k, rfl⟩ := KZero.exists_eq_cls_sub x
  have hQ : IsIdempotentElem ((P.map f).map s) :=
    isIdempotentElem_map s (isIdempotentElem_map f hP)
  have h₁ : ((P.map f).map s).map f = P.map f := Matrix.ext fun i j ↦ hfs _
  rw [map_sub, map_sub, KZero.map_cls, KZero.map_cls, KZero.map_free, KZero.map_free]
  refine congrArg (· - KZero.free R k) (KZero.cls_eq_of_equiv _ _ (.of_isConj hQ
    (isConj_of_isUnit hQ hP ?_)))
  have h₂ : (P.map f).map s * P + (1 - (P.map f).map s) * (1 - P) =
      1 + ((P.map f).map s - P) * (2 * P - 1) := by
    have h₃ : ((P.map f).map s - P) * (2 * P - 1) =
        2 * ((P.map f).map s * P) - (P.map f).map s - 2 * (P * P) + P := by noncomm_ring
    rw [h₃, hP.eq]
    noncomm_ring
  rw [h₂]
  refine h n _ ?_
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub f), h₁, sub_self, zero_mul]

end KernelJets
