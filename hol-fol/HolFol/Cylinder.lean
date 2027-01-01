module

public import HolFol.Tensor

/-!
# Cylinders of commutative dg algebras

Let `A` be a commutative algebra, for example the algebra of the smooth functions on a manifold. We
consider dg algebras `𝓑` with a homomorphism from `A` to the part of degree zero of `𝓑`
(`HolFol.Cdga.Functions`), for example the Chevalley–Eilenberg algebra of an `L∞`-algebroid over
`A`. The differential of a function need not be zero.

A cylinder on `𝓑` (`HolFol.Cdga.Cylinder`) is a dg algebra `𝓒` with those data and properties of the
families of elements of `𝓑` over the interval which we use. The families have values at the two end
points, there are constant families, and the integration from an end point is a homotopy from the
constant family with the value at this end point to the identity. The filtration of a cylinder
counts the degree of the values and not the degree in the direction of the interval. For example,
let `𝓑` be the Chevalley–Eilenberg algebra of a Lie algebroid, and let `t` be the coordinate of the
interval. Then `f + g dt` belongs to the part `r` of the filtration if and only if the degrees of
the cochains `f` and `g` are at least `r`. The example which we use is the algebra of families of
cochains with polynomial coefficients (`HolFol.LInfAlgebroidCat.ceCylinder`).

A homomorphism `H : 𝓑₁ → 𝓒` is pointed if it is the identity on functions and sends the elements of
positive degree to the part `1` of the filtration (`HolFol.Cdga.Cylinder.IsPointed`). Then `H` is a
homotopy between its values at the end points for which the image of an element of degree one has no
component `g dt` with a function `g`. Two homomorphisms with a pointed homotopy are related by
`HolFol.CdgaHom.PointedHomotopic`.
-/

@[expose] public section

namespace HolFol

variable {k A B B' B₁ C : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Ring B₁] [Algebra k B₁] [Ring C] [Algebra k C]

/-- The functions in a dg algebra `𝓑`: a homomorphism of algebras from `A` to the part of degree
zero of `𝓑`. The differential of a function need not be zero. -/
structure Cdga.Functions (A : Type*) [CommRing A] [Algebra k A] (𝓑 : Cdga k B) where
  /-- The homomorphism of algebras. -/
  toAlgHom : A →ₐ[k] B
  map_mem : ∀ a, toAlgHom a ∈ 𝓑.gr 0

variable {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓑₁ : Cdga k B₁} {𝓒 : Cdga k C}

/-- The elements of negative degree of `𝓑` are zero, and `f` is a bijection from `A` to the elements
of degree zero. -/
structure Cdga.Functions.IsConnected (f : 𝓑.Functions A) : Prop where
  injective : Function.Injective f.toAlgHom
  isNonneg : 𝓑.IsNonneg
  exists_eq : ∀ b ∈ 𝓑.gr 0, ∃ a, f.toAlgHom a = b

/-- The homomorphism `φ` is the identity on functions. -/
def CdgaHom.IsOver (φ : CdgaHom 𝓑 𝓑') (f : 𝓑.Functions A) (f' : 𝓑'.Functions A) : Prop :=
  ∀ a, φ.toAlgHom (f.toAlgHom a) = f'.toAlgHom a

/-- The identity is the identity on functions. -/
theorem CdgaHom.isOver_id (f : 𝓑.Functions A) : (CdgaHom.id 𝓑).IsOver f f := fun _ ↦ rfl

/-- The composition of two homomorphisms which are the identity on functions is the identity on
functions. -/
theorem CdgaHom.IsOver.comp {f : 𝓑.Functions A} {f' : 𝓑'.Functions A} {f₁ : 𝓑₁.Functions A}
    {ψ : CdgaHom 𝓑' 𝓑₁} {φ : CdgaHom 𝓑 𝓑'} (hψ : ψ.IsOver f' f₁) (hφ : φ.IsOver f f') :
    (ψ.comp φ).IsOver f f₁ := fun a ↦ (congrArg ψ.toAlgHom (hφ a)).trans (hψ a)

/-- A cylinder on the dg algebra `𝓑` with the functions `f`: a dg algebra `𝓒` with those data and
properties of the families of elements of `𝓑` over the interval which we use. We think of the
elements of `𝓒` as such families, but this is not a part of the definition. The main example is
`HolFol.LInfAlgebroidCat.ceCylinder`, the families of cochains with polynomial coefficients. If
there is a cylinder on `𝓑`, then `𝓑` has no elements of negative degree
(`HolFol.Cdga.Cylinder.isNonneg`). -/
structure Cdga.Cylinder (f : 𝓑.Functions A) (𝓒 : Cdga k C) where
  /-- The functions as constant families. -/
  functions : 𝓒.Functions A
  /-- The values at the two end points. -/
  ev : Fin 2 → CdgaHom 𝓒 𝓑
  /-- The constant families. -/
  const : CdgaHom 𝓑 𝓒
  /-- The integration from an end point. -/
  contr : Fin 2 → C →ₗ[k] C
  /-- The filtration by the degree of the values. -/
  fil : ℕ → Submodule k C
  /-- The constant family of a function is this function as an element of the cylinder. -/
  const_isOver : const.IsOver f functions
  /-- A constant family has the same value at both end points. -/
  ev_const : ∀ i b, (ev i).toAlgHom (const.toAlgHom b) = b
  /-- The integration lowers the degree by one. -/
  contr_mem : ∀ i {n c}, c ∈ 𝓒.gr n → contr i c ∈ 𝓒.gr (n - 1)
  /-- The integration is linear over the functions. -/
  contr_functions_mul : ∀ i a c,
    contr i (functions.toAlgHom a * c) = functions.toAlgHom a * contr i c
  /-- The integral from an end point vanishes at this end point. -/
  ev_contr : ∀ i c, (ev i).toAlgHom (contr i c) = 0
  /-- The integration from the end point `i` is a homotopy between the identity and the map which
  replaces a family by the constant family with its value at `i`. -/
  d_contr_add : ∀ i c,
    𝓒.d (contr i c) + contr i (𝓒.d c) = c - const.toAlgHom ((ev i).toAlgHom c)
  /-- The part `0` of the filtration is everything. -/
  fil_zero : fil 0 = ⊤
  /-- The filtration is decreasing. -/
  fil_anti : Antitone fil
  /-- The parts of the filtration are graded submodules. -/
  decompose_mem_fil : ∀ r, ∀ c ∈ fil r, ∀ n, (DirectSum.decompose 𝓒.gr c n : C) ∈ fil r
  /-- The filtration is multiplicative. -/
  mul_mem_fil : ∀ {r s c c'}, c ∈ fil r → c' ∈ fil s → c * c' ∈ fil (r + s)
  /-- The integration preserves the filtration. -/
  contr_mem_fil : ∀ i r, ∀ c ∈ fil r, contr i c ∈ fil r
  /-- The constant families of the elements of positive degree belong to the part `1`. -/
  const_mem_fil : ∀ n : ℤ, 0 < n → ∀ b ∈ 𝓑.gr n, const.toAlgHom b ∈ fil 1
  /-- The total degree of a family is at least the degree of its values. -/
  eq_zero_of_mem_fil : ∀ (r : ℕ) (n : ℤ), n < r → ∀ c ∈ fil r, c ∈ 𝓒.gr n → c = 0

namespace Cdga.Cylinder

variable {f : 𝓑.Functions A} (Z : Cdga.Cylinder f 𝓒)

/-- The values at the end points are the identity on functions. -/
theorem ev_isOver (i : Fin 2) : (Z.ev i).IsOver Z.functions f := fun a ↦ by
  rw [← Z.const_isOver, Z.ev_const]

include Z in
/-- If there is a cylinder on `𝓑`, then `𝓑` has no elements of negative degree. -/
theorem isNonneg : 𝓑.IsNonneg := fun n hn ↦ (Submodule.eq_bot_iff _).2 fun b hb ↦ by
  rw [← Z.ev_const 0 b, Z.eq_zero_of_mem_fil 0 n (by simpa using hn) _
    (by rw [Z.fil_zero]; trivial) (Z.const.map_mem hb), map_zero]

/-- The homomorphism `H` to the cylinder is pointed: it is the identity on functions, and it sends
the elements of positive degree to the part `1` of the filtration. -/
structure IsPointed (f₁ : 𝓑₁.Functions A) (H : CdgaHom 𝓑₁ 𝓒) : Prop where
  isOver : H.IsOver f₁ Z.functions
  map_mem_fil : ∀ n : ℤ, 0 < n → ∀ b ∈ 𝓑₁.gr n, H.toAlgHom b ∈ Z.fil 1

end Cdga.Cylinder

universe u

/-- There is a pointed homotopy from `φ` to `ψ`: a pointed homomorphism to a cylinder on `𝓑` with
the values `φ` and `ψ` at the end points. -/
def CdgaHom.PointedHomotopic (f₁ : 𝓑₁.Functions A) (f : 𝓑.Functions A) (φ ψ : CdgaHom 𝓑₁ 𝓑) :
    Prop :=
  ∃ (C : Type u) (_ : Ring C) (_ : Algebra k C) (𝓒 : Cdga k C) (Z : Cdga.Cylinder f 𝓒)
    (H : CdgaHom 𝓑₁ 𝓒), Z.IsPointed f₁ H ∧ (Z.ev 0).comp H = φ ∧ (Z.ev 1).comp H = ψ

end HolFol
