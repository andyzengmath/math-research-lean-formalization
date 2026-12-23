import Hopf.NormalCommutator

/-!
# Translating the quadratic normal variation

The change of motion by a multiple of the rotation slope follows from the pointwise
commutation law and metric compatibility along the second coordinate.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal

open Surface

private theorem xi_product {D : Param → Columns} {f : Param → Param} {x : Param}
    (hf : ContDiffAt ℝ ∞ f x) (hd : ContDiffAt ℝ ∞ D x) :
    Xi f D x = (D x).2.2 (d eU f x) + (d eU D x).2.2 (f x) -
      ((D x).2.1 (d eV f x) + (d eV D x).2.1 (f x)) := by
  have hf' := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
  unfold Xi flux2 d
  rw [(hd'.snd.snd.clm_apply hf').fderiv, (hd'.snd.fst.clm_apply hf').fderiv]
  rfl

/-- Pairing the rotation commutator with a column array picks up its angular flux. -/
theorem crossG_T (g : Param → Data) {x : Param} {D : Param → Columns}
    {f : Param → Param} (hi : (g x).B.IsInvertible)
    (hs : ∀ a b, (g x).B a b = (g x).B b a)
    (hf : ContDiffAt ℝ ∞ f x) (hd : ContDiffAt ℝ ∞ D x) :
    crossG (g x) (T g f x) (D x) =
      L (g x) D x (slope (f x)) - 2 * κ * Xi f D x := by
  have cancel (a : Param) (c : Cov) : (g x).B a ((g x).B.inverse c) = c a := by
    rw [hs, hi.self_apply_inverse]
  simp [L, crossG_expand, T, normalD, J₀, slope, firstPart, xi_product hf hd, cancel,
    hi.inverse_apply_self, map_add]
  ring

private theorem L_shift (g : Data) (D : Param → Columns) (x : Param) (v e : Motion)
    (r : ℝ) : L g D x (v + r • e) = L g D x v + r * L g D x e := by
  simp [L, firstPart, crossG_expand, J₀, map_add, map_smul]
  ring

private theorem comm_shift (D : Param → Columns) (x : Param) (v e : Motion)
    (r : ℝ) : comm D x (v + r • e) = comm D x v + r * comm D x e := by
  simp [comm, map_add, map_smul]
  ring

private theorem xi_T {g : Param → Data} {f : Param → Param} {x : Param}
    (hf : ContDiffAt ℝ ∞ f x) (hT : ContDiffAt ℝ ∞ (T g f) x)
    (hm : ∀ᶠ y in 𝓝 x, d eV (fun z ↦ (g z).B (f z) (f z)) y =
      2 * (T g f y).2.1 (f y)) :
    2 * Xi f (T g f) x = -d eV (d eV (fun z ↦ (g z).B (f z) (f z))) x := by
  have smooth := (hT.snd.fst.clm_apply hf).differentiableAt (by simp)
  have he := d_congr hm eV
  rw [d_scale smooth] at he
  have hz : (fun y ↦ (T g f y).2.2 (f y)) = fun _ ↦ (0 : ℝ) := rfl
  rw [Xi, flux2, hz, he]
  simp [d]

/-- The scalar coefficient of the translated polynomial, with `Qcurl` the angular curl
of the restricted second-order metric variation. -/
def translationConstant (g : Param → Data) (f : Param → Param) (w : Param → Columns)
    (x : Param) (Qcurl : ℝ) : ℝ :=
  κ * (J g f x).2.2 (f x) - 2 * κ * Xi f w x + G (g x) (w x) +
    κ / 2 * (d eV (d eV (fun z ↦ (g z).B (f z) (f z))) x - Qcurl)

/-- Proposition 5.1 in local coordinates. The pointwise commutation law determines
the translated linear coefficient, and metric compatibility determines the constant. -/
theorem translate_quadratic (g : Param → Data) {x : Param} {f : Param → Param}
    {w : Param → Columns} (H : Hessian) (hH : ∀ a b, H a b = H b a)
    (hi : (g x).B.IsInvertible) (hs : ∀ a b, (g x).B a b = (g x).B b a)
    (hf : ContDiffAt ℝ ∞ f x) (hw : ContDiffAt ℝ ∞ w x)
    (hT : ContDiffAt ℝ ∞ (T g f) x)
    (hc : ∀ a, L (g x) (T g f) x a = H a (slope (f x)) - comm (J g f) x a)
    (hm : ∀ᶠ y in 𝓝 x, d eV (fun z ↦ (g z).B (f z) (f z)) y =
      2 * (T g f y).2.1 (f y)) (Qcurl : ℝ) (v : Motion) (r : ℝ) :
    let z := v + r • slope (f x)
    1 / 2 * H v v + r * (L (g x) (T g f) x v + L (g x) w x v) +
        r ^ 2 * (G (g x) (T g f x + w x) - κ / 2 * Qcurl) =
      1 / 2 * H z z + r * (L (g x) w x z - comm (J g f) x z) +
        r ^ 2 * translationConstant g f w x Qcurl := by
  let e := slope (f x)
  have hj : comm (J g f) x e = 2 * κ * (J g f x).2.2 (f x) := by
    simp [comm, e, slope]
  have self (C : Columns) : crossG (g x) C C = 2 * G (g x) C := by
    rw [crossG_expand, G]
    ring
  have ht := crossG_T g hi hs hf hT
  rw [self, hc, hj] at ht
  have hsum (C D : Columns) :
      G (g x) (C + D) = G (g x) C + G (g x) D + crossG (g x) C D := by
    unfold crossG
    ring
  have hscalar : G (g x) (T g f x + w x) - κ / 2 * Qcurl =
      1 / 2 * H e e + (L (g x) w x e - comm (J g f) x e) +
        translationConstant g f w x Qcurl := by
    rw [hsum, crossG_T g hi hs hf hw, hj, translationConstant]
    linear_combination ht / 2 - κ / 2 * xi_T hf hT hm
  dsimp only
  rw [hscalar, hc, L_shift, comm_shift]
  simp [map_add, map_smul, hH e v, e]
  ring

end Hopf.Ambient.Normal
