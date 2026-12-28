module

public import Resolution.Algebra.Minors
public import Resolution.Monics.Separated

/-!
# Exactness on germs away from the zero section

Generic pointwise exactness gives exactness of smooth germs where the second matrix has constant
rank, and also where the third matrix has constant rank and two separated monics act on the second
one through generalized inverses.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix

namespace Resolution

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {a b e f : ℕ} {p : X}

theorem GenericExact.comp_fst {M : X → Matrix (Fin a) (Fin b) ℝ} {N : X → Matrix (Fin b) (Fin e) ℝ}
    (h : GenericExact M N p) (y : Y) :
    GenericExact (fun x : X × Y ↦ M x.1) (fun x : X × Y ↦ N x.1) (p, y) := by
  have first : SmoothNear (Prod.fst : X × Y → X) (p, y) := .of_contDiff contDiff_fst
  filter_upwards [first.continuousAt.eventually h] with x hx
  exact (Continuous.prodMk_left x.2).continuousAt.tendsto.frequently hx

theorem SmoothMatrix.comp_fst {M : X → Matrix (Fin a) (Fin b) ℝ} (h : SmoothMatrix M p) (y : Y) :
    SmoothMatrix (fun x : X × Y ↦ M x.1) (p, y) :=
  SmoothMatrix.comp (q := Prod.fst) h (.of_contDiff contDiff_fst)

/-- Exactness with an additional passive parameter implies exactness without it. -/
theorem ExactNear.of_comp_fst {M : X → Matrix (Fin a) (Fin b) ℝ} {N : X → Matrix (Fin b) (Fin e) ℝ}
    {y : Y} (h : ExactNear (fun x : X × Y ↦ M x.1) (fun x : X × Y ↦ N x.1) (p, y)) :
    ExactNear M N p := by
  intro z sz hz
  have first : SmoothNear (Prod.fst : X × Y → X) (p, y) := .of_contDiff contDiff_fst
  have slice : SmoothNear (fun x : X ↦ (x, y)) p := .of_contDiff (contDiff_id.prodMk contDiff_const)
  obtain ⟨w, sw, hw⟩ := h (fun x ↦ z x.1) (SmoothNear.comp (q := Prod.fst) sz first)
    (first.continuousAt.eventually hz)
  exact ⟨fun x ↦ w (x, y), SmoothNear.comp (q := fun x ↦ (x, y)) sw slice,
    slice.continuousAt.eventually hw⟩

/-- Two functions smooth near `p` that agree on a set dense near `p` agree near `p`. -/
private theorem SmoothNear.eventuallyEq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : X → F} (hg : SmoothNear g p) (hh : SmoothNear h p)
    (eq : ∀ᶠ x in 𝓝 p, ∃ᶠ x' in 𝓝 x, g x' = h x') : ∀ᶠ x in 𝓝 p, g x = h x :=
  eventuallyEq_of_frequently (hg.mono fun _ c ↦ c.continuousAt) (hh.mono fun _ c ↦ c.continuousAt)
    eq

/-- If the pair `M`, `N` is generically exact and `N B N = P N` near `p`, then `N B` multiplies
every smooth cycle of `M` by `P`. -/
private theorem GenericExact.mulVec_mulVec_eq_smul {M : X → Matrix (Fin a) (Fin b) ℝ}
    {N : X → Matrix (Fin b) (Fin e) ℝ} (gen : GenericExact M N p) (hN : SmoothMatrix N p)
    {B : X → Matrix (Fin e) (Fin b) ℝ} (hB : SmoothMatrix B p) {P : X → ℝ} (hP : SmoothNear P p)
    (eq : ∀ᶠ x in 𝓝 p, N x * B x * N x = P x • N x) {z : X → Fin b → ℝ} (sz : SmoothNear z p)
    (hz : ∀ᶠ x in 𝓝 p, M x *ᵥ z x = 0) :
    ∀ᶠ x in 𝓝 p, N x *ᵥ (B x *ᵥ z x) = P x • z x := by
  refine (hN.mulVec (hB.mulVec sz)).eventuallyEq (hP.smul sz) ?_
  filter_upwards [gen, hz.eventually_nhds, eq.eventually_nhds] with x gx zx ex
  refine (gx.and_eventually (zx.and ex)).mono ?_
  rintro x' ⟨onto, cycle, eq'⟩
  obtain ⟨u, hu⟩ := onto _ cycle
  rw [← hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq', Matrix.smul_mulVec]

/-- Constant rank of the second matrix and generic pointwise exactness give exactness on germs. -/
theorem exactNear_of_rank {M : X → Matrix (Fin a) (Fin b) ℝ} {N : X → Matrix (Fin b) (Fin e) ℝ}
    (hN : SmoothMatrix N p) (gen : GenericExact M N p) {r : ℕ}
    (rank : ∀ᶠ x in 𝓝 p, (N x).rank = r) : ExactNear M N p := by
  intro z sz hz
  have sI := hN.pinv rank.self_of_nhds
  refine ⟨fun x ↦ pinv r (N x) *ᵥ z x, sI.mulVec sz, ?_⟩
  filter_upwards [gen.mulVec_mulVec_eq_smul hN sI (.const 1)
    (rank.mono fun x hx ↦ by rw [mul_pinv_mul hx, one_smul]) sz hz] with x hx
  rw [hx, one_smul]

/-- Separated monics `P` and `Q` that act on the second matrix through generalized inverses give
exactness on germs, without constant rank of the second matrix. -/
theorem exactNear_of_monics [FiniteDimensional ℝ X] {M : X → Matrix (Fin a) (Fin b) ℝ}
    {N : X → Matrix (Fin b) (Fin e) ℝ} {L : X → Matrix (Fin e) (Fin f) ℝ}
    (hN : SmoothMatrix N p) (hL : SmoothMatrix L p) (zero : ∀ᶠ x in 𝓝 p, N x * L x = 0)
    (gen : GenericExact M N p) (gen' : GenericExact N L p) {r : ℕ}
    (rank : ∀ᶠ x in 𝓝 p, (L x).rank = r) {u v : X} {P Q : X → ℝ} (sep : SeparatedMonics u v P Q)
    {B C : X → Matrix (Fin e) (Fin b) ℝ} (hB : SmoothMatrix B p) (hC : SmoothMatrix C p)
    (eqB : ∀ᶠ x in 𝓝 p, N x * B x * N x = P x • N x)
    (eqC : ∀ᶠ x in 𝓝 p, N x * C x * N x = Q x • N x) : ExactNear M N p := by
  intro z sz hz
  have sP : SmoothNear P p := .of_contDiff sep.smooth_left
  have sQ : SmoothNear Q p := .of_contDiff sep.smooth_right
  have sBz := hB.mulVec sz
  have sCz := hC.mulVec sz
  have sI := hL.pinv rank.self_of_nhds
  have NB := gen.mulVec_mulVec_eq_smul hN hB sP eqB sz hz
  have NC := gen.mulVec_mulVec_eq_smul hN hC sQ eqC sz hz
  -- `Q B z - P C z` is a cycle of `N`, so `L L⁺` fixes it for the generalized inverse `L⁺` of `L`.
  have cycle : ∀ᶠ x in 𝓝 p, N x *ᵥ (Q x • (B x *ᵥ z x) - P x • (C x *ᵥ z x)) = 0 := by
    filter_upwards [NB, NC] with x hb hc
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hb, hc, smul_smul, smul_smul,
      mul_comm, sub_self]
  have fixed := gen'.mulVec_mulVec_eq_smul hL sI (.const 1)
    (rank.mono fun x hx ↦ by rw [mul_pinv_mul hx, one_smul])
    ((sQ.smul sBz).sub (sP.smul sCz)) cycle
  -- Hence `Q β = P γ` for `β = (1 - L L⁺) B z` and `γ = (1 - L L⁺) C z`.
  let β : X → Fin e → ℝ := fun x ↦ B x *ᵥ z x - L x *ᵥ (pinv r (L x) *ᵥ (B x *ᵥ z x))
  let γ : X → Fin e → ℝ := fun x ↦ C x *ᵥ z x - L x *ᵥ (pinv r (L x) *ᵥ (C x *ᵥ z x))
  have sβ : SmoothNear β p := sBz.sub (hL.mulVec (sI.mulVec sBz))
  have sγ : SmoothNear γ p := sCz.sub (hL.mulVec (sI.mulVec sCz))
  have rel (i : Fin e) : ∀ᶠ x in 𝓝 p, P x * -γ x i + Q x * β x i = 0 := by
    filter_upwards [fixed] with x hx
    have := congrFun hx i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [β, γ, Pi.sub_apply]
    linear_combination -this
  -- The theorem on separated monics gives `β = P W`, and `P N W = N β = N B z = P z`.
  choose W sW hW using fun i ↦ exists_smoothNear_quotient sep (SmoothNear.pi_iff.mp sγ i).neg
    (SmoothNear.pi_iff.mp sβ i) (rel i)
  have sW' : SmoothNear (fun x i ↦ W i x) p := SmoothNear.pi_iff.mpr sW
  have mult : ∀ᶠ x in 𝓝 p, P x • (N x *ᵥ fun i ↦ W i x) = P x • z x := by
    filter_upwards [eventually_all.mpr hW, NB, zero] with x hw hb hx
    have quotient : (P x • fun i ↦ W i x) = β x := funext fun i ↦ (hw i).1.symm
    rw [← Matrix.mulVec_smul, quotient, Matrix.mulVec_sub, hb, Matrix.mulVec_mulVec _ (N x) (L x),
      hx, Matrix.zero_mulVec, sub_zero]
  -- The factor `P` can be cancelled, because it is nonzero on a dense set.
  obtain ⟨d, hd⟩ := sep.monic_left
  refine ⟨_, sW', (hN.mulVec sW').eventuallyEq sz ?_⟩
  filter_upwards [mult.eventually_nhds] with x hx
  exact ((hd.frequently x).and_eventually hx).mono fun x' h ↦ smul_right_injective _ h.1 h.2

end Resolution
