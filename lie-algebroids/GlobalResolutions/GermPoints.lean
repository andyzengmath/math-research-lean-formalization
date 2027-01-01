module

public import GlobalResolutions.SimplicialPresheaves
public import GlobalResolutions.TestSiteGluing
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# The germ points of the site of Euclidean open sets

Consider the site of the open subsets of the spaces `ℝ^d` with all smooth maps and with the ordinary
open covers. For each `d ≥ 0` there is a point `p_d` of this site. The fibre of `p_d` at an open set
`X` is the set of the germs at `0` of smooth maps from `ℝ^d` to `X`, and the stalk of a presheaf `F`
is the colimit

`F_d = p_d^* F = colim_n F(D_n)`

over the open balls `D_n ⊆ ℝ^d` with center `0`. In the paper the balls have the radii `1, 1/2, …`
with respect to the euclidean norm. Here they have the radii `1/(n+1)`, `n ≥ 0`, and the norm on the
space `Fin d → ℝ` is the maximum norm. Each of the two systems of balls is cofinal with the other
one, and also with the system of all open neighborhoods of `0`, so the colimits are the same.

An element of `F_d` is a germ `s_0` of a section `s` over an open neighborhood of `0` in `ℝ^d`, and
two sections have the same germ if and only if they agree on a neighborhood of `0`. By translation a
section `s` of `F` over an open subset `U` of `ℝ^d` has a germ `s_x` in `F_d` at each point `x` of
`U`.

The points `p_d` for all `d ≥ 0` are jointly conservative. So a morphism of sheaves is an
isomorphism, a monomorphism or an epimorphism if and only if the maps of the stalks are bijective,
injective or surjective. For epimorphisms there is also the usual description by local sections.

## Main definitions

* `TestOpen.germPoint`: the point `p_d` of the site.
* `TestOpen.fiberPoint`: the element of the fibre of `p_d` at `U ⊆ ℝ^d` which belongs to a point `x`
  of `U`. This is the germ at `0` of the translation `t ↦ x + t`.
* `TestOpen.germ`: the germ of a section at a point.

## Main results

* `TestOpen.isColimitGermCocone`: the stalk `F_d` is the colimit of the sequence of the `F(D_n)`.
* `TestOpen.germ_eq_iff`: two sections have the same germ at a point if and only if they agree on a
  neighborhood of this point.
* `TestOpen.exists_germ_eq`, `TestOpen.exists_germ_eq_of_mem`: each element of a stalk is the germ
  of a section over an arbitrarily small neighborhood.
* `TestOpen.bijective_germ_origin`: the stalk at `p_0` is the set of the sections over the point.
* `TestOpen.isConservativeFamilyOfPoints_germPoint`: the points `p_d` are jointly conservative.
* `TestOpen.isIso_iff_bijective_stalk`, `TestOpen.mono_iff_injective_stalk`,
  `TestOpen.epi_iff_surjective_stalk`: the criteria for morphisms of sheaves in terms of stalks.
* `TestOpen.epi_iff_exists_local_lift`: a morphism of sheaves is an epimorphism if and only if
  each section of the target is locally the image of a section of the source.
-/

@[expose] public section

open CategoryTheory Limits Opposite Set Topology
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar.TestOpen

universe u v w

variable {U X Y : TestOpen}

/-- Two smooth maps between open sets are equal if they have the same values. -/
theorem hom_ext_val {f g : X ⟶ Y} (h : ∀ x, (f.toFun x).val = (g.toFun x).val) : f = g :=
  hom_ext fun x hx => by rw [ambient_apply f hx, ambient_apply g hx, h]

/-! ### Translations and inclusions -/

section Translation

variable {d : ℕ} {W W' W'' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W') (ho'' : IsOpen W'')

/-- The translation `t ↦ c + t` as a smooth map from `W'` to `W`, where `W'` and `W` are open
subsets of `ℝ^d` with `c + W' ⊆ W`. -/
def translation (c : Fin d → ℝ) (h : MapsTo (c + ·) W' W) :
    (⟨d, W', ho'⟩ : TestOpen) ⟶ ⟨d, W, ho⟩ :=
  ofSmooth (g := (c + ·)) (.of_contDiff h (contDiff_const.add contDiff_id))

/-- The inclusion of an open subset `W'` of `ℝ^d` in an open subset `W` which contains it. -/
def inclusion (h : W' ⊆ W) : (⟨d, W', ho'⟩ : TestOpen) ⟶ ⟨d, W, ho⟩ :=
  ofSmooth (.restrict h)

theorem inclusion_refl : inclusion ho ho Subset.rfl = 𝟙 _ := hom_ext_val fun _ => rfl

theorem inclusion_comp (h : W' ⊆ W) (h' : W'' ⊆ W') :
    inclusion ho' ho'' h' ≫ inclusion ho ho' h = inclusion ho ho'' (h'.trans h) :=
  hom_ext_val fun _ => rfl

theorem inclusion_translation (c : Fin d → ℝ) (h : MapsTo (c + ·) W' W) (h' : W'' ⊆ W') :
    inclusion ho' ho'' h' ≫ translation ho ho' c h =
      translation ho ho'' c (h.mono_left h') :=
  hom_ext_val fun _ => rfl

end Translation

/-- A sieve on `U` is a covering sieve if and only if each point of `U` has an open neighborhood `W`
in `U` such that the inclusion of `W` in `U` belongs to the sieve. -/
theorem mem_testTopology_iff_inclusion {S : Sieve U} :
    S ∈ testTopology U ↔ ∀ x ∈ U.domain, ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W)
      (h : W ⊆ U.domain), x ∈ W ∧ S (inclusion U.isOpen ho h) := by
  refine ⟨fun h x hx => ?_, fun h => mem_testTopology.mpr fun x hx => ?_⟩
  · obtain ⟨W, ho, hxW, hS⟩ := mem_testTopology.mp h x hx
    exact ⟨_, (U.cut W ho).isOpen, inter_subset_left, ⟨hx, hxW⟩, hS⟩
  · obtain ⟨W, ho, hW, hxW, hS⟩ := h x hx
    have e : U.incl W ho = inclusion ho (U.cut W ho).isOpen inter_subset_right ≫
      inclusion U.isOpen ho hW := hom_ext_val fun _ => rfl
    exact ⟨W, ho, hxW, e ▸ S.downward_closed hS _⟩

/-! ### The balls -/

/-- The open ball `D_n` in `ℝ^d` with center `0` and radius `1/(n+1)` for the maximum norm. -/
abbrev ball (d n : ℕ) : TestOpen := ⟨d, Metric.ball 0 (1 / (n + 1)), Metric.isOpen_ball⟩

theorem zero_mem_ball (d n : ℕ) : (0 : Fin d → ℝ) ∈ (ball d n).domain :=
  Metric.mem_ball_self Nat.one_div_pos_of_nat

theorem ball_anti (d : ℕ) {m n : ℕ} (h : n ≤ m) : (ball d m).domain ⊆ (ball d n).domain :=
  Metric.ball_subset_ball (Nat.one_div_le_one_div h)

/-- Each neighborhood of `0` in `ℝ^d` contains a ball `D_m`, where `m` is as large as we want. -/
theorem exists_ball_subset {d : ℕ} {W : Set (Fin d → ℝ)} (hW : W ∈ 𝓝 0) (n : ℕ) :
    ∃ m, n ≤ m ∧ (ball d m).domain ⊆ W := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact ⟨max n k, le_max_left _ _, ((ball_anti d (le_max_right n k)).trans
    (Metric.ball_subset_ball hk.le)).trans h⟩

/-- For each point `x` of `U` there is a ball `D_m` with `x + D_m ⊆ U`, where `m` is as large as we
want. -/
theorem exists_translation_ball (U : TestOpen) (x : U.domain) (n : ℕ) :
    ∃ m, n ≤ m ∧ MapsTo (x.val + ·) (ball U.dim m).domain U.domain := by
  have h : (x.val + ·) ⁻¹' U.domain ∈ 𝓝 (0 : Fin U.dim → ℝ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using U.isOpen.mem_nhds x.2)
  exact exists_ball_subset h n

/-- The inclusion of the ball `D_m` in the ball `D_n` for `n ≤ m`. -/
def ballIncl (d : ℕ) {m n : ℕ} (h : n ≤ m) : ball d m ⟶ ball d n :=
  inclusion _ _ (ball_anti d h)

theorem ballIncl_comp (d : ℕ) {k m n : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    ballIncl d h' ≫ ballIncl d h = ballIncl d (h.trans h') :=
  inclusion_comp _ _ _ _ _

theorem ballIncl_comp_assoc (d : ℕ) {k m n : ℕ} (h : n ≤ m) (h' : m ≤ k) (f : ball d n ⟶ X) :
    ballIncl d h' ≫ ballIncl d h ≫ f = ballIncl d (h.trans h') ≫ f := by
  rw [← Category.assoc, ballIncl_comp]

/-- The decreasing sequence of the balls `D_n` in `ℝ^d` with the inclusions, as a functor. -/
def ballSystem (d : ℕ) : ℕᵒᵖ ⥤ TestOpen where
  obj n := ball d n.unop
  map h := ballIncl d (leOfHom h.unop)
  map_id _ := inclusion_refl _
  map_comp _ _ := (ballIncl_comp _ _ _).symm

/-- A smooth map from the ball `D_n` to `X` sends a smaller ball into a given open neighborhood of
the value at `0`. -/
theorem exists_ball_mapsTo {d n : ℕ} (f : ball d n ⟶ X) {W : Set (Fin X.dim → ℝ)}
    (ho : IsOpen W) (h : (f.toFun ⟨0, zero_mem_ball d n⟩).val ∈ W) :
    ∃ (m : ℕ) (h : n ≤ m), MapsTo (ballIncl d h ≫ f).ambient (ball d m).domain W := by
  have h₀ : (0 : Fin d → ℝ) ∈ (ball d n).domain ∩ f.ambient ⁻¹' W :=
    ⟨zero_mem_ball d n, (congrArg (· ∈ W) (ambient_apply f (zero_mem_ball d n))).mpr h⟩
  obtain ⟨m, hm, hW⟩ := exists_ball_subset ((isOpen_preimage f W ho).mem_nhds h₀) n
  refine ⟨m, hm, fun t ht => ?_⟩
  exact (congrArg (· ∈ W) ((ambient_apply (ballIncl d hm ≫ f) ht).trans
    (ambient_apply f (ball_anti d hm ht)).symm)).mpr (hW ht).2

/-! ### The germ points -/

instance initiallySmall_nat_op : InitiallySmall.{u} ℕᵒᵖ :=
  have : EssentiallySmall.{u} ℕᵒᵖ := by infer_instance
  initiallySmall_of_essentiallySmall _

/-- Let `R` be a covering sieve of `X`. Then the restriction of a smooth map `D_n → X` to a smaller
ball factors through a map in `R`. -/
theorem exists_factor_ball {d : ℕ} (R : Sieve X) (hR : R ∈ testTopology X) {n : ℕᵒᵖ}
    (f : (ballSystem d).obj n ⟶ X) :
    ∃ (Y : TestOpen) (g : Y ⟶ X) (_ : R g) (m : ℕᵒᵖ) (q : m ⟶ n) (a : (ballSystem d).obj m ⟶ Y),
      a ≫ g = (ballSystem d).map q ≫ f := by
  obtain ⟨W, ho, hx, hW⟩ := mem_testTopology.mp hR _ (f.toFun ⟨0, zero_mem_ball d n.unop⟩).2
  obtain ⟨m, hm, h⟩ := exists_ball_mapsTo f ho hx
  exact ⟨_, X.incl W ho, hW, op m, (homOfLE hm).op, lift (ballIncl d hm ≫ f) W ho h,
    lift_incl _ W ho h⟩

/-- The germ point `p_d` of the site of Euclidean open sets. The fibre at `X` is the set of the
germs at `0` of smooth maps from `ℝ^d` to `X`, and the stalk of a presheaf `F` is the colimit of the
sets `F(D_n)` over the balls `D_n` in `ℝ^d` with the radii `1/(n+1)` for the maximum norm. The paper
uses the euclidean balls with the radii `1/r`. Each of the two systems is cofinal with the other
one. -/
def germPoint (d : ℕ) : testTopology.Point :=
  GrothendieckTopology.Point.ofIsCofiltered.{u} (ballSystem d)
    fun _ R hR _ f => exists_factor_ball R hR f

/-! ### The fibres -/

section Fiber

open GrothendieckTopology.Point.ofIsCofiltered

/-- The germ at `0` of a smooth map `D_n → X`, as an element of the fibre of `p_d` at `X`. -/
def fiberMkBall {d n : ℕ} (f : ball d n ⟶ X) : (germPoint.{u} d).fiber.obj X :=
  fiberMk.{u} (p := ballSystem d) (U := op n) f

/-- The germ at `0` of a smooth map `D_n → X` does not change if the map is restricted to a smaller
ball. -/
theorem fiberMkBall_ballIncl_comp {d m n : ℕ} (h : n ≤ m) (f : ball d n ⟶ X) :
    fiberMkBall.{u} (ballIncl d h ≫ f) = fiberMkBall f :=
  fiberMk_map_comp.{u} (ballSystem d) (homOfLE h).op f

theorem fiber_map_fiberMkBall {d n : ℕ} (f : ball d n ⟶ X) (g : X ⟶ Y) :
    (germPoint.{u} d).fiber.map g (fiberMkBall f) = fiberMkBall (f ≫ g) :=
  fiber_map_fiberMk.{u} (ballSystem d) f g

/-- Each element of the fibre of `p_d` at `X` is the germ at `0` of a smooth map `D_m → X`, where
`m` is as large as we want. -/
theorem exists_fiberMkBall_eq {d : ℕ} (z : (germPoint.{u} d).fiber.obj X) (n : ℕ) :
    ∃ (m : ℕ) (_ : n ≤ m) (f : ball d m ⟶ X), fiberMkBall f = z := by
  obtain ⟨k, f, rfl⟩ := fiberMk_jointly_surjective.{u} (p := ballSystem d) z
  exact ⟨max n k.unop, le_max_left _ _, ballIncl d (le_max_right _ _) ≫ f,
    fiberMkBall_ballIncl_comp _ f⟩

/-- Two smooth maps `D_m → X` and `D_n → X` have the same germ at `0` if and only if they agree on a
smaller ball. -/
theorem fiberMkBall_eq_iff {d m n : ℕ} (f : ball d m ⟶ X) (g : ball d n ⟶ X) :
    fiberMkBall.{u} f = fiberMkBall g ↔ ∃ (k : ℕ) (h : m ≤ k) (h' : n ≤ k),
      ballIncl d h ≫ f = ballIncl d h' ≫ g := by
  constructor
  · intro h
    rw [← fiberMkBall_ballIncl_comp (le_max_left m n) f,
      ← fiberMkBall_ballIncl_comp (le_max_right m n) g] at h
    obtain ⟨k, q, h⟩ := exists_of_fiberMk_eq_fiberMk.{u} (p := ballSystem d) h
    have hk : max m n ≤ k.unop := leOfHom q.unop
    exact ⟨k.unop, (le_max_left m n).trans hk, (le_max_right m n).trans hk,
      (ballIncl_comp_assoc d _ hk f).symm.trans (h.trans (ballIncl_comp_assoc d _ hk g))⟩
  · rintro ⟨k, h, h', e⟩
    rw [← fiberMkBall_ballIncl_comp h f, e, fiberMkBall_ballIncl_comp]

/-- Let `U` be an open subset of `ℝ^d`. A point `x` of `U` gives an element of the fibre of `p_d` at
`U`, the germ at `0` of the translation `t ↦ x + t`. -/
def fiberPoint (U : TestOpen) (x : U.domain) : (germPoint.{u} U.dim).fiber.obj U :=
  fiberMkBall (translation U.isOpen Metric.isOpen_ball x.val
    (exists_translation_ball U x 0).choose_spec.2)

/-- The element of the fibre at a point `x` of `U` is the germ at `0` of the translation
`t ↦ x + t` on each ball `D_n` with `x + D_n ⊆ U`. -/
theorem fiberMkBall_translation (U : TestOpen) (x : U.domain) (n : ℕ)
    (h : MapsTo (x.val + ·) (ball U.dim n).domain U.domain) :
    fiberMkBall.{u} (translation U.isOpen Metric.isOpen_ball x.val h) = fiberPoint U x :=
  (fiberMkBall_eq_iff _ _).mpr ⟨_, le_max_left _ _, le_max_right _ _,
    (inclusion_translation _ _ _ _ _ _).trans (inclusion_translation _ _ _ _ _ _).symm⟩

theorem fiberMkBall_id (d n : ℕ) :
    fiberMkBall.{u} (𝟙 (ball d n)) = fiberPoint (ball d n) ⟨0, zero_mem_ball d n⟩ := by
  have h : MapsTo ((0 : Fin d → ℝ) + ·) (ball d n).domain (ball d n).domain := fun t ht =>
    (congrArg (· ∈ _) (zero_add t)).mpr ht
  rw [← fiberMkBall_translation (ball d n) ⟨0, zero_mem_ball d n⟩ n h]
  exact congrArg _ (hom_ext_val fun t => (zero_add t.val).symm)

theorem fiber_map_translation {d : ℕ} {W W' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W')
    (c : Fin d → ℝ) (h : MapsTo (c + ·) W' W) (x : Fin d → ℝ) (hx : x ∈ W') :
    (germPoint.{u} d).fiber.map (translation ho ho' c h) (fiberPoint ⟨d, W', ho'⟩ ⟨x, hx⟩) =
      fiberPoint ⟨d, W, ho⟩ ⟨c + x, h hx⟩ := by
  obtain ⟨n, -, hn⟩ := exists_translation_ball ⟨d, W', ho'⟩ ⟨x, hx⟩ 0
  have hn' : MapsTo (c + x + ·) (ball d n).domain W := fun t ht =>
    (congrArg (· ∈ W) (add_assoc c x t)).mpr (h (hn ht))
  rw [← fiberMkBall_translation ⟨d, W', ho'⟩ ⟨x, hx⟩ n hn]
  refine (fiber_map_fiberMkBall _ _).trans ?_
  rw [← fiberMkBall_translation ⟨d, W, ho⟩ ⟨c + x, h hx⟩ n hn']
  exact congrArg _ (hom_ext_val fun t => (add_assoc c x t.val).symm)

theorem fiber_map_inclusion {d : ℕ} {W W' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W')
    (h : W' ⊆ W) (x : Fin d → ℝ) (hx : x ∈ W') :
    (germPoint.{u} d).fiber.map (inclusion ho ho' h) (fiberPoint ⟨d, W', ho'⟩ ⟨x, hx⟩) =
      fiberPoint ⟨d, W, ho⟩ ⟨x, h hx⟩ := by
  obtain ⟨n, -, hn⟩ := exists_translation_ball ⟨d, W', ho'⟩ ⟨x, hx⟩ 0
  rw [← fiberMkBall_translation ⟨d, W', ho'⟩ ⟨x, hx⟩ n hn]
  refine (fiber_map_fiberMkBall _ _).trans ?_
  rw [← fiberMkBall_translation ⟨d, W, ho⟩ ⟨x, h hx⟩ n (hn.mono_right h)]
  exact congrArg _ (hom_ext_val fun _ => rfl)

/-- Let `x` be a point of `U ⊆ ℝ^d` and let `f : Y → U` be a smooth map. If the germ at `0` of the
translation `t ↦ x + t` is the composition of `f` with a germ of a smooth map from `ℝ^d` to `Y`,
then `f` has a smooth section over a neighborhood of `x`. -/
theorem exists_section_of_fiber_map_eq (x : U.domain) (f : Y ⟶ U)
    (y : (germPoint.{u} U.dim).fiber.obj Y)
    (h : (germPoint.{u} U.dim).fiber.map f y = fiberPoint U x) :
    ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (hW : W ⊆ U.domain)
      (b : (⟨U.dim, W, ho⟩ : TestOpen) ⟶ Y), x.val ∈ W ∧ b ≫ f = inclusion U.isOpen ho hW := by
  obtain ⟨n, -, hn⟩ := exists_translation_ball U x 0
  obtain ⟨m, -, a, rfl⟩ := exists_fiberMkBall_eq y 0
  rw [← fiberMkBall_translation U x n hn, fiber_map_fiberMkBall, fiberMkBall_eq_iff] at h
  obtain ⟨k, hm, hn', e⟩ := h
  let g : (Fin U.dim → ℝ) → Fin U.dim → ℝ := fun t => -x.val + t
  have hg : Continuous g := continuous_const.add continuous_id
  have ho : IsOpen (U.domain ∩ g ⁻¹' (ball U.dim k).domain) :=
    U.isOpen.inter ((ball U.dim k).isOpen.preimage hg)
  have hx : g x.val = 0 := neg_add_cancel _
  refine ⟨_, ho, inter_subset_left, translation (ball U.dim k).isOpen ho (-x.val)
    (fun _ ht => ht.2) ≫ ballIncl _ hm ≫ a,
    ⟨x.2, (congrArg (· ∈ _) hx).mpr (zero_mem_ball _ _)⟩, ?_⟩
  refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans e))).trans ?_
  exact hom_ext_val fun t => add_neg_cancel_left x.val t.val

end Fiber

/-! ### Germs of sections -/

section Germs

variable {A : Type v} [Category.{w} A] [HasColimitsOfSize.{u, u} A] (F : TestOpenᵒᵖ ⥤ A)

/-- The germ at a point `x` of `U ⊆ ℝ^d`, as a map from the sections of `F` over `U` to the stalk of
`F` at `p_d`. For `x = 0` and `U = D_n` this is the canonical map to the colimit, and in general it
is defined by means of the translation `t ↦ x + t`. -/
def germ (U : TestOpen) (x : U.domain) :
    F.obj (op U) ⟶ (germPoint.{u} U.dim).presheafFiber.obj F :=
  (germPoint.{u} U.dim).toPresheafFiber U (fiberPoint U x) F

variable {F} in
/-- Germs are natural in the presheaf: the germ of the image of a section under a map `F → G` is the
image of its germ. -/
@[reassoc]
theorem germ_naturality {G : TestOpenᵒᵖ ⥤ A} (φ : F ⟶ G) (U : TestOpen) (x : U.domain) :
    germ F U x ≫ (germPoint.{u} U.dim).presheafFiber.map φ = φ.app (op U) ≫ germ G U x :=
  (germPoint.{u} U.dim).toPresheafFiber_naturality φ U (fiberPoint U x)

/-- The germ of a section does not change if the section is restricted to a neighborhood of the
point. -/
@[reassoc]
theorem map_inclusion_germ {d : ℕ} {W W' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W')
    (h : W' ⊆ W) (x : Fin d → ℝ) (hx : x ∈ W') :
    F.map (inclusion ho ho' h).op ≫ germ.{u} F ⟨d, W', ho'⟩ ⟨x, hx⟩ =
      germ.{u} F ⟨d, W, ho⟩ ⟨x, h hx⟩ :=
  ((germPoint.{u} d).toPresheafFiber_w (inclusion ho ho' h) _ F).trans
    (congrArg (fun z => (germPoint.{u} d).toPresheafFiber ⟨d, W, ho⟩ z F)
      (fiber_map_inclusion ho ho' h x hx))

/-- The germ at `x` of the pull-back of a section along `t ↦ c + t` is the germ of the section at
`c + x`. -/
@[reassoc]
theorem map_translation_germ {d : ℕ} {W W' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W')
    (c : Fin d → ℝ) (h : MapsTo (c + ·) W' W) (x : Fin d → ℝ) (hx : x ∈ W') :
    F.map (translation ho ho' c h).op ≫ germ.{u} F ⟨d, W', ho'⟩ ⟨x, hx⟩ =
      germ.{u} F ⟨d, W, ho⟩ ⟨c + x, h hx⟩ :=
  ((germPoint.{u} d).toPresheafFiber_w (translation ho ho' c h) _ F).trans
    (congrArg (fun z => (germPoint.{u} d).toPresheafFiber ⟨d, W, ho⟩ z F)
      (fiber_map_translation ho ho' c h x hx))

@[reassoc]
theorem map_ballIncl_germ (d : ℕ) {m n : ℕ} (h : n ≤ m) :
    F.map (ballIncl d h).op ≫ germ.{u} F (ball d m) ⟨0, zero_mem_ball d m⟩ =
      germ.{u} F (ball d n) ⟨0, zero_mem_ball d n⟩ :=
  map_inclusion_germ.{u} F (ball d n).isOpen (ball d m).isOpen (ball_anti d h) 0
    (zero_mem_ball d m)

/-- The cocone of the maps `F(D_n) → F_d`, `s ↦ s_0`, over the sequence
`F(D_0) → F(D_1) → F(D_2) → …`. -/
def germCocone (d : ℕ) : Cocone ((ballSystem d).rightOp ⋙ F) where
  pt := (germPoint.{u} d).presheafFiber.obj F
  ι :=
    { app := fun n => germ.{u} F (ball d n) ⟨0, zero_mem_ball d n⟩
      naturality := fun _ _ h =>
        (map_ballIncl_germ.{u} F d (leOfHom h)).trans (Category.comp_id _).symm }

/-- The stalk of `F` at `p_d` is the colimit of the sequence `F(D_0) → F(D_1) → F(D_2) → …`. -/
def isColimitGermCocone (d : ℕ) : IsColimit (germCocone.{u} F d) :=
  ((GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{u} (ballSystem d)
    (fun _ R hR _ f => exists_factor_ball R hR f) F).whiskerEquivalence
      (opOpEquivalence ℕ).symm).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun n => (Category.comp_id _).trans
      (congrArg (fun z => (germPoint.{u} d).toPresheafFiber (ball d n) z F) (fiberMkBall_id d n)))

end Germs

section Sets

variable {F : TestOpenᵒᵖ ⥤ Type u}

theorem map_op_comp_apply (F : TestOpenᵒᵖ ⥤ Type u) (f : X ⟶ Y) (g : Y ⟶ U) (s : F.obj (op U)) :
    F.map (f ≫ g).op s = F.map f.op (F.map g.op s) :=
  Functor.map_comp_apply F g.op f.op s

/-- Let `W` and `W'` be open subsets of `ℝ^d` which contain `x`. A section over `W` and a section
over `W'` have the same germ at `x` if and only if they agree on a neighborhood of `x`. -/
theorem germ_eq_iff {d : ℕ} {W W' : Set (Fin d → ℝ)} (ho : IsOpen W) (ho' : IsOpen W')
    {x : Fin d → ℝ} (hx : x ∈ W) (hx' : x ∈ W') (s : F.obj (op ⟨d, W, ho⟩))
    (s' : F.obj (op ⟨d, W', ho'⟩)) :
    germ F ⟨d, W, ho⟩ ⟨x, hx⟩ s = germ F ⟨d, W', ho'⟩ ⟨x, hx'⟩ s' ↔
      ∃ (V : Set (Fin d → ℝ)) (hV : IsOpen V) (h : V ⊆ W) (h' : V ⊆ W'), x ∈ V ∧
        F.map (inclusion ho hV h).op s = F.map (inclusion ho' hV h').op s' := by
  constructor
  · intro h
    have hi := ho.inter ho'
    have e := ConcreteCategory.congr_hom (map_inclusion_germ.{u} F ho hi inter_subset_left x
      ⟨hx, hx'⟩) s
    have e' := ConcreteCategory.congr_hom (map_inclusion_germ.{u} F ho' hi inter_subset_right x
      ⟨hx, hx'⟩) s'
    obtain ⟨Y, f, y, hy, hs⟩ := ((germPoint.{u} d).toPresheafFiber_eq_iff' (P := F) _ _ _ _).mp
      (e.trans (h.trans e'.symm))
    obtain ⟨V, hV, hW, b, hxV, hb⟩ :=
      exists_section_of_fiber_map_eq (U := ⟨d, W ∩ W', hi⟩) ⟨x, hx, hx'⟩ f y hy
    refine ⟨V, hV, hW.trans inter_subset_left, hW.trans inter_subset_right, hxV, ?_⟩
    rw [← inclusion_comp ho hi hV inter_subset_left hW, ← hb,
      ← inclusion_comp ho' hi hV inter_subset_right hW, ← hb]
    simp only [Category.assoc, map_op_comp_apply]
    exact congrArg (F.map b.op) hs
  · rintro ⟨V, hV, h, h', hxV, e⟩
    rw [← map_inclusion_germ F ho hV h x hxV, ← map_inclusion_germ F ho' hV h' x hxV]
    exact congrArg (germ F ⟨d, V, hV⟩ ⟨x, hxV⟩) e

/-- Each element of the stalk at `p_d` is the germ at `0` of a section over a ball `D_m`, where `m`
is as large as we want. -/
theorem exists_germ_eq {d : ℕ} (z : (germPoint.{u} d).presheafFiber.obj F) (n : ℕ) :
    ∃ (m : ℕ) (_ : n ≤ m) (s : F.obj (op (ball d m))),
      germ F (ball d m) ⟨0, zero_mem_ball d m⟩ s = z := by
  obtain ⟨X, x, s, rfl⟩ := (germPoint.{u} d).toPresheafFiber_jointly_surjective (P := F) z
  obtain ⟨m, hm, f, rfl⟩ := exists_fiberMkBall_eq x n
  refine ⟨m, hm, F.map f.op s, ?_⟩
  refine (ConcreteCategory.congr_hom ((germPoint.{u} d).toPresheafFiber_w f _ F) s).trans ?_
  rw [← fiberMkBall_id, fiber_map_fiberMkBall, Category.id_comp]

/-- Let `W` be an open neighborhood of a point `x` of `ℝ^d`. Each element of the stalk at `p_d` is
the germ at `x` of a section over an open neighborhood of `x` in `W`. -/
theorem exists_germ_eq_of_mem {d : ℕ} (z : (germPoint.{u} d).presheafFiber.obj F)
    {W : Set (Fin d → ℝ)} (hW : IsOpen W) {x : Fin d → ℝ} (hx : x ∈ W) :
    ∃ (V : Set (Fin d → ℝ)) (hV : IsOpen V) (hxV : x ∈ V) (s : F.obj (op ⟨d, V, hV⟩)),
      V ⊆ W ∧ germ F ⟨d, V, hV⟩ ⟨x, hxV⟩ s = z := by
  obtain ⟨n, -, hn⟩ := exists_translation_ball ⟨d, W, hW⟩ ⟨x, hx⟩ 0
  obtain ⟨m, hm, s, rfl⟩ := exists_germ_eq z n
  let g : (Fin d → ℝ) → Fin d → ℝ := fun t => -x + t
  have hg : Continuous g := continuous_const.add continuous_id
  have ho : IsOpen (g ⁻¹' (ball d m).domain) := (ball d m).isOpen.preimage hg
  have hgx : g x = 0 := neg_add_cancel _
  have hxV : x ∈ g ⁻¹' (ball d m).domain :=
    (congrArg (· ∈ (ball d m).domain) hgx).mpr (zero_mem_ball d m)
  refine ⟨_, ho, hxV, F.map (translation (ball d m).isOpen ho (-x) fun _ ht => ht).op s,
    fun t ht => ?_, ?_⟩
  · exact (congrArg (· ∈ W) (add_neg_cancel_left x t)).mp (hn (ball_anti d hm ht))
  · refine (ConcreteCategory.congr_hom
      (map_translation_germ.{u} F (ball d m).isOpen ho (-x) _ x hxV) s).trans ?_
    exact congrArg (fun y => germ F (ball d m) y s) (Subtype.ext hgx)

/-- The stalk at the point `p_0` is the set of the sections over the one-point space `ℝ^0`. -/
theorem bijective_germ_origin (F : TestOpenᵒᵖ ⥤ Type u) :
    Function.Bijective (germ F point origin) := by
  have h {V : Set (Fin 0 → ℝ)} (hV : 0 ∈ V) : V = univ :=
    eq_univ_of_forall fun t => Subsingleton.elim 0 t ▸ hV
  constructor
  · intro s s' hs
    obtain ⟨V, hV, h₁, h₂, hxV, e⟩ :=
      (germ_eq_iff isOpen_univ isOpen_univ trivial trivial s s').mp hs
    obtain rfl := h hxV
    have hi : inclusion isOpen_univ hV h₁ = 𝟙 point := hom_ext_val fun _ => rfl
    have hF (t : F.obj (op point)) : F.map (𝟙 point).op t = t := Functor.map_id_apply F _ t
    exact (hF s).symm.trans ((hi ▸ e).trans (hF s'))
  · intro z
    obtain ⟨V, hV, hxV, s, -, rfl⟩ := exists_germ_eq_of_mem z isOpen_univ (mem_univ 0)
    obtain rfl := h hxV
    exact ⟨s, rfl⟩

/-- Two sections of a sheaf over `U` are equal if and only if they have the same germ at each point
of `U`. -/
theorem section_ext_iff_germ (hF : Presheaf.IsSheaf testTopology F) (s s' : F.obj (op U)) :
    s = s' ↔ ∀ x : U.domain, germ F U x s = germ F U x s' := by
  refine ⟨fun h x => h ▸ rfl, fun h => ?_⟩
  refine (((isSheaf_iff_isSheaf_of_type _ _).mp hF).isSeparated
    (Presheaf.equalizerSieve (F := F) s s')
    (mem_testTopology_iff_inclusion.mpr fun x hx => ?_)).ext fun _ _ hf => hf
  obtain ⟨V, hV, hW, _, hxV, e⟩ :=
    (germ_eq_iff U.isOpen U.isOpen hx hx s s').mp (h ⟨x, hx⟩)
  exact ⟨V, hV, hW, hxV, e⟩

end Sets

/-! ### The points are conservative -/

/-- The germ points `p_d` for all `d ≥ 0` form a conservative family of points of the site of
Euclidean open sets. -/
theorem isConservativeFamilyOfPoints_germPoint :
    (ObjectProperty.ofObj germPoint.{u}).IsConservativeFamilyOfPoints := by
  refine .mk' fun X S hS => mem_testTopology_iff_inclusion.mpr fun x hx => ?_
  obtain ⟨Y, g, hg, y, hy⟩ := hS ⟨germPoint X.dim, ObjectProperty.ofObj_apply _ _⟩
    (fiberPoint X ⟨x, hx⟩)
  obtain ⟨W, ho, hW, b, hxW, hb⟩ := exists_section_of_fiber_map_eq ⟨x, hx⟩ g y hy
  exact ⟨W, ho, hW, hxW, hb ▸ S.downward_closed hg b⟩

/-- The stalk functors at the points `p_d`, `d ≥ 0`, jointly reflect isomorphisms of sheaves. -/
theorem jointlyReflectIsomorphisms_germPoint :
    JointlyReflectIsomorphisms (fun d : ℕ => (germPoint.{u} d).sheafFiber (A := Type u)) where
  isIso f h := by
    refine ((isConservativeFamilyOfPoints_germPoint.{u}.jointlyReflectIsomorphisms_type).isIso_iff
      f).mpr ?_
    rintro ⟨_, ⟨d⟩⟩
    exact h d

section Sheaves

variable {F G : Sheaf testTopology (Type u)} (f : F ⟶ G)

/-- A morphism of sheaves is an isomorphism if and only if all maps of the stalks at the points
`p_d` are bijective. -/
theorem isIso_iff_bijective_stalk :
    IsIso f ↔ ∀ d : ℕ, Function.Bijective ((germPoint.{u} d).sheafFiber.map f) := by
  simp only [← isIso_iff_bijective]
  exact jointlyReflectIsomorphisms_germPoint.{u}.isIso_iff f

/-- A morphism of sheaves is a monomorphism if and only if all maps of the stalks at the points
`p_d` are injective. -/
theorem mono_iff_injective_stalk :
    Mono f ↔ ∀ d : ℕ, Function.Injective ((germPoint.{u} d).sheafFiber.map f) := by
  simp only [← mono_iff_injective]
  exact jointlyReflectIsomorphisms_germPoint.{u}.jointlyReflectMonomorphisms.mono_iff f

/-- A morphism of sheaves is an epimorphism if and only if all maps of the stalks at the points
`p_d` are surjective. -/
theorem epi_iff_surjective_stalk :
    Epi f ↔ ∀ d : ℕ, Function.Surjective ((germPoint.{u} d).sheafFiber.map f) := by
  simp only [← epi_iff_surjective]
  exact jointlyReflectIsomorphisms_germPoint.{u}.jointlyReflectEpimorphisms.epi_iff f

/-- A morphism of sheaves `f : F → G` is an epimorphism if and only if it is locally surjective: for
each section `s` of `G` over `U` and each point `x` of `U` there is an open neighborhood `W` of `x`
in `U` such that the restriction of `s` to `W` is the image of a section of `F`. -/
theorem epi_iff_exists_local_lift :
    Epi f ↔ ∀ (U : TestOpen) (s : G.obj.obj (op U)), ∀ x ∈ U.domain,
      ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (h : W ⊆ U.domain)
        (t : F.obj.obj (op ⟨U.dim, W, ho⟩)),
        x ∈ W ∧ f.hom.app _ t = G.obj.map (inclusion U.isOpen ho h).op s := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  constructor
  · intro h U s x hx
    obtain ⟨W, ho, hW, hxW, t, ht⟩ :=
      mem_testTopology_iff_inclusion.mp (h.imageSieve_mem s) x hx
    exact ⟨W, ho, hW, t, hxW, ht⟩
  · intro h
    refine ⟨fun {U} s => mem_testTopology_iff_inclusion.mpr fun x hx => ?_⟩
    obtain ⟨W, ho, hW, t, hxW, ht⟩ := h U s x hx
    exact ⟨W, ho, hW, hxW, t, ht⟩

end Sheaves

end GlobalResolutions.Kernel.Bar.TestOpen
