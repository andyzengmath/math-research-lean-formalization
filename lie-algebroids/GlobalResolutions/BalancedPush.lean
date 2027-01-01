module

public import GlobalResolutions.BalancedValues
public import GlobalResolutions.BalancedHomExtension
public import GlobalResolutions.BalancedIteration

/-!
# Change of the scalars of an extended module

Let `f : A → B`, `g : B → C` and `f' : A → C` be homomorphisms of graded algebras with `g ∘ f = f'`,
and let `V` be a graded right `A`-module. The map

  `push : V ⊗_A B → V ⊗_A C`, `x ⊗ b ↦ x ⊗ g b`,

is linear along `g`, and the elements of its image generate `V ⊗_A C`. Hence each structure on the
right `B`-module `V ⊗_A B` induces at most one structure on the right `C`-module `V ⊗_A C` which is
compatible with `push`. We construct these structures:

* `pushConnection`: a connection `D` induces the connection `D'` with `D' (push z) = push (D z)`,
  if `g` commutes with the differentials;
* `pushMap`: a right `B`-linear map `F` from `V ⊗_A B` to `W ⊗_A B` induces the right `C`-linear map
  `F'` with `F' (push z) = push (F z)`.

The construction is functorial in `g` (`push_push`, `pushConnection_pushConnection`,
`pushMap_pushMap`), it is compatible with the composition of right linear maps (`pushMap_comp`), and
it commutes with the differentials of the Hom complexes (`pushMap_homD`).

The underlying module `V` does not change. Under the isomorphism `(V ⊗_A B) ⊗_B C ≃ V ⊗_A C` the
induced structures are the extensions of scalars along `g` (`flatten_extendConnection`,
`flatten_extendMap`).
-/

@[expose] public section

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B C E M N P : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [Ring C]
  [Algebra ℝ C] [Ring E] [Algebra ℝ E] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P] {α : RingGrade A} {β : RingGrade B} {γ : RingGrade C}
  {ε : RingGrade E} {f : ScalarMap α β} {f' : ScalarMap α γ} {f'' : ScalarMap α ε}

theorem ScalarMap.apply_apply (g : ScalarMap β γ) (f : ScalarMap α β) (a : A) :
    g.hom (f.hom a) = (g.comp f).hom a := rfl

/-! ### The map on elements -/

section Push

variable (g : ScalarMap β γ) (h : ∀ a, g.hom (f.hom a) = f'.hom a) (V : Right α M)

/-- The map `V ⊗_A B → V ⊗_A C` with `x ⊗ b ↦ x ⊗ g b`, for homomorphisms `f : A → B`, `g : B → C`
and `f' = g ∘ f`. -/
def push : Extension V f →ₗ[ℝ] Extension V f' :=
  lift V f ((gen V f').compl₂ g.hom.toLinearMap) fun x a b => by
    change gen V f' (V.act x a) (g.hom b) = gen V f' x (g.hom (f.hom a * b))
    rw [balance, map_mul g.hom, h]

theorem push_gen (x : M) (b : B) : push g h V (gen V f x b) = gen V f' x (g.hom b) := rfl

theorem push_gen_one (x : M) : push g h V (gen V f x 1) = gen V f' x 1 := by
  rw [push_gen, map_one g.hom]

/-- The map `push` is linear along `g`. -/
theorem push_act (z : Extension V f) (b : B) :
    push g h V ((extend V f).act z b) = (extend V f').act (push g h V z) (g.hom b) := by
  induction z using gen_induction V f with
  | one x c => rw [extend_act_gen, push_gen, push_gen, extend_act_gen, map_mul g.hom]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

theorem push_mem {i : ℤ} {z : Extension V f} (hz : z ∈ (extend V f).grade.part i) :
    push g h V z ∈ (extend V f').grade.part i := by
  refine grade_induction V f hz ?_ ?_
  · intro j k x b hx hb hjk
    rw [push_gen, ← hjk]
    exact gen_mem V f' hx (g.preserves hb)
  · intro u v hu hv
    rw [map_add]
    exact add_mem hu hv

theorem push_eq_self {g : ScalarMap β β} (h : ∀ a, g.hom (f.hom a) = f.hom a)
    (hg : ∀ b, g.hom b = b) (z : Extension V f) : push g h V z = z := by
  induction z using gen_induction V f with
  | one x b => rw [push_gen, hg]
  | add u v hu hv => rw [map_add, hu, hv]

theorem push_push (g' : ScalarMap γ ε) (h' : ∀ a, g'.hom (f'.hom a) = f''.hom a)
    (h'' : ∀ a, (g'.comp g).hom (f.hom a) = f''.hom a) (z : Extension V f) :
    push g' h' V (push g h V z) = push (g'.comp g) h'' V z := by
  induction z using gen_induction V f with
  | one x b => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

end Push

/-! ### Connections -/

section Connection

variable {V : Right α M} {d : Differential β} {e : Differential γ} {e' : Differential ε}
  (D : Connection (extend V f) d) {g : ScalarMap β γ} (hg : g.Commutes d e)
  (h : ∀ a, g.hom (f.hom a) = f'.hom a)

include hg in
theorem pushConnection_along : ConnectionAlong V f' e
    ((push g h V).comp (D.toLinearMap.comp ((gen V f).flip 1))) where
  degree hx := push_mem g h V (D.degree (gen_one_mem V f hx))
  leibniz {i x} hx a := by
    change push g h V (D.toLinearMap (gen V f (V.act x a) 1)) =
      (extend V f').act (push g h V (D.toLinearMap (gen V f x 1))) (f'.hom a) +
        koszul i • gen V f' x (e.toLinearMap (f'.hom a))
    rw [balance, mul_one, D.apply_gen hx, map_add, map_zsmul, push_act, push_gen, hg, h]

private theorem derivation_push (z : Extension V f) :
    (pushConnection_along D hg h).derivation (push g h V z) = push g h V (D.toLinearMap z) := by
  induction z using gen_induction V f with
  | add u v hu hv => simp only [map_add, hu, hv]
  | one x b =>
    induction x using V.grade.induction with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | hom i x hx =>
      rw [push_gen, (pushConnection_along D hg h).derivation_gen hx, D.apply_gen hx, map_add,
        map_zsmul, push_act, push_gen, hg]
      rfl

/-- The connection `D'` on `V ⊗_A C` induced by the connection `D` on `V ⊗_A B`. It is determined by
`D' (push z) = push (D z)`, and `D' (x ⊗ c) = push (D (x ⊗ 1)) · c + (-1) ^ i x ⊗ d c` for `x` of
degree `i`. -/
def pushConnection : Connection (extend V f') e :=
  (pushConnection_along D hg h).connection fun x => by
    change (pushConnection_along D hg h).derivation
      (push g h V (D.toLinearMap (gen V f x 1))) = 0
    rw [derivation_push D hg h, D.square, map_zero]

theorem pushConnection_push (z : Extension V f) :
    (pushConnection D hg h).toLinearMap (push g h V z) = push g h V (D.toLinearMap z) :=
  derivation_push D hg h z

theorem pushConnection_gen_one (x : M) :
    (pushConnection D hg h).toLinearMap (gen V f' x 1) =
      push g h V (D.toLinearMap (gen V f x 1)) := by
  rw [← push_gen_one g h V, pushConnection_push]

/-- The induced connection is the only connection `D'` with `D' (x ⊗ 1) = push (D (x ⊗ 1))`. -/
theorem eq_pushConnection {D' : Connection (extend V f') e}
    (hD : ∀ x, D'.toLinearMap (gen V f' x 1) = push g h V (D.toLinearMap (gen V f x 1))) :
    D' = pushConnection D hg h :=
  Connection.ext_gen_one fun x => by rw [hD, pushConnection_gen_one]

theorem pushConnection_eq_self {g : ScalarMap β β} (hg : g.Commutes d d)
    (h : ∀ a, g.hom (f.hom a) = f.hom a) (hg' : ∀ b, g.hom b = b) :
    pushConnection D hg h = D :=
  Connection.ext_gen_one fun x => by rw [pushConnection_gen_one, push_eq_self V h hg']

theorem pushConnection_pushConnection {g' : ScalarMap γ ε} (hg' : g'.Commutes e e')
    (h' : ∀ a, g'.hom (f'.hom a) = f''.hom a) (hg'' : (g'.comp g).Commutes d e')
    (h'' : ∀ a, (g'.comp g).hom (f.hom a) = f''.hom a) :
    pushConnection (pushConnection D hg h) hg' h' = pushConnection D hg'' h'' :=
  Connection.ext_gen_one fun x => by
    rw [pushConnection_gen_one, pushConnection_gen_one, pushConnection_gen_one, push_push]

end Connection

/-! ### Right linear maps -/

section Map

variable {V : Right α M} {W : Right α N} {U : Right α P} {m n : ℤ} (g : ScalarMap β γ)
  (h : ∀ a, g.hom (f.hom a) = f'.hom a)

variable {F F' : Extension V f →ₗ[ℝ] Extension W f} {G : Extension W f →ₗ[ℝ] Extension U f}
  (hF : Morphism (extend V f) (extend W f) m F) (hF' : Morphism (extend V f) (extend W f) m F')
  (hG : Morphism (extend W f) (extend U f) n G)

include hF in
theorem pushMap_along : MorphismAlong V (extend W f') f' m
    ((push g h W).comp (F.comp ((gen V f).flip 1))) where
  degree hx := push_mem g h W (hF.degree (gen_one_mem V f hx))
  linear x a := by
    change push g h W (F (gen V f (V.act x a) 1)) =
      (extend W f').act (push g h W (F (gen V f x 1))) (f'.hom a)
    rw [gen_act_one, hF.linear, push_act, h]

/-- The right `C`-linear map `F'` from `V ⊗_A C` to `W ⊗_A C` induced by a right `B`-linear map `F`
from `V ⊗_A B` to `W ⊗_A B`. It is determined by `F' (push z) = push (F z)`. -/
def pushMap : Extension V f' →ₗ[ℝ] Extension W f' :=
  extendAlong (pushMap_along g h hF)

theorem pushMap_morphism : Morphism (extend V f') (extend W f') m (pushMap g h hF) :=
  extendAlong_morphism _

theorem pushMap_gen_one (x : M) :
    pushMap g h hF (gen V f' x 1) = push g h W (F (gen V f x 1)) :=
  extendAlong_gen_one _ x

theorem pushMap_push (z : Extension V f) :
    pushMap g h hF (push g h V z) = push g h W (F z) := by
  induction z using gen_induction V f with
  | add u v hu hv => simp only [map_add, hu, hv]
  | one x b =>
    rw [push_gen, gen_eq_act V f' x, (pushMap_morphism g h hF).linear, pushMap_gen_one,
      gen_eq_act V f x b, hF.linear, push_act]

/-- The induced map is the only right linear map `F'` with `F' (x ⊗ 1) = push (F (x ⊗ 1))`. -/
theorem eq_pushMap {G : Extension V f' →ₗ[ℝ] Extension W f'}
    (hG : Morphism (extend V f') (extend W f') n G)
    (hFG : ∀ x, G (gen V f' x 1) = push g h W (F (gen V f x 1))) : G = pushMap g h hF :=
  hG.ext_gen_one (pushMap_morphism g h hF) fun x => by rw [hFG, pushMap_gen_one]

theorem pushMap_id : pushMap g h (Morphism.id (extend V f)) = LinearMap.id :=
  (eq_pushMap g h _ (Morphism.id _) fun x => (push_gen_one g h V x).symm).symm

theorem pushMap_add :
    pushMap g h (hF.add hF') = pushMap g h hF + pushMap g h hF' :=
  (eq_pushMap g h _ ((pushMap_morphism g h hF).add (pushMap_morphism g h hF')) fun x => by
    simp only [LinearMap.add_apply, pushMap_gen_one, map_add]).symm

theorem pushMap_smul (c : ℝ) : pushMap g h (hF.smul c) = c • pushMap g h hF :=
  (eq_pushMap g h _ ((pushMap_morphism g h hF).smul c) fun x => by
    simp only [LinearMap.smul_apply, pushMap_gen_one, map_smul]).symm

theorem pushMap_comp :
    pushMap g h (hG.comp hF) = (pushMap g h hG).comp (pushMap g h hF) :=
  (eq_pushMap g h _ ((pushMap_morphism g h hG).comp (pushMap_morphism g h hF)) fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pushMap_gen_one, pushMap_push]).symm

variable {g} in
/-- The passage to the induced maps commutes with the differentials of the Hom complexes. -/
theorem pushMap_homD {d : Differential β} {e : Differential γ} (hg : g.Commutes d e)
    (D : Connection (extend V f) d) (D' : Connection (extend W f) d) :
    pushMap g h (hF.homD D D') =
      homD m (pushConnection D hg h) (pushConnection D' hg h) (pushMap g h hF) :=
  (eq_pushMap g h _ ((pushMap_morphism g h hF).homD _ _) fun x => by
    rw [homD_apply, homD_apply, pushMap_gen_one, pushConnection_push, pushConnection_gen_one,
      pushMap_push, map_sub, map_zsmul]).symm

theorem pushMap_eq_self {g : ScalarMap β β} (h : ∀ a, g.hom (f.hom a) = f.hom a)
    (hg : ∀ b, g.hom b = b) : pushMap g h hF = F :=
  (eq_pushMap g h _ hF fun x => by rw [push_eq_self W h hg]).symm

theorem pushMap_pushMap (g' : ScalarMap γ ε) (h' : ∀ a, g'.hom (f'.hom a) = f''.hom a)
    (h'' : ∀ a, (g'.comp g).hom (f.hom a) = f''.hom a) :
    pushMap g' h' (pushMap_morphism g h hF) = pushMap (g'.comp g) h'' hF :=
  eq_pushMap _ h'' _ (pushMap_morphism g' h' _) fun x => by
    rw [pushMap_gen_one, pushMap_gen_one, push_push]

end Map

/-! ### Comparison with the iterated extension -/

section Flatten

variable (V : Right α M) (f) (g : ScalarMap β γ)

theorem flatten_gen_eq_act (z : Extension V f) (c : C) :
    flatten V f g (gen (extend V f) g z c) =
      (extend V (g.comp f)).act (push g (g.apply_apply f) V z) c := by
  induction z using gen_induction V f with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | one x b => rw [flatten_gen, push_gen, extend_act_gen]

variable {V f g} in
/-- Under the isomorphism `(V ⊗_A B) ⊗_B C ≃ V ⊗_A C` the induced connection is the connection on
the extension of scalars of the right `B`-module `V ⊗_A B`. -/
theorem flatten_extendConnection {d : Differential β} {e : Differential γ} (hg : g.Commutes d e)
    (D : Connection (extend V f) d) (w : Extension (extend V f) g) :
    flatten V f g ((extendConnection g D e hg).toLinearMap w) =
      (pushConnection D hg (g.apply_apply f)).toLinearMap (flatten V f g w) := by
  induction w using gen_induction (extend V f) g with
  | add u v hu hv => simp only [map_add, hu, hv]
  | one z c =>
    induction z using (extend V f).grade.induction with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | hom i z hz =>
      rw [extendConnection_gen g D e hg hz, map_add, map_zsmul, flatten_gen_eq_act,
        flatten_gen_eq_act, flatten_gen_eq_act,
        (pushConnection D hg (g.apply_apply f)).leibniz (push_mem g _ V hz), pushConnection_push]

variable {V f g} in
/-- Under the isomorphism `(V ⊗_A B) ⊗_B C ≃ V ⊗_A C` the induced map is the extension of scalars of
a right `B`-linear map. -/
theorem flatten_extendMap {W : Right α N} {m : ℤ} {F : Extension V f →ₗ[ℝ] Extension W f}
    (hF : Morphism (extend V f) (extend W f) m F) (w : Extension (extend V f) g) :
    flatten W f g (extendMap g hF w) = pushMap g (g.apply_apply f) hF (flatten V f g w) := by
  induction w using gen_induction (extend V f) g with
  | add u v hu hv => simp only [map_add, hu, hv]
  | one z c =>
    rw [extendMap_gen, flatten_gen_eq_act, flatten_gen_eq_act,
      (pushMap_morphism g (g.apply_apply f) hF).linear, pushMap_push]

end Flatten

end GlobalResolutions.Kernel.Balanced
