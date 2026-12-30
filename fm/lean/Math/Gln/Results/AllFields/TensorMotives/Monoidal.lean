import Gln.Results.AllFields.TensorMotives.MorphismLemmas

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

namespace Monoidal

attribute [local irreducible] EtaleCohomologyTheory.W in
theorem category (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E] :
    ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N),
      IsIdempotentComplete (Motive k E) ∧ (∀ M v, (φ M M (𝟙 M)).app v = M.π v) ∧
      (∀ (M N P : Motive k E) (u : M ⟶ N) (w : N ⟶ P) v, (φ M P (u ≫ w)).app v = (φ N P w).app v ∘ₗ (φ M N u).app v) ∧
      ∀ (M N : Motive k E) (u u' : M ⟶ N) (a : E) v, (φ M N (a • u + u')).app v = v.j a • (φ M N u).app v + (φ M N u').app v := by
  obtain ⟨_, _, _, φ, complete, id, comp, add, _⟩ := (motiveResult.2.2.2.2.1 k E).2
  exact ⟨_, _, _, φ, complete, fun M => congrFun (id M), comp, add⟩

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.Product.cross Motive.π Motive.Hom.app Alg lift

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] (K : TensorMotiveProperties k E)

def IsCross {W X Y : Variety k} (Q : W.Product X Y) (z : Fam E W W) (p : Fam E X X) (q : Fam E Y Y) : Prop := ∀ v x y, z v (Q.cross v x y) = Q.cross v (p v x) (q v y)

structure Data [Category.{0} (Motive k E)] (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) (T : Motive k E → Motive k E → Motive k E) (Q : ∀ M N, (T M N).X.Product M.X N.X)
    (t : ∀ M M' N N' : Motive k E, (M ⟶ M') → (N ⟶ N') → (T M N ⟶ T M' N')) (U : Motive k E) (α : ∀ M N P, T (T M N) P ≅ T M (T N P)) (l : ∀ M, T U M ≅ M)
    (r : ∀ M, T M U ≅ M) : Prop where
  unit : IsIso U.X.f ∧ U.X.d = 0 ∧ U.m = 0 ∧ ∀ v, U.π v = .id
  m (M N) : (T M N).m = M.m + N.m
  p (M N v x y) : (T M N).π v ((Q M N).cross v x y) = (Q M N).cross v (M.π v x) (N.π v y)
  tensor (M M' N N' u w v x y) : (φ _ _ (t M M' N N' u w)).app v ((Q M N).cross v x y) = (Q M' N').cross v ((φ _ _ u).app v x) ((φ _ _ w).app v y)
  associator (M N P v x y z) : (φ _ _ (α M N P).hom).app v ((Q _ _).cross v ((Q _ _).cross v x y) z) = (Q _ _).cross v (M.π v x) ((Q _ _).cross v (N.π v y) (P.π v z))
  left (M v x) : (φ _ _ (l M).hom).app v ((Q _ _).cross v (Variety.one _ v) x) = M.π v x
  right (M v x) : (φ _ _ (r M).hom).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x

include K

theorem exists_unit : ∃ U : Motive k E, IsIso U.X.f ∧ U.X.d = 0 ∧ U.m = 0 ∧ ∀ v, U.π v = .id :=
  K.examples.point.elim fun X h => ⟨X.motive E, h.1, h.2, rfl, K.basic.motive_π X⟩

theorem exists_tensor (M N : Motive k E) : ∃ (T : Motive k E) (Q : T.X.Product M.X N.X), T.m = M.m + N.m ∧ IsCross Q T.π M.π N.π := by
  obtain ⟨W, ⟨Q⟩⟩ := K.products.exist M.X N.X
  obtain ⟨z, a, h⟩ := K.products.tensor Q Q (K.basic.alg M) (K.basic.alg N) (add_zero 0).symm
  exact ⟨mk W z _ a fun v => K.cross_ext Q fun x y => by simp only [LinearMap.comp_apply, h, K.π_π], Q, rfl,
    (congrArg (IsCross Q · M.π N.π) (funext (K.basic.mk_π W z _ _ _))).mpr h⟩

section

variable {W X Y : Variety k} {v : Place E} {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A] {f g : W.Coh v →ₗ[PadicAlgCl v.ℓ] A}

theorem left_ext (Q : W.Product X Y) (h : ∀ y, f ∘ₗ (Q.cross v).flip y = g ∘ₗ (Q.cross v).flip y) : f = g := K.cross_ext Q fun x y => LinearMap.congr_fun (h y) x

theorem right_ext (Q : W.Product X Y) (h : ∀ x, f ∘ₗ Q.cross v x = g ∘ₗ Q.cross v x) : f = g := K.cross_ext Q fun x => LinearMap.congr_fun (h x)

theorem one_ext (i : IsIso W.f) (d : W.d = 0) (h : f (W.one v) = g (W.one v)) : f = g :=
  LinearMap.ext fun x => by rw [((K.examples.scalars W i d).1 v).2 x, map_smul, map_smul, h]

end

variable [Category.{0} (Motive k E)] {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} (id : ∀ M v, (φ M M (𝟙 M)).app v = M.π v)
  (comp : ∀ (M N P : Motive k E) (u : M ⟶ N) (w : N ⟶ P) v, (φ M P (u ≫ w)).app v = (φ N P w).app v ∘ₗ (φ M N u).app v)
  {T : Motive k E → Motive k E → Motive k E} {Q : ∀ M N, (T M N).X.Product M.X N.X} (m : ∀ M N, (T M N).m = M.m + N.m)
  (p : ∀ M N v x y, (T M N).π v ((Q M N).cross v x y) = (Q M N).cross v (M.π v x) (N.π v y))
  {U : Motive k E} (unit : IsIso U.X.f ∧ U.X.d = 0 ∧ U.m = 0 ∧ ∀ v, U.π v = .id)

include id comp in
theorem exists_monoidal [S : MonoidalCategoryStruct (Motive k E)] {Q} (D : Data φ tensorObj Q (@tensorHom _ _ _) (𝟙_ _) associator leftUnitor rightUnitor)
    (l : ∀ (M : Motive k E) {N N' : Motive k E} (w : N ⟶ N'), 𝟙 M ⊗ₘ w = M ◁ w) (r : ∀ {M M' : Motive k E} (u : M ⟶ M') (N : Motive k E), u ⊗ₘ 𝟙 N = u ▷ N) :
    ∃ C : MonoidalCategory (Motive k E), C.toMonoidalCategoryStruct = S := by
  refine ⟨ofTensorHom (fun _ _ => Pinned.ext K φ fun v => K.cross_ext (Q _ _) fun _ _ => ?_) l r
    (fun _ _ _ _ => Pinned.ext K φ fun v => K.cross_ext (Q _ _) fun _ _ => ?_)
    (fun _ _ _ => Pinned.ext K φ fun v => left_ext K (Q _ _) fun _ => K.cross_ext (Q _ _) fun _ _ => ?_)
    (fun _ => Pinned.ext K φ fun v => left_ext K (Q _ _) fun _ => one_ext K D.unit.1 D.unit.2.1 ?_)
    (fun _ => Pinned.ext K φ fun v => right_ext K (Q _ _) fun _ => one_ext K D.unit.1 D.unit.2.1 ?_)
    (fun _ _ _ _ => Pinned.ext K φ fun v => left_ext K (Q _ _) fun _ => left_ext K (Q _ _) fun _ => K.cross_ext (Q _ _) fun _ _ => ?_)
    (fun _ _ => Pinned.ext K φ fun v => left_ext K (Q _ _) fun _ => right_ext K (Q _ _) fun _ => one_ext K D.unit.1 D.unit.2.1 ?_), rfl⟩ <;>
  simp only [id, comp, LinearMap.comp_apply, LinearMap.flip_apply, D.tensor, D.associator, D.left, D.right, D.p, K.π_π, K.π_app, K.app_π, D.unit.2.2.2, LinearMap.id_apply]

include m p

variable (φ) in
theorem exists_map (M M' N N' : Motive k E) (u : M ⟶ M') (w : N ⟶ N') :
    ∃ t : T M N ⟶ T M' N', ∀ v x y, (φ _ _ t).app v ((Q M N).cross v x y) = (Q M' N').cross v ((φ _ _ u).app v x) ((φ _ _ w).app v y) := by
  obtain ⟨z, a, h⟩ := K.products.tensor (Q M N) (Q M' N') (K.basic.alg_app (φ _ _ u)) (K.basic.alg_app (φ _ _ w)) rfl
  obtain ⟨t, e⟩ := Pinned.exists_hom K φ a (by rw [m, m]; ring)
  exact ⟨t, fun v x y => by simp only [e, h, p, K.π_app, K.app_π]⟩

include id comp

theorem exists_associator (M N P : Motive k E) : ∃ α : T (T M N) P ≅ T M (T N P),
    ∀ v x y z, (φ _ _ α.hom).app v ((Q _ _).cross v ((Q _ _).cross v x y) z) = (Q _ _).cross v (M.π v x) ((Q _ _).cross v (N.π v y) (P.π v z)) := by
  obtain ⟨a, ha⟩ := Pinned.exists_hom K φ (K.ring.pull (lift (Q (T M N) P) (lift (Q M N) (Q M (T N P)).fst ((Q _ _).snd ≫ (Q N P).fst)) ((Q _ _).snd ≫ (Q N P).snd)))
    (by simp only [m]; ring)
  obtain ⟨b, hb⟩ := Pinned.exists_hom K φ (K.ring.pull (lift (Q M (T N P)) ((Q (T M N) P).fst ≫ (Q M N).fst) (lift (Q N P) ((Q _ _).fst ≫ (Q M N).snd) (Q _ _).snd)))
    (by simp only [m]; ring)
  replace ha (v x y z) : (φ _ _ a).app v ((Q _ _).cross v ((Q _ _).cross v x y) z) = (Q _ _).cross v (M.π v x) ((Q _ _).cross v (N.π v y) (P.π v z)) := by
    simp only [ha, p, K.pull_lift, K.ring.assoc, ← K.pull_pull, ← K.ring.pull_mul]
    simp only [← cross_apply, p, K.π_π]
  replace hb (v x y z) : (φ _ _ b).app v ((Q _ _).cross v x ((Q _ _).cross v y z)) = (Q _ _).cross v ((Q _ _).cross v (M.π v x) (N.π v y)) (P.π v z) := by
    simp only [hb, p, K.pull_lift, ← K.ring.assoc, ← K.pull_pull, ← K.ring.pull_mul]
    simp only [← cross_apply, p, K.π_π]
  refine ⟨⟨a, b, Pinned.ext K φ fun v => left_ext K (Q _ _) fun z => K.cross_ext (Q _ _) fun x y => ?_,
    Pinned.ext K φ fun v => right_ext K (Q _ _) fun x => K.cross_ext (Q _ _) fun y z => ?_⟩, ha⟩ <;>
  simp only [id, comp, LinearMap.comp_apply, LinearMap.flip_apply, ha, hb, p, K.π_π]

include unit

theorem exists_left (M : Motive k E) : ∃ l : T U M ≅ M, ∀ v x, (φ _ _ l.hom).app v ((Q _ _).cross v (Variety.one _ v) x) = M.π v x := by
  have := unit.1
  obtain ⟨a, ha⟩ := Pinned.exists_hom K φ (K.ring.pull (lift (Q U M) (toPoint _ _) (𝟙 _))) (by rw [m, unit.2.2.1]; ring)
  obtain ⟨b, hb⟩ := Pinned.exists_hom K φ (K.ring.pull (Q U M).snd) (by rw [m, unit.2.2.1]; ring)
  have e (v : Place E) (x) : Variety.pull (Q U M).snd v x = (Q U M).cross v (Variety.one _ v) x := by rw [cross_apply, K.ring.pull_one, K.ring.one_mul]
  refine ⟨⟨a, b, Pinned.ext K φ fun v => left_ext K (Q _ _) fun x => one_ext K this unit.2.1 ?_, Pinned.ext K φ fun v => LinearMap.ext fun x => ?_⟩, fun v x => ?_⟩ <;>
  simp only [id, comp, LinearMap.comp_apply, LinearMap.flip_apply, ha, hb, e, p, K.π_π, unit.2.2.2, LinearMap.id_apply, K.pull_lift, K.ring.pull_one, K.ring.pull_id, K.ring.one_mul]

theorem exists_right (M : Motive k E) : ∃ r : T M U ≅ M, ∀ v x, (φ _ _ r.hom).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x := by
  have := unit.1
  obtain ⟨a, ha⟩ := Pinned.exists_hom K φ (K.ring.pull (lift (Q M U) (𝟙 _) (toPoint _ _))) (by rw [m, unit.2.2.1]; ring)
  obtain ⟨b, hb⟩ := Pinned.exists_hom K φ (K.ring.pull (Q M U).fst) (by rw [m, unit.2.2.1]; ring)
  have e (v : Place E) (x) : Variety.pull (Q M U).fst v x = (Q M U).cross v x (Variety.one _ v) := by rw [cross_apply, K.ring.pull_one, K.ring.mul_one]
  refine ⟨⟨a, b, Pinned.ext K φ fun v => right_ext K (Q _ _) fun x => one_ext K this unit.2.1 ?_, Pinned.ext K φ fun v => LinearMap.ext fun x => ?_⟩, fun v x => ?_⟩ <;>
  simp only [id, comp, LinearMap.comp_apply, ha, hb, e, p, K.π_π, unit.2.2.2, LinearMap.id_apply, K.pull_lift, K.ring.pull_one, K.ring.pull_id, K.ring.mul_one]

end Monoidal

attribute [local irreducible] Variety.Coh Variety.one Variety.Product.cross Motive.π Motive.Hom.app

open Monoidal in
theorem pinned {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [CharZero E] (K : TensorMotiveProperties k E) :
    ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (_ : MonoidalCategory (Motive k E)) (φ : _) (Q : _), Pinned (k := k) (E := E) φ Q := by
  obtain ⟨_, _, _, φ, complete, id, comp, add⟩ := category k E
  obtain ⟨S, Q, D, l, r⟩ : ∃ (_ : MonoidalCategoryStruct (Motive k E)) (Q : _), Data φ tensorObj Q (@tensorHom _ _ _) (𝟙_ _) associator leftUnitor rightUnitor ∧
      (∀ (M : Motive k E) {N N' : Motive k E} (w : N ⟶ N'), 𝟙 M ⊗ₘ w = M ◁ w) ∧ ∀ {M M' : Motive k E} (u : M ⟶ M') (N : Motive k E), u ⊗ₘ 𝟙 N = u ▷ N := by
    obtain ⟨U, unit⟩ := exists_unit K
    choose T Q m p using exists_tensor K
    choose t ht using exists_map K φ m p
    choose α hα using exists_associator K id comp m p
    choose l hl using exists_left K id comp m p unit
    choose r hr using exists_right K id comp m p unit
    have D : Data φ T Q t U α l r := ⟨unit, m, p, ht, hα, hl, hr⟩
    exact ⟨⟨T, fun M _ _ w => t _ _ _ _ (𝟙 M) w, fun u N => t _ _ _ _ u (𝟙 N), t _ _ _ _, U, α, l, r⟩, Q, D, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨C, rfl⟩ := exists_monoidal K id comp D l r
  exact ⟨_, _, _, C, φ, Q, id, comp _ _ _, add _ _, complete, D.unit, fun u w => ⟨D.m _ _, D.tensor _ _ _ _ u w⟩, D.associator, D.left, D.right⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
