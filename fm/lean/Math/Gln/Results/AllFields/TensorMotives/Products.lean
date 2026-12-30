import Gln.Results.AllFields.TensorMotives.Steps
import Gln.Results.AllFields.Kunneth.PureSchemeProducts
import Gln.Results.AllFields.Kunneth.CorrespondenceProduct

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct pullTotal integral cupTotal totalPushPull

namespace Kun

open Category (variety_bar)
open Natural (map_fst map_snd pure_fibre)

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {W X Y W' X' Y' : Variety k} {r s t : ℤ}

theorem baseChangeMap_comm {T W Z X : Scheme.{0}} {t : T ⟶ Sp k} {w : W ⟶ Sp k} {z : Z ⟶ Sp k} {f : X ⟶ Sp k} {A : T ⟶ W} {a : W ⟶ X} {q : T ⟶ Z} {α : Z ⟶ X} (s : A ≫ a = q ≫ α)
    (h₁ : A ≫ w = t) (h₂ : a ≫ f = w) (h₃ : q ≫ z = t) (h₄ : α ≫ f = z) :
    bcMap (algebraMap k Qb) A h₁ ≫ bcMap _ a h₂ = bcMap _ q h₃ ≫ bcMap _ α h₄ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, map_fst, map_fst, reassoc_of% map_fst h₁, reassoc_of% map_fst h₃, s]
  · rw [Category.assoc, Category.assoc, map_snd, map_snd, map_snd, map_snd]

def act (c : Roof X Y r) (v : Place E) : X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v := (c.act v.h).baseChange (PadicAlgCl v.ℓ)

theorem alg_iff {u : Fam E X Y} : Alg r u ↔ ∃ p : Roof X Y r →₀ E, ∀ v, u v = p.sum fun c a => v.j a • act c v := Iff.rfl

variable (ku : Kunneth) (Q : W.Product X Y) (Q' : W'.Product X' Y')
include ku

theorem exists_spanCorrespondence_act_cross (e : t = r + s) (c : Roof X X' r) (c' : Roof Y Y' s) :
    ∃ z : Roof W W' t, ∀ (v : Place E) x y, act z v (Q.cross v x y) = Q'.cross v (act c v x) (act c' v y) := by
  have sq := IsPullback.of_hasPullback c.g c'.g
  obtain ⟨A, s₁, s₂⟩ := Q.isPullback.exists_lift (pullback.fst c.g c'.g ≫ c.a) (pullback.snd _ _ ≫ c'.a) (by rw [Category.assoc, Category.assoc, c.ha, c'.ha, sq.w])
  obtain ⟨B, s₃, s₄⟩ := Q'.isPullback.exists_lift (pullback.fst c.g c'.g ≫ c.b) (pullback.snd _ _ ≫ c'.b) (by rw [Category.assoc, Category.assoc, c.hb, c'.hb, sq.w])
  have hA : A ≫ W.f = pullback.fst c.g c'.g ≫ c.g := by rw [← Q.fst.2, reassoc_of% s₁, c.ha]
  have hB : B ≫ W'.f = pullback.fst c.g c'.g ≫ c.g := by rw [← Q'.fst.2, reassoc_of% s₃, c.hb]
  refine ⟨⟨_, _, A, B, hA, hB, _, pure sq c.pure c'.pure, by have := c.degree; have := c'.degree; have := Q'.dim; omega⟩, fun v x y => ?_⟩
  exact base_cross (totalPushPull_crossProduct (W := W'.bar) (X := X'.bar) (Y := Y'.bar) (W' := W.bar) (X' := X.bar) (Y' := Y.bar) ku v.h (Tot.isPullback_baseChangeMap₄ _ Q'.isPullback Q'.fst.2 Q'.snd.2)
    (variety_bar X') (variety_bar Y') (map_snd _) Q'.dim (variety_bar W') (Tot.isPullback_baseChangeMap₄ _ sq rfl sq.w.symm) (pure_fibre st_sheets c.pure) (pure_fibre st_sheets c'.pure)
    (map_snd c.hb) (map_snd c'.hb) (baseChangeMap_comm s₁ hA Q.fst.2 _ c.ha) (baseChangeMap_comm s₂ hA Q.snd.2 _ c'.ha) (baseChangeMap_comm s₃ hB _ _ _) (baseChangeMap_comm s₄ hB _ _ _)) x y

theorem bijective (v : Place E) : Function.Bijective (TensorProduct.lift (Q.cross v)) :=
  Base.lift_bijective ((ku v.ℓ _ _ W.bar X.bar Y.bar _ _ _ _ (Tot.isPullback_baseChangeMap₄ _ Q.isPullback Q.fst.2 Q.snd.2)).1 (variety_bar X) (variety_bar Y))

theorem integral_cross (v : Place E) (x y) : W.integral v (Q.cross v x y) = X.integral v x * Y.integral v y :=
  Base.fn_mul (int_product (W := W.bar) (X := X.bar) (Y := Y.bar) ku v.h (Tot.isPullback_baseChangeMap₄ _ Q.isPullback Q.fst.2 Q.snd.2) (variety_bar X) (variety_bar Y) (map_snd _) Q.dim) x y

end Kun

attribute [local irreducible] Variety.Coh Variety.Product.cross Variety.integral Alg Kun.act

open Kun in
theorem products (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] (ku : Kunneth) : Products k E where
  exist X Y := ⟨⟨_, _, _, variety (.of_hasPullback X.f Y.f) X.variety Y.variety⟩, ⟨⟨⟨_, rfl⟩, ⟨_, pullback.condition.symm⟩, .of_hasPullback X.f Y.f, rfl⟩⟩⟩
  kunneth := bijective ku
  fubini := integral_cross ku
  tensor Q Q' _ _ _ u w hu hw e := by
    obtain ⟨p, hp⟩ := alg_iff.1 hu
    obtain ⟨q, hq⟩ := alg_iff.1 hw
    choose σ hσ using exists_spanCorrespondence_act_cross (E := E) ku Q Q' e
    refine ⟨_, alg_iff.2 ⟨p.sum fun i a => q.sum fun k b => Finsupp.single (σ i k) (a * b), fun _ => rfl⟩, fun v x y => ?_⟩
    rw [hp, hq]
    exact sum_cross v.j (fun c c' => hσ c c' v x y) p q

end MainClauses.ArithmeticGeometry.Chow.Tensor
