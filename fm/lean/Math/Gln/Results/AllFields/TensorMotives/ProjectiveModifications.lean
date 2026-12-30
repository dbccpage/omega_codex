import Gln.Results.AllFields.Kunneth.Surjectivity
import Gln.Results.AllFields.TensorMotives.ModificationGraphs
import Gln.Results.AllFields.ProperCorrespondences.Main

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (bcMap)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

open ProperChow (Chart geo)

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct cupTotal totalPushPull pullTotal integral push ProperChow.pushTotal bcMap UnitarySimilitudeShimura.galMap ProperChow.Roof.act Roof.act
  ProperChow.Variety.galois Variety.galois

namespace Modifications

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {W X Y : ProperChow.Variety k} (C : Chart X) (C' : Chart Y) {r : ℤ}

theorem selfAdjoint (v : Place E) (x y) : C.Y.integral v (C.Y.mul v (C.pull v (C.push v x)) y) = C.Y.integral v (C.Y.mul v x (C.pull v (C.push v y))) :=
  adjoint (transpose (X := X.bar) (Y := C.Y.bar) v.h (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C.π C.w) ((geo.bc _ _).2 X.smooth) (Category.variety_bar C.Y) C.dim) x y

variable {a : W.X ⟶ X.X} {b : W.X ⟶ Y.X} (wa : a ≫ X.f = W.f) (wb : b ≫ Y.f = W.f)

theorem surjective (sq : IsPullback a b X.f Y.f) (v : Place E) : Function.Surjective (TensorProduct.lift ((W.mul v).compl₁₂ (ProperChow.Variety.pull v wa) (ProperChow.Variety.pull v wb))) :=
  Base.lift_surjective (span v.ℓ X.d Y.d W.bar X.bar Y.bar _ _ _ _ (Tot.isPullback_baseChangeMap₄ _ sq wa wb) ((geo.bc _ _).2 X.smooth) ((geo.bc _ _).2 Y.smooth))

theorem pull_mul (v : Place E) (x y) : C.pull v (X.mul v x y) = C.Y.mul v (C.pull v x) (C.pull v y) := Base.map_mul (Tot.pull_cup (X := X.bar) (Y := C.Y.bar) _) x y

theorem pull_pull (D : Chart W) (p : D.Y ⟶ C.Y) (e : D.π ≫ a = p.1 ≫ C.π) (v : Place E) (x) : D.pull v (ProperChow.Variety.pull v wa x) = Variety.pull p v (C.pull v x) :=
  comm (square (T := D.Y.bar) (W := W.bar) (X := X.bar) (X' := C.Y.bar) (baseChangeMap_comm e D.w wa p.2 C.w)) x

theorem graph_app (v : Place E) : (graph wa).app v = ProperChow.Variety.pull v wa := congrArg (LinearMap.baseChange _) (graph_act v.h wa)

theorem pull_one (X : ProperChow.Variety k) (v : Place E) : ProperChow.Variety.pull (X := X) (Y := X) v (Category.id_comp X.f) = .id :=
  (congrArg (LinearMap.baseChange _) (pull_id X)).trans LinearMap.baseChange_id

attribute [local irreducible] Chart.up Chart.down

def act {T T' : Variety k} (c : Roof T T' r) : Fam E T T' := fun v => (c.act v.h).baseChange (PadicAlgCl v.ℓ)

theorem exists_sum {T T' : Variety k} {u : Fam E T T'} (hu : Alg r u) : ∃ p : Roof T T' r →₀ E, ∀ v, u v = p.sum fun c a => v.j a • act c v := hu

theorem lift_app (v : Place E) (c : Roof C.Y C'.Y r) : C'.push v ∘ₗ act c v ∘ₗ C.pull v = (ProperChow.CorrespondenceRoofs.lift geo C C' c).app v :=
  comp_eq (ProperChow.CorrespondenceRoofs.lift_act geo (fun _ _ => Tot.calculus) C C' v.h c).symm

section

variable [NumberField k]

theorem push_pull (v : Place E) : C.push v ∘ₗ C.pull v = .id := comp_id (((ProperChow.result.2.2.1 k X).2 C).1 v.ℓ v.h).1

theorem galois (v : Place E) (g x) : C.pull v (X.ρ v g x) = gal C.Y v g (C.pull v x) := comm ((((ProperChow.result.2.2.1 k X).2 C).1 v.ℓ v.h).2 g) x

theorem up [CharZero E] (z : ProperChow.Roof X Y r) : Alg (E := E) (X := C.Y) (Y := C'.Y) r fun v => C'.pull v ∘ₗ z.app v ∘ₗ C.push v :=
  (((ProperChow.result.2.2.1 k X).2 C).2.2 _ C' r z).elim fun p hp => ⟨p.mapRange (Rat.cast : ℚ → E) Rat.cast_zero, fun v =>
    (comp_eq (hp v.ℓ v.h)).trans (Category.baseChange_sum (fun c : Roof C.Y C'.Y r => c.act v.h) v.j p)⟩

end

attribute [local irreducible] Variety.Coh ProperChow.Variety.Coh Chart.pull Chart.push ProperChow.Variety.pull ProperChow.Variety.mul Variety.pull Variety.mul act ProperChow.Roof.app

theorem down {u : Fam E C.Y C'.Y} (hu : Alg r u) : ∃ p : ProperChow.Roof X Y r →₀ E, ∀ v, C'.push v ∘ₗ u v ∘ₗ C.pull v = p.sum fun z a => v.j a • z.app v :=
  (exists_sum hu).elim fun p hp => ⟨p.mapDomain (ProperChow.CorrespondenceRoofs.lift geo C C'), fun v =>
    sum_map v.j p _ (fun c => act c v) (fun z : ProperChow.Roof X Y r => z.app v) (lift_app C C' v) (hp v)⟩

def cross {T : Variety k} (P : T.Product C.Y C'.Y) (v : Place E) (x : X.Coh v) (y : Y.Coh v) : T.Coh v := P.cross v (C.pull v x) (C'.pull v y)

theorem cross_eq {T : Variety k} (P : T.Product C.Y C'.Y) (v : Place E) (x y) : cross C C' P v x y = P.cross v (C.pull v x) (C'.pull v y) := rfl

theorem pull_cross (D : Chart W) (P : D.Y.Product C.Y C'.Y) (ha : D.π ≫ a = P.fst.1 ≫ C.π) (hb : D.π ≫ b = P.snd.1 ≫ C'.π) (v : Place E) (x y) :
    D.pull v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y)) = cross C C' P v x y := by
  rw [pull_mul, pull_pull C wa D P.fst ha, pull_pull C' wb D P.snd hb, cross_eq, Variety.Product.cross, LinearMap.compl₁₂_apply]

theorem exists_chart (sq : IsPullback a b X.f Y.f) (dim : W.d = X.d + Y.d) (T : Variety k) (P : T.Product C.Y C'.Y) : ∃ π w d m, ∀ (v : Place E) x y,
    Chart.pull (X := W) ⟨T, π, w, d, m⟩ v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y)) = P.cross v (C.pull v x) (C'.pull v y) := by
  obtain ⟨ρ, ha, hb, m⟩ := product sq (by rw [C.w, C'.w]; exact P.isPullback) C.modification C'.modification
  have w : ρ ≫ W.f = T.f := by rw [← wa, reassoc_of% ha, C.w, P.fst.2]
  have d : T.d = W.d := by rw [P.dim, C.dim, C'.dim, dim]
  exact ⟨ρ, w, d, m, fun v x y => (pull_cross C C' wa wb ⟨T, ρ, w, d, m⟩ P ha hb v x y).trans (cross_eq C C' (T := T) P v x y)⟩

end Modifications

open Modifications in
theorem charts (k : CharactersWithLocalConditions.Fld) (E : Type) [NumberField k] [Field E] [CharZero E] : Charts k E where
  exist X := (ProperChow.result.2.2.1 k X).1
  push_pull C := push_pull C
  galois C := galois C
  adjoint := selfAdjoint
  up C C' := up C C'
  down C C' := down C C'
  graph w := ⟨graph w, graph_app w⟩
  pull_id := pull_one
  smooth X Y := Span.smooth (.of_hasPullback _ _) X.smooth Y.smooth
  product wa wb sq dim := ⟨surjective wa wb sq, fun C C' => exists_chart C C' wa wb sq dim⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
