import Gln.Results.AllFields.Kunneth.CohomologyRing
import Gln.Results.AllFields.ProperCorrespondences.RoofsLinearAlgebra

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Modifications

open ProperChow (IsModification geo)

section linear

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A A' B B' : Type} [AddCommMonoid A] [Module F A] [AddCommMonoid A'] [Module F A'] [AddCommMonoid B] [Module F B]
  [AddCommMonoid B'] [Module F B']

theorem comp_id {U : A →ₗ[F] A'} {D : A' →ₗ[F] A} (e : D ∘ₗ U = .id) : D.baseChange K ∘ₗ U.baseChange K = .id := by
  rw [← LinearMap.baseChange_comp, e, LinearMap.baseChange_id]

theorem comp_eq {a : A →ₗ[F] A'} {u : A' →ₗ[F] B'} {b : B' →ₗ[F] B} {w : A →ₗ[F] B} (e : b ∘ₗ u ∘ₗ a = w) : b.baseChange K ∘ₗ u.baseChange K ∘ₗ a.baseChange K = w.baseChange K := by
  rw [← e, LinearMap.baseChange_comp, LinearMap.baseChange_comp]

theorem adjoint {m : LinearMap.BilinMap F A' A'} {t : A' →ₗ[F] F} {U : A →ₗ[F] A'} {D : A' →ₗ[F] A} (e : ∀ x y, t (m ((U ∘ₗ D) x) y) = t (m x ((U ∘ₗ D) y))) (x y : K ⊗[F] A') :
    Base.fn K t (m.baseChange K (U.baseChange K (D.baseChange K x)) y) = Base.fn K t (m.baseChange K x (U.baseChange K (D.baseChange K y))) := by
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using Base.adjoint e x y

theorem sum_map {E : Type} {I J : Type*} [Field E] (j : E →+* F) (p : I →₀ E) (σ : I → J) (u : I → A' →ₗ[F] B') (w : J → A →ₗ[F] B) {a : A →ₗ[F] A'} {b : B' →ₗ[F] B}
    (e : ∀ i, b ∘ₗ u i ∘ₗ a = w (σ i)) {S : A' →ₗ[F] B'} (hS : S = p.sum fun i q => j q • u i) : b ∘ₗ S ∘ₗ a = (p.mapDomain σ).sum fun i q => j q • w i := by
  rw [hS, Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]]
  refine LinearMap.ext fun x => ?_
  simp only [Finsupp.sum, ← e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_smul]

theorem comm {π : B →ₗ[F] B'} {a : A →ₗ[F] B} {U : A →ₗ[F] A'} {a' : A' →ₗ[F] B'} (e : π ∘ₗ a = a' ∘ₗ U) (x : K ⊗[F] A) :
    π.baseChange K (a.baseChange K x) = a'.baseChange K (U.baseChange K x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp, LinearMap.comp_apply]

end linear

section geometry

variable {K : Type} [Field K] {T W X X' Y Y' : Scheme.{0}} {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)} {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) {π : X' ⟶ X} {a' : T ⟶ X'}

include sq

theorem modification {ρ : T ⟶ W} (sq' : IsPullback a' ρ π a) : IsModification π → IsModification ρ := by
  rintro ⟨U, dense, dense', _⟩
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : UniversallyOpen a := MorphismProperty.of_isPullback (P := @UniversallyOpen) sq.flip inferInstance
  have : UniversallyOpen a' := MorphismProperty.of_isPullback (P := @UniversallyOpen) sq'.flip this
  exact ⟨a ⁻¹ᵁ U, dense.preimage a.isOpenMap, (dense'.preimage a'.isOpenMap).mono (congrArg (fun t : T ⟶ X => t ⁻¹' U) sq'.w).le, ProperChow.ProperModifications.isIso_of_isPullback sq' U⟩

theorem product {π' : Y' ⟶ Y} {b' : T ⟶ Y'} (sq' : IsPullback a' b' (π ≫ f) (π' ≫ g)) (m : IsModification π) (m' : IsModification π') :
    ∃ ρ : T ⟶ W, ρ ≫ a = a' ≫ π ∧ ρ ≫ b = b' ≫ π' ∧ IsModification ρ := by
  have left := IsPullback.of_hasPullback π a
  have middle := left.paste_vert sq
  obtain ⟨τ, h, h'⟩ := middle.exists_lift a' (b' ≫ π') (sq'.w.trans (Category.assoc _ _ _).symm)
  refine ⟨τ ≫ pullback.snd π a, by rw [Category.assoc, ← left.w, ← Category.assoc, h], by rw [Category.assoc, h'],
    geo.comp _ _ (modification middle.flip (.of_bot ?_ h'.symm middle.flip) m') (modification sq left m)⟩
  rw [h]
  exact sq'.flip

end geometry

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct cupTotal totalPushPull pullTotal integral push ProperChow.pushTotal ProperChow.form bcMap UnitarySimilitudeShimura.galMap

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {T W X X' : Scheme.{0}} {ρ : T ⟶ W} {a : W ⟶ X} {a' : T ⟶ X'} {π : X' ⟶ X} (e : ρ ≫ a = a' ≫ π)

include e

theorem square : pullTotal ℓ ρ ∘ₗ pullTotal ℓ a = pullTotal ℓ a' ∘ₗ pullTotal ℓ π := by
  rw [← Category.pullTotal_comp, ← Category.pullTotal_comp, e]

theorem baseChangeMap_comm {t : T ⟶ Spec (.of k)} {w : W ⟶ Spec (.of k)} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)} (hρ : ρ ≫ w = t) (ha : a ≫ f = w) (ha' : a' ≫ f' = t) (hπ : π ≫ f = f') :
    bcMap (algebraMap k Qb) ρ hρ ≫ bcMap (algebraMap k Qb) a ha = bcMap (algebraMap k Qb) a' ha' ≫ bcMap (algebraMap k Qb) π hπ := by
  have h : (ρ ≫ a) ≫ f = t := by rw [Category.assoc, ha, hρ]
  rw [UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp ρ a hρ ha h, UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp a' π ha' hπ (e ▸ h), UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_congr e h]

end

variable (h : Hyper ℓ Qb)

theorem transpose {X Y : Scheme.{0}} {x : X ⟶ Spec (.of Qb)} {y : Y ⟶ Spec (.of Qb)} {π : Y ⟶ X} (w : π ≫ x = y) {d d' : ℕ} (hx : Proper.IsSmoothProper d x) (hy : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d' y) (dim : d' = d)
    (u v : Total ℓ Y) : Tot.int d' h y (cupTotal ℓ Y ((pullTotal ℓ π ∘ₗ ProperChow.pushTotal h d d x π) u) v) = Tot.int d' h y (cupTotal ℓ Y u ((pullTotal ℓ π ∘ₗ ProperChow.pushTotal h d d x π) v)) := by
  subst dim
  rw [← Tot.form_eq h (Duality.isPure hy), ← Tot.form_eq h (Duality.isPure hy)]
  exact ProperChow.CorrespondenceRoofs.form_transpose (Tot.calculus h) w w hx rfl u v

variable {X Y : ProperChow.Variety k}

def graph {a : Y.X ⟶ X.X} (w : a ≫ X.f = Y.f) : ProperChow.Roof X Y 0 := ⟨Y.X, Y.f, a, 𝟙 _, w, Category.id_comp _, Y.d, (geo.pure _ _).2 Y.smooth, add_zero _⟩

theorem graph_act {a : Y.X ⟶ X.X} (w : a ≫ X.f = Y.f) : (graph w).act h = pullTotal (X := X.bar) (Z := Y.bar) ℓ (bcMap _ a w) := by
  change ProperChow.pushTotal (Y := Y.bar) (Z := Y.bar) h Y.d Y.d _ (bcMap _ (𝟙 Y.X) (Category.id_comp _)) ∘ₗ pullTotal (X := X.bar) (Z := Y.bar) ℓ (bcMap _ a w) = _
  rw [UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id, (Tot.calculus h).push_id ((geo.bc _ _).2 Y.smooth), LinearMap.id_comp]

theorem pull_id (X : ProperChow.Variety k) : pullTotal (X := X.bar) (Z := X.bar) ℓ (bcMap _ (𝟙 X.X) (Category.id_comp _)) = .id := by
  rw [UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id, Category.pullTotal_id]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Modifications
