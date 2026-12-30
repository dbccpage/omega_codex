import Gln.Results.AllFields.ProperCorrespondences.Statement
import Gln.Results.AllFields.ProperCorrespondences.RoofsLinearAlgebra

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bc bcMap spectrumMap₂ galMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal)
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W

open MainClauses.ArithmeticGeometry.ProperChow.CorrespondenceRoofs

attribute [local irreducible] gysin Chow.gysin push pushTotal pullTotal Chow.totalPushPull form bcMap galMap

theorem duality (geo : St_Geo) (trace : St_Trace) (per : St_Perfect) (cal : St_Calc) : Duality := by
  intro ℓ _ d X f
  obtain ⟨h₀⟩ := (Chow.pushforward ℓ).2.1
  refine ⟨fun hf t => ⟨fun ht => ?_, fun e => e ▸ trace ℓ d X f hf⟩, fun hf => ((cal ℓ h₀).chow d f hf).1, fun h x => (cal ℓ h).integral d f x,
    fun hf => ⟨(per ℓ d X f hf).2.2.2, fun Z b => ⟨fun i => (((cal ℓ h₀).isPush b hf).1 i).2, fun h => ⟨fun i => (((cal ℓ h).isPush b hf).1 i).1, ((cal ℓ h).isPush b hf).2⟩⟩⟩⟩
  obtain ⟨Y, π, hY, m⟩ := geo.cover Qb f d hf
  exact (ht Y π (Chow.Natural.isPure hY) m).trans (trace ℓ d X f hf Y π (Chow.Natural.isPure hY) m).symm

namespace CorrespondenceRoofs

theorem gysin_chow_comp {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} (cal : InverseDirectImageCalculus h) {d : ℕ} {X Y Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} {b : Z ⟶ Y} {i : ℕ}
    {u : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ Z i} (hy : IsVariety d y) (hz : Chow.IsPure d (b ≫ y)) : gysin ℓ d y b i ∘ₗ u = Chow.gysin ℓ d y b i ∘ₗ u := by
  rw [gysin_chow cal hy rfl hz]

variable {k : CharactersWithLocalConditions.Fld} {X Z : Scheme.{0}} {f : X ⟶ Spec (.of k)} {g : Z ⟶ Spec (.of k)} (ℓ : ℕ) [Fact ℓ.Prime] (i d : ℕ)

def actOf (a b : Z ⟶ X) (ha : a ≫ f = g) (hb : b ≫ f = g) : Module.End ℚ_[ℓ] (Projector.Cohomology f ℓ i) :=
  gysin ℓ d (Limits.pullback.snd f _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) b hb) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha) i

theorem act_eq (c : Correspondence d f) : c.act ℓ i = actOf ℓ i d c.a c.b c.ha c.hb := rfl

theorem act_mk (a b : Z ⟶ X) (ha : a ≫ f = g) (hb : b ≫ f = g) (p : IsPure d g) : Correspondence.act ℓ i ⟨Z, g, a, b, ha, hb, p⟩ = actOf ℓ i d a b ha hb :=
  act_eq ℓ i d ⟨Z, g, a, b, ha, hb, p⟩

theorem pullBack_eq (e : End (Over.mk f)) : Projector.pullBack ℓ i e = (EtaleCohomologyTheory.W ℓ).pull (bcMap (f := f) (f' := f) (algebraMap k Qb) e.left (Over.w e)) i := by
  unfold Projector.pullBack
  rfl

theorem actOf_graph (geo : St_Geo) (cal : St_Calc) (hf : IsSmoothProper d f) (a : X ⟶ X) (ha : a ≫ f = f) :
    actOf ℓ i d a (𝟙 X) ha (CategoryTheory.Category.id_comp f) = (EtaleCohomologyTheory.W ℓ).pull (bcMap (f := f) (f' := f) (algebraMap k Qb) a ha) i := by
  obtain ⟨h⟩ := (Chow.pushforward ℓ).2.1
  unfold actOf
  refine gysin_id (cal ℓ h) ?_ ?_ i _
  · exact (geo.bc f d).2 hf
  · exact UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id _

theorem actOf_chow (cal : St_Calc) (hf : IsVariety d f) (c : Chow.Correspondence d f) : actOf ℓ i d c.a c.b c.ha c.hb = c.act ℓ i := by
  obtain ⟨h⟩ := (Chow.pushforward ℓ).2.1
  unfold actOf Chow.Correspondence.act
  refine gysin_chow_comp (cal ℓ h) ?_ ?_
  · exact hf.baseChange (IsPullback.of_hasPullback _ _)
  · rw [UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd]
    exact chow_fibre c.pure

theorem act_graph (geo : St_Geo) (cal : St_Calc) (hf : IsSmoothProper d f) (p : IsPure d f) (e : End (Over.mk f)) :
    Correspondence.act ℓ i ⟨X, f, e.left, 𝟙 X, Over.w e, CategoryTheory.Category.id_comp f, p⟩ = Projector.pullBack ℓ i e :=
  (act_mk (Z := X) (g := f) ℓ i d e.left (𝟙 X) (Over.w e) _ p).trans ((actOf_graph ℓ i d geo cal hf e.left (Over.w e)).trans (pullBack_eq ℓ i e).symm)

end CorrespondenceRoofs

theorem examples (geo : St_Geo) (cal : St_Calc) : Examples := fun _ _ f d =>
  ⟨(geo.bc f d).1, geo.subvariety f d, fun hf => ⟨(geo.bc f d).2 hf, (geo.pure f d).2 hf, fun e ℓ _ i => act_graph ℓ i d geo cal hf _ e⟩,
    fun hf c => ⟨(geo.pure _ _).1 c.pure, fun ℓ _ i => (act_mk ℓ i d c.a c.b c.ha c.hb _).trans (actOf_chow ℓ i d cal hf c)⟩⟩

end MainClauses.ArithmeticGeometry.ProperChow
