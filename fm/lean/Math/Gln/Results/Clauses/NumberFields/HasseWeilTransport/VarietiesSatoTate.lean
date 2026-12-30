import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Assembly
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Main
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain AlgebraicGeometry Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Algebraic Matching Has)

theorem unramified {k : Fld} [NumberField k] {A : AutomorphicTensorProduct.Isob k} {v} (s : ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) :
    SymmetricPowerDeduction.Loc.Unr (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A) ∧ SymmetricPowerDeduction.Loc.sat (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A) = AutomorphicTensorProduct.satI A v := by
  have u := fun π (m : π ∈ A) => (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π.rk (WeilDeligneTheory.ptV k v) π.f).2.2.2.2.2.1.1 ((s π m).elim fun _ h => h.1)
  refine ⟨fun a m => ?_, ?_⟩
  · obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
    exact u π mπ a m
  · rw [SymmetricPowerDeduction.Loc.sat, LocalLanglandsTheory.finiteParameter, Multiset.map_bind]
    refine Multiset.bind_congr fun π mπ => ?_
    obtain ⟨α, -, e, e'⟩ := PureGeometricRepresentations.hecke_of_unr LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (u π mπ)
    exact e'.trans e.symm

theorem congr_polynomials {k : Fld} [NumberField k] {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of k)} {P P' : HeightOneSpectrum (𝓞 k) → Polynomial ℤ} {b i A U D m}
    (h : Variety.IsLFunctionOfCohomology d f P (b := b) i A U D m) (e : ∀ v, Etale.HasGoodReduction d f v → P v = P' v) : Variety.IsLFunctionOfCohomology d f P' i A U D m :=
  ⟨{ h.1 with
      euler := fun v => (h.1.euler v).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, fun g => (q.2.2.2 g).trans (e v g)⟩
      satake := fun v g => e v g ▸ h.1.satake v g },
    h.2.1, fun ℓ _ => ⟨(h.2.2 ℓ).1, fun c σ ρ coh => { (h.2.2 ℓ).2 c σ ρ coh with unramified := fun v V g => e v g ▸ ((h.2.2 ℓ).2 c σ ρ coh).unramified v V g }⟩⟩

variable (H : HasseWeilTransportHypotheses) (G : St_galois) (T : St_factors) (Y : St_geometry) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F]

include H G T Y L in
theorem hasseWeilSerre : HasseWeilSerre ε rec F := fun X f d hf => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨var, good, cone, coh, weil⟩ := Y G F k σ X f d
  obtain ⟨b, P, W₀, all⟩ := Variety.result.2.2.2.1 k X _ d (var hf)
  have W := weil b P W₀
  refine ⟨b, _, W, fun i => ?_⟩
  obtain ⟨A, U, D, m, Z, ⟨c⟩, side⟩ := all i
  obtain ⟨D, rfl⟩ := (T F k σ).1.2 D
  obtain ⟨ρ₀, coh₀⟩ := W.cohomology 2 i
  obtain ⟨ι₀⟩ := (side 2).1
  have real₀ := ((side 2).2 c ι₀ _ ((coh θ t 2 _ i ρ₀).1 coh₀)).realises
  obtain ⟨ψ, h⟩ := exists_family H L σ real₀.compatible.rank
  have each (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (q : IsCohomology f i ρ) : IsLFunction ε rec i ψ D m ∧ IsGaloisSide rec i ψ D m ι ρ :=
    have s := (side ℓ).2 c ι _ ((coh θ t ℓ _ i ρ).1 q)
    core H G T L t c h s.geometric s.realises.compatible s.realises.factors Z.system.completed
  obtain ⟨main, s₀⟩ := each 2 ι₀ ρ₀ coh₀
  have symm := ((s₀.factors D).2 rfl).1.symm
  refine ⟨ψ, D, m, main, fun ℓ _ ι ρ q => (each ℓ ι ρ q).2, fun v => ?_, fun v g => ?_, ?_, fun n e τ closed eq => ?_, fun k' _ σ' => ?_⟩
  · obtain ⟨Q, x, y, z, u⟩ := Z.euler (plE σ v)
    rw [((G F k σ).1 v).1] at y z
    exact ⟨Q, x, fun s => (congrFun (congrArg D.linv ((plE σ).symm_apply_apply v)) s).symm.trans (y s), z, fun g => u ((good v).1 g)⟩
  · obtain ⟨x, y⟩ := Z.satake _ ((good v).1 g)
    exact (TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (h.1 v) _).2 ⟨(unramified x).1, (unramified x).2.trans y⟩
  · obtain ⟨C, η, Λ, x, y⟩ := Z.equation
    exact ⟨C, η, Λ, ((((T F k σ).2 D i).1 symm).2.2 _ C η Λ).1 x, y⟩
  · obtain ⟨e', closed', eq', same⟩ := cone n e closed eq
    obtain ⟨dec, tate⟩ := (hodgeTate.2 k X _ d (var hf)).2 n e' closed' eq' i
    have tate := (tate 2).2.2.2 _ _ ((coh θ t 2 _ i ρ₀).1 coh₀)
    rw [← same]
    exact ⟨dec _, tate.rank _, (congrArg D.hodge (RingHom.ext fun x => (congrArg τ (σ.apply_symm_apply x)).symm)).trans (((tate.serre ι₀).2 _ real₀.factors).1 _)⟩
  · obtain ⟨θ', t'⟩ := (G F k' σ').2.2.2.1
    obtain ⟨var', good', -, coh', weil'⟩ := Y G F k' σ' X f d
    obtain ⟨b', P', W', all'⟩ := Variety.result.2.2.2.1 k' X _ d (var' hf)
    have W' := weil' b' P' W'
    obtain rfl : b = b' := funext fun j => (W.cohomology 2 j).elim fun ρ q => (W'.independent 2 j _ ρ q).1
    obtain ⟨A', U', D', m', H'⟩ := all' i
    obtain ⟨c'⟩ := H'.2.1
    have s' := (H'.2.2 2).2 c' ι₀ _ ((coh' θ' t' 2 _ i ρ₀).1 coh₀)
    obtain ⟨B, q⟩ := s₀.models k' σ' θ' t'
    obtain rfl := s'.unique.2 _ q.factors
    obtain rfl := s'.unique.1 B ((matching_iff G t' c' q.has).1 ((matching_iff G t c h).2 real₀.satake))
    obtain rfl := order_eq q.compatible q.factors H'.1.system.completed
      (main.completed.imp fun C => Exists.imp fun η => Exists.imp fun Λ => ((((T F k' σ').2 D i).1 symm).2.2 _ C η Λ).2)
    refine ⟨B, U', q.has, congr_polynomials H' fun v g => ?_⟩
    obtain ⟨v, rfl⟩ := (plE σ').surjective v
    obtain ⟨ℓ, prime, away⟩ := Etale.exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨ρ, x⟩ := W.cohomology ℓ i
    rw [Equiv.symm_apply_apply]
    exact ((W'.independent ℓ i _ ρ x).2.2 v ((good' v).2 g) away).unique ((W.independent ℓ i _ ρ x).2.2 v ((good' v).2 g) away)

include H G Y in
theorem subquotients : TateTwistSubquotients F := fun X f d hf ℓ i r _ ρ m q => by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨var, -, -, coh, -⟩ := Y G F k σ X f d
  have W := ((G F k σ).2.2.2.2 θ t).2.2 ℓ
  have E ι := ((pureMotives.2.2.2.2.1 k c X _ d (var hf) ℓ ι i).2 r _ ((coh θ t ℓ r i ρ).1 q)).2.2 m
  refine ⟨?_, fun ρ' tw n τ ⟨S, p, top, sub⟩ => ?_⟩
  · obtain ⟨R, tw⟩ := (E ι₀).1
    obtain ⟨ρ', rfl⟩ : ∃ ρ' : _ →* _, ρ'.comp θ.toMonoidHom = R := ⟨R.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg R (θ.symm_apply_apply g)⟩
    exact ⟨ρ', ((W r ρ).2.2.1 m ρ').2 tw⟩
  · have E ι := (E ι).2 _ (((W r ρ).2.2.1 m ρ').1 tw) n (τ.comp θ.toMonoidHom) ⟨S, p, top, fun g => sub (θ g)⟩
    refine ⟨(geometric_iff G t c).2 (E ι₀).1, fun ι => ((W n τ).2.1 ι _).2 ?_⟩
    obtain ⟨g, ⟨A, -, -, ex, -⟩, -⟩ := E ι
    exact DualFunctionalEquation.isPure_of_exact c LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g ex fun _ _ => rfl

include H G T Y L in
theorem satoTate : SatoTate rec F := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F H
  obtain ⟨θ, t⟩ := (G F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  refine ⟨fun ℓ r prime ι ρ => ?_, fun r ψ i alg => ?_⟩
  · have law (g : Geometric ρ) : FontaineMazurTheory.SatoTate.Law ι ρ :=
      ((G F k σ).2.2.1 _ (((G F k σ).2.2.2.2 θ t).1 c) ℓ r ρ).2 ι (by
        rw [comp_eq]
        exact SatoTateMaximalCompact.result.2.2.2.1 k ℓ ι r _ ((geometric_iff G t c).1 g))
    refine ⟨law, fun X f d i hf q => ?_⟩
    obtain ⟨b, P, W, all⟩ := hasseWeilSerre H G T Y L F X f d hf
    obtain ⟨ψ, D, m, Z⟩ := all i
    obtain ⟨rfl, -, has⟩ := W.independent ℓ i r ρ q
    obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv ℓ
    refine ⟨?_, law (Z.galois ℓ ι₀ ρ q).geometric.1⟩
    filter_upwards [W.good, (plE σ).injective.tendsto_cofinite.eventually (GoodReductionPurity.eventually_away k prime.out.ne_zero)] with v g away
    exact ⟨P i v, W.pure i v g, has v g (mt (((G F k σ).1 v).2 ℓ).2 away)⟩
  · obtain ⟨A, h⟩ := ((forms H L σ).isobaric r ψ).2.1.1 i
    obtain rfl := ((forms H L σ).unique r ψ A h).1
    obtain ⟨K, closed, x, equi, roots⟩ := (SatoTateMaximalCompact.result.2.2.2.2.2 k A ((Model.algebraic_iff transfers_holds.2.1 h).1 alg)).2
    have ae {P : HeightOneSpectrum (𝓞 k) → Prop} (p : ∀ᶠ v in cofinite, P v) := (plE σ).injective.tendsto_cofinite.eventually p
    exact ⟨K, closed, x ∘ plE σ, fun v => AutomorphicTensorProduct.satI A (plE σ v), (G F k σ).2.1 K x equi, CompletedLFunctionTheory.FrobeniusEigenvalues.frob_sat σ h.1 (ae (Transfer.Finite.unr_ae A)), ae roots⟩

include H G T Y in
theorem glue : Result := ⟨H.adic, pureMotives.2.1, fun _ _ _ L F _ _ =>
  ⟨⟨exists_model F H, fun k _ σ => (G F k σ).2.2.2.1, Etale.nonempty_ringEquiv⟩, pure F H G T L, geometric F H G L, hasseWeilSerre H G T Y L F, subquotients H G Y F, satoTate H G T Y L F⟩⟩

end MainClauses.ArithmeticGeometry.Field
