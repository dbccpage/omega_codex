import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionStatement
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper
open AutomorphicRepresentationsGL (plE)
open _root_.MainClauses.ArithmeticGeometry.Field (toModel inputs st_galois st_factors)

section

variable {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} (σ : k ≃+* F) {X : Scheme.{0}} {f : X ⟶ Spec (.of F)}

theorem IsSmoothProper.toModel {d : ℕ} (h : IsSmoothProper d f) : IsSmoothProper d (toModel f σ) :=
  haveI := Field.Geometry.isIso σ
  haveI := h.1
  haveI := h.2
  ⟨inferInstanceAs (SmoothOfRelativeDimension (d + 0) (f ≫ UnitarySimilitudeShimura.spectrumMap₂ σ.toRingHom)), inferInstanceAs (IsProper (f ≫ UnitarySimilitudeShimura.spectrumMap₂ σ.toRingHom))⟩

theorem HasBettiNumber.of_toModel [NumberField F] [NumberField k] {i b : ℕ} (h : HasBettiNumber CharactersWithLocalConditions.Qb (toModel f σ) i b) :
    HasBettiNumber (AlgebraicClosure F) f i b := fun ℓ _ => by
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨⟨ρ, q⟩, rank⟩ := h ℓ
  have same : (ρ.comp θ.symm.toMonoidHom).comp θ.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (θ.symm_apply_apply g)
  exact ⟨⟨ρ.comp θ.symm.toMonoidHom, (Field.Geometry.chart σ t ℓ _ i _).2 (by rw [same]; exact q)⟩,
    fun r ρ q => rank r _ ((Field.Geometry.chart σ t ℓ r i ρ).1 q)⟩

end

theorem overField (h : HasseWeilSerre) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] :
    HasseWeilSerreOver ε rec F := fun X f d hf i => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  obtain ⟨norm, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  have coh := Field.Geometry.chart (f := f) σ t
  obtain ⟨b, W, above, A, U, D, m, S, P, Z, side⟩ := h k X _ d (hf.toModel σ) i
  have W := W.of_toModel σ
  obtain ⟨D, rfl⟩ := (st_factors F k σ).1.2 D
  obtain ⟨ρ₀, coh₀⟩ := (W 2).1
  have real₀ := (side 2 c ι₀ _ ((coh 2 _ i ρ₀).1 coh₀)).realises
  obtain ⟨ψ, has⟩ := Field.exists_family inputs L σ real₀.compatible.rank
  have each (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) (q : IsCohomology f i ρ) :
      Field.IsLFunction ε rec i ψ D m ∧ Field.IsGaloisSide rec i ψ D m ι ρ :=
    have s := side ℓ c ι _ ((coh ℓ _ i ρ).1 q)
    Field.core inputs st_galois st_factors L t c has s.geometric s.realises.compatible s.realises.factors Z.system.completed
  obtain ⟨main, s₀⟩ := each 2 ι₀ ρ₀ coh₀
  have symm := ((s₀.factors D).2 rfl).1.symm
  have good {v} (g : v ∉ S.map (plE σ).symm.toEmbedding) : plE σ v ∉ S := mt Finset.mem_map_equiv.2 g
  refine ⟨b, W, above, ψ, D, m, S.map (plE σ).symm.toEmbedding, fun v => P (plE σ v), main, fun ℓ _ ι ρ q => ⟨(each ℓ ι ρ q).2, fun v g away => ?_⟩,
    fun v g => ?_, fun v => ?_, fun v g => ?_, ?_, fun k' _ σ' => ?_⟩
  · exact (((rest θ t).2.2 ℓ b ρ).2.2.2.1 v _).2 ((side ℓ c ι _ ((coh ℓ _ i ρ).1 q)).polynomial _ (good g) (mt ((norm v).2 ℓ).1 away))
  · rw [← (norm v).1]
    exact Z.polynomial _ (good g)
  · obtain ⟨Q, x, y, z, u⟩ := Z.euler (plE σ v)
    rw [(norm v).1] at y z
    exact ⟨Q, x, fun s => (congrFun (congrArg D.linv ((plE σ).symm_apply_apply v)) s).symm.trans (y s), z, fun g => u (good g)⟩
  · obtain ⟨x, y⟩ := Z.satake _ (good g)
    exact (TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (has.1 v) _).2 ⟨(Field.unramified x).1, (Field.unramified x).2.trans y⟩
  · obtain ⟨C, η, Λ, x, y⟩ := Z.equation
    exact ⟨C, η, Λ, ((((st_factors F k σ).2 D i).1 symm).2.2 _ C η Λ).1 x, y⟩
  · obtain ⟨θ', t'⟩ := (st_galois F k' σ').2.2.2.1
    obtain ⟨c'⟩ := Etale.nonempty_equiv k'
    obtain ⟨b', W', -, A', U', D', m', S', P', Z', side'⟩ := h k' X _ d (hf.toModel σ') i
    have coh' := (Field.Geometry.chart σ' t' 2 _ i ρ₀).1 coh₀
    obtain rfl : b = b' := (W' 2).2 _ _ coh'
    have s' := side' 2 c' ι₀ _ coh'
    obtain ⟨B, q⟩ := s₀.models k' σ' θ' t'
    obtain rfl := s'.unique.2 _ q.factors
    obtain rfl := s'.unique.1 B ((Field.matching_iff st_galois t' c' q.has).1 ((Field.matching_iff st_galois t c has).2 real₀.satake))
    obtain rfl := Field.order_eq q.compatible q.factors Z'.system.completed
      (main.completed.imp fun C => Exists.imp fun η => Exists.imp fun Λ => ((((st_factors F k' σ').2 D i).1 symm).2.2 _ C η Λ).2)
    exact ⟨B, U', q.has, S', P', Z', side'⟩

theorem lFunctions_of (h : HasseWeilSerre) : SmoothProperLFunctions :=
  ⟨words, inputs.adic, pureMotives.2.1, fun k _ => Etale.nonempty_equiv k, h, fun a ε rec L F _ _ =>
    ⟨⟨Field.exists_model F inputs, fun k _ σ => (st_galois F k σ).2.2.2.1, Etale.nonempty_ringEquiv⟩, overField h a ε rec L F⟩⟩

end MainClauses.ArithmeticGeometry.Proper
