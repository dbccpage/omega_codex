import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneStatement

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Ring

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝒪" => Periods.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => Periods.PadicComplexCompletion ℓ
local notation "𝕜" => PadicAlgCl ℓ

structure GaussRing : Prop where
  complete : CompleteSpace (Periods.Bmax ℓ)
  mul : ∀ x y : Periods.Bmax ℓ, ‖x * y‖ = ‖x‖ * ‖y‖
  unit : IsUnit (ℓ : Periods.Bmax ℓ)
  norm : ∀ s (a : PeriodRingTheory.Ainf ℓ 𝒪), ‖PeriodRingTheory.ιb ℓ 𝒪 𝐂 (WittVector.teichmuller ℓ s + a * (ℓ : PeriodRingTheory.Ainf ℓ 𝒪))‖ =
    max ‖PeriodRingTheory.sharp ℓ 𝒪 𝐂 s‖ (‖(ℓ : 𝐂)‖ ^ (3 / 2 : ℝ) * ‖PeriodRingTheory.ιb ℓ 𝒪 𝐂 a‖)
  bounded : ∀ a, ‖PeriodRingTheory.ιb ℓ 𝒪 𝐂 a‖ ≤ 1
  dense : Dense {y : Periods.Bmax ℓ | ∃ (k : ℕ) (a : PeriodRingTheory.Ainf ℓ 𝒪), ℓ ^ k * y = PeriodRingTheory.ιb ℓ 𝒪 𝐂 a}

variable {ℓ}

structure IsPeriodRingIdentification (v : PadicHodge.Fl ℓ ≃+* PreTilt 𝒪 ℓ) (f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ) (j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ) : Prop where
  theta : ∀ a, WittVector.map v.toRingHom a ∈ PeriodRingTheory.kerTheta ℓ 𝒪 ↔ PadicHodge.θ ℓ a = 0
  tilt : ∀ (g : PadicHodge.Γ ℓ) x, v (PadicHodge.σF g x) = g • v x
  base : ∀ a, f (algebraMap _ _ (PadicHodge.aD ℓ a)) = PeriodRingTheory.toB ℓ 𝒪 (PeriodRingTheory.iota ℓ 𝒪 (WittVector.map v.toRingHom a))
  filtration : ∀ m : ℕ, f '' deRhamFiltration ℓ m = PeriodRingTheory.toB ℓ 𝒪 '' PeriodRingTheory.fil ℓ 𝒪 m
  act : ∀ (g : PadicHodge.Γ ℓ) φ, PeriodRingTheory.IsLift ℓ 𝒪 (MulSemiringAction.toRingHom _ _ g) φ ↔ ∀ x, φ (f x) = f (PadicHodge.σD g x)
  const : ∀ y, f (j (AtEll.incl ℓ (.C y))) = PeriodRingTheory.toB ℓ 𝒪 (PeriodRingTheory.jB ℓ 𝒪 𝐂 y)
  log : ∃ u, f (j .X) = PeriodRingTheory.toB ℓ 𝒪 u ∧
    PeriodRingTheory.IsLog ℓ 𝒪 (PeriodRingTheory.qp ℓ 𝒪 (ℓ : ℚ_[ℓ])⁻¹ * PeriodRingTheory.iota ℓ 𝒪 (WittVector.teichmuller ℓ (PeriodRingTheory.pFlat₂ ℓ ℤ_[ℓ] ℚ_[ℓ]))) u

def Images (f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ) : Prop :=
  (Set.range fun z => f (algebraMap _ _ (crisPlus ℓ z))) = PeriodRingTheory.toB ℓ 𝒪 '' PeriodRingTheory.Acris ℓ 𝒪 ∧
    (Set.range fun x => f (crisToDeRham ℓ x)) = PeriodRingTheory.Bcris ℓ 𝒪 ∧ (Set.range fun x => f (semistableRingToDeRhamRing ℓ x)) = PeriodRingTheory.Bst ℓ 𝒪

structure IsSandwich (j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ) (α : AtEll.Bst ℓ →+* PadicHodge.Bst ℓ) (β : PadicHodge.Bst ℓ →+* AtEll.Bst ℓ) : Prop where
  injective : Function.Injective j
  act : ∀ (g : PadicHodge.Γ ℓ) y, j (AtEll.actSt ℓ g y) = PadicHodge.σD g (j y)
  rat : ∀ c : ℚ_[ℓ], j (algebraMap _ _ c) = PadicHodge.W.fZ ℓ (algebraMap _ _ c)
  alpha : ∀ y, semistableRingToDeRhamRing ℓ (α y) = j (AtEll.frobSt ℓ y)
  beta : ∀ x, j (β x) = semistableRingToDeRhamRing ℓ (PadicHodge.φS x)
  meet : ∀ x y, semistableRingToDeRhamRing ℓ x = j y → semistableRingToDeRhamRing ℓ (PadicHodge.φS x) = j (AtEll.frobSt ℓ y) ∧ semistableRingToDeRhamRing ℓ (PadicHodge.BstMonodromy x) = -j (AtEll.derSt ℓ y)

variable {n : ℕ}

def GaussRingInvariants (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜) : Submodule 𝕜 (Fin n → AtEll.PeriodRing ℓ) :=
  ⨅ g ∈ K.fixingSubgroup, LinearMap.eqLocus (AtEll.weilAction (fun g => (ρ g).val) 0 g) .id

def PeriodRingInvariantsAgree (j : AtEll.Bst ℓ →+* PadicHodge.BdR ℓ) : Prop :=
  ∃ J : AtEll.PeriodRing ℓ →ₐ[𝕜] 𝕜 ⊗[ℤ_[ℓ]] PadicHodge.BdR ℓ, (∀ a y, J (a ⊗ₜ[ℚ_[ℓ]] y) = a ⊗ₜ j y) ∧ Function.Injective J ∧
    (∀ (x : 𝕜 ⊗[ℤ_[ℓ]] PadicHodge.Bst ℓ) y, PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) x = J y → PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) (PadicHodge.coeffTensorMap 𝕜 PadicHodge.φS x) = J (AtEll.frob ℓ y) ∧
      PadicHodge.coeffTensorMap 𝕜 (semistableRingToDeRhamRing ℓ) (PadicHodge.BstMonodromy.baseChange 𝕜 x) = -J (AtEll.der ℓ y)) ∧
    (∀ (g : PadicHodge.Γ ℓ) y, J (AtEll.act g y) = PadicHodge.coeffTensorMap 𝕜 (PadicHodge.σD g) (J y)) ∧
    ∀ (n : ℕ) (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin n) 𝕜), IsRep K ρ →
      (GaussRingInvariants K ρ).map (J.toLinearMap.compLeft (Fin n)) = (FontaineDst K ρ).map (semistableToDeRham ℓ 𝕜 n)

def PeriodRingsComparison : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], GaussRing ℓ ∧ ∃ v f j α β, IsPeriodRingIdentification (ℓ := ℓ) v f j ∧ Images f ∧ IsSandwich j α β ∧ PeriodRingInvariantsAgree j

def completion (F : CharactersWithLocalConditions.Fld) (e : CharactersWithLocalConditions.Qb →+* 𝕜) : PadicHodge.PadicCoeffField ℓ := .adjoin ℚ_[ℓ] (e '' F)

def FontaineDefinitionsAgree : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    (∀ i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F,
      FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom) ↔ ∀ e, IsDeRham (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e)) ∧
    ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
      let K := completion F e
      let ρ := ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e
      K.fixingSubgroup = (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e) ∧ IsRep K ρ ∧
      (∀ (g : PadicHodge.Γ ℓ) (s : Gal(CharactersWithLocalConditions.Qb/F)), (∀ x, e (s x) = g (e x)) → ρ g = R s) ∧
      (ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline R e ↔ IsCrystalline K ρ) ∧ (ReciprocityAllWeights.LocalGlobalCompatibility.IsSemistable R e ↔ IsSemistable K ρ) ∧
      (IsDeRham K ρ → ∀ h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h ↔ ∀ i, gradedPieceDim (deRhamEmbeddingPart K ρ 1) i = h.count i) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P → ∀ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r,
        IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V ↔ IsFontaineWeilDeligne K ρ (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N

end MainClauses.ArithmeticGeometry.Ring
