import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CharacterStatements
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def A2Core : Prop := AllF fun l _ E L _ _ q U _ _ F Z => ∀ (𝒢 : PointGaloisData Z) (M : ℕ) (s : Fin (2 * Rank.r) → ℤ), 𝒢.Ok →
  (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) → HMod Z →
  EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T (fun δ => piE F.Lc (𝒢.em δ)) ∧
  LimPts (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T (fun δ => piE F.Lc (𝒢.em δ)) Rank.r M (fun g => 𝒢.r₀ fun _ => PadicHodge.res 𝒢.j g)
    (fun δ => Fin.append (fun k => Z.β (𝒢.em δ, false) k + Rank.r + k.val) fun k => Z.β (𝒢.em δ, true) k + k.val)
    (fun _ i => s (i.cast (two_mul _).symm))
    fun i => ((l : Ql l) ^ 𝒢.f) ^ (i * (i - 1) / 2 + Rank.r * i) *
      Z.ζ (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, false), ⟨min i Rank.r, by omega⟩)))) *
      ∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (Z.β (e, false)) i
def A2CoreOf : Prop := AutomorphicCellExistence → UpB → CenEx → GenericElementExists → SiegelStratumTorsion → BdZ → LimitPointsOfSidonDirection → MonomialModuleProperties → A2Core
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def ResidualHeckeRootsOfUnity [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r) (N₀ : ℕ) : Prop :=
  ∀ (E : Cf l) (q : ℕ) (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (X : GLmLevelInput l E L Λ 𝒬) S ix τ τc, 0 < Rank.r → X.Ok J₀ → GeneralLinearGlobalData 𝒬 J₀ ix → IsHyperspecialOutsideLevel l J₀ S →
    (∀ n i, Λ.w n i ∉ S ∧ cP (Λ.w n i) ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) →
    (∀ n, Λ.κ n = 0 ∨ (l : OE E) ^ n ∈ X.I ^ Λ.κ n) → HasAllSplitOperators X ix S τ τc →
    ∀ z, ‖(((τ z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1 ∧ ‖(((τc z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} (𝒢 : GaloisInput X)
def GaloisInput.rj (j : ℤ) (g : G) : Matrix (Fin (Rank.r + Rank.r)) (Fin (Rank.r + Rank.r)) (Ql l) := Matrix.reindex finSumFinEquiv finSumFinEquiv
  (Matrix.fromBlocks ((((𝒢.χ g ^ ((Rank.r : ℤ) + j) : (Ol l)ˣ) : Ol l) : Ql l) • (𝒢.ρ fun _ => g).val) 0 0
    ((((𝒢.χ g ^ ((Rank.r : ℤ) - 1 - j) : (Ol l)ˣ) : Ol l) : Ql l) • ((𝒢.ρ fun _ => 𝒢.cx * g * 𝒢.cx⁻¹)⁻¹).val.transpose))
def GLmLevelInput.al (X : GLmLevelInput l E L Λ 𝒬) (f i : ℕ) : Ql l := ((l : Ql l) ^ f) ^ (i * (i - 1) / 2) *
  X.ζ (fun _ => MvPolynomial.X (.inr (.inl ((X.v₀, false), ⟨min i Rank.r, by omega⟩)))) *
  ∏ e ∈ Finset.univ.filter (X.Lc.pl · = X.v₀), piE X.Lc e ^ PeriodModule.partialWeightSum (X.β (e, false)) i
def GaloisInput.Out : Prop := ∀ (f : ℕ) (em : PadicHodge.Γ l → X.Lc.Emb) (T : Finset (PadicHodge.Γ l)), UnitarySimilitudeShimura.qw (X.pv X.v₀) = l ^ f → PlaceEmbeddingRepresentatives X.κ X.v₀ 𝒢.j em T →
  EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) f T (fun δ => piE X.Lc (em δ)) ∧ ∀ M₁ > 0, ∃ j₀ : ℤ, ∀ j ≤ j₀, ∃ (M : ℕ) (s : Fin (Rank.r + Rank.r) → ℤ),
    0 < M ∧ M₁ ∣ M ∧ LimPts (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) f T (fun δ => piE X.Lc (em δ)) Rank.r M (fun g => 𝒢.rj j (PadicHodge.res 𝒢.j g))
      (fun δ => Fin.append (fun k => X.β (em δ, false) k + j + Rank.r + k.val) fun k => X.β (em δ, true) k - j + k.val) (fun _ => s)
      fun i => ((l : Ql l) ^ f) ^ (((Rank.r : ℤ) + j) * i) * X.al f i
end
namespace T
def ResEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J₀ : LvJ L Rank.r) (N₁ : ℕ), 0 < N₁ →
  ∃ N₀ > 0, N₁ ∣ N₀ ∧ ResidualHeckeRootsOfUnity l L J₀ N₀
def SiegelStratumConclusion : Prop := ∀ (l q : ℕ) [Fact l.Prime], ForallGLmLevelData l q fun {_} E L _ _ U _ Λ 𝒬 X J S ix => ∀ (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (N₀ : ℕ) (M : Fld),
  (U : Filter ℕ) ≤ cofinite → UnitaryLift.Unr L → 2 ≤ Rank.r → (∀ v, 0 < X.Lc.d v) → (∀ v, (Rank.r ^ 2 + 4) * X.Lc.d v ≤ ∑ v', X.Lc.d v') →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → (∀ i (w : Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w) →
  (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) →
  ResidualHeckeRootsOfUnity l L J N₀ → Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → 𝒢.Ok S ix Θ N₀ → 𝒢.Out
end T
end Classicality
end
end
section

open ChangeOfWeight Filter IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def profiniteRestrictScalars {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] (g : A →+* B) (M : ProfiniteCoefficientModule B Δ) : ProfiniteCoefficientModule A Δ :=
  letI : Module A M.X := Module.compHom M.X g
  { X := M.X
    md := Module.compHom M.X g
    act := { toFun := fun δ => { toFun := M.act δ, map_add' := map_add _, map_smul' := fun a v => (M.act δ).map_smul (g a) v }
             map_one' := by ext v; simp, map_mul' := fun x y => by ext v; simp }
    F := fun i => { carrier := M.F i, add_mem' := (M.F i).add_mem, zero_mem' := (M.F i).zero_mem,
                    smul_mem' := fun a v hv => (M.F i).smul_mem (g a) hv }
    anti := fun i j h v hv => M.anti h hv
    stab := fun i δ v hv => M.stab i δ v hv
    fin := fun i => M.fin i }
namespace T
def HeckeOperatorMultiplicativity : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => ∀ (Kp Km : Subgroup 𝒢) (Tp : Submonoid 𝒢) (a b : σ) (e : ℕ),
  IwahoriFactorization P.K Kp Km Tp → (P.t a : 𝒢) ∈ Tp → (P.t b : 𝒢) = (P.t a : 𝒢) ^ e → ∀ n (N : FiniteCoefficientModule A P.Δ) (x : Ind P (𝒳.F n) N),
    (MvPolynomial.X b : MvPolynomial σ (R n)) • x = (MvPolynomial.X a ^ e : MvPolynomial σ (R n)) • x
def PtSurj : Prop := ∀ (T T' H H' K : Type) [CommRing T] [CommRing T'] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module T' H'] [Field K]
  (ψ : T →+* T') (ε : H ≃+ H') (ζ : T →+* K), Function.Surjective ψ → (∀ t x, ε (t • x) = ψ t • ε x) → ¬ ZeroAt (RingHom.ker ζ) H →
  ∃ ζ' : T' →+* K, ζ'.comp ψ = ζ ∧ ¬ ZeroAt (RingHom.ker ζ') H'
def ConeSc : Prop := TwLaw → TowerLongExactSequence → ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (θ c : ∀ n, R n) (z : Ideal (∀ n, R n)) [z.IsPrime], T.Bdd U → c ∉ z →
  (∃ j, ¬ ZeroAt z ((T.cone (c * θ)).L U j)) → ∃ j, ¬ ZeroAt z ((T.cone θ).L U j)
def SmallSlopeCone : Prop := TwLaw → TowerLongExactSequence → ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (X c u w : ∀ n, R n), T.Bdd U → (∀ i j, ∀ᶠ n in (U : Filter ℕ),
  ∃ k, ∀ v : (T.X n i).X j, (w ^ k) n • v = 0) → (∃ c', c = w * c') → IsUnit u → ∀ j (x : ((T.cone (c * X - u)).L U j)), ∃ e : ℕ, (u ^ e) • x = 0
end T
structure LocRadD {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} (LB : LocalDataAtP O') (LA : LocalDataAtPrime l (OE E) E) (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (s : ℕ)
    (A B : Type) [CommRing A] [CommRing B] [IsLocalRing B] (g : A →+* B) (f₀ : PowerSeries (OE E) →+* B) (lam i : LB.Emb → Fin LB.m → ℤ)
    (M : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (χ : LB.IwahoriTorusMonoid →* OE E) (C : ℕ) (ϖ : OE E)
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid LB.m) (LA.MonomialExponent LB.m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule B (LA.IwahoriDominantMonoid LB.m)) : Prop where
  iw : ∀ δ : LB.IwahoriTorusMonoid, (D.φ δ : LA.G LB.m) ∈ LA.SemilocalIwahoriSubgroup LB.m → χ δ = 1
  tor : ∀ (δ : LB.IwahoriTorusMonoid) (a : LA.V → Fin LB.m → ℤ), (D.φ δ : LA.G LB.m) = LA.tor a → algebraMap (OE E) E (χ δ) =
    ∏ e, ((LB.τ e LB.ϖp : O') : E) ^ (∑ k : Fin LB.m, (i e k.rev - lam e k.rev) * a (LA.pl (D.em e)) k).toNat
  pts : LocalDataAtPrime.Pts (fun e k => i (D.em.symm e) k.rev) (fun _ _ => 0) 𝔞
  mono : IsMono 𝔞 f₀ Set.univ M₀
  rad : FactorsThroughEquivariantly (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) M (profiniteRestrictScalars g (twP (((f₀.comp PowerSeries.C).toMonoidHom).comp χ) (resP D.φ M₀)))
namespace T
def LocRad : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O')
  (LA : LocalDataAtPrime l (OE E) E) (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (s hA : ℕ) [IsLocalRing (PS E hA)] (ϖ : OE E) (B : Type) [CommRing B] [IsLocalRing B] [Algebra (PS E hA) B]
  [Algebra O' B] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (f₀ : PowerSeries (OE E) →+* B),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → PhiModuleTheory.D.Hyp LB s → (∀ e, D.oe ϖ ∣ LB.τ e LB.ϖp) → Function.Surjective (algebraMap (PS E hA) B) →
  IsNoetherianRing B → IsDomain B → (∀ x, algebraMap O' B (D.oe x) = f₀ (PowerSeries.C x)) →
  (∀ x, algebraMap (PS E hA) B (MvPowerSeries.C x) = f₀ (PowerSeries.C x)) → f₀ (PowerSeries.C ϖ) ≠ 0 → f₀ PowerSeries.X = 0 → (∀ e, Antitone (lam e) ∧ PhiModuleTheory.O.DomLe (i e) (lam e)) →
  PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) B lam i M →
  ∃ (χ : LB.IwahoriTorusMonoid →* OE E) (C : ℕ) (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid LB.m) (LA.MonomialExponent LB.m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule B (LA.IwahoriDominantMonoid LB.m)),
    LocRadD LB LA D s (PS E hA) B (algebraMap _ B) f₀ lam i M χ C ϖ 𝔞 M₀
end T
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality

theorem ptSurj_holds : Classicality.T.PtSurj :=
  fun T T' H H' K _ _ _ _ _ _ _ ψ ε ζ hψ hε hH => WangSequenceScaling.ptSurjAux T T' H H' K ψ ε ζ hψ hε hH

theorem coneSc_holds : Classicality.T.ConeSc := by
  intro hLaw hLes R _ U T θ c z _ hB hc hex
  obtain ⟨-, -, -, -, hC, -⟩ := hLaw R U
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hex
  exact hj (WangSequenceScaling.wangScale z (fun q => T.L U q) (fun q => (T.cone θ).L U q) (fun q => (T.cone (c * θ)).L U q) θ c hc
    ((hC T θ).2.2.2.2.2.2.2 hB) ((hC T (c * θ)).2.2.2.2.2.2.2 hB) hne j)

theorem smallSlopeCone_holds : Classicality.T.SmallSlopeCone := by
  intro hLaw hLes R _ U T X c u w hB hw hc' hu j x
  obtain ⟨c', hc⟩ := hc'
  obtain ⟨-, -, -, hK, hC, -⟩ := hLaw R U
  refine ⟨0, ?_⟩
  rw [pow_zero]
  refine hK _ j 1 (fun i => ?_) x
  have hθ := (hC T (c * X - u)).2.2.2.2.1 j i
  filter_upwards [hθ, hw i j, hw i (j - 1)] with n h1 h2 h3
  obtain ⟨k1, hk1⟩ := h2
  obtain ⟨k2, hk2⟩ := h3
  intro y
  have hun : IsUnit (u n) := hu.map (Pi.evalRingHom R n)
  have hy : y = 0 := by
    refine ConeAnnihilationLevelZero.levelZero (c n) (c' n) (X n) (u n) (w n) (k1 + k2) (by rw [hc]; rfl) hun y (h1 y) ?_
    refine ConeAnnihilationLevelZero.smul_cohomology_eq_zero _ j _ (ConeAnnihilationLevelZero.killCone _ _ j _ (fun v => ?_) (fun v => ?_)) y
    · have hv := hk1 v
      rw [Pi.pow_apply] at hv
      rw [pow_add, mul_comm, mul_smul, hv, smul_zero]
    · have hv := hk2 v
      rw [Pi.pow_apply] at hv
      rw [pow_add, mul_smul, hv, smul_zero]
  rw [hy, smul_zero]

end Classicality

end
end
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ZeroExponentActsAsOneStatement
def TrivialExponentValueOne : Prop := T.MonomialModuleProperties → T.AllF fun l _ E L _ _ q U _ _ F Z =>
  Z.ζ (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), 0)))) = 1
end ZeroExponentActsAsOneStatement
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ZeroExponentActsAsOneProof
section ind
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

theorem functorMap_act_one (v : FX P F M) : fm F (M.act 1) v = v := by
  rw [map_one, Module.End.one_eq_id]; unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

variable {P} in
theorem rep_one (a : σ) (ha : (P.t a : 𝒢) = 1) : ∃ x₀ : P.Δ, P.rep a = {x₀} ∧ (x₀ : 𝒢) ∈ P.K := by
  obtain ⟨x₀, ⟨hx₀, h₀⟩, hu⟩ := P.uniq a 1 (one_mem _)
  have hK : ∀ x ∈ P.rep a, (x : 𝒢) ∈ P.K := by
    intro x hx
    obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
    rw [e, ha, mul_one]; exact mul_mem hk hk'
  refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun x hx => hu x ⟨hx, ?_⟩⟩, hK x₀ hx₀⟩
  rw [one_mul, ha]; simpa using inv_mem (hK x hx)

theorem inducedHecke_of_eq_one (a : σ) (ha : (P.t a : 𝒢) = 1) (f : IndS P F M) : indU P F M a f = f := by
  obtain ⟨x₀, hr, h₀⟩ := rep_one a ha
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)) = f.1 g
  rw [hr, Finset.sum_singleton]
  have := induced_act_eq_of_coset P F M f g 1 x₀ (by simpa using h₀)
  rw [this]; simp only [OneMemClass.coe_one, mul_one]; exact functorMap_act_one P F M _

theorem X_smul (a : σ) (ha : (P.t a : 𝒢) = 1) (f : Ind P F M) : (MvPolynomial.X a : MvPolynomial σ R) • f = f := by
  show indA P F M (MvPolynomial.X a) f = f
  rw [indA_X]; exact inducedHecke_of_eq_one P F M a ha f
theorem X_smul' (a : σ) (ha : (P.t a : 𝒢) = 1) (f : (indRep P F M).V) : (MvPolynomial.X a : MvPolynomial σ R) • f = f :=
  X_smul P F M a ha f
end ind

theorem coch_kill {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : _root_.Rep.{0} T Γ) (b : T)
    (h : ∀ w : N.V, b • w = 0) (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) : b • v = 0 := by
  apply Subtype.ext; funext y; exact h (v.1 y)
theorem tor_zero {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (N : ℕ) :
    L.tor (N := N) (fun _ _ => 0) = 1 := by
  funext v
  apply Units.ext
  show Matrix.diagonal (fun i => ((L.ϖ v ^ (0 : ℤ) : (L.K v)ˣ) : L.K v)) = 1
  simp

theorem xOne_holds : ZeroExponentActsAsOneStatement.TrivialExponentValueOne := by
  intro ma Rk l _ E L _ _ q U _ _ F Z hF hZ
  have hex : exG (V := F.Lc.V) (m := Rank.r) (.inr (.inl ((F.v₀, true), 0))) = fun _ _ => 0 := by
    funext v i; simp [exG]
  have ht : (F.PG.t (.inr (.inl ((F.v₀, true), 0))) : F.Lc.dbl.G Rank.r) = 1 := by
    rw [hF.tg, hex]; exact tor_zero _ _
  have hgood : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C F.ϖ)) := by
    rw [PowerSeries.constantCoeff_C]
    exact ⟨inferInstance, hF.coefficientConditions.cpl, hF.coefficientConditions.fin, hF.coefficientConditions.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hF.coefficientConditions.irr.ne_zero⟩
  obtain ⟨M₀, hM₀⟩ := (ma (PowerSeries (OE E)) (OE E) F.PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Z.𝔟
    PowerSeries.constantCoeff hgood).1
  obtain ⟨j, hj⟩ := hZ.occ M₀ hM₀
  by_contra hne
  apply hj
  intro x
  refine ⟨fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), 0))) - 1, ?_, ?_⟩
  · rw [RingHom.mem_ker]
    have : (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), 0))) - 1 : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) =
      (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), 0)))) - 1 := rfl
    rw [this, map_sub, map_one]; exact sub_ne_zero.2 hne
  · refine ConeAnnihilationLemmas.limit_smul_eq_zero_of_eventually _ j _ (fun i => Filter.Eventually.of_forall fun n y => ?_) x
    refine ConeAnnihilationLemmas.hkill _ _ (ConeAnnihilationLemmas.cone_terms _ _ _ (coch_kill _ _ _ _ fun w => ?_)) j y
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 (X_smul' F.PG (Z.Pk₂.𝒟.F n) (M₀.q i) _ ht w)
end ZeroExponentActsAsOneProof
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace HeckeSumListProduct
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.MonoidCosetRepresentatives PhiModuleTheory.HeckeSumOperator PhiModuleTheory.InducedModuleActionComparison

variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : ChangeOfWeight.FiniteCoefficientModule A P.Δ)
variable {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

theorem listProduct_represents_doubleCoset (h : IwahoriCosetHypotheses P.K Kp Km Tp) : ∀ l : List σ, (∀ b ∈ l, (P.t b : 𝒢) ∈ Tp) →
    IsMonoidDoubleCosetTransversal P.K (tprod P l) (repList P l) ∧ tprod P l ∈ Tp
  | [], _ => ⟨one_val, one_mem Tp⟩
  | b :: l, ht => by
    have hb : (P.t b : 𝒢) ∈ Tp := ht b (by simp)
    obtain ⟨h1, h2⟩ := listProduct_represents_doubleCoset h l fun c hc => ht c (List.mem_cons_of_mem b hc)
    have e : tprod P (b :: l) = (P.t b : 𝒢) * tprod P l := by simp [PhiModuleTheory.HeckeSumOperator.tprod]
    rw [e]
    exact ⟨representativeProducts_val h hb h2 (rep_val P b) h1, mul_mem hb h2⟩

theorem heckeSum_list_prod_eq_prod_U (h : IwahoriCosetHypotheses P.K Kp Km Tp) (f : IndS P F M) :
    ∀ l : List σ, (∀ b ∈ l, (P.t b : 𝒢) ∈ Tp) → ∀ g : 𝒢,
      heckeSum P F M (repList P l) f.1 g = (((l.map (indU P F M)).prod) f).1 g
  | [], _, g => by
    show heckeSum P F M {1} f.1 g = _
    rw [heckeSum_singleton_one]
    rfl
  | b :: l, ht, g => by
    have hb : (P.t b : 𝒢) ∈ Tp := ht b (by simp)
    have ht' : ∀ c ∈ l, (P.t c : 𝒢) ∈ Tp := fun c hc => ht c (List.mem_cons_of_mem b hc)
    obtain ⟨h1, h2⟩ := listProduct_represents_doubleCoset P h l ht'
    show heckeSum P F M (representativeProducts (P.rep b) (repList P l)) f.1 g = _
    rw [heckeSum_representativeProducts P F M _ _ _ _ (representativeProducts_inj h hb h2 (rep_val P b) h1), List.map_cons, List.prod_cons,
      Module.End.mul_apply]
    have e : heckeSum P F M (repList P l) f.1 = (((l.map (indU P F M)).prod) f).1 := funext (heckeSum_list_prod_eq_prod_U h f l ht')
    rw [e]
    rfl

end HeckeSumListProduct

open HeckeSumListProduct PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.HeckeSumOperator PhiModuleTheory.InducedModuleActionComparison in
theorem heckeOperatorMultiplicativity_holds : T.HeckeOperatorMultiplicativity := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ Kp Km Tp a b e hIw ha hb n N x
  have h : IwahoriCosetHypotheses P.K Kp Km Tp := ⟨hIw.lp, hIw.lm, hIw.fac, hIw.cp, hIw.cm, hIw.cap⟩
  have hl : ∀ c ∈ List.replicate e a, (P.t c : 𝒢) ∈ Tp := fun c hc => by
    rw [List.eq_of_mem_replicate hc]; exact ha
  have ht : tprod P (List.replicate e a) = (P.t b : 𝒢) := by simp [PhiModuleTheory.HeckeSumOperator.tprod, hb, List.prod_replicate]
  have hX : (MvPolynomial.X a ^ e : MvPolynomial σ (R n)) = ((List.replicate e a).map MvPolynomial.X).prod := by simp
  show indA P (𝒳.F n) N (MvPolynomial.X b) x = indA P (𝒳.F n) N (MvPolynomial.X a ^ e) x
  rw [hX, indA_list, indA_X]
  refine Subtype.ext (funext fun g => ?_)
  rw [← heckeSum_list_prod_eq_prod_U P _ N h x _ hl g]
  have h1 := (listProduct_represents_doubleCoset P h _ hl).1
  rw [ht] at h1
  exact heckeSum_congr_transversal P _ N x (rep_val P b) h1 g

end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality
namespace FamilyLimitPointChain
theorem chain (hZ : T.AutomorphicCellExistence) (hU : T.UpB) (hC : T.CenEx) (hG : T.GenericElementExists) (hT : T.SiegelStratumTorsion) (hB : T.BdZ) (hL : T.LimitPointsOfSidonDirection)
    [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U) (Z : TwistedFamilyData F) (hF : F.Ok) (hZo : Z.Ok)
    (𝒢 : PointGaloisData Z) (M : ℕ) (s : Fin (2 * Rank.r) → ℤ) (h𝒢 : 𝒢.Ok)
    (hD : ∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) (hM : HMod Z) :
    ∃ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o), Φ.Ok ∧
    LimPts (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T (fun δ => piE F.Lc (𝒢.em δ)) Rank.r M (fun g => 𝒢.r₀ fun _ => PadicHodge.res 𝒢.j g)
    (fun δ i => wtU F.Lc.pl o Z.β Rank.r (𝒢.em δ) (i.cast (two_mul _).symm) + i.val) (fun _ i => s (i.cast (two_mul _).symm))
    (normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (wtU F.Lc.pl o Z.β Rank.r) (F.yU Φ.pointOnThirdRing)) ∧
    EmbeddingRepresentatives (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) 𝒢.f 𝒢.T (fun δ => piE F.Lc (𝒢.em δ)) := by
  have hb : ZigzagFinitenessBounds Z := hU l E L q U F Z hF hZo
  obtain ⟨o, Φ, hΦ, hO⟩ := hZ l E L q U F Z hF hZo hb (hG l E L q U F Z hF hZo hb 𝒢 h𝒢)
    (hC l E L q U F Z hF hZo 𝒢.E₀ h𝒢.base.1) (hT l E L q U F Z hF hZo hb 𝒢 h𝒢 M s hD)
    (hB l E L q U F Z hF hZo hb 𝒢 h𝒢) hM
  exact ⟨o, Φ, hΦ, hL l E L q U F Z hF hZo hb 𝒢 h𝒢 o Φ M s hΦ hO (hD o hΦ.cl)⟩
end FamilyLimitPointChain
end Classicality
end
end
