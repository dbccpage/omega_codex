import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.W
open _root_.TameTaylorWilesSystems hiding Aut

def AbsNear : Prop := ∀ (l k : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] (Δ U : Subgroup Γ) (I I' : Type) [Fintype I]
  [DecidableEq I] [Fintype I'] [DecidableEq I'] [Nonempty I'] (τ : Γ → Matrix I I (Ql l)) (τ' : Γ → Matrix I' I' (Ql l))
  (S : Type) [Fintype S] (η : S → Γ → Ql l) (m : S → Ql l), RepOn U τ → RepOn U τ' → Small (Ol l) Δ U →
  (∀ u ∈ U, (∀ i j, ‖(τ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧ ∀ i j, ‖(τ' u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  (∀ s, η s 1 = 1 ∧ ∀ x ∈ U, ∀ y ∈ U, η s (x * y) = η s x * η s y) →
  (∀ u ∈ U, ‖∑ s, m s * η s u - 1‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ f ∈ AlgebraicForms₃ Δ U τ, f ≠ 0 → ∀ (a : Γ →₀ Ql l) (c : Ql l), (∀ g, ‖a g‖ ≤ 1) →
    (∀ x, (a.sum fun g t => t • f (x * g)) = c • f x) →
    (∀ s, ∀ F ∈ AlgebraicForms₃ Δ U (fun g => η s g • τ' g), ∀ x, (a.sum fun g t => t • F (x * g)) = 0) → ‖c‖ ≤ ‖(l : Ql l)‖ ^ k

variable {l n : ℕ} [Fact l.Prime]
def CharpolyCoeffsNear {J : Type} (k : ℕ) (D : Set G) (r : Rep n (Ol l)) (ρ : J → Rep n (Ol l)) : Prop :=
  ∀ Q : MvPolynomial (D × ℕ) (Ol l), (∀ j, MvPolynomial.eval (fun v : D × ℕ => (ρ j v.1).val.charpoly.coeff v.2) Q = 0) →
    (l : Ol l) ^ k ∣ MvPolynomial.eval (fun v : D × ℕ => (r v.1).val.charpoly.coeff v.2) Q
def CongruenceExtendsFromDenseSet : Prop := ∀ (l n k : ℕ) [Fact l.Prime] (L : Fld) (J : Type) [Fintype J] (D : Set G) (r : Rep n (Ol l))
  (ρ : J → Rep n (Ol l)), 0 < n → D ⊆ Gal L → (Gal L : Set G) ⊆ closure D → IsRep (Gal L) r → (∀ j, IsRep (Gal L) (ρ j)) →
  CharpolyCoeffsNear k D r ρ → DeRhamReciprocity.Near k L r fun j : {j // DeRhamReciprocity.Cong L (ρ j) r} => ρ j.1

def Four : Prop := ∀ (l : ℕ) [Fact l.Prime] (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
  (ψ : A → B → Ql l) (H : AddSubgroup B), (∀ a, ψ a 0 = 1) → (∀ b, ψ 0 b = 1) →
  (∀ a b b', ψ a (b + b') = ψ a b * ψ a b') → (∀ a a' b, ψ (a + a') b = ψ a b * ψ a' b) →
  (∀ b, b ≠ 0 → ∃ a, ψ a b ≠ 1) → ∃ m : A → Ql l, (∀ a, m a ≠ 0 → ∃ h ∈ H, ψ a h ≠ 1) ∧
    ∀ b, ‖∑ a, m a * ψ a b - 1‖ ≤ ‖(Nat.card H : Ql l)‖
def RegularTameCharacterCombination : Prop := ∀ (l n k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K),
  l ^ (k + n) ∣ Ideal.absNorm w.asIdeal - 1 → ∃ (S : Type) (_ : Fintype S) (χ : S → Fin n → Fv w → Ql l) (m : S → Ql l),
    (∀ s, (∀ j, IsTameChar w (χ s j)) ∧ (∀ j y, Valued.v y = 1 → ‖χ s j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ s i y ≠ χ s j y) ∧
    ∀ g ∈ IwahoriSubgroup₃ w n, ‖∑ s, m s * chB w (fun i : Fin n => i.val) (χ s) g - 1‖ ≤ ‖(l : Ql l)‖ ^ k
def LocalCharacterCombination : Prop := ∀ (l n k c : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K), 0 < c →
  (l : 𝓞 K) ∈ w.asIdeal → n ≤ Ideal.absNorm w.asIdeal → l ^ k ≤ Ideal.absNorm w.asIdeal →
  ∃ (S : Type) (_ : Fintype S) (ψ : AddChar (Fv w) ℂ) (β : S → Fin n → Fv w) (m : S → Ql l),
    (∀ s, TensorProductLifting.W.Setup (A2.pw w c) ψ (β s)) ∧ (∀ y, ∃ N : ℕ, ψ y ^ l ^ N = 1) ∧
    ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) c, ‖∑ s, m s * ι.symm (TensorProductLifting.W.chi ψ (β s) g) - 1‖ ≤ ‖(l : Ql l)‖ ^ k

structure UnitaryDatumOne {a : ℕ} {K : Fld} [NumberField K] (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) :
    Type 1 extends AutomorphyLifting.E.UD0 𝒢 ι wt where
  deepK : ∀ ε > (0 : ℝ), ∃ m, ∀ u ∈ 𝒢.U, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
    ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' a m) → ∀ i j, ‖(ξ u - 1) i j‖ ≤ ε
  sphA : ∀ x w P, Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P → ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ j ≤ a,
    ∀ f ∈ V x ⊓ Iso (𝒢.D.tr w _ _) (Kx w a) 1,
      ((-1) ^ j * (Ideal.absNorm w.asIdeal : Ql l) ^ (j * (j - 1) / 2)) •
        hkR (𝒢.D.tr w _ _) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a j)) f =
          (gen (r x) φ⁻¹).val.charpoly.coeff (a - j) • f
def UnitaryDatumOneExists : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ), 1 < a →
  AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → ∃ 𝒢 : DefiniteUnitaryGroupDatum l a K ∅, 𝒢.n = 1 ∧ (∀ g, 𝒢.ρ g = 1) ∧ ∀ wt, IsDominantConjSelfDualWeight wt → Nonempty (UnitaryDatumOne 𝒢 ι wt)

def DefiniteGroupCongruence : Prop := ∀ (l a k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅)
  (wt wt' : (K →+* ℂ) → Fin a → ℤ) (𝒟 : UnitaryDatumOne 𝒢 ι wt) (𝒟' : UnitaryDatumOne 𝒢 ι wt') (Q : Finset (TameTaylorWilesSystems.Pl K))
  (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) (S : TameTaylorWilesSystems.Pl K → Type) [∀ w, Fintype (S w)] [∀ w, Nonempty (S w)]
  (η : ∀ w : TameTaylorWilesSystems.Pl K, S w → Gv w a → Ql l)
  (m : ∀ w : TameTaylorWilesSystems.Pl K, S w → Ql l), 0 < a → PolarisedDeformation.Fd K → 𝒢.n = 1 → (∀ g, 𝒢.ρ g = 1) →
  IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → (∀ s : ∀ w, S w, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J fun w => η w (s w)) →
  Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, ∀ g ∈ J w, ‖∑ s, m w s * η w s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k) →
  (∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun _ _ => 1) ≠ ⊥ →
    ∃ (X₀ : Finset 𝒟'.X) (D : Set G), D ⊆ Gal K ∧ (Gal K : Set G) ⊆ closure D ∧
      (∀ x' ∈ X₀, ∃ s : ∀ w, S w, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (s w)) ≠ ⊥) ∧
      CharpolyCoeffsNear k D (𝒟.r x) fun x' : X₀ => 𝒟'.r x'.1

section
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def W2C : Prop := ∀ (l n k : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (U U₀ : Set (Ideal Zb)) (wt : (K →+* ℂ) → Fin n → ℤ), 0 < k → AutomorphyLifting.E.Rg π →
  AutomorphyLifting.IsDefiniteUnitaryBaseField l n K → IsDominantConjSelfDualWeight wt → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r → IsSplitPlaceSetAwayFromEll l K U → IsSplitPlaceSetAwayFromEll l K U₀ → Disjoint U U₀ →
  (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc (l ^ (k + n)))) → (∀ P ∈ U₀, HasIwahoriFixedVector π P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → n ≤ GaloisComparison.qq K P ∧ l ^ k ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → P ∉ U₀ → (l : Zb) ∉ P → Sph π P) →
  ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep n (Ol l)), DeRhamReciprocity.Near k K r ρ ∧ ∀ j, IsRep (Gal K) (ρ j) ∧ DeRhamReciprocity.Cong K (ρ j) r ∧
    (Irr (Gal K) (gen (ρ j)) → ∃ π₃ : Cusp K (Fin n), IsUnitaryConjSelfDual π₃ ∧ π₃.Wt wt ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₃ ι (AutomorphyLifting.E.hf n) (ρ j) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ((P ∈ U ∨ (l : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧
        (P ∉ U → P ∉ U₀ → (l : Zb) ∉ P → Sph π₃ P))
def TowerWithPrescribedCompletions : Prop := ∀ (l n d : ℕ) (K N Y : Fld) (B B' : Finset ℕ), l.Prime → Fd K → FiniteDimensional ℚ N → DeRhamReciprocity.IsAvoidField K Y →
  Disjoint B B' → l ∈ B → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → Spl K P) →
  ∃ K', FieldTower₃ K K' ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField l n K' ∧ LinearlyDisjointFromGalois K K' Y ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K' P ∧ loc K' P ≤ Gal N ∧
      ∀ K'' : Fld, K' ≤ K'' → FiniteDimensional ℚ K'' → d ≤ GaloisComparison.qq K'' P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → loc K P ≤ Gal K'
def WtC : Prop := ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily l), Fd K → DworkFamily.IsRegularHodgeTate n μ →
  (∀ π : Cusp K (Fin n), (∀ j : Qb →+* Ql l, π.inf (rsC K (ι.toRingHom.comp j)) =
    (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ)) → π.IsRegularAlgebraic) ∧
  (AutomorphyLifting.X.IsConjugateSymmetricWeights K (AutomorphyLifting.E.hf n) μ → ∃ wt : (K →+* ℂ) → Fin n → ℤ, IsDominantConjSelfDualWeight wt ∧ ∀ π : Cusp K (Fin n), π.Wt wt →
    ∀ j : Qb →+* Ql l, π.inf (rsC K (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ))
end

def LocalTypeImplication : Prop := Four → RegularTameCharacterCombination
def LocalAtPImplication : Prop := Four → LocalCharacterCombination
def CongruenceModPowerImplication : Prop := AbsNear → TaylorWilesLevels.SplitDense → T.FormsFiniteFreeBaseChange → DefiniteGroupCongruence
def WeightChangeAssembly : Prop := UnitaryDatumOneExists → DefiniteGroupCongruence → CongruenceExtendsFromDenseSet → RegularTameCharacterCombination → LocalCharacterCombination → AutomorphyLifting.E.T.Out0 → PolarisedDeformation.K.Fl → PolarisedDeformation.K.Lo → AutomorphyLifting.E.At → SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector →
  SphericalHeckeEigenvalues₂.PrincipalSeriesOfType → SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree → BaseChangeAndInduction.Glob → W2C
def AuxiliaryTowerImplication : Prop := PolarisedDeformation.K.Fl → TowerWithPrescribedCompletions
def TowerWeightChangeAssembly : Prop := W2C → TowerWithPrescribedCompletions → WtC → PolarisedDeformation.K.Fl → PolarisedDeformation.K.Lo → PolarisedDeformation.K.Up → PolarisedDeformation.K.Kill → AutomorphyLifting.T.PotentiallyIwahoriLevel → AutomorphyLifting.T.BfF → AutomorphyLifting.E.At → DeRhamReciprocity.W2T
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W.TowerTransitivity
open PolarisedDeformation

theorem wOk_up {l : ℕ} [Fact l.Prime] {K K₁ : Fld} {f : ℤ} {ν : LocalLiftingRing.HodgeTateWeightFamily l} (hK : Fd K) (hK₁ : Fd K₁) (h : K ≤ K₁)
    (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights K f ν) : AutomorphyLifting.X.IsConjugateSymmetricWeights K₁ f ν := fun τ =>
  ⟨fun g hg => (hw τ).1 g (Gal_anti h hg), fun s hs sn =>
    (hw τ).2 s (Gal_anti (hu.totally_real_subfield_mono h) hs) fun m => sn (hu.cm_key hK hK₁ h ⟨hs, m⟩)⟩

theorem disj_trans {K₀ L₁ L₂ Y Y' : Fld} (h1 : LinearlyDisjointFromGalois K₀ L₁ Y) (h2 : LinearlyDisjointFromGalois L₁ L₂ Y') (hY : Y ≤ Y') :
    LinearlyDisjointFromGalois K₀ L₂ Y := fun g hg => by
  obtain ⟨h, hh, e⟩ := h1 g hg
  obtain ⟨h', hh', e'⟩ := h2 h hh
  refine ⟨h', hh', ?_⟩
  have : h'⁻¹ * g = (h'⁻¹ * h) * (h⁻¹ * g) := by group
  rw [this]
  exact mul_mem (Gal_anti hY e') e

theorem prime_ne {P : Ideal Zb} (hP : P.IsMaximal) {B : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpB : p ∉ B)
    (hoff : ¬ Off B P) (hpP : (p : Zb) ∈ P) : False := by
  apply hoff
  intro q hq qp qP
  exact hpB (AutomorphyLifting.PrescribedCompletionTower.prime_uniq hP qp hp qP hpP ▸ hq)

theorem dv_places_over_of_split {l : ℕ} [Fact l.Prime] {K : Fld} {B : Finset ℕ} (hl : l ∉ B)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl K P) :
    IsSplitPlaceSetAwayFromEll l K {P | P.IsMaximal ∧ ¬ Off B P} := by
  refine ⟨fun P hP => hP.1, fun P hP => hs P hP.1 hP.2, fun P hP h => prime_ne hP.1 Fact.out hl hP.2 h,
    ⟨B, fun P hP => hP.2⟩, fun P hP g _ => ⟨LocalLiftingRing.smul_max g hP.1, fun o => hP.2 fun q hq qp a => o q hq qp
      (mh1.nat_mem_smul.2 a)⟩⟩

theorem dv_of_tower {l : ℕ} [Fact l.Prime] {K K₁ : Fld} {U : Set (Ideal Zb)} (h : IsSplitPlaceSetAwayFromEll l K U) (t : FieldTower₃ K K₁) (hK₁ : Fd K₁) :
    IsSplitPlaceSetAwayFromEll l K₁ U :=
  ⟨h.max, fun P hP => ke.spl_of_tower t hK₁ (h.spl P hP), h.ne, h.fin, fun P hP g hg =>
    h.inv P hP g (Gal_anti (hu.totally_real_subfield_mono (hu.le_of_fieldTower₂ t)) hg)⟩

theorem near_mono {l n : ℕ} [Fact l.Prime] {J : Type} {k k' : ℕ} {K₁ K₂ : Fld} {r : Rep n (Ol l)}
    {ρ : J → Rep n (Ol l)} (h : DeRhamReciprocity.Near k' K₁ r ρ) (hk : k ≤ k') (hK : K₁ ≤ K₂) : DeRhamReciprocity.Near k K₂ r ρ := by
  intro Q hQ
  let i : Gal K₂ → Gal K₁ := fun g => ⟨g.1, Gal_anti hK g.2⟩
  have e : ∀ (f : Gal K₁ → Ol l), MvPolynomial.eval f (MvPolynomial.rename i Q) = MvPolynomial.eval (f ∘ i) Q :=
    fun f => MvPolynomial.eval_rename i f Q
  have := h (MvPolynomial.rename i Q) fun j => by rw [e]; exact hQ j
  rw [e] at this
  exact (pow_dvd_pow _ hk).trans this

theorem loc_trans {K₀ L₁ L₂ : Fld} {P : Ideal Zb} (h1 : loc K₀ P ≤ Gal L₁) (h2 : loc L₁ P ≤ Gal L₂) :
    loc K₀ P ≤ Gal L₂ := fun g hg => h2 ⟨hg.1, h1 hg⟩
end DeRhamReciprocity.W.TowerTransitivity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W
open PolarisedDeformation DeRhamReciprocity.W.TowerTransitivity

theorem strongWeightChange_of_potentiallyIwahoriLevel (hW2C : W2C) (hTow : TowerWithPrescribedCompletions) (hWt : WtC) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hUp : PolarisedDeformation.K.Up)
    (hKill : PolarisedDeformation.K.Kill) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hBfF : AutomorphyLifting.T.BfF) (hAt : AutomorphyLifting.E.At) : DeRhamReciprocity.StrongWeightChange := by
  intro p n k _ ι K₀ K Y _ π r μ ν B₀ U₀ hn hK₀ hK hgal htw hY hKY haut hirr hreg hwok hpB₀ hsplB₀ hU₀ hU₀i hsph
  classical
  have pp : p.Prime := Fact.out
  have hn0 : 0 < n := by omega
  set k' := max k 1 with hk'
  have hk'0 : 0 < k' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hun : π.Unitary := haut.conjSelfDual₂.1
  obtain ⟨-, Batt, hBatt⟩ := haut.att
  set B : Finset ℕ := insert p (Batt \ B₀) with hB
  have hBB₀ : Disjoint B B₀ := by
    rw [Finset.disjoint_left]
    intro q hq hq₀
    rcases Finset.mem_insert.1 hq with e | e
    · exact hpB₀ (e ▸ hq₀)
    · exact (Finset.mem_sdiff.1 e).2 hq₀
  obtain ⟨N₁, fN₁, hN₁⟩ := hIw n K π hn0 hK hun
  have fC : FiniteDimensional ℚ (cyc (p ^ (k' + n))) := fd_cyc (pow_pos pp.pos _)
  obtain ⟨L₁, hT1, hBf1, hD1, hB1, hB01⟩ := hTow p n (n + p ^ k') K₀ (N₁ ⊔ cyc (p ^ (k' + n))) Y B B₀ pp hK₀
    inferInstance hY hBB₀ (Finset.mem_insert_self _ _) hsplB₀
  have hL₁ : Fd L₁ := hBf1.fd
  have htw1 : FieldTower₃ K (K ⊔ L₁) := hFl.2.2.2.1 K₀ L₁ K hK₀ hT1 htw
  have htwL : FieldTower₃ L₁ (K ⊔ L₁) := sup_comm L₁ K ▸ hFl.2.2.2.1 K₀ K L₁ hK₀ htw hT1
  have hK₁ : Fd (K ⊔ L₁) := (ke.fieldTower_isUnramifiedCMField_and_le htw1 hK).1
  have : NumberField (K ⊔ L₁ : Fld) := PolarisedDeformation.hu.nf hK₁
  have le₁ : K ≤ K ⊔ L₁ := le_sup_left
  have hBfK₁ : AutomorphyLifting.IsDefiniteUnitaryBaseField p n (K ⊔ L₁) := (hBfF p n L₁ pp).1 _ hBf1 htwL
  have hAt0 := (hAt p n K ι π (AutomorphyLifting.E.hf n) r).2 hn0 hun haut.att
  obtain ⟨π₁, hu₁, hbc⟩ := hAt0.2.2.2.2.2.2 (K ⊔ L₁) htw1 (hirr _ le₁ inferInstance)
  have hUp1 := hUp n K (K ⊔ L₁) π π₁ hK htw1 hun hu₁ hbc
  have hatt₁ : AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf n) r := (hAt0.1 (K ⊔ L₁) π₁ le₁).1 hbc
  have hsp : ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π₁ P := fun P _ h => (hUp1.2.2.2.2.2.2 P).2.1 h
  have hover : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → ¬ Off B P → P ∈ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off (B.erase p) P} ∨ (p : Zb) ∈ P := by
    intro P hP h₀ hBP
    by_cases hpP : (p : Zb) ∈ P
    · exact .inr hpP
    · refine .inl ⟨hP, fun o => hBP fun q hq qp qP => ?_⟩
      have : q ≠ p := fun e => hpP (e ▸ qP)
      exact o q (Finset.mem_erase.2 ⟨this, hq⟩) qp qP
  have sphOff : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → Off B P → Sph π P := by
    intro P hP h₀ hBP
    refine (hBatt P hP fun q hq qp qP => ?_).1
    by_cases hq₀ : q ∈ B₀
    · exact h₀ q hq₀ qp qP
    · exact hBP q (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hq, hq₀⟩)) qp qP
  have splB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl (K ⊔ L₁) P := fun P hP h =>
    ke.spl_of_tower htwL hK₁ (hB1 P hP h).1
  have splB₀ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl (K ⊔ L₁) P := fun P hP h =>
    ke.spl_of_tower (htw.trans htw1) hK₁ (hsplB₀ P hP h)
  have hRg : AutomorphyLifting.E.Rg π₁ := by
    refine ⟨hn, hK₁, hUp1.2.1 haut.conjSelfDual₂, (hWt p n ι (K ⊔ L₁) μ hK₁ haut.reg).1 π₁ fun j => ?_, fun P hP => ?_⟩
    · rw [hUp1.2.2.1 (ι.toRingHom.comp j)]
      exact haut.inf j
    · by_cases h₀ : Off B₀ P
      · by_cases hBP : Off B P
        · exact .inr (hsp P hP (sphOff P hP h₀ hBP))
        · exact .inl (splB P hP hBP)
      · exact .inl (splB₀ P hP h₀)
  obtain ⟨wt, hwt, hwtinf⟩ := (hWt p n ι (K ⊔ L₁) ν hK₁ hreg).2 (wOk_up hK hK₁ le₁ hwok)
  set U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off (B.erase p) P} with hUdef
  have hUd : IsSplitPlaceSetAwayFromEll p (K ⊔ L₁) U := dv_places_over_of_split (by simp) fun P hP h => splB P hP fun o => h fun q hq => o q (Finset.mem_of_mem_erase hq)
  have hU₀d : IsSplitPlaceSetAwayFromEll p (K ⊔ L₁) U₀ := dv_of_tower hU₀ htw1 hK₁
  have hdisj : Disjoint U U₀ := by
    rw [Set.disjoint_left]
    intro P hPU hPU₀
    obtain ⟨q, hq, qp, qP⟩ : ∃ q ∈ B.erase p, q.Prime ∧ (q : Zb) ∈ P := by
      by_contra c; push_neg at c; exact hPU.2 fun q hq qp qP => c q hq qp qP
    obtain ⟨q₀, hq₀, qp₀, qP₀⟩ : ∃ q ∈ B₀, q.Prime ∧ (q : Zb) ∈ P := by
      by_contra c; push_neg at c; exact (hU₀i P hPU₀).1 fun q hq qp qP => c q hq qp qP
    have e := AutomorphyLifting.PrescribedCompletionTower.prime_uniq hPU.1 qp qp₀ qP qP₀
    exact Finset.disjoint_left.1 hBB₀ (Finset.mem_of_mem_erase hq) (e ▸ hq₀)
  have hUi : ∀ P ∈ U, HasIwahoriFixedVector π₁ P ∧ loc (K ⊔ L₁) P ≤ Gal (cyc (p ^ (k' + n))) := by
    intro P hP
    have hPB : ¬ Off B P := fun o => hP.2 fun q hq => o q (Finset.mem_of_mem_erase hq)
    have hl : loc (K ⊔ L₁) P ≤ Gal (N₁ ⊔ cyc (p ^ (k' + n))) :=
      (loc_mono le_sup_right).trans (hB1 P hP.1 hPB).2.1
    exact ⟨hN₁ (K ⊔ L₁) π₁ htw1 hu₁ hbc P hP.1 (hl.trans (Gal_anti le_sup_left)), hl.trans (Gal_anti le_sup_right)⟩
  have hU₀i' : ∀ P ∈ U₀, HasIwahoriFixedVector π₁ P := fun P hP => (hUp1.2.2.2.2.2.2 P).2.2.1 (hU₀i P hP).2
  have hl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → n ≤ GaloisComparison.qq (K ⊔ L₁) P ∧ p ^ k' ≤ GaloisComparison.qq (K ⊔ L₁) P := by
    intro P hP hpP
    have := (hB1 P hP fun o => o p (Finset.mem_insert_self _ _) pp hpP).2.2 (K ⊔ L₁) le_sup_right inferInstance
    omega
  have hout : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → P ∉ U₀ → (p : Zb) ∉ P → Sph π₁ P := by
    intro P hP hPU hPU₀ hpP
    by_cases h₀ : Off B₀ P
    · refine hsp P hP (sphOff P hP h₀ fun q hq qp qP => ?_)
      rcases Finset.mem_insert.1 hq with e | e
      · exact hpP (e ▸ qP)
      · exact hPU ⟨hP, fun o => o q (Finset.mem_erase.2 ⟨fun e' => hpP (e' ▸ qP), hq⟩) qp qP⟩
    · exact hsp P hP (hsph P hP h₀ hPU₀)
  obtain ⟨J, _, ρ, hnear, hρ⟩ := hW2C p n k' (K ⊔ L₁) ι π₁ r U U₀ wt hk'0 hRg hBfK₁ hwt hatt₁ hUd hU₀d hdisj hUi
    hU₀i' hl hout
  set Uk : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P} with hUk
  have key : ∀ j, ∃ Nj : Fld, FiniteDimensional ℚ Nj ∧ (Irr (Gal (K ⊔ L₁)) (gen (ρ j)) →
      ∃ π₃ : AutomorphicRepresentationsGL.Cusp (K ⊔ L₁ : Fld) (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π₃ ∧ π₃.Wt wt ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₃ ι (AutomorphyLifting.E.hf n) (ρ j) ∧
        (∀ P : Ideal Zb, P.IsMaximal → ((P ∈ U ∨ (p : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧
          (P ∉ U → P ∉ U₀ → (p : Zb) ∉ P → Sph π₃ P)) ∧
        ∀ (K' : Fld) [NumberField K'] (π' : AutomorphicRepresentationsGL.Cusp K' (Fin n)), FieldTower₃ (K ⊔ L₁) K' → π'.Unitary → IsWeakBaseChangeOf π₃ π' →
          ∀ P ∈ Uk, loc K' P ≤ Gal Nj → ((∃ X, IsUnlinkedPrincipalSeries π₃ P X) → Sph π' P)) := by
    intro j
    by_cases hi : Irr (Gal (K ⊔ L₁)) (gen (ρ j))
    · obtain ⟨π₃, c3, w3, a3, s3⟩ := (hρ j).2.2 hi
      obtain ⟨Nj, fNj, -, hNj⟩ := hKill n (K ⊔ L₁) π₃ Uk B hK₁ c3.1 fun P hP => hP.2
      exact ⟨Nj, fNj, fun _ => ⟨π₃, c3, w3, a3, s3, fun K' _ π' t u b P hP hl => (hNj K' π' t u b P hP hl).1⟩⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hi⟩
  choose Nj fNj hNj using key
  have fN' : FiniteDimensional ℚ (⨆ j, Nj j : Fld) := inferInstance
  have : FiniteDimensional ℚ Y := hY.fin
  have : FiniteDimensional ℚ L₁ := hL₁.1.fd
  obtain ⟨Y', fY', leY', nY'⟩ := CharactersWithLocalConditions.exists_normal (Y ⊔ L₁)
  have hAvY' : DeRhamReciprocity.IsAvoidField L₁ Y' := ⟨fY', le_sup_right.trans leY',
    ⟨inf_le_left.trans (le_sup_right.trans leY'), fun g _ h hh => nY' g h hh⟩⟩
  obtain ⟨L₂, hT2, hBf2, hD2, hB2, hB02⟩ := hTow p n (n + p ^ k') L₁ (⨆ j, Nj j) Y' B B₀ pp hL₁ fN' hAvY' hBB₀
    (Finset.mem_insert_self _ _) (fun P hP h => ke.spl_of_tower hT1 hL₁ (hsplB₀ P hP h))
  have hL₂ : Fd L₂ := hBf2.fd
  have le12 : L₁ ≤ L₂ := hu.le_of_fieldTower₂ hT2
  have htw2 : FieldTower₃ K (K ⊔ L₂) := hFl.2.2.2.1 K₀ L₂ K hK₀ (hT1.trans hT2) htw
  have hK₂ : Fd (K ⊔ L₂) := (ke.fieldTower_isUnramifiedCMField_and_le htw2 hK).1
  have : NumberField (K ⊔ L₂ : Fld) := PolarisedDeformation.hu.nf hK₂
  have eK : (K ⊔ L₁) ⊔ L₂ = K ⊔ L₂ := by rw [sup_assoc, sup_eq_right.2 le12]
  have htw12 : FieldTower₃ (K ⊔ L₁) (K ⊔ L₂) := eK ▸ hFl.2.2.2.1 L₁ L₂ (K ⊔ L₁) hL₁ hT2 htwL
  have le12' : K ⊔ L₁ ≤ K ⊔ L₂ := sup_le_sup_left le12 K
  refine ⟨L₂, inferInstance, hT1.trans hT2, hL₂, disj_trans hD1 hD2 (le_sup_left.trans leY'), htw2, hK₂,
    fun P hP h => loc_trans (hB01 P hP h) (hB02 P hP h), fun P hP h => (hBf2.ell P hP h).1, J, inferInstance, ρ, near_mono hnear (le_max_left _ _) le12',
    fun j => ⟨hu.isRep_mono (Gal_anti le12') (hρ j).1, fun g hg => (hρ j).2.1 g (Gal_anti le12' hg), fun hi => ?_⟩⟩
  have hi₁ : Irr (Gal (K ⊔ L₁)) (gen (ρ j)) := hu.irr_mono (Gal_anti le12') hi
  obtain ⟨π₃, c3, w3, a3, s3, k3⟩ := hNj j hi₁
  have hAt3 := (hAt p n (K ⊔ L₁) ι π₃ (AutomorphyLifting.E.hf n) (ρ j)).2 hn0 c3.1 a3
  obtain ⟨π', hu', hbc'⟩ := hAt3.2.2.2.2.2.2 (K ⊔ L₂) htw12 hi
  have hUp3 := hUp n (K ⊔ L₁) (K ⊔ L₂) π₃ π' hK₁ htw12 c3.1 hu' hbc'
  refine ⟨π', ⟨hUp3.2.1 c3, (hAt3.1 (K ⊔ L₂) π' le12').1 hbc', hreg, fun jj => ?_⟩, fun P hP hPU₀ => ?_⟩
  · rw [hUp3.2.2.1 (ι.toRingHom.comp jj)]
    exact hwtinf π₃ w3 jj
  · by_cases hPB : Off B P
    · have hpP : (p : Zb) ∉ P := fun h => hPB p (Finset.mem_insert_self _ _) pp h
      have hPU : P ∉ U := fun h => h.2 fun q hq => hPB q (Finset.mem_of_mem_erase hq)
      exact (hUp3.2.2.2.2.2.2 P).2.1 ((s3 P hP).2 hPU hPU₀ hpP)
    · have hin : P ∈ U ∨ (p : Zb) ∈ P := by
        by_cases hpP : (p : Zb) ∈ P
        · exact .inr hpP
        · refine .inl ⟨hP, fun o => hPB fun q hq qp qP => o q (Finset.mem_erase.2 ⟨fun e => hpP (e ▸ qP), hq⟩) qp qP⟩
      exact k3 (K ⊔ L₂) π' htw12 hu' hbc' P ⟨hP, hPB⟩
        ((loc_mono le_sup_right).trans ((hB2 P hP hPB).2.1.trans (Gal_anti (le_iSup Nj j)))) ((s3 P hP).1 hin)

theorem towerWeightChangeAssembly_holds : TowerWeightChangeAssembly := fun hW2C hTow hWt hFl hLo hUp hKill hIw hBfF hAt =>
  (strongWeightChange_of_potentiallyIwahoriLevel hW2C hTow hWt hFl hLo hUp hKill hIw hBfF hAt).w2t
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing MvPolynomial Filter Topology

noncomputable section
namespace DeRhamReciprocity.W
namespace UnitCoefficientExtension
variable {l n : ℕ} [Fact l.Prime]

def cf (H : Subgroup G) (x : Rep n (Ol l)) : H × ℕ → Ol l := fun v => (x v.1).val.charpoly.coeff v.2

theorem coeff_gen (x : Rep n (Ol l)) (g : G) (i : ℕ) :
    (((x g).val.charpoly.coeff i : Ol l) : Ql l) = (gen x g).val.charpoly.coeff i := by
  show _ = ((x g).val.map (algebraMap (Ol l) (Ql l))).charpoly.coeff i
  rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl

theorem coeff_red (x : Rep n (Ol l)) (g : G) (i : ℕ) :
    (red x g).val.charpoly.coeff i = residue (Ol l) ((x g).val.charpoly.coeff i) := by
  show ((x g).val.map (residue (Ol l))).charpoly.coeff i = _
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem cont_coeff (i : ℕ) : Continuous fun A : Matrix (Fin n) (Fin n) (Ql l) => A.charpoly.coeff i := by
  have : (fun A : Matrix (Fin n) (Fin n) (Ql l) => A.charpoly.coeff i) = fun A =>
      MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2) ((Matrix.charpoly.univ (Ql l) (Fin n)).coeff i) := by
    funext A
    have := Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (RingHom.id (Ql l)) (fun ij : Fin n × Fin n => A ij.1 ij.2) i
    rw [show Matrix.of (Function.curry fun ij : Fin n × Fin n => A ij.1 ij.2) = A from Matrix.ext fun _ _ => rfl] at this
    exact this.symm
  rw [this]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))

theorem cont {H : Subgroup G} {x : Rep n (Ol l)} (hx : IsRep H x) (i : ℕ) :
    ContinuousOn (fun g => (((x g).val.charpoly.coeff i : Ol l) : Ql l)) H := by
  simp only [coeff_gen]
  exact (cont_coeff i).comp_continuousOn hx.2

theorem dvd_of_le {x : Ol l} {m : ℕ} (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m) : (l : Ol l) ^ m ∣ x := by
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have y : (x : Ql l) / (l : Ql l) ^ m ∈ Ol l := UnitarySimilitudeShimura.Cl.mem_Ol.2 (by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ h (pow_nonneg (norm_nonneg _) m))
  refine ⟨⟨_, y⟩, Subtype.ext ?_⟩
  change (x : Ql l) = ((l : Ol l) : Ql l) ^ m * ((x : Ql l) / (l : Ql l) ^ m)
  rw [show ((l : Ol l) : Ql l) = (l : Ql l) by simp]
  field_simp

theorem dense {H : Subgroup G} {J : Type} [Fintype J] {D : Set G} {r : Rep n (Ol l)} {ρ : J → Rep n (Ol l)} {k : ℕ}
    (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D) (hr : IsRep H r) (hρ : ∀ j, IsRep H (ρ j)) (h : CharpolyCoeffsNear k D r ρ)
    (Q : MvPolynomial (H × ℕ) (Ol l)) (hQ : ∀ j, eval (cf H (ρ j)) Q = 0) : (l : Ol l) ^ k ∣ eval (cf H r) Q := by
  obtain ⟨δ, d0, hδ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound (fun v : D × ℕ => (r v.1).val.charpoly.coeff v.2)
    (fun j (v : D × ℕ) => (ρ j v.1).val.charpoly.coeff v.2) k h
  apply dvd_of_le
  have nb : ∀ g : H, (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  let P : G → ℕ → MvPolynomial (D × ℕ) (Ol l) := fun g i => if a : g ∈ D then X (⟨g, a⟩, i) else 0
  let F := Filter.pi fun g : H => 𝓝[D] (g : G)
  have key : ∀ x : Rep n (Ol l), IsRep H x → Tendsto (fun d : H → G =>
      ‖((eval (fun v : D × ℕ => (x v.1).val.charpoly.coeff v.2)
        (bind₁ (fun v : H × ℕ => P (d v.1) v.2) Q) : Ol l) : Ql l)‖) F (𝓝 ‖((eval (cf H x) Q : Ol l) : Ql l)‖) := by
    intro x hx
    simp only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind]
    refine (UnitarySimilitudeShimura.IdempotentLifting₂.tend (fun v => ?_) Q).norm
    have t := ((cont hx v.2 v.1 v.1.2).mono hD).tendsto
    refine Tendsto.comp (g := fun d => ((eval (fun v : D × ℕ => (x v.1).val.charpoly.coeff v.2) (P d v.2) : Ol l) : Ql l))
      ?_ (tendsto_eval_pi _ v.1)
    exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp [P, hd]) t
  refine le_of_tendsto (key r hr) ?_
  filter_upwards [eventually_all.2 fun j => (key _ (hρ j)).eventually_lt_const (by simpa [hQ j] using d0)] with d hd
  exact hδ _ hd

theorem trace_eq (n0 : 0 < n) (M : Matrix (Fin n) (Fin n) (Ol l)) : M.trace = -M.charpoly.coeff (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  simpa using Matrix.trace_eq_neg_charpoly_coeff M

theorem unit_of {L : Fld} {r ρ : Rep n (Ol l)} (a : ¬ DeRhamReciprocity.Cong L ρ r) :
    ∃ u : MvPolynomial (Gal L × ℕ) (Ol l), IsUnit (eval (cf (Gal L) r) u) ∧ eval (cf (Gal L) ρ) u = 0 := by
  unfold DeRhamReciprocity.Cong at a
  push Not at a
  obtain ⟨g, hg, a⟩ := a
  obtain ⟨i, hi⟩ : ∃ i, (red ρ g).val.charpoly.coeff i ≠ (red r g).val.charpoly.coeff i := by
    by_contra b
    push Not at b
    exact a (Polynomial.ext b)
  rw [coeff_red, coeff_red] at hi
  refine ⟨X (⟨g, hg⟩, i) - C ((ρ g).val.charpoly.coeff i), ?_, by simp [cf]⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  simp only [cf, map_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (Ne.symm hi)

theorem ext : CongruenceExtendsFromDenseSet := by
  intro l n k _ L J _ D r ρ n0 hD hc hr hρ h Q hQ
  let Q1 : MvPolynomial (Gal L × ℕ) (Ol l) := bind₁ (fun g => -X (g, n - 1)) Q
  have e1 : ∀ x : Rep n (Ol l), eval (cf (Gal L) x) Q1 = eval (fun g : Gal L => (x g).val.trace) Q := by
    intro x
    simp only [Q1, UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind]
    refine congrArg (fun f => eval f Q) (funext fun g => ?_)
    simp [cf, trace_eq n0]
  have hu : ∀ j, ∃ u : MvPolynomial (Gal L × ℕ) (Ol l), IsUnit (eval (cf (Gal L) r) u) ∧
      (¬ DeRhamReciprocity.Cong L (ρ j) r → eval (cf (Gal L) (ρ j)) u = 0) := by
    intro j
    by_cases a : DeRhamReciprocity.Cong L (ρ j) r
    · exact ⟨1, by simp, fun b => (b a).elim⟩
    · obtain ⟨u, u1, u2⟩ := unit_of a
      exact ⟨u, u1, fun _ => u2⟩
  choose u u1 u2 using hu
  have := dense hD hc hr hρ h ((∏ j, u j) * Q1) fun j => by
    by_cases a : DeRhamReciprocity.Cong L (ρ j) r
    · rw [map_mul, e1]
      exact mul_eq_zero_of_right _ (hQ ⟨j, a⟩)
    · rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (u2 j a), zero_mul]
  rw [map_mul, map_prod, e1] at this
  exact (IsUnit.dvd_mul_left (IsUnit.prod_univ_iff.2 u1)).1 this

end UnitCoefficientExtension
end DeRhamReciprocity.W
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W
namespace AntitoneWeight
open DecreasingMultisetSort
variable {l : ℕ} [Fact l.Prime]

def wOf (n : ℕ) (m : Multiset ℤ) (i : Fin n) : ℤ := nthLargest m i.val - ((n : ℤ) - 1 - i.val)

theorem anti {n : ℕ} {m : Multiset ℤ} (hm : m.Nodup) (hc : m.card = n) : Antitone (wOf n m) := by
  intro i i' hle
  have hle' : i.val ≤ i'.val := hle
  have := gap hm (i'.val - i.val) i.val (by have := i'.2; omega)
  rw [show i.val + (i'.val - i.val) = i'.val by omega] at this
  simp only [wOf]
  push_cast [hle'] at this ⊢
  omega

theorem inf_eq {n : ℕ} {m : Multiset ℤ} (hc : m.card = n) :
    (Finset.univ : Finset (Fin n)).val.map (fun i => -((wOf n m i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) =
      m.map (fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ)) := by
  conv_rhs => rw [← univ_map hc, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have h1 : 1 ≤ n := by have := i.2; omega
  simp only [wOf, AutomorphicRepresentationsGL.rhoB, AutomorphyLifting.E.hf, Function.comp_apply]
  push_cast [Nat.cast_sub h1]
  ring

theorem conj_eq {n : ℕ} {m : Multiset ℤ} (hc : m.card = n) (i : Fin n) :
    wOf n (m.map (AutomorphyLifting.E.hf n - ·)) i = -wOf n m i.rev := by
  have h1 : 1 ≤ n := by have := i.2; omega
  have e := srt_map_const_sub (AutomorphyLifting.E.hf n) (m := m) (i := i.val) (by rw [hc]; exact i.2)
  simp only [wOf, e, Fin.val_rev, hc, AutomorphyLifting.E.hf]
  have := i.2
  rw [show n - (i.val + 1) = n - 1 - i.val by omega]
  push_cast [Nat.cast_sub h1, Nat.cast_sub (show i.val ≤ n - 1 by omega)]
  ring

theorem ext_emb (ι : Ql l ≃+* ℂ) (K : Fld) (τ : K →+* ℂ) : ∃ j : Qb →+* Ql l, PolarisedDeformation.rsC K (ι.toRingHom.comp j) = τ := by
  let _ : Algebra K ℂ := τ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨ι.symm.toRingHom.comp φ.toRingHom, RingHom.ext fun x => ?_⟩
  simp only [PolarisedDeformation.rsC, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  exact φ.commutes x

theorem comp_of (j j' : Qb →+* Ql l) : ∃ s : G, j' = j.comp (s : Qb →+* Qb) := by
  let _ := j.toAlgebra
  exact ⟨j'.toRatAlgHom.restrictNormal' Qb,
    RingHom.ext fun x => (j'.toRatAlgHom.restrictNormal_commutes Qb x).symm⟩

theorem agree {ι : Ql l ≃+* ℂ} {K : Fld} {f : ℤ} {μ : HodgeTateWeightFamily l} (hW : AutomorphyLifting.X.IsConjugateSymmetricWeights K f μ) {j j' : Qb →+* Ql l}
    (h : PolarisedDeformation.rsC K (ι.toRingHom.comp j) = PolarisedDeformation.rsC K (ι.toRingHom.comp j')) : μ j = μ j' := by
  obtain ⟨s, rfl⟩ := comp_of j j'
  have hs : s ∈ Gal K := CharactersWithLocalConditions.mem_Gal.2 fun x hx => j.injective (by
    have := RingHom.congr_fun h ⟨x, hx⟩
    simp only [PolarisedDeformation.rsC, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
    exact (ι.injective this).symm)
  exact ((hW j).1 s hs).symm

theorem cc (φ : Qb →+* ℂ) : ∃ s : G, ∀ x, φ (s x) = starRingEnd ℂ (φ x) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra]; simp
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, fun x => c.restrictNormal_commutes Qb x⟩

theorem cc_mem {K : Fld} (hK : PolarisedDeformation.Fd K) {s : G} (h : PolarisedDeformation.GreenbergWilesCohomology.Conj s) : s ∈ Gal (PolarisedDeformation.kp K) ∧ s ∉ Gal K := by
  refine ⟨CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_, hK.1.cx s h⟩
  have := (IntermediateField.mem_inf.1 hx).2
  exact (IntermediateField.mem_fixedField_iff _ _).1 this s (Subgroup.subset_closure h)

end AntitoneWeight
end DeRhamReciprocity.W
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.W
namespace WeightConstruction
open AntitoneWeight

theorem wt : WtC := by
  intro l n _ ι K _ μ hK hR
  choose jOf hjOf using fun τ : K →+* ℂ => ext_emb ι K τ
  let a : (K →+* ℂ) → Fin n → ℤ := fun τ => wOf n (μ (jOf τ))
  have hWt : ∀ π : Cusp K (Fin n), (∀ j : Qb →+* Ql l, π.inf (PolarisedDeformation.rsC K (ι.toRingHom.comp j)) =
      (μ j).map fun x : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (x : ℂ)) → π.Wt a := by
    intro π h τ
    refine ⟨anti (hR _).1 (hR _).2, ?_⟩
    have e := h (jOf τ)
    rw [hjOf τ] at e
    rw [e]
    exact (inf_eq (hR _).2).symm
  refine ⟨fun π h => ⟨a, hWt π h⟩, fun hW => ⟨a, ?_, ?_⟩⟩
  · intro τ
    refine ⟨anti (hR _).1 (hR _).2, fun i => ?_⟩
    obtain ⟨s, hs⟩ := cc (ι.toRingHom.comp (jOf τ))
    obtain ⟨h1, h2⟩ := cc_mem hK ⟨_, hs⟩
    have e1 : μ ((jOf τ).comp (s : Qb →+* Qb)) = (μ (jOf τ)).map (AutomorphyLifting.E.hf n - ·) := (hW (jOf τ)).2 s h1 h2
    have e2 : μ (jOf (NumberField.ComplexEmbedding.conjugate τ)) = μ ((jOf τ).comp (s : Qb →+* Qb)) :=
      agree hW (by
        rw [hjOf]
        refine RingHom.ext fun x => ?_
        have h3 := hs (x : Qb)
        have h4 := RingHom.congr_fun (hjOf τ) x
        simp only [PolarisedDeformation.rsC, RingHom.comp_apply] at h3 h4 ⊢
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← h4]
        exact h3.symm)
    show wOf n (μ (jOf _)) i = -wOf n (μ (jOf τ)) i.rev
    rw [e2, e1, conj_eq (hR _).2]
  · intro π hπ j
    rw [(hπ (PolarisedDeformation.rsC K (ι.toRingHom.comp j))).2, inf_eq (hR _).2, agree hW (hjOf _)]

end WeightConstruction
end DeRhamReciprocity.W
end
end
section

namespace DeRhamReciprocity.W

theorem extC_holds : CongruenceExtendsFromDenseSet := UnitCoefficientExtension.ext

theorem wtC_holds : WtC := WeightConstruction.wt

end DeRhamReciprocity.W

end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.W
namespace FourierOrthogonality
open AutomorphyLiftingStatement

variable {l : ℕ} [Fact l.Prime] {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

theorem orth (ψ : A → B → Ql l) (hA : ∀ a a' b, ψ (a + a') b = ψ a b * ψ a' b)
    (hnd : ∀ b, b ≠ 0 → ∃ a, ψ a b ≠ 1) (c : B) (hc : c ≠ 0) : ∑ a, ψ a c = 0 := by
  obtain ⟨a0, ha0⟩ := hnd c hc
  have key : ψ a0 c * ∑ a, ψ a c = ∑ a, ψ a c := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft a0) _ _ (fun a => by simp [Equiv.coe_addLeft, hA])
  have h1 : (ψ a0 c - 1) * ∑ a, ψ a c = 0 := by rw [sub_mul, key, one_mul, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h) ha0
  · exact h

theorem orth' (ψ : A → B → Ql l) (h0 : ∀ a, ψ a 0 = 1) (hA : ∀ a a' b, ψ (a + a') b = ψ a b * ψ a' b)
    (hnd : ∀ b, b ≠ 0 → ∃ a, ψ a b ≠ 1) (c : B) :
    ∑ a, ψ a c = if c = 0 then (Fintype.card A : Ql l) else 0 := by
  split_ifs with hc
  · subst hc; simp [h0]
  · exact orth ψ hA hnd c hc

def coef (ψ : A → B → Ql l) (F : B → Ql l) (a : A) : Ql l :=
  (Fintype.card A : Ql l)⁻¹ * ∑ y, F y * ψ a (-y)

theorem inv_fourier (ψ : A → B → Ql l) (h0 : ∀ a, ψ a 0 = 1)
    (hB : ∀ a b b', ψ a (b + b') = ψ a b * ψ a b') (hA : ∀ a a' b, ψ (a + a') b = ψ a b * ψ a' b)
    (hnd : ∀ b, b ≠ 0 → ∃ a, ψ a b ≠ 1) (F : B → Ql l) (b : B) :
    ∑ a, coef ψ F a * ψ a b = F b := by
  have hc : (Fintype.card A : Ql l) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := A)).ne'
  have e1 : ∀ a, coef ψ F a * ψ a b =
      ∑ y, (Fintype.card A : Ql l)⁻¹ * F y * ψ a (b - y) := by
    intro a
    simp only [coef, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, hB]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ y, ∑ a, (Fintype.card A : Ql l)⁻¹ * F y * ψ a (b - y) = if b = y then F b else 0 := by
    intro y
    rw [← Finset.mul_sum, orth' ψ h0 hA hnd]
    by_cases hy : b = y
    · subst hy; simp only [sub_self, if_true]; rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
    · simp [hy, sub_eq_zero]
  simp only [e2, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem coef_zero (ψ : A → B → Ql l) (hB : ∀ a b b', ψ a (b + b') = ψ a b * ψ a b')
    (h0 : ∀ a, ψ a 0 = 1) (H : AddSubgroup B) (F : B → Ql l)
    (hF : ∀ y, ∑ h : H, F (y + h) = 0) (a : A) (ha : ∀ h ∈ H, ψ a h = 1) : coef ψ F a = 0 := by
  have hneg : ∀ y, ψ a (-y) * ψ a y = 1 := fun y => by rw [← hB, neg_add_cancel, h0]
  have sh : ∀ h : H, ∑ y, F y * ψ a (-y) = ∑ y, F (y + h) * ψ a (-y) := by
    intro h
    refine (Fintype.sum_equiv (Equiv.addRight (h : B)) _ _ (fun y => ?_)).symm
    have hh : ψ a (-(h : B)) = 1 := ha _ (H.neg_mem h.2)
    simp [Equiv.coe_addRight, hB, hh]
  have hcH : (Fintype.card H : Ql l) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := H)).ne'
  have : (Fintype.card H : Ql l) * ∑ y, F y * ψ a (-y) = 0 := by
    calc (Fintype.card H : Ql l) * ∑ y, F y * ψ a (-y)
        = ∑ h : H, ∑ y, F (y + h) * ψ a (-y) := by
          rw [← Finset.sum_congr rfl (fun h _ => sh h)]; simp
      _ = ∑ y, (∑ h : H, F (y + h)) * ψ a (-y) := by
          rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ = 0 := by simp [hF]
  have : ∑ y, F y * ψ a (-y) = 0 := (mul_eq_zero.mp this).resolve_left hcH
  simp [coef, this]

def rep (H : AddSubgroup B) (y : B) : B := (QuotientAddGroup.mk y : B ⧸ H).out

def fT (H : AddSubgroup B) (y : B) : Ql l := 1 - (Fintype.card H : Ql l) * if y = rep H y then 1 else 0

theorem rep_add (H : AddSubgroup B) (y : B) (h : H) : rep H (y + h) = rep H y := by
  simp only [rep, QuotientAddGroup.mk_add_of_mem y h.2]

theorem rep_mem (H : AddSubgroup B) (y : B) : -y + rep H y ∈ H := by
  have : (QuotientAddGroup.mk (rep H y) : B ⧸ H) = QuotientAddGroup.mk y := by
    simp only [rep, QuotientAddGroup.out_eq']
  exact QuotientAddGroup.eq.mp this.symm

theorem cosum (H : AddSubgroup B) (y : B) : ∑ h : H, fT (l := l) H (y + h) = 0 := by
  have e : ∀ h : H, (if y + (h : B) = rep H (y + h) then (1 : Ql l) else 0) =
      if h = ⟨-y + rep H y, rep_mem H y⟩ then 1 else 0 := by
    intro h
    rw [rep_add]
    congr 1
    apply propext
    rw [Subtype.ext_iff]
    constructor
    · intro h1; simp only; rw [← h1]; abel
    · intro h1; simp only at h1; rw [h1]; abel
  simp only [fT, e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Finset.mul_sum, Fintype.sum_ite_eq', mul_one, sub_self]

theorem four_aux : Four := by
  intro l _ A B _ _ _ _ ψ H h0 h0' hB hA hnd
  refine ⟨coef ψ (fT H), fun a ha => ?_, fun b => ?_⟩
  · by_contra hc
    push_neg at hc
    exact ha (coef_zero ψ hB h0 H _ (cosum H) a hc)
  · rw [inv_fourier ψ h0 hB hA hnd, fT, Nat.card_eq_fintype_card]
    rw [sub_sub_cancel_left, norm_neg, norm_mul]
    have : ‖(if b = rep H b then (1 : Ql l) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact mul_le_of_le_one_right (norm_nonneg _) this

end FourierOrthogonality
end DeRhamReciprocity.W
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace SupremumAttained
open DoubleCosetTransversal DoubleCosetSumTerms UltrametricSumBound

theorem mem_Ol_iff_norm_le_one₃ {l : ℕ} [Fact l.Prime] (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem unit_norm {l : ℕ} [Fact l.Prime] (N : ℕ) (h : IsUnit ((N : ℕ) : Ol l)) : 1 ≤ ‖(N : Ql l)‖ := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  have hb' : (N : Ql l) * (b : Ql l) = 1 := by
    have := congrArg Subtype.val hb; simpa using this
  have hbn : ‖(b : Ql l)‖ ≤ 1 := (mem_Ol_iff_norm_le_one₃ _).mp b.2
  have : ‖(N : Ql l)‖ * ‖(b : Ql l)‖ = 1 := by rw [← norm_mul, hb', norm_one]
  nlinarith [norm_nonneg (N : Ql l), norm_nonneg (b : Ql l)]

variable {Γ : Type} [Group Γ] (Δ U : Subgroup Γ) {K : Type} [NormedField K] [IsUltrametricDist K]
  {I : Type} [Fintype I] [DecidableEq I]

theorem exists_norm_max_of_mem_Fm (X : Finset Γ) (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u)
    (τ : Γ → Matrix I I K) (hτ : ∀ u ∈ U, ∀ i j, ‖τ u i j‖ ≤ 1) (f : Γ → I → K) (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)
    (hf0 : f ≠ 0) : ∃ x0 i0, f x0 i0 ≠ 0 ∧ ∀ x j, ‖f x j‖ ≤ ‖f x0 i0‖ := by
  obtain ⟨x1, i1, h1⟩ : ∃ x1 i1, f x1 i1 ≠ 0 := by
    by_contra hc; push_neg at hc; exact hf0 (funext fun x => funext fun i => hc x i)
  obtain ⟨δ1, -, y1, hy1, -, -, -⟩ := hX x1
  have hne : (X ×ˢ (Finset.univ : Finset I)).Nonempty := ⟨(y1, i1), by simp [hy1]⟩
  obtain ⟨p, hp, hmax⟩ := (X ×ˢ (Finset.univ : Finset I)).exists_max_image (fun p => ‖f p.1 p.2‖) hne
  have bound : ∀ x j, ‖f x j‖ ≤ ‖f p.1 p.2‖ := by
    intro x j
    obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX x
    have e : f (δ * y * u) = τ u⁻¹ *ᵥ f y := by
      rw [mul_assoc, hf.1 δ hδ (y * u), ← hf.2 u⁻¹ (U.inv_mem hu) (y * u), mul_inv_cancel_right]
    rw [e]
    simpa using mulVec_le (τ u⁻¹) (f y) zero_le_one (norm_nonneg _) (hτ _ (U.inv_mem hu))
      (fun j' => hmax (y, j') (by simp [hy])) j
  refine ⟨p.1, p.2, fun h0 => ?_, bound⟩
  have := bound x1 i1
  rw [h0, norm_zero] at this
  exact h1 (norm_le_zero_iff.mp this)

end SupremumAttained
end DeRhamReciprocity.W
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace AbstractNearness
open DoubleCosetTransversal DoubleCosetSumTerms DoubleCosetSumEstimate SupremumAttained UltrametricSumBound

theorem absNear_aux : AbsNear := by
  intro l k _ Γ _ Δ U I I' _ _ _ _ _ τ τ' S _ η m _ hτ'R hSm hτ hη hm f hf hf0 a c ha hac ha0
  set ε : ℝ := ‖(l : Ql l)‖ ^ k
  have hε0 : 0 ≤ ε := pow_nonneg (norm_nonneg _) _
  have hε1 : ε ≤ 1 := pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hτ1 : ∀ u ∈ U, ∀ i j, ‖τ u i j‖ ≤ 1 := fun u hu => entry_le_one (τ u) hε1 (hτ u hu).1
  obtain ⟨X, hX⟩ := hSm.1
  obtain ⟨x0, i0, hx0, hmax⟩ := exists_norm_max_of_mem_Fm Δ U X hX τ hτ1 f hf hf0
  set d : Ql l := (f x0 i0)⁻¹
  set f' : Γ → I → Ql l := d • f
  have hf' : f' ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ := Submodule.smul_mem _ d hf
  have hf'1 : ∀ x j, ‖f' x j‖ ≤ 1 := by
    intro x j
    simp only [f', d, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    have hp : 0 < ‖f x0 i0‖ := norm_pos_iff.mpr hx0
    rw [inv_mul_le_iff₀ hp, mul_one]; exact hmax x j
  obtain ⟨e0⟩ := (inferInstance : Nonempty I')
  have hfin : ∀ x, (tS Δ U x (rep Δ U x)).Finite := by
    intro x
    obtain ⟨δ0, hδ0, u0, hu0, hy⟩ := rep_spec Δ U x
    haveI : Finite (stab Δ U (rep Δ U x)) := (hSm.2 (rep Δ U x)⁻¹).2
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (tEquiv Δ U x _ δ0 u0 hδ0 hu0 hy).symm)
  have hcard : ∀ x, 1 ≤ ‖((tF Δ U hfin x).card : Ql l)‖ := by
    intro x
    obtain ⟨δ0, hδ0, u0, hu0, hy⟩ := rep_spec Δ U x
    have : (tF Δ U hfin x).card = Nat.card (stab Δ U (rep Δ U x)) := by
      rw [tF, ← Set.ncard_eq_toFinset_card _ (hfin x), ← Nat.card_coe_set_eq]
      exact Nat.card_congr (tEquiv Δ U x _ δ0 u0 hδ0 hu0 hy)
    rw [this]
    exact unit_norm _ (hSm.2 (rep Δ U x)⁻¹).1
  set F : S → Γ → I' → Ql l := fun s => fS Δ U hfin (η s) τ' f' i0 e0
  have hF : ∀ s, F s ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => η s g • τ' g) := fun s =>
    fS_mem Δ U hfin (η s) τ' f' i0 e0 (hη s).2 hτ'R
  have hG : ∀ x i, ‖(∑ s, m s • F s x) i - (Pi.single e0 (f' x i0) : I' → Ql l) i‖ ≤ ε :=
    fun x i => est Δ U hfin hcard τ τ' f' hf' hf'1 hε0 hε1 hτ η m hm i0 e0 x i
  have h1 : c = ∑ g ∈ a.support, a g * f' (x0 * g) i0 := by
    have := congrFun (hac x0) i0
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [f', d, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ g ∈ a.support, a g * ((f x0 i0)⁻¹ * f (x0 * g) i0)) =
      (f x0 i0)⁻¹ * ∑ g ∈ a.support, a g * f (x0 * g) i0 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring), this]
    field_simp
  have h2 : ∑ g ∈ a.support, a g * (∑ s, m s • F s (x0 * g)) e0 = 0 := by
    have : ∀ s, ∑ g ∈ a.support, a g * F s (x0 * g) e0 = 0 := by
      intro s
      have := congrFun (ha0 s (F s) (hF s) x0) e0
      simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    calc ∑ g ∈ a.support, a g * (m s * F s (x0 * g) e0)
        = m s * ∑ g ∈ a.support, a g * F s (x0 * g) e0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
      _ = 0 := by rw [this s, mul_zero]
  have h3 : c = ∑ g ∈ a.support, a g * ((Pi.single e0 (f' (x0 * g) i0) : I' → Ql l) e0 -
      (∑ s, m s • F s (x0 * g)) e0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero, Pi.single_eq_same]
    exact h1
  rw [h3]
  refine sum_le _ _ hε0 fun g _ => ?_
  rw [norm_mul]
  have := hG (x0 * g) e0
  rw [← norm_neg, neg_sub] at this
  calc ‖a g‖ * _ ≤ 1 * ε := mul_le_mul (ha g) this (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

end AbstractNearness
end DeRhamReciprocity.W
end
end
section

namespace DeRhamReciprocity.W

theorem absNear_holds : AbsNear := AbstractNearness.absNear_aux

theorem four_holds : Four := FourierOrthogonality.four_aux

end DeRhamReciprocity.W

end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace AdditiveCharacterSum
variable {l : ℕ} [Fact l.Prime]

def ex (ζ : Ql l) (M : ℕ) (c : ZMod M) : Ql l := ζ ^ c.val

theorem ex_add {ζ : Ql l} {M : ℕ} [NeZero M] (hζ : IsPrimitiveRoot ζ M) (c c' : ZMod M) :
    ex ζ M (c + c') = ex ζ M c * ex ζ M c' := by
  simp only [ex]
  rw [ZMod.val_add, ← pow_add, pow_eq_pow_mod (c.val + c'.val) hζ.pow_eq_one]

theorem ex_zero (ζ : Ql l) (M : ℕ) [NeZero M] : ex ζ M 0 = 1 := by simp [ex]

theorem ex_eq_one {ζ : Ql l} {M : ℕ} [NeZero M] (hζ : IsPrimitiveRoot ζ M) (c : ZMod M) :
    ex ζ M c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have h1 := (hζ.pow_eq_one_iff_dvd _).1 h
    exact (ZMod.val_eq_zero c).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt c))
  · rintro rfl; exact ex_zero ζ M

theorem ex_ne_zero {ζ : Ql l} {M : ℕ} [NeZero M] (hζ : IsPrimitiveRoot ζ M) (c : ZMod M) :
    ex ζ M c ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne M))

theorem ex_inj {ζ : Ql l} {M : ℕ} [NeZero M] (hζ : IsPrimitiveRoot ζ M) {c c' : ZMod M}
    (h : ex ζ M c = ex ζ M c') : c = c' := by
  have h2 : ex ζ M (c - c') * ex ζ M c' = 1 * ex ζ M c' := by
    rw [← ex_add hζ, sub_add_cancel, h, one_mul]
  have h3 := mul_right_cancel₀ (ex_ne_zero hζ c') h2
  exact sub_eq_zero.1 ((ex_eq_one hζ _).1 h3)

theorem ex_pow {ζ : Ql l} {M : ℕ} (hζ : IsPrimitiveRoot ζ M) (c : ZMod M) : ex ζ M c ^ M = 1 := by
  simp only [ex]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem ex_sum {ζ : Ql l} {M : ℕ} [NeZero M] (hζ : IsPrimitiveRoot ζ M) {ι : Type} (t : Finset ι)
    (f : ι → ZMod M) : ex ζ M (∑ i ∈ t, f i) = ∏ i ∈ t, ex ζ M (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add hζ, ih]

theorem key {M n d : ℕ} (s : ZMod M) (hM : ∃ N, M = l ^ N) (hd0 : 0 < d) (hdn : d < n)
    (h : s * (d : ZMod M) = 0) : s * ((l ^ n : ℕ) : ZMod M) = 0 := by
  obtain ⟨N, rfl⟩ := hM
  have hp : l.Prime := Fact.out
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' l hp.one_lt.ne'
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero l)
  have he : e < n := by
    have h1 : l ^ e ≤ l ^ e * u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    have h2 : n < l ^ n := Nat.lt_pow_self hp.one_lt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 (by omega)
  have hcop : u.Coprime (l ^ N) :=
    (Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)).symm
  have hunit : IsUnit (u : ZMod (l ^ N)) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  have h2 : s * ((l ^ e : ℕ) : ZMod (l ^ N)) = 0 := by
    rw [Nat.cast_mul, ← mul_assoc] at h
    exact (hunit.mul_left_eq_zero).1 h
  have h3 : l ^ n = l ^ e * l ^ (n - e) := by rw [← pow_add]; congr 1; omega
  rw [h3, Nat.cast_mul, ← mul_assoc, h2, zero_mul]

end AdditiveCharacterSum
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace LocalTypeCardinality
open AdditiveCharacterSum

theorem card_H (l n k : ℕ) [Fact l.Prime] :
    ‖((Nat.card (AddSubgroup.zmultiples ((l ^ n : ℕ) : ZMod (l ^ (k + n)))) : ℕ) : Ql l)‖ =
      ‖(l : Ql l)‖ ^ k := by
  have hp : l.Prime := Fact.out
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow l (by omega)), Nat.pow_div (by omega) hp.pos,
    Nat.add_sub_cancel, Nat.cast_pow, norm_pow]

theorem regularTameCharacterCombination_of_four (hF : Four) : RegularTameCharacterCombination := by
  intro l n k _ K _ w hdiv
  have hp : l.Prime := Fact.out
  have hl : 0 < l ^ (k + n) := pow_pos hp.pos _
  have : NeZero (l ^ (k + n)) := ⟨hl.ne'⟩
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog K w (l ^ (k + n)) hl hdiv
  have : NeZero ((l ^ (k + n) : ℕ) : Ql l) := ⟨by exact_mod_cast hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ (k + n))
  obtain ⟨m, hm, hsum⟩ := hF l (ZMod (l ^ (k + n))) (ZMod (l ^ (k + n)))
    (fun a b => ex ζ _ (a * b)) (AddSubgroup.zmultiples ((l ^ n : ℕ) : ZMod (l ^ (k + n))))
    (fun a => by simp [ex_zero]) (fun b => by simp [ex_zero])
    (fun a b b' => by simp only [mul_add, ex_add hζ])
    (fun a a' b => by simp only [add_mul, ex_add hζ])
    (fun b hb => ⟨1, by rwa [one_mul, Ne, ex_eq_one hζ]⟩)
  rw [card_H] at hsum
  have hmS : ∀ s, m s ≠ 0 → s * ((l ^ n : ℕ) : ZMod (l ^ (k + n))) ≠ 0 := by
    intro s hs h0
    obtain ⟨h, hh, hne⟩ := hm s hs
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hh
    apply hne
    rw [mul_smul_comm, h0, zsmul_zero, ex_zero]
  have hdist : ∀ s, m s ≠ 0 → ∀ a b : ℕ, a < b → b < n →
      s * (a : ZMod (l ^ (k + n))) ≠ s * (b : ZMod (l ^ (k + n))) := by
    intro s hs a b hab hbn heq
    apply hmS s hs
    refine key s ⟨k + n, rfl⟩ (d := b - a) (by omega) (by omega) ?_
    rw [Nat.cast_sub hab.le, mul_sub, heq, sub_self]
  refine ⟨{s : ZMod (l ^ (k + n)) // m s ≠ 0}, inferInstance,
    fun s i y => ex ζ _ (s.1 * (i.val : ZMod (l ^ (k + n))) * lg y), fun s => m s.1,
    fun s => ⟨fun j => ⟨?_, ?_, ?_⟩, fun j y _ => ?_, fun i j hij => ?_⟩, ?_⟩
  · have : lg 1 = 0 := hone 1 (by simp)
    simp [this, ex_zero]
  · intro x y hx hy
    simp only [hadd x y hx hy, mul_add, ex_add hζ]
  · intro x hx
    simp [hone x hx, ex_zero]
  · exact TameTaylorWilesSystems.RootOfUnityCharacter₂.close_one (N := k + n) (ex_pow hζ _)
  · obtain ⟨y, hy, hy1⟩ := hsurj 1
    refine ⟨y, hy, fun h => ?_⟩
    have h2 := ex_inj hζ h
    simp only [hy1, mul_one] at h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h3 | h3
    · exact hdist s.1 s.2 _ _ h3 j.2 h2
    · exact hdist s.1 s.2 _ _ h3 i.2 h2.symm
  · intro g _
    set b : ZMod (l ^ (k + n)) := ∑ j : Fin n, (j.val : ZMod (l ^ (k + n))) *
      lg (TameTaylorWilesSystems.blockDet w (fun i : Fin n => i.val) j g) with hb
    have hch : ∀ s : {s : ZMod (l ^ (k + n)) // m s ≠ 0}, TameTaylorWilesSystems.chB w (fun i : Fin n => i.val)
        (fun (i : Fin n) y => ex ζ _ (s.1 * (i.val : ZMod (l ^ (k + n))) * lg y)) g = ex ζ _ (s.1 * b) := by
      intro s
      simp only [TameTaylorWilesSystems.chB]
      rw [← ex_sum hζ, hb, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hch]
    have hS : ∑ s : {s : ZMod (l ^ (k + n)) // m s ≠ 0}, m s.1 * ex ζ _ (s.1 * b) =
        ∑ a, m a * ex ζ _ (a * b) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun a => m a ≠ 0) (by simp)
        (fun a => m a * ex ζ _ (a * b)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · simp only [ne_eq, not_not] at h; simp [h]
    rw [hS]
    exact hsum b

end LocalTypeCardinality
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace SocleCardinality
variable {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K)

theorem norm_le_iff (y : 𝓞 K) (j : ℕ) :
    ‖AdelicSymplecticBasics.toV w (y : K)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ j ↔ y ∈ w.asIdeal ^ j := by
  rw [← w.intValuation_le_pow_iff_mem]
  have hv : Valued.v (AdelicSymplecticBasics.toV w (y : K)) = w.intValuation y := by
    simp only [AdelicSymplecticBasics.toV]
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := K) w (y : K)
  by_cases hy : AdelicSymplecticBasics.toV w (y : K) = 0
  · have h0 : w.intValuation y = 0 := by rw [← hv, hy, map_zero]
    rw [hy, h0, norm_zero]
    exact ⟨fun _ => zero_le, fun _ => pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _⟩
  · have hx : Valued.v (AdelicSymplecticBasics.toV w (y : K)) ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    obtain ⟨e, he⟩ : ∃ e : ℤ, Valued.v (AdelicSymplecticBasics.toV w (y : K)) = WithZero.exp e :=
      ⟨_, (WithZero.exp_log hx).symm⟩
    rw [SymplecticTransfer.norm_of_val w he, ← hv, he, WithZero.exp_le_exp, inv_pow, ← zpow_natCast, ← zpow_neg,
      zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)]

theorem card_map_ideal_pow_pred_eq_absNorm (c : ℕ) (hc : 0 < c) :
    Nat.card (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1))) =
      Ideal.absNorm w.asIdeal := by
  have hle : w.asIdeal ^ c ≤ w.asIdeal ^ (c - 1) := Ideal.pow_le_pow_right (by omega)
  have h1 := Submodule.card_eq_card_quotient_mul_card
    (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1)))
  rw [Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hle).toEquiv] at h1
  have h2 : ∀ j, Nat.card (𝓞 K ⧸ w.asIdeal ^ j) = Ideal.absNorm w.asIdeal ^ j := fun j => by
    rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [h2, h2] at h1
  have hq : 0 < Ideal.absNorm w.asIdeal ^ (c - 1) :=
    pow_pos (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) _
  have h3 : Ideal.absNorm w.asIdeal ^ c = Ideal.absNorm w.asIdeal * Ideal.absNorm w.asIdeal ^ (c - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h3] at h1
  exact (Nat.eq_of_mul_eq_mul_right hq h1).symm

theorem norm_q {l k : ℕ} [Fact l.Prime] (hl : (l : 𝓞 K) ∈ w.asIdeal)
    (hk : l ^ k ≤ Ideal.absNorm w.asIdeal) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
  have hp : l.Prime := Fact.out
  have hd : Ideal.absNorm w.asIdeal ∣ l ^ Module.finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 hl : Ideal.span {(l : 𝓞 K)} ≤ w.asIdeal)
    rw [Ideal.absNorm_span_singleton] at h1
    have h2 : (l : 𝓞 K) = algebraMap ℤ (𝓞 K) (l : ℤ) := by simp
    rw [h2, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 hd
  rw [hf] at hk ⊢
  have hkf : k ≤ f := (Nat.pow_le_pow_iff_right hp.one_lt).1 hk
  rw [Nat.cast_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _) hkf

end SocleCardinality
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace LocalPairingDefinition
variable {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) (c : ℕ)

def lift (a : 𝓞 K ⧸ w.asIdeal ^ c) : TameTaylorWilesSystems.Fv w := AdelicSymplecticBasics.toV w ((Quotient.out a : 𝓞 K) : K)

def pair {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ)
    (a b : 𝓞 K ⧸ w.asIdeal ^ c) : Ql l :=
  ι.symm (ψ (lift w c a * lift w c b * (TameTaylorWilesSystems.A2.pw w c)⁻¹))

theorem psi_small (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ) (ht : ∀ x : TameTaylorWilesSystems.Fv w, ‖x‖ ≤ 1 → ψ x = 1) (x : TameTaylorWilesSystems.Fv w)
    (hx : ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c) : ψ (x * (TameTaylorWilesSystems.A2.pw w c)⁻¹) = 1 := by
  apply ht
  have hne : (SymplecticTransfer.qv w)⁻¹ ^ c ≠ 0 := pow_ne_zero _ (inv_ne_zero (SymplecticTransfer.residueCard_pos₃ w).ne')
  rw [norm_mul, norm_inv, TameTaylorWilesSystems.A2.norm_uniformiserPow]
  calc ‖x‖ * ((SymplecticTransfer.qv w)⁻¹ ^ c)⁻¹ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c * ((SymplecticTransfer.qv w)⁻¹ ^ c)⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _))
    _ = 1 := mul_inv_cancel₀ hne

theorem psi_congr (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ) (ht : ∀ x : TameTaylorWilesSystems.Fv w, ‖x‖ ≤ 1 → ψ x = 1) (u v : TameTaylorWilesSystems.Fv w)
    (h : ‖u - v‖ ≤ 1) : ψ u = ψ v := by
  have e : u = (u - v) + v := by ring
  rw [e, AddChar.map_add_eq_mul, ht _ h, one_mul]

theorem out_eq (a : 𝓞 K ⧸ w.asIdeal ^ c) (x : 𝓞 K) (hx : Ideal.Quotient.mk _ x = a) :
    ∃ z ∈ w.asIdeal ^ c, (Quotient.out a : 𝓞 K) = x + z := by
  refine ⟨Quotient.out a - x, ?_, by ring⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, hx, sub_self]

theorem norm_I (z : 𝓞 K) (hz : z ∈ w.asIdeal ^ c) : ‖AdelicSymplecticBasics.toV w (z : K)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c :=
  (SocleCardinality.norm_le_iff w z c).2 hz

theorem toV_add (x z : 𝓞 K) : AdelicSymplecticBasics.toV w ((x + z : 𝓞 K) : K) = AdelicSymplecticBasics.toV w (x : K) + AdelicSymplecticBasics.toV w (z : K) := by
  rw [← map_add]; congr 1

theorem pair_mk {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ)
    (ht : ∀ x : TameTaylorWilesSystems.Fv w, ‖x‖ ≤ 1 → ψ x = 1) (a b : 𝓞 K ⧸ w.asIdeal ^ c) (x y : 𝓞 K)
    (hx : Ideal.Quotient.mk _ x = a) (hy : Ideal.Quotient.mk _ y = b) :
    pair w c ι ψ a b = ι.symm (ψ (AdelicSymplecticBasics.toV w (x : K) * AdelicSymplecticBasics.toV w (y : K) * (TameTaylorWilesSystems.A2.pw w c)⁻¹)) := by
  obtain ⟨z1, hz1, e1⟩ := out_eq w c a x hx
  obtain ⟨z2, hz2, e2⟩ := out_eq w c b y hy
  simp only [pair, lift]
  rw [e1, e2, toV_add, toV_add]
  set X := AdelicSymplecticBasics.toV w (x : K)
  set Y := AdelicSymplecticBasics.toV w (y : K)
  set Z1 := AdelicSymplecticBasics.toV w (z1 : K)
  set Z2 := AdelicSymplecticBasics.toV w (z2 : K)
  have e : (X + Z1) * (Y + Z2) * (TameTaylorWilesSystems.A2.pw w c)⁻¹ =
      X * Y * (TameTaylorWilesSystems.A2.pw w c)⁻¹ + (Z1 * (Y + Z2) + X * Z2) * (TameTaylorWilesSystems.A2.pw w c)⁻¹ := by ring
  have hX : ‖X‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one x
  have hY : ‖Y + Z2‖ ≤ 1 := by rw [← toV_add]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
  have hb : ‖Z1 * (Y + Z2) + X * Z2‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c := by
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hY).trans (norm_I w c z1 hz1)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hX).trans (norm_I w c z2 hz2)
  rw [e, AddChar.map_add_eq_mul, psi_small w c ψ ht _ hb, mul_one]

end LocalPairingDefinition
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace LocalPairingBilinear
open LocalPairingDefinition
variable {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) (c : ℕ) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ) (ht : ∀ x : TameTaylorWilesSystems.Fv w, ‖x‖ ≤ 1 → ψ x = 1)
include ht

theorem pair_zero_right (a : 𝓞 K ⧸ w.asIdeal ^ c) : pair w c ι ψ a 0 = 1 := by
  rw [pair_mk w c ι ψ ht a 0 _ 0 (Ideal.Quotient.mk_out a) (map_zero _)]
  simp

theorem pair_zero_left (b : 𝓞 K ⧸ w.asIdeal ^ c) : pair w c ι ψ 0 b = 1 := by
  rw [pair_mk w c ι ψ ht 0 b 0 _ (map_zero _) (Ideal.Quotient.mk_out b)]
  simp

theorem pair_add_right (a b b' : 𝓞 K ⧸ w.asIdeal ^ c) :
    pair w c ι ψ a (b + b') = pair w c ι ψ a b * pair w c ι ψ a b' := by
  rw [pair_mk w c ι ψ ht a (b + b') _ (Quotient.out b + Quotient.out b') (Ideal.Quotient.mk_out a)
      (by rw [map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]),
    pair_mk w c ι ψ ht a b _ _ (Ideal.Quotient.mk_out a) (Ideal.Quotient.mk_out b),
    pair_mk w c ι ψ ht a b' _ _ (Ideal.Quotient.mk_out a) (Ideal.Quotient.mk_out b'),
    ← map_mul ι.symm, ← AddChar.map_add_eq_mul, toV_add]
  congr 2; ring

theorem pair_add_left (a a' b : 𝓞 K ⧸ w.asIdeal ^ c) :
    pair w c ι ψ (a + a') b = pair w c ι ψ a b * pair w c ι ψ a' b := by
  rw [pair_mk w c ι ψ ht (a + a') b (Quotient.out a + Quotient.out a') _
      (by rw [map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]) (Ideal.Quotient.mk_out b),
    pair_mk w c ι ψ ht a b _ _ (Ideal.Quotient.mk_out a) (Ideal.Quotient.mk_out b),
    pair_mk w c ι ψ ht a' b _ _ (Ideal.Quotient.mk_out a') (Ideal.Quotient.mk_out b),
    ← map_mul ι.symm, ← AddChar.map_add_eq_mul, toV_add]
  congr 2; ring

theorem norm_unit (a : 𝓞 K ⧸ w.asIdeal ^ c) (hc : 0 < c)
    (h : ∃ b ∈ Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1)), pair w c ι ψ a b ≠ 1) :
    ‖lift w c a‖ = 1 := by
  refine le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one _) (not_lt.1 fun hlt => ?_)
  obtain ⟨b, hb, hne⟩ := h
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hb
  apply hne
  rw [pair_mk w c ι ψ ht a _ _ y (Ideal.Quotient.mk_out a) rfl]
  have h1 : ‖lift w c a‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ 1 := by
    rw [pow_one, ← SymplecticTransfer.norm_lt_one_iff]; exact hlt
  have h2 := (SocleCardinality.norm_le_iff w y (c - 1)).2 hy
  have h3 : ‖lift w c a * AdelicSymplecticBasics.toV w (y : K)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c := by
    rw [norm_mul]
    calc ‖lift w c a‖ * ‖AdelicSymplecticBasics.toV w (y : K)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ 1 * (SymplecticTransfer.qv w)⁻¹ ^ (c - 1) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _)
      _ = (SymplecticTransfer.qv w)⁻¹ ^ c := by rw [← pow_add]; congr 1; omega
  have h4 := psi_small w c ψ ht _ h3
  simp only [lift] at h4
  rw [h4, map_one]

end LocalPairingBilinear
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace LocalPairingNondegenerate
open LocalPairingDefinition LocalPairingBilinear
variable {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) (c : ℕ)

theorem norm_small (x : TameTaylorWilesSystems.Fv w) (hx : ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c) : ‖x * (TameTaylorWilesSystems.A2.pw w c)⁻¹‖ ≤ 1 := by
  have hne : (SymplecticTransfer.qv w)⁻¹ ^ c ≠ 0 := pow_ne_zero _ (inv_ne_zero (SymplecticTransfer.residueCard_pos₃ w).ne')
  rw [norm_mul, norm_inv, TameTaylorWilesSystems.A2.norm_uniformiserPow]
  calc ‖x‖ * ((SymplecticTransfer.qv w)⁻¹ ^ c)⁻¹ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c * ((SymplecticTransfer.qv w)⁻¹ ^ c)⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _))
    _ = 1 := mul_inv_cancel₀ hne

theorem pair_nondeg {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ψ : AddChar (TameTaylorWilesSystems.Fv w) ℂ)
    (ht : ∀ x : TameTaylorWilesSystems.Fv w, ‖x‖ ≤ 1 → ψ x = 1)
    (hcond : ∃ z, ψ z ≠ 1 ∧ ∀ y : TameTaylorWilesSystems.Fv w, 1 < ‖y‖ → ‖z‖ ≤ ‖y‖)
    (b : 𝓞 K ⧸ w.asIdeal ^ c) (hb : b ≠ 0) : ∃ a, pair w c ι ψ a b ≠ 1 := by
  obtain ⟨z, hz, hzmin⟩ := hcond
  have hQ : 1 < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  have hQ0 : 0 < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have hn1 : ‖(TameTaylorWilesSystems.A2.pw w 1)⁻¹‖ = SymplecticTransfer.qv w := by rw [norm_inv, TameTaylorWilesSystems.A2.norm_uniformiserPow, pow_one, inv_inv]
  have hzQ : ‖z‖ ≤ SymplecticTransfer.qv w := hn1 ▸ hzmin _ (hn1 ▸ hQ)
  set Y := AdelicSymplecticBasics.toV w ((Quotient.out b : 𝓞 K) : K) with hYd
  have hY : ¬ ‖Y‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c := fun h => hb (by
    rw [← Ideal.Quotient.mk_out b]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((SocleCardinality.norm_le_iff w _ c).1 h))
  have hY2 : SymplecticTransfer.qv w * (SymplecticTransfer.qv w)⁻¹ ^ c ≤ ‖Y‖ := by
    have h1 := (SymplecticTransfer.norm_lt_zpow_iff (x := Y) (k := -(c : ℤ))).not.2
      (by rwa [zpow_neg, zpow_natCast, ← inv_pow])
    have e : SymplecticTransfer.qv w ^ (-(c : ℤ) + 1) = SymplecticTransfer.qv w * (SymplecticTransfer.qv w)⁻¹ ^ c := by
      rw [zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ w), zpow_one, zpow_neg, zpow_natCast, inv_pow, mul_comm]
    rw [e] at h1; exact not_lt.1 h1
  have hpos : 0 < (SymplecticTransfer.qv w)⁻¹ ^ c := pow_pos (inv_pos.2 hQ0) c
  have hYpos : 0 < ‖Y‖ := lt_of_lt_of_le (mul_pos hQ0 hpos) hY2
  have hY0 : Y ≠ 0 := norm_pos_iff.1 hYpos
  have hp0 : TameTaylorWilesSystems.A2.pw w c ≠ 0 := TameTaylorWilesSystems.A2.uniformiserPow_ne_zero w c
  set t := z * TameTaylorWilesSystems.A2.pw w c * Y⁻¹ with htd
  have ht1 : ‖t‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_inv, TameTaylorWilesSystems.A2.norm_uniformiserPow, ← div_eq_mul_inv, div_le_one hYpos]
    exact (mul_le_mul_of_nonneg_right hzQ hpos.le).trans hY2
  obtain ⟨x, hx⟩ := SymplecticTransfer.exists_int_approx ht1 hpos
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [pair_mk w c ι ψ ht _ b x _ rfl (Ideal.Quotient.mk_out b), ← hYd]
  have htz : t * Y * (TameTaylorWilesSystems.A2.pw w c)⁻¹ = z := by rw [htd]; field_simp
  have e : AdelicSymplecticBasics.toV w (x : K) * Y * (TameTaylorWilesSystems.A2.pw w c)⁻¹ =
      z + (AdelicSymplecticBasics.toV w (x : K) - t) * Y * (TameTaylorWilesSystems.A2.pw w c)⁻¹ := by
    rw [sub_mul, sub_mul, htz]; ring
  have hsm : ‖(AdelicSymplecticBasics.toV w (x : K) - t) * Y‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ c := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one _)).trans hx.le
  rw [e, AddChar.map_add_eq_mul, psi_small w c ψ ht _ hsm, mul_one]
  intro h
  apply hz
  have := congrArg ι h
  simpa using this

end LocalPairingNondegenerate
end DeRhamReciprocity.W
end
end
section

open scoped Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace LocalPairingExistence
open LocalPairingDefinition LocalPairingBilinear LocalPairingNondegenerate

theorem locP (hF : Four) : LocalCharacterCombination := by
  intro l n k c _ K _ ι w hc hl hn hk
  obtain ⟨ψ, β₀, hS, hψl⟩ := DefiniteUnitaryGroup.w1_data K w n l (TameTaylorWilesSystems.A2.pw w c) hl hn (TameTaylorWilesSystems.A2.uniformiserPow_ne_zero w c) (TameTaylorWilesSystems.A2.norm_uniformiserPow_lt_one w hc)
  have ht := hS.triv
  have : Finite (𝓞 K ⧸ w.asIdeal ^ c) :=
    (w.asIdeal ^ c).finiteQuotientOfFreeOfNeBot (pow_ne_zero _ w.ne_bot)
  letI : Fintype (𝓞 K ⧸ w.asIdeal ^ c) := Fintype.ofFinite _
  obtain ⟨m, hm, hsum⟩ := hF l (𝓞 K ⧸ w.asIdeal ^ c) (𝓞 K ⧸ w.asIdeal ^ c) (pair w c ι ψ)
    (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1))).toAddSubgroup
    (pair_zero_right w c ι ψ ht) (pair_zero_left w c ι ψ ht) (pair_add_right w c ι ψ ht)
    (pair_add_left w c ι ψ ht) (pair_nondeg w c ι ψ ht hS.cond)
  have hcard : ‖((Nat.card (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c))
      (w.asIdeal ^ (c - 1))).toAddSubgroup : ℕ) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k := by
    have e : Nat.card (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1))).toAddSubgroup =
        Nat.card (Ideal.map (Ideal.Quotient.mk (w.asIdeal ^ c)) (w.asIdeal ^ (c - 1))) := rfl
    rw [e, SocleCardinality.card_map_ideal_pow_pred_eq_absNorm w c hc]
    exact SocleCardinality.norm_q w hl hk
  have hp0 : TameTaylorWilesSystems.A2.pw w c ≠ 0 := TameTaylorWilesSystems.A2.uniformiserPow_ne_zero w c
  refine ⟨{a // m a ≠ 0}, inferInstance, ψ, fun s i => lift w c s.1 * β₀ i, fun s => m s.1,
    fun s => ?_, hψl, ?_⟩
  · have hu := norm_unit w c ι ψ ht s.1 hc (hm s.1 s.2)
    exact ⟨hS.p0, hS.p1, hS.triv, hS.cond,
      fun i => by rw [mul_assoc, norm_mul, hu, one_mul]; exact hS.bd i,
      fun i j hij => by rw [← mul_sub, mul_assoc, norm_mul, hu, one_mul]; exact hS.sep i j hij⟩
  · intro g hg
    have hcong := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hc).1 hg
    set X := ∑ i, β₀ i * (g.val i i - 1) with hX
    have hT : ‖X * TameTaylorWilesSystems.A2.pw w c‖ ≤ 1 := by
      rw [hX, Finset.sum_mul]
      refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
      have h1 : ‖g.val i i - 1‖ ≤ ‖TameTaylorWilesSystems.A2.pw w c‖ := by
        rw [TameTaylorWilesSystems.A2.norm_uniformiserPow]
        have := hcong i i
        simpa [Matrix.sub_apply, Matrix.one_apply_eq] using this
      calc ‖β₀ i * (g.val i i - 1) * TameTaylorWilesSystems.A2.pw w c‖
          = ‖β₀ i‖ * ‖g.val i i - 1‖ * ‖TameTaylorWilesSystems.A2.pw w c‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖β₀ i‖ * ‖TameTaylorWilesSystems.A2.pw w c‖ * ‖TameTaylorWilesSystems.A2.pw w c‖ := by gcongr
        _ = ‖β₀ i * TameTaylorWilesSystems.A2.pw w c ^ 2‖ := by rw [norm_mul, norm_pow]; ring
        _ ≤ 1 := hS.bd i
    obtain ⟨y, hy⟩ := SymplecticTransfer.exists_int_approx hT (pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) c)
    have hch : ∀ s : {a // m a ≠ 0}, ι.symm (TensorProductLifting.W.chi ψ (fun i => lift w c s.1 * β₀ i) g) =
        pair w c ι ψ s.1 (Ideal.Quotient.mk _ y) := by
      intro s
      rw [pair_mk w c ι ψ ht _ _ _ y (Ideal.Quotient.mk_out s.1) rfl]
      congr 1
      simp only [TensorProductLifting.W.chi]
      apply psi_congr w ψ ht
      have e1 : ∑ i, lift w c s.1 * β₀ i * (g.val i i - 1) = lift w c s.1 * X := by
        rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      have e2 : lift w c s.1 * X - lift w c s.1 * AdelicSymplecticBasics.toV w (y : K) * (TameTaylorWilesSystems.A2.pw w c)⁻¹ =
          lift w c s.1 * (X * TameTaylorWilesSystems.A2.pw w c - AdelicSymplecticBasics.toV w (y : K)) * (TameTaylorWilesSystems.A2.pw w c)⁻¹ := by
        field_simp
      rw [e1]
      change ‖lift w c s.1 * X - lift w c s.1 * AdelicSymplecticBasics.toV w (y : K) * (TameTaylorWilesSystems.A2.pw w c)⁻¹‖ ≤ 1
      rw [e2]
      refine norm_small w c _ ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one _)).trans hy.le
    simp only [hch]
    have hsub : ∑ s : {a // m a ≠ 0}, m s.1 * pair w c ι ψ s.1 (Ideal.Quotient.mk _ y) =
        ∑ a, m a * pair w c ι ψ a (Ideal.Quotient.mk _ y) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun a => m a ≠ 0) (by simp)
        (fun a => m a * pair w c ι ψ a (Ideal.Quotient.mk _ y)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rfl
      · simp only [ne_eq, not_not] at h; simp [h]
    rw [hsub]
    exact (hsum _).trans hcard

end LocalPairingExistence
end DeRhamReciprocity.W
end
end
section

namespace DeRhamReciprocity.W

theorem loct_holds : LocalTypeImplication := fun hF => LocalTypeCardinality.regularTameCharacterCombination_of_four hF

theorem locp_holds : LocalAtPImplication := fun hF => LocalPairingExistence.locP hF

end DeRhamReciprocity.W

end
