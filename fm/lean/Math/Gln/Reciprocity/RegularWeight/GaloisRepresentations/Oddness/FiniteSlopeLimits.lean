import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.AutomorphicHypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.MultisetEnumeration
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def BaseChangeAwayFromFiniteSet : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (m : ℕ) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 k m)) (D : UnitaryTraceFormula.DefiniteUnitaryForms₂ l)
  (Y : Submodule ℂ D.M.Y) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin (m + 1))) (S : Set (AdelicSymplecticBasics.Pl k)) (lam : AdelicSymplecticBasics.Pl k → Multiset ℂ),
  UnitaryBaseChange.IsIrreducibleSubrepresentation D.M Y → D.IsUnitaryBaseChange₃ Y Pi → D.Off Y S lam → ∀ w ∉ S, UnitaryLift.cP w ≠ w → (Pi.loc w).Sph ∧ lam w = AutomorphicTensorProduct.sat (Pi.loc w)
def ExistsPlaceOverPrime : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (p : ℕ) [Fact p.Prime], ∃ w, w ∈ UnitaryTraceFormula.ovP k p
def ExDf : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (m : ℕ) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 k m)), Nonempty (UnitaryTraceFormula.DefiniteUnitaryForms₂ l)
def EvRat : Prop := ∀ (k : Fld) [NumberField k] (w : AdelicSymplecticBasics.Pl k) (N : ℕ) (s : Multiset ℂ) (M : Subfield ℂ),
  s.card = N → (∀ i, (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff i ∈ M) → ∀ j ≤ N, UnitaryTraceFormula.ev w N j s ∈ M
def NumberFieldInFinitePadicExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Subfield ℂ), FiniteDimensional ℚ M →
  ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ x : Ql p, ι x ∈ M → x ∈ E

theorem definiteGroupHeckeFamily_of (hF : UnitaryTraceFormula.SupercuspidalCongruences) (hU : UnitaryTraceFormula.Up) (hR : UnitaryTraceFormula.DefiniteFormHeckeRationality) (ob : BaseChangeAwayFromFiniteSet) (eo : ExistsPlaceOverPrime) (ed : ExDf) (er : EvRat) (re : NumberFieldInFinitePadicExtension) :
    DefiniteGroupHeckeFamily := by
  intro k _ _ p _ ι m l l' D Y S lam hBs hUnr hS sym irr sph off
  obtain ⟨w₀, h₀⟩ := eo k p
  obtain ⟨D'⟩ := ed k m l'
  obtain ⟨a, ha, ⟨E1, fd1, haE⟩, hm⟩ := hF k p ι m l l' D D' Y S lam w₀ hUnr hS h₀ sym irr sph off
  refine ⟨a, ha, fun M => ?_⟩
  obtain ⟨J, fJ, Y', lam', b, h1, h2⟩ := hm M
  have ex : ∀ j, ∃ Pi, D'.IsUnitaryBaseChange₃ (Y' j) Pi := fun j => by
    obtain ⟨i, s, ⟨ρ, lc, sc⟩, of, ev⟩ := h1 j
    exact (hU k m hBs l' D' (Y' j) i s).2 ⟨w₀, ρ, (hS w₀ h₀).1, lc, sc⟩
  choose Pi' hPi using ex
  have hev : ∀ j, UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((Pi' j).loc w)) (b j) := fun j x => by
    obtain ⟨i, s, -, of, ev⟩ := h1 j
    have e := (ob k m l' D' (Y' j) (Pi' j) S (lam' j) i (hPi j) of x.1.1 x.1.2.1 x.1.2.2).2
    show (AutomorphicTensorProduct.sat ((Pi' j).loc x.1.1)).card = m + 1 ∧ ι (b j x) = UnitaryTraceFormula.ev x.1.1 (m + 1) x.2 (AutomorphicTensorProduct.sat ((Pi' j).loc x.1.1))
    rw [← e]; exact ev x
  have rat : ∀ j, ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ x, (b j x : Ql p) ∈ E := fun j => by
    obtain ⟨i, s, -, of, ev⟩ := h1 j
    obtain ⟨Mj, fdM, hM⟩ := hR k m l' D' (Y' j) hUnr i s
    obtain ⟨E, fdE, hE⟩ := re p ι Mj fdM
    refine ⟨E, fdE, fun x => hE _ ?_⟩
    obtain ⟨ρ, lc, sp, st⟩ := of x.1.1 x.1.2.1 x.1.2.2
    obtain ⟨c1, c2⟩ := ev x
    rw [c2]
    exact er k x.1.1 (m + 1) (lam' j x.1.1) Mj c1 (fun i => by rw [← st]; exact hM x.1.1 ρ x.1.2.2 lc sp i) x.2
      (Nat.lt_succ_iff.1 x.2.2)
  choose E hE hbE using rat
  haveI := fd1
  haveI : ∀ j, FiniteDimensional ℚ_[p] (E j) := hE
  refine ⟨J, fJ, Pi', b, fun j => ⟨(hPi j).1, (hPi j).2.1, hev j⟩, ⟨E1 ⊔ ⨆ j, E j, inferInstance, fun x => (le_sup_left : E1 ≤ E1 ⊔ ⨆ j, E j) (haE x),
    fun j x => (le_sup_right : (⨆ j, E j) ≤ E1 ⊔ ⨆ j, E j) ((le_iSup E j) (hbE j x))⟩, h2⟩

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def RankOneCuspIsHecke : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (P : AutomorphicRepresentationsGL.Cusp k (Fin 1)), ∃ χ : AutomorphicRepresentationsGL.Hecke k, P = χ.cusp
def HeckeCharacterSatake : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (χ : AutomorphicRepresentationsGL.Hecke k) (v : AdelicSymplecticBasics.Pl k),
  (χ.cusp.loc v).Sph → AutomorphicTensorProduct.sat (χ.cusp.loc v) = {((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)}
def SatakeCardEqRank : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)) (v : AdelicSymplecticBasics.Pl k), 0 < N →
  (P.loc v).Sph → (AutomorphicTensorProduct.sat (P.loc v)).card = N
def SphAll : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)), ∀ᶠ v in Filter.cofinite, (P.loc v).Sph
def SplitInf : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k], {w : AdelicSymplecticBasics.Pl k | UnitaryLift.cP w ≠ w}.Infinite

namespace SymmetricFiniteness

theorem sym_fin {L : Fld} [NumberField L] [NumberField.IsCMField L] (B₀ : Set (AdelicSymplecticBasics.Pl L)) (hB : B₀.Finite) :
    ∃ S : Finset (AdelicSymplecticBasics.Pl L), (∀ w ∈ B₀, w ∈ S) ∧ (∀ w ∈ S, UnitaryLift.cP w ∈ S) ∧ ∀ w ∉ S, w ∉ B₀ ∧ UnitaryLift.cP w ∉ B₀ := by
  have cc : ∀ w : AdelicSymplecticBasics.Pl L, UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  have fA := hB.union (hB.image fun w => UnitaryLift.cP w)
  refine ⟨fA.toFinset, fun w q => fA.mem_toFinset.2 (.inl q), fun w q => ?_, fun w q => ⟨fun h => q (fA.mem_toFinset.2 (.inl h)),
    fun h => q (fA.mem_toFinset.2 (.inr ⟨_, h, cc w⟩))⟩⟩
  rw [Set.Finite.mem_toFinset] at q ⊢
  rcases q with q | ⟨y, q, rfl⟩
  · exact .inr ⟨w, q, rfl⟩
  · exact .inl ((cc y).symm ▸ q)

end SymmetricFiniteness

theorem evenRankTransferForm_of (hE : UnitaryTraceFormula.EvenRankOccurrence) (m2 : UnitaryTraceFormula.CharactersUnramifiedAtPlaces) (ex : UnitaryTraceFormula.ExistsHeckeCharacter) (hW : HeckeEigenvalueInterpolation.WgA) (hD : HeckeEigenvalueInterpolation.ExDf) (fo : HeckeEigenvalueInterpolation.FinitePlacesOverPrime)
    (cs : SatakeCardEqRank) (sc : HeckeCharacterSatake) (ec : RankOneCuspIsHecke) (sa : SphAll) (si : SplitInf) : EvenRankTransferForm := by
  intro n he
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun p _ L _ _ E₀ M π hr _ _ hEv => ?_⟩
    exfalso
    obtain ⟨_, _, m', h, _⟩ := hEv
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k₀, hk₀, hE'⟩ := hE m he
  refine ⟨k₀, fun p _ L _ _ E₀ M π hr hGd hBl hEv => ?_⟩
  obtain ⟨_, _, m', h, l, Lw, hc, hs, hap, hwt⟩ := hEv
  obtain rfl : m = m' := by omega
  have hc' : UnitaryTraceFormula.Coh l.a (HeckeEigenvalueInterpolation.cfN π hr) := hc
  have hs' : UnitaryTraceFormula.SphIn (HeckeEigenvalueInterpolation.cfN π hr) := hs
  obtain ⟨hb, hB2, hsp⟩ := hBl
  have hU : UnitaryLift.Unr L := hB2.1.1
  have cc : ∀ w : AdelicSymplecticBasics.Pl L, UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨l₁, hl₁⟩ := hW L 0 (fun i _ => UnitaryTraceFormula.wt Lw i 0 + (m + 1 : ℕ)) fun i a b _ => le_rfl
  obtain ⟨D⟩ := hD L (m + 1) Lw
  set T₀ : Set (AdelicSymplecticBasics.Pl L) := UnitaryTraceFormula.ovP L p ∪ {w | ¬ ((HeckeEigenvalueInterpolation.cfN π hr).loc w).Sph} with hT₀
  have fT₀ : T₀.Finite := (fo L p).union (Filter.eventually_cofinite.1 (sa L _ (HeckeEigenvalueInterpolation.cfN π hr)))
  obtain ⟨S₀, i₀, -, n₀⟩ := SymmetricFiniteness.sym_fin T₀ fT₀
  obtain ⟨u, hu, hu'⟩ := ((si L).sdiff S₀.finite_toSet).nonempty
  have hu : UnitaryLift.cP u ≠ u := hu
  have hu0 := n₀ u hu'
  obtain ⟨μ, R, hμ, hR, hd⟩ := m2 L hU ({u, UnitaryLift.cP u} : Finset (AdelicSymplecticBasics.Pl L))
  have uR : u ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  have cuR : UnitaryLift.cP u ∉ R := fun q => Finset.disjoint_left.1 hd q (by simp)
  obtain ⟨P₁, P₁', ne₁, c1, c1', s1, s1', hT⟩ := ex L hU ({u, UnitaryLift.cP u} : Finset (AdelicSymplecticBasics.Pl L)) l₁.a fun τ i => by
    rw [l₁.cj, Subsingleton.elim i.rev i]
  obtain ⟨χ, rfl⟩ := ec L P₁
  have nsu : ((HeckeEigenvalueInterpolation.cfN π hr).loc u).Sph := of_not_not fun q => hu0.1 (.inr q)
  obtain ⟨Y, y1, y2, y3⟩ := hE' L hB2 l l₁ Lw D hap hwt (fun i => by rw [hl₁]; push_cast; rfl) (HeckeEigenvalueInterpolation.cfN π hr) χ.cusp
    hc' hs' c1 s1 μ R hμ hR u hu uR cuR nsu (hT u (by simp)).1
  set B₀ : Set (AdelicSymplecticBasics.Pl L) := T₀ ∪ R ∪ {u} ∪ {w | ¬ (χ.cusp.loc w).Sph} with hB₀
  have fB : B₀.Finite := ((fT₀.union R.finite_toSet).union (Set.finite_singleton u)).union
    (Filter.eventually_cofinite.1 (sa L _ χ.cusp))
  obtain ⟨S, iS, symS, nS⟩ := SymmetricFiniteness.sym_fin B₀ fB
  have mem : ∀ w ∉ S, w ∉ T₀ ∧ w ∉ R ∧ UnitaryLift.cP w ∉ R ∧ w ≠ u ∧ w ≠ UnitaryLift.cP u ∧ (χ.cusp.loc w).Sph := fun w h => by
    obtain ⟨a, b⟩ := nS w h
    simp only [hB₀, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at a b
    refine ⟨a.1.1.1, a.1.1.2, b.1.1.2, a.1.2, fun e => b.1.2 (by rw [e, cc]), a.2⟩
  refine ⟨Lw, D, Y, S, μ, χ, l₁.a, hB2, hU, fun w q => ⟨hsp w q, iS w (.inl (.inl (.inl (.inl q))))⟩, symS, y1, y2,
    hμ, c1, fun w hw hs => ?_, fun w hw hs => ?_⟩
  · obtain ⟨a, b, c, d, e, f⟩ := mem w hw
    obtain ⟨ρ, r1, r2, r3⟩ := y3 w hs b c d e (of_not_not fun q => a (.inr q)) f
    exact ⟨ρ, r1, r2, by rw [r3, sc L χ w f]⟩
  · exact cs L _ _ w (Nat.succ_pos _) (of_not_not fun q => (mem w hw).1 (.inr q))

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem cheb_eq (B : Basic) (hSD : SplitDense) {p : ℕ} [Fact p.Prime] {L : Fld} (hN : IsCMNumberField₂ L) (F₁ F₂ : DworkFamily.St.AbsGaloisRat → Ql p)
    (h₁ : ContinuousOn F₁ (DworkFamily.St.Gal L)) (h₂ : ContinuousOn F₂ (DworkFamily.St.Gal L)) (B' : Finset ℕ)
    (hF : ∀ P, P.IsMaximal → DworkFamily.St.Off B' P → (∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P) →
      ∀ f, DworkFamily.St.IsFrob L P f → F₁ f⁻¹ = F₂ f⁻¹) :
    ∀ g ∈ DworkFamily.St.Gal L, F₁ g = F₂ g := by
  intro g hg
  by_contra hne
  have hδ : 0 < ‖F₁ g - F₂ g‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  obtain ⟨nf, -⟩ := id hN
  have hL : IsFiniteOverRat L := inferInstance
  obtain ⟨U, hU, hUL, hgU, hUδ⟩ := nbhd B hL (I := Bool) (fun b => if b then F₁ else F₂)
    (fun b => by cases b <;> simpa) hg hδ
  obtain ⟨P, hP, hO, hS, f, hf, hfU⟩ := hSD p L hN U hU hUL g hgU B'
  have e := hF P hP hO hS f hf
  have a := hUδ _ hfU true
  have b := hUδ _ hfU false
  simp only [if_true, Bool.false_eq_true, if_false] at a b
  have : ‖F₁ g - F₂ g‖ ≤ ‖F₁ f⁻¹ - F₁ g‖ + ‖F₂ f⁻¹ - F₂ g‖ := by
    calc ‖F₁ g - F₂ g‖ = ‖(F₂ f⁻¹ - F₂ g) - (F₁ f⁻¹ - F₁ g)‖ := by rw [e]; congr 1; ring
      _ ≤ ‖F₂ f⁻¹ - F₂ g‖ + ‖F₁ f⁻¹ - F₁ g‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def TyH {k : Fld} [NumberField k] [NumberField.IsCMField k] (η : AutomorphicRepresentationsGL.Hecke k) (m m' : AutomorphicRepresentationsGL.CP k → ℤ) : Prop :=
  ∀ (i : AutomorphicRepresentationsGL.CP k) (z : ℂˣ), (η.χ ((1, Pi.mulSingle i z), 1) : ℂ) = z.val ^ m i * star z.val ^ m' i

def HeckeGaloisCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : Fld) [NumberField L] [NumberField.IsCMField L] (ι : Ql p ≃+* ℂ)
  (η : AutomorphicRepresentationsGL.Hecke L) (m m' : AutomorphicRepresentationsGL.CP L → ℤ), TyH η m m' → ∃ (ψ : DworkFamily.St.AbsGaloisRat → Ql p) (B : Finset ℕ), ψ 1 = 1 ∧
    (∀ a ∈ DworkFamily.St.Gal L, ∀ b ∈ DworkFamily.St.Gal L, ψ (a * b) = ψ a * ψ b) ∧ ContinuousOn ψ (DworkFamily.St.Gal L) ∧
    (∀ g ∈ DworkFamily.St.Gal L, ‖ψ g‖ = 1) ∧ ∀ P (hP : P.IsMaximal), DworkFamily.St.Off B P → ∀ f, DworkFamily.St.IsFrob L P f →
      ι (ψ f⁻¹) = ((η.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ)

def ExistsHeckeCharacterTypeZeroNegOne : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (μ : AutomorphicRepresentationsGL.Hecke L), UnitaryTraceFormula.IsSplittingCharacter μ → ∃ κ : AutomorphicRepresentationsGL.Hecke L,
  TyH κ 0 (-1) ∧ ∀ v, ((κ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((Real.sqrt (SymplecticTransfer.qv v) : ℝ) : ℂ) * ((μ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)⁻¹

def CohomologicalCharacterType : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (χ : AutomorphicRepresentationsGL.Hecke L) (wa : (L →+* ℂ) → Fin 1 → ℤ),
  UnitaryTraceFormula.Coh wa χ.cusp → ∃ m m' : AutomorphicRepresentationsGL.CP L → ℤ, TyH χ m m'

def QvE : Prop := ∀ (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal), SymplecticTransfer.qv (TensorDualLaws.pl L P hP) = (DworkFamily.St.qN L P : ℝ)

def LocPol : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (μ χ : AutomorphicRepresentationsGL.Hecke L) (wa : (L →+* ℂ) → Fin 1 → ℤ),
  UnitaryTraceFormula.IsSplittingCharacter μ → UnitaryTraceFormula.Coh wa χ.cusp → ∃ T : Set (AdelicSymplecticBasics.Pl L), T.Finite ∧ ∀ w ∉ T, UnitaryLift.cP w ≠ w →
    ((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * ((μ.loc (UnitaryLift.cP w) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = 1 ∧
    ((χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * ((χ.loc (UnitaryLift.cP w) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = 1

def ComplexConjugationFrobenius : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (c : DworkFamily.St.AbsGaloisRat), St.IsComplexConjugationElement c →
  c * c = 1 ∧ (∀ g ∈ DworkFamily.St.Gal L, c * g * c ∈ DworkFamily.St.Gal L) ∧ ∀ P (hP : P.IsMaximal), ∃ (P' : Ideal Zb) (hP' : P'.IsMaximal),
    (∀ B, DworkFamily.St.Off B P → DworkFamily.St.Off B P') ∧ TensorDualLaws.pl L P' hP' = UnitaryLift.cP (TensorDualLaws.pl L P hP) ∧ DworkFamily.St.qN L P' = DworkFamily.St.qN L P ∧
    ∀ f, DworkFamily.St.IsFrob L P f → DworkFamily.St.IsFrob L P' (c * f * c)

def CyclotomicCharacterFrobenius₂ : Prop := ∀ (p : ℕ) [Fact p.Prime], Continuous (DworkFamily.St.eps p) ∧ (∀ g, DworkFamily.St.eps p g ≠ 0) ∧
  ∀ (L : Fld) [NumberField L] (P : Ideal Zb), P.IsMaximal → DworkFamily.St.Off {p} P → ∀ f, DworkFamily.St.IsFrob L P f →
    DworkFamily.St.eps p f⁻¹ * (DworkFamily.St.qN L P : Ql p) = 1

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem off_sub {B₁ B₂ : Finset ℕ} (h : B₁ ⊆ B₂) {P : Ideal Zb} (hO : DworkFamily.St.Off B₂ P) : DworkFamily.St.Off B₁ P :=
  fun l hl => hO l (h hl)

theorem pol_alg (s q a b x y : ℂ) (k : ℕ) (hs : s ^ 2 = q) (hab : a * b = 1) (hxy : x * y = 1) :
    s ^ k * a * (x ^ k)⁻¹ * (s ^ k * b * (y ^ k)⁻¹) = (q⁻¹)⁻¹ ^ k := by
  have h1 : (x ^ k)⁻¹ * (y ^ k)⁻¹ = 1 := by rw [← mul_inv, ← mul_pow, hxy, one_pow, inv_one]
  rw [inv_inv]
  calc s ^ k * a * (x ^ k)⁻¹ * (s ^ k * b * (y ^ k)⁻¹) = (s ^ 2) ^ k * (a * b) * ((x ^ k)⁻¹ * (y ^ k)⁻¹) := by ring
    _ = q ^ k := by rw [hs, hab, h1]; ring

theorem inv_mul_mul_inv_mul_eq_inv_of_sq_eq (s q x y : ℂ) (hs : s ^ 2 = q) (hxy : x * y = 1) : s⁻¹ * x * (s⁻¹ * y) = q⁻¹ := by
  calc s⁻¹ * x * (s⁻¹ * y) = (s ^ 2)⁻¹ * (x * y) := by ring
    _ = q⁻¹ := by rw [hs, hxy, mul_one]

theorem sq_q (q : ℕ) : (((Real.sqrt q : ℝ) : ℂ)) ^ 2 = (q : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]

theorem eps_frob (hE : CyclotomicCharacterFrobenius₂) {p : ℕ} [Fact p.Prime] {L : Fld} [NumberField L] {P : Ideal Zb} (hP : P.IsMaximal)
    (hO : DworkFamily.St.Off {p} P) {f : DworkFamily.St.AbsGaloisRat} (hf : DworkFamily.St.IsFrob L P f) (ι : Ql p ≃+* ℂ) :
    ι (DworkFamily.St.eps p f⁻¹) = ((DworkFamily.St.qN L P : ℂ))⁻¹ := by
  have h := (hE p).2.2 L P hP hO f hf
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, map_natCast]

theorem polarisedCharacterGaloisData_of (hG : HeckeGaloisCharacter) (hK : ExistsHeckeCharacterTypeZeroNegOne) (hC : CohomologicalCharacterType) (hQ : QvE) (hL : LocPol) (hF : ComplexConjugationFrobenius) (hE : CyclotomicCharacterFrobenius₂) (Bs : Basic)
    (hSD : SplitDense) (hS : HeckeEigenvalueInterpolation.SplitP) : PolarisedCharacterGaloisData := by
  intro n p _ L _ _ ι μ χ wa hN hU hμ hχ n1 c hc
  obtain ⟨κ, tk, hk⟩ := hK L μ hμ
  obtain ⟨d, Bd, d1, dm, dc, dn, dv⟩ := hG p L ι κ 0 (-1) tk
  obtain ⟨m, m', tc⟩ := hC L χ wa hχ
  obtain ⟨e, Be, e1, em, ec, en, ev⟩ := hG p L ι χ m m' tc
  obtain ⟨T, fT, hT⟩ := hL L μ χ wa hμ hχ
  obtain ⟨BT, hBT⟩ := HeckeEigenvalueInterpolation.exB fT
  obtain ⟨cc, cG, obj54⟩ := hF L c hc
  obtain ⟨eC, e0, -⟩ := hE p
  have sD : Bd ⊆ Bd ∪ Be ∪ BT ∪ {p} := fun x hx => by simp [hx]
  have sE : Be ⊆ Bd ∪ Be ∪ BT ∪ {p} := fun x hx => by simp [hx]
  have sT : BT ⊆ Bd ∪ Be ∪ BT ∪ {p} := fun x hx => by simp [hx]
  have sP : {p} ⊆ Bd ∪ Be ∪ BT ∪ {p} := fun x hx => by simp at hx; simp [hx]
  have d0 : ∀ g ∈ DworkFamily.St.Gal L, d g ≠ 0 := fun g hg h => by simpa [h] using dn g hg
  have vd : ∀ P (hP : P.IsMaximal), DworkFamily.St.Off (Bd ∪ Be ∪ BT ∪ {p}) P → ∀ f, DworkFamily.St.IsFrob L P f →
      ι (d f⁻¹) = ((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) * (((μ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ))⁻¹ := by
    intro P hP hO f hf
    rw [dv P hP (off_sub sD hO) f hf, hk, hQ]
  have ve : ∀ P (hP : P.IsMaximal), DworkFamily.St.Off (Bd ∪ Be ∪ BT ∪ {p}) P → ∀ f, DworkFamily.St.IsFrob L P f →
      ι (e f⁻¹) = ((χ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) := fun P hP hO f hf => ev P hP (off_sub sE hO) f hf
  refine ⟨fun g => e g * d g ^ (n - 1), fun g => (d g)⁻¹,
    fun P => if hP : P.IsMaximal then ι.symm (((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ) ^ (n - 1) *
      ((χ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) * (((μ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) ^ (n - 1))⁻¹) else 0,
    fun P => if hP : P.IsMaximal then ι.symm (((Real.sqrt (DworkFamily.St.qN L P) : ℝ) : ℂ)⁻¹ *
      ((μ.loc (TensorDualLaws.pl L P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ)) else 0,
    Bd ∪ Be ∪ BT ∪ {p}, ?mulR, ?polψ, by simp [d1], fun a ha b hb => by simp only [dm a ha b hb, mul_inv],
    fun g hg => ⟨by simp [dn g hg], by simp [en g hg, dn g hg]⟩, ?polθ, ec.mul (dc.pow _), dc.inv₀ d0, ?frob, ?vals⟩
  case mulR =>
    refine ⟨?_, fun a ha b hb => ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [d1, e1]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, dm a ha b hb, em a ha b hb, mul_pow]; ring
  case frob =>
    intro P hP hO f hf
    simp only [dif_pos hP]
    constructor
    · apply ι.injective
      rw [ι.apply_symm_apply, map_mul, map_pow, ve P hP hO f hf, vd P hP hO f hf]
      ring
    · apply ι.injective
      rw [ι.apply_symm_apply, map_inv₀, vd P hP hO f hf, mul_inv, inv_inv]
  case vals => exact fun P hP _ _ => by simp only [dif_pos hP, ι.apply_symm_apply, and_self]
  all_goals
    have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
    have cont : Continuous fun g : DworkFamily.St.AbsGaloisRat => c * g * c := (continuous_const.mul continuous_id).mul continuous_const
    have e1' : ∀ f : DworkFamily.St.AbsGaloisRat, c * f⁻¹ * c = (c * f * c)⁻¹ := fun f => by rw [mul_inv_rev, mul_inv_rev, ci, mul_assoc]
  case polψ =>
    have hψc : ContinuousOn (fun g => e g * d g ^ (n - 1)) (DworkFamily.St.Gal L) := ec.mul (dc.pow _)
    have hfr : ∀ P, P.IsMaximal → DworkFamily.St.Off (Bd ∪ Be ∪ BT ∪ {p}) P →
        (∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P) → ∀ f, DworkFamily.St.IsFrob L P f →
        (e f⁻¹ * d f⁻¹ ^ (n - 1)) * (e (c * f⁻¹ * c) * d (c * f⁻¹ * c) ^ (n - 1)) = cyclotomicMultiplier p n f⁻¹ := by
      intro P hP hO hSp f hf
      obtain ⟨P', hP', oP', plP', qP', fP'⟩ := obj54 P hP
      have hO' := oP' _ hO
      have hf' := fP' f hf
      obtain ⟨nf, cm⟩ := id hN
      have hsp := hS L P hP (hSp nf cm)
      have hwT := hBT P hP (off_sub sT hO)
      obtain ⟨h1, h2⟩ := hT _ hwT hsp
      apply ι.injective
      rw [e1', cyclotomicMultiplier, map_mul, map_mul, map_mul, map_pow, map_pow, ve P hP hO f hf, vd P hP hO f hf, ve P' hP' hO' _ hf',
        vd P' hP' hO' _ hf', map_pow, map_inv₀, eps_frob hE hP (off_sub sP hO) hf ι, plP', qP']
      rw [← pol_alg _ _ _ _ _ _ (n - 1) (sq_q _) h2 h1]
      ring
    exact cheb_eq Bs hSD hN (fun g => (e g * d g ^ (n - 1)) * (e (c * g * c) * d (c * g * c) ^ (n - 1))) (cyclotomicMultiplier p n)
      (hψc.mul (hψc.comp cont.continuousOn fun g hg => cG g hg)) (((eC.inv₀ e0).pow _).continuousOn) _ hfr
  case polθ =>
    have hfr : ∀ P, P.IsMaximal → DworkFamily.St.Off (Bd ∪ Be ∪ BT ∪ {p}) P →
        (∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P) → ∀ f, DworkFamily.St.IsFrob L P f →
        (d f⁻¹)⁻¹ * (d (c * f⁻¹ * c))⁻¹ = DworkFamily.St.eps p f⁻¹ := by
      intro P hP hO hSp f hf
      obtain ⟨P', hP', oP', plP', qP', fP'⟩ := obj54 P hP
      have hO' := oP' _ hO
      have hf' := fP' f hf
      obtain ⟨nf, cm⟩ := id hN
      have hsp := hS L P hP (hSp nf cm)
      have hwT := hBT P hP (off_sub sT hO)
      obtain ⟨h1, h2⟩ := hT _ hwT hsp
      apply ι.injective
      rw [e1', map_mul, map_inv₀, map_inv₀, vd P hP hO f hf, vd P' hP' hO' _ hf', eps_frob hE hP (off_sub sP hO) hf ι,
        plP', qP']
      rw [← inv_mul_mul_inv_mul_eq_inv_of_sq_eq _ _ _ _ (sq_q _) h1]
      simp only [mul_inv, inv_inv]
    have key := cheb_eq Bs hSD hN (fun g => (d g)⁻¹ * (d (c * g * c))⁻¹) (DworkFamily.St.eps p)
      ((dc.inv₀ d0).mul ((dc.inv₀ d0).comp cont.continuousOn fun g hg => cG g hg)) eC.continuousOn _ hfr
    intro g hg
    have k1 : (d g)⁻¹ * (d (c * g * c))⁻¹ = DworkFamily.St.eps p g := key g hg
    show (d g)⁻¹ * (d (c * g * c))⁻¹ * (DworkFamily.St.eps p g)⁻¹ ^ n = (DworkFamily.St.eps p g)⁻¹ ^ (n - 1)
    rw [k1]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' n1
    rw [Nat.add_sub_cancel, pow_succ]
    have := e0 g
    field_simp

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical Pointwise
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def ConjugationMovesPlace : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (c : DworkFamily.St.AbsGaloisRat), St.IsComplexConjugationElement c →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal) (hP' : (c • P).IsMaximal), TensorDualLaws.pl L (c • P) hP' = UnitaryLift.cP (TensorDualLaws.pl L P hP)

theorem epsF (B : Basic) : CyclotomicCharacterFrobenius₂ := by
  intro p _
  refine ⟨(B.ab.2 p).2.2.2.2.1, fun g => ((B.ab.2 p).2.2.2.1 g g).2, fun L _ P hP hO f hf => ?_⟩
  have hp : (p : Zb) ∉ P := hO p (Finset.mem_singleton_self p) (Fact.out)
  rw [← AlmostEverywherePowerSumMatching.eps_frob B (inferInstance : IsFiniteOverRat L) hP hp hf]
  exact AbstractCliffordTheory.eps_inv B.ab f

theorem qvE : QvE := fun L _ P hP => by
  rw [← TensorDualLaws.absNorm_place_eq_qN P hP]
  rfl

theorem complexConjugationFrobenius_of (B : Basic) (hPl : ConjugationMovesPlace) : ComplexConjugationFrobenius := by
  intro L _ _ c hc
  have hN : Nice L := ((B.cm.2.2.2.2 L inferInstance).2.2.1.1 ⟨inferInstance, inferInstance⟩).1
  have cc : c * c = 1 := (B.cm.2.1 c hc).1
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have hmv := AlmostEverywhereUntwisting.cc_moves B hN hc
  refine ⟨cc, fun g hg => AlmostEverywhereUntwisting.cc_mem B hN hc hg, fun P hP => ⟨c • P, AlmostEverywherePowerSumMatching.max_move B hP c, fun B' hO l hl hl' h => ?_,
    hPl L c hc P hP _, AlmostEverywherePowerSumMatching.q_move B inferInstance hP hmv, fun f hf => ?_⟩⟩
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
    have e : c⁻¹ • ((l : ℕ) : Zb) = l := map_natCast (MulSemiringAction.toRingHom _ Zb c⁻¹) l
    rw [e] at h
    exact hO l hl hl' h
  · have := AlmostEverywherePowerSumMatching.frob_move B inferInstance hP hmv hf
    rwa [ci] at this

theorem conjugationMovesPlace_of (B : Basic) (hU : RegularAlgebraicWeight.UnderC) : ConjugationMovesPlace := by
  intro L _ _ c hc P hP hP'
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  have := hU L c hc P (TensorDualLaws.pl L P hP) rfl
  rw [hcc] at this
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [TensorDualLaws.place_asIdeal_eq_under, this]

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def SphIff : Prop := ∀ (k : Fld) [NumberField k] [NumberField.IsCMField k] (χ : AutomorphicRepresentationsGL.Hecke k) (v : AdelicSymplecticBasics.Pl k),
  (χ.cusp.loc v).Sph → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v)

theorem tr_one {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Matrix (Fin 1) (Fin 1) (Ql p)) (a : ℂ)
    (h : M.charpoly.map ι.toRingHom = Polynomial.X - Polynomial.C a) : ι (M 0 0) = a := by
  have h1 := congrArg (fun q => Polynomial.coeff q 0) h
  have e1 : ι (M.charpoly.coeff 0) = -a := by simpa using h1
  have h2 := Matrix.trace_eq_neg_charpoly_coeff M
  simp only [Fintype.card_fin, Nat.sub_self, Matrix.trace_fin_one] at h2
  rw [h2, map_neg, e1, neg_neg]

theorem galCh_of (h1 : UnitaryTraceFormula.GaloisAlgebraicCharacter) (sa : SphAll) (si : SphIff) (fo : HeckeEigenvalueInterpolation.FinitePlacesOverPrime) : HeckeGaloisCharacter := by
  intro p _ L _ _ ι η m m' hT
  obtain ⟨c, ⟨hm, hcont⟩, hfr⟩ := h1 L p ι η m m' hT
  have fT : (UnitaryTraceFormula.ovP L p ∪ {w | ¬ (η.cusp.loc w).Sph}).Finite :=
    (fo L p).union (Filter.eventually_cofinite.1 (sa L _ η.cusp))
  obtain ⟨B, hB⟩ := HeckeEigenvalueInterpolation.exB fT
  have c1 : c 1 = 1 := by
    have h := hm 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    exact mul_eq_left.1 h.symm
  refine ⟨fun g => (AutomorphyLiftingStatement.gen c g).val 0 0, B, ?_, ?_, ?_, ?_, ?_⟩
  · simp [AutomorphyLiftingStatement.gen, c1]
  · intro a ha b hb
    simp [AutomorphyLiftingStatement.gen, hm a ha b hb, Matrix.mul_apply]
  · exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hcont
  · intro g _
    have e : ((c g).val 0 0 : Ql p) * ((c g)⁻¹.val 0 0 : Ql p) = 1 := by
      have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ol p) => ((M 0 0 : Ol p) : Ql p)) (Units.mul_inv (c g))
      simpa [Matrix.mul_apply] using this
    have n1 := norm_coe_integers_le_one₄ ((c g).val 0 0)
    have n2 := norm_coe_integers_le_one₄ ((c g)⁻¹.val 0 0)
    have n3 : ‖((c g).val 0 0 : Ql p)‖ * ‖((c g)⁻¹.val 0 0 : Ql p)‖ = 1 := by rw [← norm_mul, e, norm_one]
    have n4 : ‖(AutomorphyLiftingStatement.gen c g).val 0 0‖ = ‖((c g).val 0 0 : Ql p)‖ := by simp [AutomorphyLiftingStatement.gen]
    rw [n4]
    nlinarith [norm_nonneg ((c g).val 0 0 : Ql p), norm_nonneg ((c g)⁻¹.val 0 0 : Ql p)]
  · intro P hP hO f hf
    have hw := hB P hP hO
    have hov : TensorDualLaws.pl L P hP ∉ UnitaryTraceFormula.ovP L p := fun q => hw (.inl q)
    have hs : (η.cusp.loc (TensorDualLaws.pl L P hP)).Sph := of_not_not fun q => hw (.inr q)
    have hF := hfr (TensorDualLaws.pl L P hP) ⟨P, hP, rfl⟩ hov (si L η _ hs)
    exact tr_one ι _ _ (hF.2 f hf)

end RegularReciprocity.LatticeLimitTrace
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem eval_opt {X R : Type} [CommRing R] (c : X → R) (Q : MvPolynomial (Option X) R) :
    MvPolynomial.eval (fun o => o.elim 0 c) Q =
      MvPolynomial.eval c (MvPolynomial.bind₁ (fun o : Option X => o.elim 0 MvPolynomial.X) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem sphericalInert_cfN {L : Fld} [NumberField L] [NumberField.IsCMField L] (π : W0.C L) {N : ℕ} (h : W0.rk π = N)
    (s : UnitaryTraceFormula.SphIn π.π.1.2) : UnitaryTraceFormula.SphIn (cfN π h) := fun w hw => (sph_cast h _ w).2 (s w hw)

theorem heckeEigenvalueFamily_of_splitP (hF : DefiniteGroupHeckeFamily) (hD : DescentToDefiniteGroup) (hW : WgA) (hT : ToW) (hFr : CohomologicalOfAutomorphicCM) (hA : RegularAlgebraicWeight.UnitaryCuspSphericalAE) (hU : UnitaryLift.UnramifiedCMComparison)
    (hSp : SplitP) (hO : FinitePlacesOverPrime) : HeckeEigenvalueFamily := by
  intro n k₀
  refine ⟨n, fun p _ L ι π hG hAu hSW he => ?_⟩
  obtain ⟨nf, cm, E₀, hGd, hBl⟩ := hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := RegularAlgebraicWeight.cuspForm_rank_pos π; have := hAu.2.1; omega⟩
  have h : W0.rk π = m + 1 := hAu.2.1
  obtain ⟨l, hl⟩ := hFr L m π h hAu
  have hsi : UnitaryTraceFormula.SphIn (cfN π h) := by obtain ⟨_, _, s⟩ := hSW; exact sphericalInert_cfN π h s
  have hBm := hBl m (by omega)
  have hBs : UnitaryTraceFormula.IsLargeCMField L (m + 1) := hBm.2.1
  have hUnr : UnitaryLift.Unr L := (hU L).1 hGd.unr
  obtain ⟨D, Y, irr, sph, loc⟩ := hD L m l (cfN π h) hBs hl hsi
  have f0 : (UnitaryTraceFormula.ovP L p ∪ {w | ¬ ((cfN π h).loc w).Sph}).Finite :=
    (hO L p).union (Filter.eventually_cofinite.1 (hA L (m + 1) (cfN π h) (Nat.succ_pos m) hl.1))
  have fT := f0.union (f0.image UnitaryLift.cP)
  set S := fT.toFinset with hSdef
  have memS : ∀ w, w ∈ S ↔ w ∈ (UnitaryTraceFormula.ovP L p ∪ {w | ¬ ((cfN π h).loc w).Sph}) ∪
      UnitaryLift.cP '' (UnitaryTraceFormula.ovP L p ∪ {w | ¬ ((cfN π h).loc w).Sph}) := fun w => fT.mem_toFinset
  have hS : ∀ w ∈ UnitaryTraceFormula.ovP L p, UnitaryLift.cP w ≠ w ∧ w ∈ S := fun w hw => ⟨hBm.2.2 w hw, (memS w).2 (.inl (.inl hw))⟩
  have sym : ∀ w ∈ S, UnitaryLift.cP w ∈ S := by
    intro w hw
    rcases (memS w).1 hw with q | ⟨u, hu, rfl⟩
    · exact (memS _).2 (.inr ⟨w, q, rfl⟩)
    · rw [show UnitaryLift.cP (UnitaryLift.cP u) = u from AutomorphyLiftingStatement.cPl_cPl u]; exact (memS u).2 (.inl hu)
  have off : D.Off Y S (fun w => AutomorphicTensorProduct.sat ((cfN π h).loc w)) := fun w hw hs =>
    ⟨_, loc w hs, not_not.1 fun q => hw ((memS w).2 (.inl (.inr q))), rfl⟩
  obtain ⟨Lw, hLw⟩ := hW L (m + 1) (fun _ j => 0 - (k₀ : ℤ) * (j : ℕ)) fun i a b hab => by
    have : ((a : ℕ) : ℤ) ≤ (b : ℕ) := by exact_mod_cast hab
    show 0 - (k₀ : ℤ) * ((b : ℕ) : ℤ) ≤ 0 - (k₀ : ℤ) * ((a : ℕ) : ℤ)
    nlinarith
  obtain ⟨l', hl'⟩ := hW L m (fun i j => UnitaryTraceFormula.wt Lw i j.succ) fun i a b hab => by
    rw [hLw]
    have : ((a.succ : ℕ) : ℤ) ≤ (b.succ : ℕ) := by exact_mod_cast Fin.succ_le_succ_iff.2 hab
    show 0 - (k₀ : ℤ) * ((b.succ : ℕ) : ℤ) ≤ 0 - (k₀ : ℤ) * ((a.succ : ℕ) : ℤ)
    nlinarith
  have ap : UnitaryTraceFormula.IsArithmeticProgressionWeight k₀ (UnitaryTraceFormula.wt Lw) := fun i => ⟨0, k₀ + 1, by omega, fun j => by rw [hLw]; push_cast; ring⟩
  obtain ⟨a, ha, fam⟩ := hF L p ι m l l' D Y S _ hBs hUnr hS sym irr sph off
  obtain ⟨B, hB⟩ := exB (k := L) (T := (S : Set (AdelicSymplecticBasics.Pl L))) S.finite_toSet
  let v : Ideal Zb → ℕ → Option (UnitaryTraceFormula.Ix (m + 1) S) := fun P k =>
    if hh : ∃ hP : P.IsMaximal, TensorDualLaws.pl L P hP ∉ S ∧ UnitaryLift.cP (TensorDualLaws.pl L P hP) ≠ TensorDualLaws.pl L P hP ∧ k ≤ m + 1 then
      some ⟨⟨TensorDualLaws.pl L P hh.1, hh.2.1, hh.2.2.1⟩, ⟨k, Nat.lt_succ_of_le hh.2.2.2⟩⟩ else none
  have hv : ∀ P (hP : Adm B L P) k (hk : k ≤ m + 1), v P k =
      some ⟨⟨TensorDualLaws.pl L P hP.1, hB P hP.1 hP.2.1, hSp L P hP.1 (hP.2.2 nf cm)⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩ :=
    fun P hP k hk => dif_pos ⟨hP.1, hB P hP.1 hP.2.1, hSp L P hP.1 (hP.2.2 nf cm), hk⟩
  refine ⟨B, Option (UnitaryTraceFormula.Ix (m + 1) S), fun o => o.elim 0 a, v, fun P hP => ?_, fun M => ?_⟩
  · have e0 := satI_esymm_at_split_place h ha P hP.1 (hB P hP.1 hP.2.1) (hSp L P hP.1 (hP.2.2 nf cm))
    refine ⟨(e0 0 (Nat.zero_le _)).1, fun k hk => ?_⟩
    rw [hv P hP k hk]
    exact (e0 k hk).2
  · obtain ⟨J, fJ, Pi', b, hj, ⟨E', fd, haE, hbE⟩, cong⟩ := fam M
    have ex := fun j => hT L m l' (Pi' j) (hj j).1
    choose πs hs hcf hA' using ex
    have hb' : ∀ j, UnitaryTraceFormula.IsEv ι (fun w => AutomorphicTensorProduct.sat ((cfN (πs j) (hs j)).loc w)) (b j) := fun j => by
      rw [hcf j]; exact (hj j).2.2
    refine ⟨J, inferInstance, πs, fun j o => o.elim 0 (b j), fun j => ⟨hA' j, ?_⟩, fun j P hP => ?_,
      ⟨E', fd, ?_, ?_⟩, fun Q hQ => ?_⟩
    · refine ⟨nf, cm, m, hs j, l', Lw, ?_, ?_, ap, fun i t => by rw [hl']⟩
      · show UnitaryTraceFormula.Coh l'.a (cfN (πs j) (hs j)); rw [hcf j]; exact (hj j).1
      · show UnitaryTraceFormula.SphIn (cfN (πs j) (hs j)); rw [hcf j]; exact (hj j).2.1
    · have e0 := satI_esymm_at_split_place (hs j) (hb' j) P hP.1 (hB P hP.1 hP.2.1) (hSp L P hP.1 (hP.2.2 nf cm))
      refine ⟨(e0 0 (Nat.zero_le _)).1, fun k hk => ?_⟩
      rw [hv P hP k hk]
      exact (e0 k hk).2
    · intro o; cases o with
      | none => exact (by simpa using E'.zero_mem)
      | some x => exact haE x
    · intro j o; cases o with
      | none => exact (by simpa using E'.zero_mem)
      | some x => exact hbE j x
    · have := cong (MvPolynomial.bind₁ (fun o => o.elim 0 MvPolynomial.X) Q) fun j => by rw [← eval_opt]; exact hQ j
      rw [eval_opt]; exact this

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation

theorem residueCard_place_pos {k : CharactersWithLocalConditions.Fld} [NumberField k] (w : AdelicSymplecticBasics.Pl k) : 0 < SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

theorem evRat : EvRat := by
  intro k _ w N s M hc hM j hj
  have hq := residueCard_place_pos w
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) with hcdef
  have e1 : UnitaryTraceFormula.NormalizedHeckePolynomial N w s = ((s.map (fun α => c * α)).map (fun t => X - C t)).prod := by
    rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]; rfl
  have hcoef := Multiset.prod_X_sub_C_coeff (s.map (fun α => c * α)) (k := N - j) (by simp [hc])
  rw [← e1, Multiset.card_map, hc, Nat.sub_sub_self hj, RegularReciprocity.HeckeFamilyApproximation.esymm_map_mul] at hcoef
  have hm1 : c ^ j * s.esymm j ∈ M := by
    have h0 := hM (N - j)
    rw [hcoef] at h0
    have h1 : ((-1 : ℂ) ^ j) ∈ M := pow_mem (neg_mem (one_mem M)) j
    have h2 := mul_mem (inv_mem h1) h0
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul] at h2
  have hsq : ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ 2 = (SymplecticTransfer.qv w : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have hcj : c ^ j = ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (j * (N - j)) *
      ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (j * (j - 1)) := by
    rw [← pow_add, hcdef, ← Complex.cpow_nat_mul]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain rfl : j = 0 := by omega
      simp
    have e : j * (N - j) + j * (j - 1) = j * (N - 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [← Nat.mul_add]; congr 1; omega
    rw [e, sqrt_pow _ hq]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self j
  have hr : ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (j * (j - 1)) ∈ M := by
    rw [ht, ← two_mul, pow_mul, hsq]
    exact pow_mem (by unfold SymplecticTransfer.qv; push_cast; exact natCast_mem M _) t
  have hne : ((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (j * (j - 1)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
  have hev : UnitaryTraceFormula.ev w N j s = (c ^ j * s.esymm j) * (((Real.sqrt (SymplecticTransfer.qv w) : ℝ) : ℂ) ^ (j * (j - 1)))⁻¹ := by
    rw [hcj, UnitaryTraceFormula.ev, ← sqrt_pow _ hq]
    field_simp
  rw [hev]
  exact mul_mem hm1 (inv_mem hr)

theorem numberFieldInFinitePadicExtension_holds : NumberFieldInFinitePadicExtension := by
  intro p _ ι M fdM
  let b := Module.finBasis ℚ M
  let S : Set (AutomorphyLiftingStatement.Ql p) := Set.range fun i => ι.symm ((b i : M) : ℂ)
  have hfin : Finite S := Set.finite_range _ |>.to_subtype
  have hint : ∀ x ∈ S, IsIntegral ℚ_[p] x := by
    rintro _ ⟨i, rfl⟩
    have h1 : IsIntegral ℚ (b i) := Algebra.IsIntegral.isIntegral _
    have h2 : IsIntegral ℚ ((b i : M) : ℂ) := h1.map M.subtype.toRatAlgHom
    have h3 : IsIntegral ℚ (ι.symm ((b i : M) : ℂ)) := h2.map (ι.symm.toRingHom.toRatAlgHom)
    exact h3.tower_top
  refine ⟨IntermediateField.adjoin ℚ_[p] S, IntermediateField.finiteDimensional_adjoin hint, fun x hx => ?_⟩
  have e := b.sum_repr ⟨ι x, hx⟩
  have e2 : ι x = ∑ i, (b.repr ⟨ι x, hx⟩ i : ℂ) * ((b i : M) : ℂ) := by
    have := congrArg (fun y : M => (y : ℂ)) e
    simpa [Rat.smul_def] using this.symm
  generalize b.repr ⟨ι x, hx⟩ = r at e2
  have e3 : x = ∑ i, ((r i : ℚ) : AutomorphyLiftingStatement.Ql p) * ι.symm ((b i : M) : ℂ) := by
    apply ι.injective
    rw [e2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_ratCast, RingEquiv.apply_symm_apply]
  rw [e3]
  refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
  · exact SubfieldClass.ratCast_mem _ _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical Pointwise
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def ConjSelfDualSatake : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ) (l : UnitaryTraceFormula.AlgebraicWeight₂ (UnitaryTraceFormula.A0 L m))
  (Pi : AutomorphicRepresentationsGL.Cusp L (Fin (m + 1))), UnitaryTraceFormula.Coh l.a Pi → ∀ w, (Pi.loc w).Sph →
    (Pi.loc (UnitaryLift.cP w)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (UnitaryLift.cP w)) = (AutomorphicTensorProduct.sat (Pi.loc w)).map (·⁻¹)

def ofC {L : Fld} [NumberField L] {m : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp L (Fin (m + 1))) (u : Pi.Unitary) : W0.C L :=
  TensorDualLaws.ofF (AutomorphicTensorProduct.cf Pi (Nat.succ_pos m)) u

theorem rank_ofC {L : Fld} [NumberField L] {m : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp L (Fin (m + 1))) (u : Pi.Unitary) :
    W0.rk (ofC Pi u) = m + 1 := rfl

theorem cfN_ofC {L : Fld} [NumberField L] {m : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp L (Fin (m + 1))) (u : Pi.Unitary) :
    cfN (ofC Pi u) (rank_ofC Pi u) = Pi := rfl

theorem toW_of (B : Basic) (hU : RegularAlgebraicWeight.UnderC) (hS : RegularAlgebraicWeight.UnitaryCuspSphericalAE) (hC : ConjSelfDualSatake) : ToW := by
  intro L _ _ m l Pi coh
  refine ⟨ofC Pi coh.1, rank_ofC Pi coh.1, cfN_ofC Pi coh.1, ⟨⟨inferInstance, inferInstance⟩, rfl, ?_, ?_, ?_⟩⟩
  · intro j z hz
    rw [TensorDualLaws.infinityType_eq_bind_toI, TensorDualLaws.toI_singleton, Multiset.singleton_bind] at hz
    change z ∈ Pi.inf (j.comp (algebraMap L Qb)) at hz
    rw [(coh.2.2 _).2] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨l.a (j.comp (algebraMap L Qb)) i + m - (i : ℕ), ?_⟩
    simp only [AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring
  · intro j
    rw [TensorDualLaws.infinityType_eq_bind_toI, TensorDualLaws.toI_singleton, Multiset.singleton_bind]
    change (Pi.inf (j.comp (algebraMap L Qb))).Nodup
    rw [(coh.2.2 _).2]
    refine Multiset.Nodup.map (fun i i' h => ?_) Finset.univ.nodup
    set τ := j.comp (algebraMap L Qb)
    simp only [AutomorphicRepresentationsGL.rhoB] at h
    have h2 : (((l.a τ i - (i : ℕ) : ℤ)) : ℂ) = ((l.a τ i' - (i' : ℕ) : ℤ) : ℂ) := by
      push_cast; linear_combination -h
    have h3 : l.a τ i - (i : ℕ) = l.a τ i' - (i' : ℕ) := by exact_mod_cast h2
    have anti := l.anti τ
    rcases lt_trichotomy i i' with hl | he | hg
    · have h4 := anti hl.le
      have h5 : ((i : ℕ) : ℤ) < (i' : ℕ) := by exact_mod_cast hl
      omega
    · exact he
    · have h4 := anti hg.le
      have h5 : ((i' : ℕ) : ℤ) < (i : ℕ) := by exact_mod_cast hg
      omega
  · intro c hc
    obtain ⟨B0, hB0⟩ := exB (k := L) (T := {w | ¬ (Pi.loc w).Sph})
      (Filter.eventually_cofinite.1 (hS L (m + 1) Pi (Nat.succ_pos m) coh.1))
    refine ⟨B0, fun P hP hO f hf => ?_⟩
    have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv DworkFamily.St.AbsGaloisRat Zb c)
    have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
    have hv : TensorDualLaws.pl L (c • P) hm = UnitaryLift.cP (TensorDualLaws.pl L P hP) := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      have := hU L c hc P (WeilDeligneTheory.ptP L inferInstance P hP).v rfl
      rw [hcc] at this
      exact this
    have sph : (Pi.loc (TensorDualLaws.pl L P hP)).Sph := not_not.1 (hB0 P hP hO)
    rw [satake_singleton_of_rank_eq (ofC Pi coh.1) (rank_ofC Pi coh.1) (c • P) hm, satake_singleton_of_rank_eq (ofC Pi coh.1) (rank_ofC Pi coh.1) P hP, hv, cfN_ofC,
      (hC L m l Pi coh _ sph).2]
    simp

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical Pointwise
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def ConjSelfDualOfPolarised : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (m : ℕ) (π : W0.C L) (h : W0.rk π = m + 1),
  AutomorphicPairingHypotheses L π (m + 1) → (cfN π h).cj (NumberField.IsCMField.complexConj L).toRingEquiv = (cfN π h).dual

theorem unit_cast {L : Fld} [NumberField L] {N N' : ℕ} (h : N = N') (P : AutomorphicRepresentationsGL.Cusp L (Fin N)) :
    (cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) P).Unitary ↔ P.Unitary := by
  subst h; rfl

theorem regularAlgebraic_cast_iff {L : Fld} [NumberField L] {N N' : ℕ} (h : N = N') (P : AutomorphicRepresentationsGL.Cusp L (Fin N)) :
    (cast (congrArg (fun N => AutomorphicRepresentationsGL.Cusp L (Fin N)) h) P).IsRegularAlgebraic ↔ P.IsRegularAlgebraic := by
  subst h; rfl

theorem loc_one {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) (x : (AdelicSymplecticBasics.Fv L w)ˣ) : (AutomorphicRepresentationsGL.Hecke.one L).loc w x = 1 := by
  have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv L w)ˣ →* ℂˣ => ∀ x, c x = (AutomorphicRepresentationsGL.Hecke.one L).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w x))
    ⟨1, fun x => rfl⟩
  exact (this x).trans rfl

theorem conjSelfDualOfPolarised_of_upToTwist (hC : RegularAlgebraicWeight.ConjSelfDualUpToTwist) (hU : RegularAlgebraicWeight.UnderC) (hS : RegularAlgebraicWeight.UnitaryCuspSphericalAE) (B : Basic) : ConjSelfDualOfPolarised := by
  intro L _ _ m π h hA
  have un : (cfN π h).Unitary := (unit_cast h _).2 π.π.2.2
  obtain ⟨c, hc⟩ := B.cm.1
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  obtain ⟨B2, h2⟩ := hA.2.2.2.2 c hc
  have H : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, DworkFamily.St.Off B2 P → (fun w => AutomorphicTensorProduct.sat ((cfN π h).loc (UnitaryLift.cP w)) =
      (AutomorphicTensorProduct.sat ((cfN π h).loc w)).map fun z => (1 : ℂ) * z⁻¹) (WeilDeligneTheory.ptP L inferInstance P hP).v := by
    intro P hP hO
    obtain ⟨f, hf⟩ := ((B.frob L inferInstance).1 P hP).2.2.2.1
    have e1 := h2 P hP hO f hf
    have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv DworkFamily.St.AbsGaloisRat Zb c)
    have hv : TensorDualLaws.pl L (c • P) hm = UnitaryLift.cP (TensorDualLaws.pl L P hP) := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      have := hU L c hc P (WeilDeligneTheory.ptP L inferInstance P hP).v rfl
      rw [hcc] at this
      exact this
    show AutomorphicTensorProduct.sat ((cfN π h).loc (UnitaryLift.cP (TensorDualLaws.pl L P hP))) = _
    rw [← hv, ← satake_singleton_of_rank_eq π h _ hm, e1, satake_singleton_of_rank_eq π h P hP]
    simp
  have s1 := hS L _ (cfN π h) (Nat.succ_pos m) un
  have s2 := RegularAlgebraicWeight.conjPlace_injective.tendsto_cofinite.eventually s1
  have key := hC L (m + 1) (cfN π h) (AutomorphicRepresentationsGL.Hecke.one L) (Nat.succ_pos m) un (fun x => by simp [AutomorphicRepresentationsGL.Hecke.one]) (by
    filter_upwards [s1, s2, RegularAlgebraicWeight.cof_of B2 (fun w => AutomorphicTensorProduct.sat ((cfN π h).loc (UnitaryLift.cP w)) =
      (AutomorphicTensorProduct.sat ((cfN π h).loc w)).map fun z => (1 : ℂ) * z⁻¹) H] with w a b d
    exact ⟨_, 1, a, rfl, b, d, fun u _ => loc_one w u, by rw [loc_one]; rfl⟩)
  rwa [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ (fun x => rfl)] at key

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical Pointwise
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem splitP_of (B : Basic) (hU : RegularAlgebraicWeight.UnderC) : SplitP := by
  intro L _ _ P hP hs e
  obtain ⟨c, hc⟩ := B.cm.1
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  have hconj : ∀ x : L, c (x : Qb) = ((NumberField.IsCMField.complexConj L x : L) : Qb) := by
    intro x
    obtain ⟨φ, hφ⟩ := hc
    apply φ.injective
    rw [hφ]
    have := NumberField.IsCMField.complexEmbedding_complexConj L (φ.comp (algebraMap L Qb)) x
    exact this.symm
  have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv DworkFamily.St.AbsGaloisRat Zb c)
  have hu : (c • P).under (𝓞 L) = P.under (𝓞 L) := by
    have := hU L c hc P (WeilDeligneTheory.ptP L inferInstance P hP).v rfl
    rw [hcc] at this
    rw [this]
    show (AutomorphyLiftingStatement.conjPlace L (TensorDualLaws.pl L P hP)).asIdeal = _
    rw [show AutomorphyLiftingStatement.conjPlace L (TensorDualLaws.pl L P hP) = TensorDualLaws.pl L P hP from e]
    rfl
  have := hP.isPrime
  have := hm.isPrime
  obtain ⟨g, hg, hgP⟩ := CharactersWithLocalConditions.trans_primes L P (c • P) hu.symm
  refine hs (g⁻¹ * c) ?_ ?_
  · show (g⁻¹ * c) • P = P
    rw [mul_smul, hgP, inv_smul_smul]
  · intro x
    rw [AlgEquiv.mul_apply, hconj]
    exact CharactersWithLocalConditions.mem_Gal.1 (inv_mem hg) _ (SetLike.coe_mem _)

end RegularReciprocity.HeckeEigenvalueInterpolation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeFamilyApproximation
open RegularReciprocity.SignApproximation

theorem coeff_lin_le {K : Type} [NormedField K] {I J : Type} [Fintype J] (G : (J → K) →ₗ[K] MvPolynomial I K) :
    ∃ C ≥ (0 : ℝ), ∀ (y : J → K) (r : ℝ), 0 ≤ r → (∀ j, ‖y j‖ ≤ r) → ∀ e, ‖(G y).coeff e‖ ≤ C * r := by
  refine ⟨∑ j, ∑ e ∈ (G (Pi.single j 1)).support, ‖(G (Pi.single j 1)).coeff e‖, by positivity,
    fun y r hr hy e => ?_⟩
  have hy' : y = ∑ j, y j • (Pi.single j 1 : J → K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy', map_sum, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, mul_comm _ r]
  refine mul_le_mul (hy j) ?_ (norm_nonneg _) hr
  by_cases he : e ∈ (G (Pi.single j 1)).support
  · exact Finset.single_le_sum (f := fun e => ‖(G (Pi.single j 1)).coeff e‖) (fun _ _ => norm_nonneg _) he
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he, norm_zero]; positivity

theorem ohLat : LatticeCongruenceContinuous := by
  intro p _ I J _ a b E' _ _ _ m hc
  haveI := Fintype.ofFinite J
  let E : MvPolynomial I (Ql p) →ₗ[Ql p] (J → Ql p) :=
    LinearMap.pi fun i => (MvPolynomial.aeval fun x => (b i x : Ql p)).toLinearMap
  obtain ⟨G₀, hG₀⟩ := E.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict E)
  obtain ⟨G, hG⟩ := LinearMap.exists_extend G₀
  have hEG : ∀ Q, E (G (E Q)) = E Q := by
    intro Q
    have h1 : G (E Q) = G₀ (E.rangeRestrict Q) := by
      rw [← hG]; rfl
    rw [h1]
    have := congrArg (fun φ => ((φ (E.rangeRestrict Q) : LinearMap.range E) : J → Ql p)) hG₀
    simpa using this
  obtain ⟨C, hC0, hC⟩ := coeff_lin_le G
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set δ : ℝ := ((p : ℝ)⁻¹) ^ m with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
  refine ⟨δ / (C + 1), by positivity, fun Q hQ => ?_⟩
  set Qk := Q.map (algebraMap (Ol p) (Ql p))
  have hEQ : ∀ i, E Qk i = (MvPolynomial.eval (b i) Q : Ql p) := fun i => by
    rw [← RegularReciprocity.LatticeLimitTrace.eval_lift]; rfl
  set Q' := G (E Qk)
  have hQ' : ∀ e, ‖Q'.coeff e‖ < δ := by
    intro e
    have h2 := hC (E Qk) (δ / (C + 1)) (by positivity) (fun j => by rw [hEQ]; exact (hQ j).le) e
    refine h2.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Q'0, hQ'0⟩ := RegularReciprocity.LatticeLimitTrace.lift_poly Q' fun e => (hQ' e).le.trans hδ1
  have hpm : ((p : Ql p) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hnp : ‖((p : Ql p) ^ m)‖ = δ := by rw [norm_pow, RegularReciprocity.LatticeLimitTrace.norm_p_eq]
  obtain ⟨Q20, hQ20⟩ := RegularReciprocity.LatticeLimitTrace.lift_poly (((p : Ql p) ^ m)⁻¹ • Q') fun e => by
    rw [CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv, hnp]
    rw [inv_mul_le_iff₀ hδ, mul_one]
    exact (hQ' e).le
  have hQ'a : ‖MvPolynomial.eval (fun x => (a x : Ql p)) Q'‖ ≤ δ := by
    have e1 : Q' = ((p : Ql p) ^ m) • (((p : Ql p) ^ m)⁻¹ • Q') := (smul_inv_smul₀ hpm Q').symm
    rw [e1, MvPolynomial.smul_eval, ← hQ20, RegularReciprocity.LatticeLimitTrace.eval_lift, norm_mul, hnp]
    exact mul_le_of_le_one_right hδ.le (RegularReciprocity.LatticeLimitTrace.norm_coe_integers_le_one₄ _)
  have hz : ∀ i, MvPolynomial.eval (b i) (Q - Q'0) = 0 := by
    intro i
    apply Subtype.val_injective
    have h3 : ((MvPolynomial.eval (b i) Q'0 : Ol p) : Ql p) = E Qk i := by
      rw [← RegularReciprocity.LatticeLimitTrace.eval_lift, hQ'0, ← hEG Qk]; rfl
    rw [map_sub]
    change ((MvPolynomial.eval (b i) Q : Ol p) : Ql p) - ((MvPolynomial.eval (b i) Q'0 : Ol p) : Ql p) = 0
    rw [h3, hEQ, sub_self]
  obtain ⟨t, ht⟩ := hc (Q - Q'0) hz
  have hsplit : ((MvPolynomial.eval a Q : Ol p) : Ql p) =
      ((MvPolynomial.eval a (Q - Q'0) : Ol p) : Ql p) + MvPolynomial.eval (fun x => (a x : Ql p)) Q' := by
    rw [← hQ'0, RegularReciprocity.LatticeLimitTrace.eval_lift, map_sub]
    change _ = ((MvPolynomial.eval a Q : Ol p) : Ql p) - ((MvPolynomial.eval a Q'0 : Ol p) : Ql p) + _
    ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hQ'a)
  rw [ht]
  change ‖((p : Ql p) ^ m) * (t : Ql p)‖ ≤ δ
  rw [norm_mul, hnp]
  exact mul_le_of_le_one_right hδ.le (RegularReciprocity.LatticeLimitTrace.norm_coe_integers_le_one₄ _)

end RegularReciprocity.HeckeFamilyApproximation
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeFamilyApproximation

theorem heckeFamilyOfForm_of_heckeEigenvalueFamily (hH : HeckeEigenvalueFamily) : HeckeFamilyOfForm := heckeFamilyOfForm_of hH newtonPowerSumIntegral_holds

theorem inertUnramifiedApproximation_of_heckeEigenvalueFamily (hH : HeckeEigenvalueFamily) : InertUnramifiedApproximation := inertUnramifiedApproximation_of_fam (heckeFamilyOfForm_of_heckeEigenvalueFamily hH) ohLat

end RegularReciprocity.HeckeFamilyApproximation

end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SignApproximation

def SplitDeg1 : Prop := ∀ L : Fld, IsCMNumberField₂ L → ∃ B1 : Finset ℕ, ∀ (P : Ideal Zb) (f : DworkFamily.St.AbsGaloisRat), P.IsMaximal → DworkFamily.St.Off B1 P →
  DworkFamily.St.IsFrob ⊥ P f → f ∈ DworkFamily.St.Gal L → ∀ (_ : NumberField L) (_ : NumberField.IsCMField L), DworkFamily.St.IsSplitInCMField L P

theorem splitDense_of (B : Basic) (h : SplitDeg1) : SplitDense := by
  intro p _ L hL U hU hUL g hgU B'
  have hfd : IsFiniteOverRat L := by obtain ⟨_, _⟩ := hL; infer_instance
  obtain ⟨B1, hB1⟩ := h L hL
  obtain ⟨B2, hB2⟩ := (B.frob L hfd).2.1
  have hbot : IsFiniteOverRat (⊥ : Fld) := inferInstance
  have hUb : U ⊆ DworkFamily.St.Gal (⊥ : Fld) := fun x _ => by
    show x ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top x
  obtain ⟨P, hP, hoff, f, hf, hfU⟩ := frob_in B p hbot hU hUb hgU (B' ∪ B1 ∪ B2)
  have hfL : f ∈ DworkFamily.St.Gal L := by simpa using (DworkFamily.St.Gal L).inv_mem (hUL hfU)
  have off' : ∀ C : Finset ℕ, C ⊆ B' ∪ B1 ∪ B2 → DworkFamily.St.Off C P := fun C hC l hl hp => hoff l (hC hl) hp
  obtain ⟨-, hfr⟩ := hB2 P hP (off' B2 (by intro x hx; simp [hx]))
  have hd : resDeg L P = 1 := Nat.dvd_one.mp (((hfr f hf).2 1).1 (by simpa using hfL))
  refine ⟨P, hP, off' B' (by intro x hx; simp [hx]), hB1 P f hP (off' B1 (by intro x hx; simp [hx])) hf hfL, f, ?_, hfU⟩
  have := (hfr f hf).1
  rwa [hd, pow_one] at this

end RegularReciprocity.SignApproximation
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SplitDegreeOnePrimes

theorem splitDeg1 : SignApproximation.SplitDeg1 := fun L hL => split_main L hL

end RegularReciprocity.SplitDegreeOnePrimes

end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.LatticeLimitTrace
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

def LCh : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp L (Fin N)) (w : AdelicSymplecticBasics.Pl L),
  0 < N → UnitaryBaseChange.IsConjugateSelfDual₂ P → UnitaryLift.cP w ≠ w → (P.loc w).Sph → (P.loc (UnitaryLift.cP w)).Sph → (P.dual.loc (UnitaryLift.cP w)).Sph →
  AutomorphicTensorProduct.sat (P.loc w) = (AutomorphicTensorProduct.sat (P.loc (UnitaryLift.cP w))).map (·⁻¹)

def ConjugateUniformiserUnit : Prop := ∀ (L : Fld) [NumberField L] [NumberField.IsCMField L] (w : AdelicSymplecticBasics.Pl L),
  ∃ u : (AdelicSymplecticBasics.Fv L (UnitaryLift.cP w))ˣ, ‖u.val‖ = 1 ∧
    Units.map (UnitaryLift.cL (rfl : UnitaryLift.cP w = UnitaryLift.cP w)).toMonoidHom (SymplecticTransfer.unif w) = SymplecticTransfer.unif (UnitaryLift.cP w) * u

theorem locPol_of (lch : LCh) (uc : ConjugateUniformiserUnit) (sa : SphAll) (si : SphIff) (sc : HeckeCharacterSatake) : LocPol := by
  intro L _ _ μ χ wa hμ hχ
  have fB : ({w | ¬ (μ.cusp.loc w).Sph} ∪ {w | ¬ (χ.cusp.loc w).Sph} ∪ {w | ¬ (χ.cusp.dual.loc w).Sph} :
      Set (AdelicSymplecticBasics.Pl L)).Finite :=
    ((Filter.eventually_cofinite.1 (sa L _ μ.cusp)).union (Filter.eventually_cofinite.1 (sa L _ χ.cusp))).union
      (Filter.eventually_cofinite.1 (sa L _ χ.cusp.dual))
  obtain ⟨S, -, -, nS⟩ := SymmetricFiniteness.sym_fin _ fB
  refine ⟨S, S.finite_toSet, fun w hw hs => ?_⟩
  obtain ⟨a, b⟩ := nS w hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at a b
  constructor
  · obtain ⟨u, hu1, hu⟩ := uc L w
    have e := hμ.spl w hs (SymplecticTransfer.unif w)
    rw [hu, map_mul, si L μ (UnitaryLift.cP w) b.1.1 u hu1, mul_one] at e
    rw [e, Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  · have e := lch L 1 χ.cusp w one_pos hχ.2.1 hs a.1.2 b.1.2 b.2
    rw [sc L χ w a.1.2, sc L χ (UnitaryLift.cP w) b.1.2, Multiset.map_singleton, Multiset.singleton_inj] at e
    rw [e]
    exact inv_mul_cancel₀ (Units.ne_zero _)

end RegularReciprocity.LatticeLimitTrace
end
end
