import Gln.Results.AllFields.NonUnitaryPairs.Statement
import Gln.Results.Clauses.NumberFields.ReciprocityModels.CuspForms
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry AutomorphicRepresentationsGL CompletedLFunctionTheory.MatchedContragredients
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF cf)
open AutomorphicRepresentation (Rep)
open AutomorphicRepComparison (IsRepresentationOfModelCuspForm)
open RamanujanSelberg (satR)

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {rec : LocalCorrespondence.Rec} {σ : k ≃+* F} {n n' : ℕ}

theorem q_pow_ne {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) (z : ℂ) : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z ≠ 0 :=
  cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'))

theorem twist_iff (π π' : Cusp k (Fin n)) (hn : 0 < n) (z : ℂ) : π'.twAbs z = π.dual ↔
    ∀ᶠ v in cofinite, satR π' v = (satR π v).map fun c => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z / c := by
  have mm (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) : (a.map (·⁻¹)).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z) = a.map fun c => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z / c :=
    (Multiset.map_map ..).trans (Multiset.map_congr rfl fun c _ => (mul_comm _ _).trans (div_eq_mul_inv _ _).symm)
  refine ⟨fun e => ?_, fun h => AutomorphicRepComparison.CuspFormMultiplicityOne.cusp_eq_of_satake_eventually_eq _ _ hn ?_⟩
  · filter_upwards [ae_tw π' z, ae_dual π] with v h1 h2
    rw [h1, e, h2, mm]
  · filter_upwards [h, ae_tw π' z, ae_dual π] with v h0 h1 h2
    refine Multiset.map_injective (mul_left_injective₀ (q_pow_ne v z)) ?_
    rw [h2, mm, ← h0, ← h1]

theorem contra_iff {π π' : CF k} {ρ : Rep F π.rk} {ρ' : Rep F π'.rk} (L : IsRepresentationOfModelCuspForm rec σ ρ π.f) (L' : IsRepresentationOfModelCuspForm rec σ ρ' π'.f) (z : ℂ) :
    Contra ρ ρ' z ↔ normTwist z π' = contragredient π := by
  obtain ⟨⟨n, π⟩, hn⟩ := π
  obtain ⟨⟨n', π'⟩, hn'⟩ := π'
  have con (a : RamanujanSelberg.Pl F → Multiset ℂ) (v) : contra z a v = (a v).map fun c => ((SymplecticTransfer.qv (plE σ v) : ℝ) : ℂ) ^ z / c := by rw [contra, q_eq σ v]
  refine ⟨fun ⟨a, ha, hb⟩ => ?_, fun e => ?_⟩
  · have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain rfl : n = n' := by
      obtain ⟨v, h1, h2⟩ := (ha.and hb).exists
      exact h1.1.symm.trans ((Multiset.card_map _ _).symm.trans h2.1)
    refine congrArg (cf · hn) ((twist_iff π π' hn z).2 ((ev_iff σ fun w => satR π' w = (satR π w).map fun c => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ z / c).1 ?_))
    filter_upwards [ha, hb] with v h1 h2
    exact (sat_eq L' h2).symm.trans ((con a v).trans (congrArg (Multiset.map _) (sat_eq L h1)))
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj (congrArg Subtype.val e)
    refine ⟨_, sats L, ?_⟩
    filter_upwards [(ev_iff σ fun w => satR π' w = (satR π w).map fun c => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ z / c).2 ((twist_iff π π' hn z).1 (eq_of_heq e)), sats L'] with v h1 h2
    exact ((con (fun v => satR π (plE σ v)) v).trans h1.symm).symm ▸ h2

theorem isAbs_iff {π : CF k} {ρ : Rep F π.rk} {o : Rep F 1} (L : IsRepresentationOfModelCuspForm rec σ ρ π.f) (O : IsRepresentationOfModelCuspForm rec σ o (Hecke.one k).cusp) (one : o.HasSatakeFamily fun _ => {1}) (z : ℂ) :
    IsAbs ρ z ↔ π = normPower k (-z) := by
  have d : contragredient (cf (Hecke.one k).cusp one_pos) = cf (Hecke.one k).cusp one_pos := congrArg (cf · one_pos) Hecke.one_dual
  rw [normPower, LFunctionPoles.twist_eq_iff, neg_neg, ← d, ← contra_iff (π := cf (Hecke.one k).cusp one_pos) O L]
  refine ⟨fun h => ⟨_, one, h⟩, fun ⟨a, ha, hb⟩ => ?_⟩
  filter_upwards [ha, hb, one] with v x y w
  have e : a v = {1} := (sat_eq O x).trans (sat_eq O w).symm
  rw [contra, e] at y
  exact y

end SectionsAndComplements.Close.NonUnitaryPairs
