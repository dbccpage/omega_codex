import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Main

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Filter Asymptotics
open SiegelFamily (sym siegel HasPeriod chg)

namespace CanonicalLiftHeightBound

theorem exists_period (hS : AppellHumbert₂.StSymplectic) (hP : SiegelFamily.StPeriod) {g : ℕ} {Ω : AppellHumbert₂.Period g} (hΩ : AppellHumbert₂.Principal Ω) :
    ∃ T τ, τ ∈ siegel g ∧ IsUnit T ∧ HasPeriod (chg Ω T) τ := by
  obtain ⟨T, hT, h⟩ := SiegelFamily.PolarisedTorusMember.exists_std hS hΩ
  obtain ⟨⟨per, hper⟩, -⟩ := hP g
  obtain ⟨A, hA⟩ : ∃ A : (HomologyBasisIndex g → ℝ) →L[ℝ] AppellHumbert₂.E g, ⇑A = chg Ω T :=
    ⟨LinearMap.toContinuousLinearMap (Ω.toLinearMap ∘ₗ mulVecLin (intMat ℝ T)), rfl⟩
  obtain ⟨hτ, k, -⟩ := hper A (hA ▸ h)
  exact ⟨T, per A, hτ, hT, hA ▸ k⟩

theorem eventually_le (A : ℕ) (C c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, C * (2 * (A * (1 + Real.log p) ^ A) + c + 1) ≤ (p : ℝ) ^ ε := by
  have h₀ (n : ℕ) : (fun x : ℝ => Real.log x ^ n) =o[atTop] fun x => x ^ ε := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop n hε
  have h₁ (a : ℝ) : (fun _ : ℝ => a) =o[atTop] fun x => x ^ ε := by simpa using (h₀ 0).const_mul_left a
  have h₂ : (fun x : ℝ => (1 + Real.log x) ^ A) =o[atTop] fun x => x ^ ε :=
    (((Real.isLittleO_const_log_atTop (c := 1)).isBigO.add (isBigO_refl _ _)).pow A).trans_isLittleO (h₀ A)
  have h₃ := (((((h₂.const_mul_left A).const_mul_left 2).add (h₁ c)).add (h₁ 1)).const_mul_left C).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₃] with p h
  exact (le_abs_self _).trans (h.trans_eq (abs_of_nonneg (by positivity)))

end CanonicalLiftHeightBound
open CanonicalLiftHeightBound

theorem hFinal (sm : HSmall) (li : CanonicalThetaHeight.SmallHeightCanonicalLiftOfTheta) (ri : VersalFamily.HRigid 2) (pa : VersalFamily.HPairing 2) (hS : AppellHumbert₂.StSymplectic) (hP : SiegelFamily.StPeriod) :
    HFinal := by
  intro W B L
  have R : Rigid W.family := lRigid 2 W.family B (pa 3 W) (ri 3 W)
  have key (g : ℕ) : ∃ (A : ℕ) (C : ℝ), 0 < g → ∀ (p : ℕ) P j (D : DeligneModule g p P j) v e x f, IsPrimeOver p v → Ordinary p P →
      (W.family g).p₀ ≤ p → (W.family g).IsLift D v e x f →
      ∃ x' f', (W.family g).IsLift D v e x' f' ∧ height x' ≤ C * (2 * (A * (1 + Real.log p) ^ A) + 2 * g + 1) := by
    by_cases hg : 0 < g
    swap
    · exact ⟨0, 0, fun h => absurd h hg⟩
    obtain ⟨A, hA⟩ := sm W g hg (B g hg)
    obtain ⟨C, hC⟩ := li W g (B g hg) fun y y' c w e e' => R e e' hg hg
    refine ⟨A, C, fun _ p P j D v e x f hv o hp hx => ?_⟩
    have on : (W.family g).IsPointOfBase (e ∘ x) := fun f hf => by
      have := congrArg e (hx.on f hf)
      rw [map_zero] at this
      rw [← this]
      exact (DFunLike.congr_fun (MvPolynomial.comp_aeval x e.toRatAlgHom) f).symm
    obtain ⟨T, τ, hτ, hT, per⟩ := exists_period hS hP ((B g hg).principal on)
    exact hC p P j D v e x f T τ _ hv hp hx hT per
      (hA p P j D e x f T τ hv.prime.two_le o ⟨hx.on, hx.unit, hx.similar⟩ hτ ⟨hT, per⟩)
  choose A C h using key
  refine ⟨fun g p => C g * (2 * (A g * (1 + Real.log p) ^ A g) + 2 * g + 1), fun g _ hε => eventually_le _ _ _ hε,
    fun {p v P} e hv o => ?_⟩
  obtain ⟨j, hj, hL⟩ := L p v P e hv o
  refine ⟨j, hj, fun g hg hp D => ?_⟩
  obtain ⟨x, f, hx⟩ := hL g hg hp D
  exact h g hg p P j D v e x f hv o hp hx

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
