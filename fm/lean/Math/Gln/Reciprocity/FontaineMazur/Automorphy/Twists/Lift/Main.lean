import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.TwistFamily
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Centre
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.SeparatingTestFunctions
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.TestFunctionProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals

open NumberField
open UnitaryLift (IsIsomorphicViaPlace chosenPlaceAbove₂)

namespace FontaineMazurTheory.Automorphy.Twists

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n r M p ν : ℕ} {a : Place E → Fin n → ℂ} {ψ : UnitaryLift.UnramifiedTraceCharacter E}

namespace Lift

variable {m : UnitaryLift.BorelRadicalQuotientMeasure E r} {κ : ℝ}

omit [IsCMField E] in
theorem exists_supercuspidal (w : Place E) (hn : 0 < n) : ∃ ρ : AutomorphicComparison.Rp (GL (Fin n) (AdelicSymplecticBasics.Fv E w)), AutomorphicRepresentationsGL.SC ρ := by
  obtain ⟨_, ⟨k, ρ, sc, rfl⟩, e⟩ := BaseChangeAndInduction.CyclicBaseChange₃.exists_supercuspidal_class_of_rank SimpleTraceFormula.simpleSupercuspidal_types E w hn
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := WeilDeligneTheory.ptV E w) sc.2.1, Fintype.card_fin] at e
  subst e
  exact ⟨ρ, sc⟩

open UnitaryConverseTheorem.UnipotentIntegralDecay UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics in
theorem realPlaceWhittakerVectorBound_holds (unr : UnitaryLift.Unr E) (glob : UnitaryWhittaker.Glob ψ m) (σ₀ : UnitaryLift.Sigma0 ψ r κ) {κ' : ℝ} (h : r * |κ'| + 3 * MM (UnitaryLift.OddUnitaryIndex r) ≤ κ) :
    UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ κ' := by
  have hκ : MM (UnitaryLift.OddUnitaryIndex r) ≤ κ := by linarith [MM_index_pos (ι := UnitaryLift.OddUnitaryIndex r), show 0 ≤ r * |κ'| by positivity]
  refine ⟨ex_w, fun t => ⟨⟨w_cont hκ t, fun g g' e _ => by simp only [w_eq, e], fun ν hν e g =>
    w_eqv hκ t glob.1 hν (mem_Ginf_iff_finiteComponent_eq_one.2 fun v => e ⟨v, by simp⟩) g, w_inf t h, by simp⟩,
    fun ν a b g => w_eqv hκ t glob.1 a b g, w_L1 hκ t glob.1, w_fix hκ t m, fun σ φ β hσ hφ hβ h0 hh hne x => ?_⟩⟩
  exact contains hκ t glob.1 (UnitaryWhittaker.base.2.2.2.1 E _ _ (UnitaryWhittaker.unitaryDatumG E r) unr) hσ hφ.1
    ((glob.2.2.2.1 σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1 hβ hh hne x

theorem formsBound (bad : AreBadPrimes E M p) (hψ : ψ.χ = psi E) (hr : 1 ≤ r) (bound : TwistBound a M p r ν)
    {σ₀ : UnitaryLift.Sigma0 ψ r κ} {f : ∀ v : UnitaryLift.V E, UnitaryLift.LocalOddUnitary r v → ℂ} {c₁ k : ℕ} (hk : 2 ≤ k) (sc : ∀ w, AutomorphicRepresentationsGL.SC (σ₀.τ0 w)) (y : UnitaryLift.V E → ℂ)
    (H : ∀ c σ 𝒲, HasType m σ₀ M (p ^ c₁) (p ^ c) σ 𝒲 → (∀ v, IsOver M v → ∃ W ∈ 𝒲 v, UnitaryLift.OddUnitaryWhittakerIntegral W (f v) ≠ 0) →
      (∀ v, IsOver M v → IsIsomorphicViaPlace (chosenPlaceAbove₂ v) (𝒲 v) ((σ₀.τ0 (chosenPlaceAbove₂ v).1).tw (y v))) ∧ ∃ τ, IsExactLift 𝒲 0 (fun _ => k) τ) :
    FormsBound a m σ₀ f M p c₁ (10 * ν) := by
  by_cases some : ∃ c ≥ c₁, ∃ σ 𝒲, HasType m σ₀ M (p ^ c₁) (p ^ c) σ 𝒲 ∧ ∀ v, IsOver M v → ∃ W ∈ 𝒲 v, UnitaryLift.OddUnitaryWhittakerIntegral W (f v) ≠ 0
  swap
  · exact ⟨1, differentiableOn_const 1, one_ne_zero, fun _ _ => ⟨1, fun s _ _ => by simp; positivity,
      fun c le σ 𝒲 h pairs => absurd ⟨c, le, σ, 𝒲, h, pairs⟩ some⟩⟩
  obtain ⟨c₀, le₀, σ', 𝒲₀, h₀, pairs₀⟩ := some
  obtain ⟨iso₀, τ₀, lift₀⟩ := H _ _ _ h₀ pairs₀
  obtain ⟨_, _, -, sat₀⟩ := exists_parameters bad hψ hr h₀ lift₀
  obtain ⟨Γ, diff, ne, hΓ⟩ := bound τ₀ _ _
    (isTwist bad hr h₀ lift₀ le₀ hk lift₀ (fun v hv => ⟨_, _, sc _, iso₀ v hv, iso₀ v hv⟩) sat₀)
  refine ⟨Γ, diff, ne, fun A hA => ?_⟩
  obtain ⟨C, strip, hC⟩ := hΓ A hA
  have one : (1 : ℝ) ≤ p := mod_cast bad.prime.one_le
  refine ⟨|C| * p ^ (ν * 4 ^ (2 * r + 1) * A), fun s h h' => (strip s h h').trans ?_, fun c le σ 𝒲 h pairs => ?_⟩
  · gcongr
    exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) (one_le_pow₀ one))
  obtain ⟨iso, τ, lift⟩ := H _ _ _ h pairs
  obtain ⟨t, e, par, sat⟩ := exists_parameters bad hψ hr h lift
  obtain ⟨F, hF, eq, small⟩ := hC _ τ _ (isTwist bad hr h lift le hk lift₀ (fun v hv => ⟨_, _, sc _, iso v hv, iso₀ v hv⟩) sat)
  refine ⟨t, par, F, hF, fun s hs => (eq s hs).trans (congrArg _ (tprod_congr fun w => congrArg _ ?_)), fun s hs => (small s hs).trans ?_⟩
  · exact Fintype.prod_equiv (.prodCongr (.refl _) (e w)) _ _ fun _ => rfl
  · rw [mul_assoc |C|, ← pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ one (by linarith [(ν * c * A).zero_le])) (by positivity) (abs_nonneg C)) (Real.exp_nonneg _)

end Lift

open Lift in
theorem exists_inner (bad : AreBadPrimes E M p) (hψ : ψ.χ = psi E) (hr : 1 ≤ r) (h : TwistBound a M p r ν)
    (m : UnitaryLift.BorelRadicalQuotientMeasure E r) (A : ℕ) :
    ∃ (κ : ℝ) (σ₀ : UnitaryLift.Sigma0 ψ r κ) (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀) (f : ∀ v : UnitaryLift.V E, UnitaryLift.LocalOddUnitary r v → ℂ) (c₁ : ℕ),
      UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ 0 ∧ UnitaryWhittaker.UnfoldingIdentity m σ₀ ∧ (∀ v, IsOver M v → IsCuspidalTest (ψ.at v) (f v)) ∧
      IsProfile M A (profile M t.w f) ∧ centralSum M (p ^ c₁) (profile M t.w f) ≠ 0 ∧
      FormsBound a m σ₀ f M p c₁ (10 * ν) := by
  have glob := (UnitaryWhittaker.endGlob_all E r ψ bad.unramified hr).2 m
  have split {v : UnitaryLift.V E} (hv : IsOver M v) := split_of_isOver bad (.inl hv) (chosenPlaceAbove₂ v)
  let κ : ℝ := r * |(A : ℝ)| + 3 * UnitaryConverseTheorem.UnipotentIntegralDecay.MM (UnitaryLift.OddUnitaryIndex r)
  obtain ⟨k₁, discrete⟩ := UnitaryWhittaker.existsRealPlaceGenericComponent_holds r κ
  obtain ⟨k₂, lifts⟩ := exists_exactLift r hr
  choose D inf decay gen using fun w => discrete E ψ w (k₁ + k₂ + 2) (by omega) 0
  choose ρ sc using fun w : Place E => exists_supercuspidal w (2 * r).succ_pos
  obtain ⟨v₀, hv₀⟩ := exists_isOver (E := E) bad.two_dvd
  let σ₀ : UnitaryLift.Sigma0 ψ r κ := ⟨D, decay, gen, {(chosenPlaceAbove₂ v₀).1}, by simp, by simpa using split hv₀, ρ, fun w _ => sc w⟩
  have h0 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ 0 := realPlaceWhittakerVectorBound_holds bad.unramified glob σ₀ (by simp [κ]; positivity)
  obtain ⟨t, ht⟩ := h0.1
  choose! f ne test parts using fun v (hv : IsOver M v) =>
    exists_isolating (chosenPlaceAbove₂ v) (UnitaryLift.tOK E ψ bad.unramified v) (split hv) (sc _)
  obtain ⟨c₁, sum⟩ := exists_centralSum_ne_zero bad.pos bad.prime bad.not_dvd ht test ne
  choose! I F total isolates using fun v (hv : IsOver M v) => parts v hv _ <| finite_twistValues glob σ₀ sc bad.pos hv (split hv) <|
    not_divides_of_coprime hv ((bad.prime.coprime_iff_not_dvd.2 bad.not_dvd).symm.pow_right c₁)
  obtain ⟨x, sum⟩ := exists_summand bad.pos I F (fun v hv x => (isolates v hv x).test) total sum
  choose! y₀ unique using fun v hv => (isolates v hv (x v)).unique
  have tests (v hv) := (isolates v hv (x v)).test
  refine ⟨κ, σ₀, t, _, c₁, h0, UnitaryConverseTheorem.FundamentalDomainUnfolding.core UnitaryWhittaker.base bad.unramified hr glob h0, tests,
    isProfile_profile hψ bad.pos (realPlaceWhittakerVectorBound_holds bad.unramified glob σ₀ le_rfl) t tests, sum,
    formsBound bad hψ hr h (k := k₁ + k₂ + 2) (by omega) sc y₀ fun c σ 𝒲 type pairs => ?_⟩
  choose! y iso using fun v hv => (isolates v hv (x v)).twist _ (type.components.1 v) (pairs v hv)
  refine ⟨fun v hv => unique v hv _ (type.components.1 v) (pairs v hv) _ (iso v hv) ⟨_, σ, 𝒲, y, type, iso, rfl⟩,
    lifts E bad.unramified κ ψ m σ₀ 0 _ (fun _ => by omega) inf σ 𝒲 (fun _ => y v₀)
      ⟨type.cusp, type.generic, type.components, type.contains, fun w hw => ?_⟩⟩
  obtain rfl := Finset.mem_singleton.1 hw
  have move {v : UnitaryLift.V E} (w : UnitaryLift.Ov v) {ρ} (i : IsIsomorphicViaPlace w (𝒲 v) ρ) : IsIsomorphicViaPlace (UnitaryLift.atO w.1) (𝒲 (UnitaryLift.orb w.1)) ρ := by
    obtain ⟨w, hw⟩ := w
    obtain rfl := UnitaryWhittaker.Pl.orb_eq hw
    exact i
  exact move _ (iso v₀ hv₀)

end FontaineMazurTheory.Automorphy.Twists
