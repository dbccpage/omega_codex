import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.MatricesUnderExtension
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ScalarMatrices
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalValues
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.ChebotarevPrime
section

open ChangeOfWeight Filter NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem zMoreX_of_unit (hQ : T.AuxiliaryLevelDataExists) (hP : UnitPointStatements.PointOverMoreOperators) (hu : UnitPointStatements.HeckeValuesMutuallyInverse) : EsymmValueStatements.ZMoreX := by
  intro l q _
  obtain ⟨n₀, h⟩ := CoefficientSequence.extraPlacesInjectiveIndex_of hQ hP l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix s1 s2 s3 s4 s5 s6 s7 s8
  obtain ⟨E0, 𝒬', ix', X', eV, eE, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h E L U Λ 𝒬 X J S ix s1 s2 s3 s4 s5 s6 s7 s8
  exact ⟨E0, 𝒬', ix', X', eV, eE, CoefficientSequence.ccSeq X' ix', a1, a2, a3, a4, a5, a6, a7,
    fun i => CoefficientSequence.coefficientSequence_isUnitPolyCoeffSeq hu X' J S ix' E0 a4 a2 a8 a3 s2 a7 s6 s7 i,
    fun i k j hk hj => CoefficientSequence.ccSeq_eq X' ix' a8 i k j hk hj⟩
end Classicality

end
end
section

noncomputable section
namespace Classicality
theorem zMoreX_holds (hQ : T.AuxiliaryLevelDataExists) (hP : UnitPointStatements.PointOverMoreOperators) : EsymmValueStatements.ZMoreX :=
  zMoreX_of_unit hQ hP zUnit_holds
end Classicality

end
end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrobeniusValueNearOne
open UnitNormEstimates CharacterValueNorm₂ FrobeniusElementChoice
variable {l : ℕ} [Fact l.Prime]

theorem prod_near {p x : Ql l} {δ : ℝ} (hx : ‖x‖ = 1) (hp : ‖p - 1‖ ≤ δ) (hx1 : ‖x - 1‖ ≤ δ) :
    ‖p * x⁻¹ - 1‖ ≤ δ := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have e : p * x⁻¹ - 1 = ((p - 1) - (x - 1)) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_inv, hx, inv_one, mul_one]
  exact sub_le hp hx1

theorem frob_near {L : Fld} [NumberField L] {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hfr : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    {v : Pl L} {φ : G} (hv : v ∉ UnitaryTraceFormula.ovP L l) (hφ : FrAt v φ) (hd : l ∣ Ideal.absNorm v.asIdeal - 1) :
    ‖cv χ φ - 1‖ ≤ ‖(l : Ql l)‖ := by
  have hφL := frL hφ
  have e := hfr v φ hv hφ
  have ev : cv χ φ⁻¹ = (Ideal.absNorm v.asIdeal : Ql l) := by
    unfold cv; rw [e]; simp
  have hN := norm_pos v
  obtain ⟨k, hk⟩ := hd
  have hN2 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN.ne')
  rw [hk] at hN2
  have hN1 : (Ideal.absNorm v.asIdeal : Ql l) - 1 = (l : Ql l) * k := by
    rw [← hN2]; push_cast; ring
  have h1 : cv χ φ - 1 = cv χ φ * (1 - cv χ φ⁻¹) := by
    rw [mul_sub, mul_one, ← charValue_mul hχ hφL ((Gal L).inv_mem hφL), mul_inv_cancel, charValue_one₂ hχ]
  rw [h1, norm_mul, norm_charValue_eq_one, one_mul, ev, ← norm_neg, neg_sub, hN1, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nat_le_one k)

theorem rho_one {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {S : ℕ → Set (Pl L)} {m : ℕ}
    {r : (ℕ → G) → GL (Fin m) (Ql l)} (hs : IsInternalSequenceRep L U S r) : r 1 = 1 := by
  have h := hs.mul 1 1 (fun _ => (Gal L).one_mem) (fun _ => (Gal L).one_mem)
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

end FrobeniusValueNearOne
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open IwahoriModel (Rank)

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open SatakeSubmultiset UnitNormEstimates CharacterValueNorm₂ FrobeniusElementChoice FrobeniusValueNearOne

theorem centralChoice_holds : Classicality.SmallDeterminantDefs.PrincipalPlacePairChoice := by
  intro hP hR _ l _ E L _ _ q U _ _ F Z hF hZ hBd 𝒢 h𝒢 e i
  have hχ := h𝒢.chi.1
  have hfr := h𝒢.chi.2.2
  obtain ⟨g₂, hg₂, h4⟩ := h𝒢.big 2 (by norm_num) (Nat.le_add_left 2 _)
  have h4' : ‖(l : Ql l)‖ ^ (𝒢.c + 1) < ‖cv 𝒢.χ g₂ ^ 4 - 1‖ := by
    have e4 : (((𝒢.χ g₂ ^ (2 * 2) : (Ol l)ˣ) : Ol l) : Ql l) = cv 𝒢.χ g₂ ^ 4 := by
      unfold cv; push_cast; rfl
    rw [← e4]; exact h4
  obtain ⟨M₀, hM₀fd, hM₀⟩ := cont_fin L 𝒢.χ hχ h𝒢.chi.2.1 (𝒢.c + 1)
  haveI := hM₀fd
  obtain ⟨M', hM'fd, hM'eq, -⟩ := FramedDeformation.ReSt.seqLim_holds l L U (fun n => (F.PlacesWithAuxiliary n : Set (Pl L))) Rank.r 𝒢.ρ ∅
    hF.cof h𝒢.seq (by simp)
  choose φ hφ using fun n => FramedDeformation.ReSt.frobEx_holds L (F.Λ.w n i)
  have hTS : ∀ n, modulusPlaces 𝒢 ⊆ F.PlacesWithAuxiliary n := fun n =>
    (Finset.erase_subset _ _).trans (by
      unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces; exact Finset.subset_union_left.trans Finset.subset_union_left)
  have hvT : ∀ n, F.Λ.w n i ∉ modulusPlaces 𝒢 := fun n h => (hF.unitaryGlobal.off n i).1 (Finset.mem_of_mem_erase h)
  have H := fun n => by
    haveI := hM'fd n
    exact FrobeniusPlacePairChoice.level hP hR h𝒢.base.1 hχ hfr hg₂ h4' hM₀ (M' n) (modulusPlaces 𝒢) (e n) (F.PlacesWithAuxiliary n) (hTS n) (hvT n) (hφ n)
  choose w w' φw φw' γ hwS hwS' hcw hcw' hsp hsp' hW hW' hfw hfw' hx0 hx1 hγ using H
  have hΛ₂ : ∀ n (u : Pl L), u ∉ F.PlacesWithAuxiliary n → ∀ a, u ≠ F.Λ₂.w n a := by
    intro n u hu a
    induction a using Fin.addCases with
    | left j =>
      obtain ⟨h, -⟩ := hF.dbl.fst n j
      rw [← h]; intro hh; apply hu; rw [hh]; unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces; simp
    | right j =>
      obtain ⟨h, -⟩ := hF.dbl.snd n j
      rw [← h]; intro hh; apply hu; rw [hh]; unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces; simp
  have hSS : ∀ n (u : Pl L), u ∉ F.PlacesWithAuxiliary n → u ∉ F.S := fun n u hu h => hu (by unfold UnitaryHeckeFrame.PlacesWithAuxiliary WeightedShifting.addTaylorWilesPlaces; simp [h])
  choose iw hiw using fun n => hF.all₂ n (w n) Rank.r true (hSS n _ (hwS n)) (hcw n) (hΛ₂ n _ (hwS n)) le_rfl
  choose iw' hiw' using fun n => hF.all₂ n (w' n) Rank.r true (hSS n _ (hwS' n)) (hcw' n) (hΛ₂ n _ (hwS' n)) le_rfl
  have hWm : ∀ n, w n ∈ 𝒢.W n := fun n => by
    show w n ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (F.PlacesWithAuxiliary n)
    exact ⟨hwS n, hcw n, hsp n, hW n⟩
  have hWm' : ∀ n, w' n ∈ 𝒢.W n := fun n => by
    show w' n ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (F.PlacesWithAuxiliary n)
    exact ⟨hwS' n, hcw' n, hsp' n, hW' n⟩
  have hφL : ∀ n, φ n ∈ Gal L := fun n => frL (hφ n)
  have hwL : ∀ n, φw n ∈ Gal L := fun n => frL (hfw n)
  have hwL' : ∀ n, φw' n ∈ Gal L := fun n => frL (hfw' n)
  have hIa : IsGaloisSequence L (fun n => (φ n)⁻¹) := fun n => (Gal L).inv_mem (hφL n)
  have hIb : IsGaloisSequence L (fun n => (φw n)⁻¹) := fun n => (Gal L).inv_mem (hwL n)
  have hIc : IsGaloisSequence L (fun n => (φw' n)⁻¹) := fun n => (Gal L).inv_mem (hwL' n)
  have hA := h𝒢.chU _ hIb
  have hB := h𝒢.chU _ hIc
  have hA1 := lim_norm hA (fun n => unit_norm _)
  have hB1 := lim_norm hB (fun n => unit_norm _)
  refine ⟨φ, w, w', φw, φw', iw, iw', γ, fun n => ?_, hA1, hB1, ?_⟩
  · exact ⟨hφ n, hWm n, hWm' n, hwS n, hwS' n, hfw n, hfw' n, hiw n, hiw' n, hγ n, hcw' n⟩
  have hm := h𝒢.seq.mul
  have hIcba : IsGaloisSequence L ((fun n => (φw' n)⁻¹) * (fun n => (φw n)⁻¹) * (fun n => (φ n)⁻¹)) := fun n =>
    (Gal L).mul_mem ((Gal L).mul_mem (hIc n) (hIb n)) (hIa n)
  have e1 : 𝒢.ρ ((fun n => (φw' n)⁻¹) * (fun n => (φw n)⁻¹) * (fun n => (φ n)⁻¹)) = 1 := by
    refine (hM'eq 1 ((fun n => (φw' n)⁻¹) * (fun n => (φw n)⁻¹) * (fun n => (φ n)⁻¹))
      (fun _ => (Gal L).one_mem) hIcba (Filter.Eventually.of_forall fun n => ?_)).symm.trans (rho_one h𝒢.seq)
    simpa [mul_assoc] using (Gal (M' n)).inv_mem (hx1 n)
  rw [hm ((fun n => (φw' n)⁻¹) * (fun n => (φw n)⁻¹)) (fun n => (φ n)⁻¹)
    (fun n => (Gal L).mul_mem (hIc n) (hIb n)) hIa, hm _ _ hIc hIb] at e1
  have hdet : (𝒢.ρ fun n => (φ n)⁻¹).val.det * (𝒢.ρ fun n => (φw n)⁻¹).val.det *
      (𝒢.ρ fun n => (φw' n)⁻¹).val.det = 1 := by
    have := congrArg (fun g : GL (Fin Rank.r) (Ql l) => g.val.det) e1
    simp only [Units.val_mul, Matrix.det_mul, Units.val_one, Matrix.det_one] at this
    rw [← this]; ring
  have hpos : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n :=
    hF.cof (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop 1)
  have hev : ∀ᶠ n in (U : Filter ℕ), ‖(((𝒢.χ (φw n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) *
      (((𝒢.χ (φw' n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ := by
    filter_upwards [hpos] with n hn
    have hd : l ∣ Ideal.absNorm (F.Λ.w n i).asIdeal - 1 :=
      (dvd_pow_self l (by omega : n ≠ 0)).trans (F.Λ.tw n i).dvd
    have hov : F.Λ.w n i ∉ UnitaryTraceFormula.ovP L l := by
      obtain ⟨h, -⟩ := hF.dbl.fst n i
      rw [h]; exact (hF.generalLinearData.off n _).1
    have h1 := frob_near hχ hfr hov (hφ n) hd
    have h2 : ‖cv 𝒢.χ (φ n * φw n * φw' n) - 1‖ ≤ ‖(l : Ql l)‖ :=
      (hM₀ _ (hx0 n)).trans (pow_le_of_le_one (norm_nonneg _) (nat_le_one l) (Nat.succ_ne_zero _))
    have h3 := prod_near (norm_charValue_eq_one _ _) h1 h2
    have e3 : cv 𝒢.χ (φw n)⁻¹ * cv 𝒢.χ (φw' n)⁻¹ = cv 𝒢.χ (φ n) * (cv 𝒢.χ (φ n * φw n * φw' n))⁻¹ := by
      rw [charValue_inv hχ (hwL n), charValue_inv hχ (hwL' n), charValue_mul hχ ((Gal L).mul_mem (hφL n) (hwL n)) (hwL' n),
        charValue_mul hχ (hφL n) (hwL n)]
      have := charValue_ne_zero 𝒢.χ (φ n)
      field_simp
    exact e3 ▸ h3
  have hAB := lim_near (hA.mul hB) hev
  have hAB1 : ‖(𝒢.χU (fun n => (φw n)⁻¹) : Ql l) * (𝒢.χU (fun n => (φw' n)⁻¹) : Ql l)‖ ≤ 1 := by
    rw [norm_mul, hA1, hB1, mul_one]
  rw [hdet, ← mul_pow, norm_sub_rev]
  exact lt_of_le_of_lt (pow_near hAB1 hAB _) (FramedDeformation.ReSt.lNorm_holds l).2

end Classicality
end
end
