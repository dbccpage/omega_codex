import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions AutomorphyLiftingStatement NormFunctor.FiniteLevelCharacter
noncomputable section
namespace Classicality
namespace CyclotomicSquareCharacter
variable {l : ℕ} [Fact l.Prime]

lemma cyc_sq (c : ℕ) : ∃ C : Subgroup (ZMod (l ^ (c + 1)))ˣ, IsCyclic C ∧ ∀ u, u ^ 2 ∈ C := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    refine ⟨⊤, ?_, fun _ ↦ Subgroup.mem_top _⟩
    have : IsCyclic (ZMod (l ^ (0 + 1)))ˣ := by
      rw [zero_add, pow_one]; infer_instance
    exact Subgroup.isCyclic_of_le le_top
  · exact NormFunctor.CyclotomicSquareCharacterKernel.sq_cyc (by omega)

lemma psi_ex (c : ℕ) : ∃ ψ : G →* (Ql l)ˣ, ∀ g, ψ g = 1 ↔ sqChi l (c + 1) g = 1 := by
  obtain ⟨C, hC, hsq⟩ := cyc_sq (l := l) c
  obtain ⟨χi, hχ⟩ := NormFunctor.CyclotomicSquareCharacterKernel.inj_char (Γ := C) (Ql l)
  let f : G →* C := (sqChi l (c + 1)).codRestrict C fun g ↦ by
    simpa [sqChi] using hsq (cyclotomicCharModPow₂ l (c + 1) g)
  refine ⟨χi.comp f, fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, (injective_iff_map_eq_one' χi).1 hχ]
  constructor
  · intro h; simpa [f] using congrArg (fun y : C ↦ (y : (ZMod (l ^ (c + 1)))ˣ)) h
  · intro h; exact Subtype.ext (by simpa [f] using h)

lemma psi_pow {c : ℕ} {ψ : G →* (Ql l)ˣ} (hψ : ∀ g, ψ g = 1 ↔ sqChi l (c + 1) g = 1) (g : G) (e : ℕ) :
    ψ g ^ e = 1 ↔ sqChi l (c + 1) g ^ e = 1 := by
  rw [← map_pow, ← map_pow, hψ]

lemma smooth_of_ker_eq_ker_sqChi {c : ℕ} {ψ : G →* (Ql l)ˣ} (hψ : ∀ g, ψ g = 1 ↔ sqChi l (c + 1) g = 1) (L : Fld)
    [FiniteDimensional ℚ L] : LocalLiftingRing.Sm (Gal L) ψ := by
  refine ⟨L ⊔ cyc (l ^ (c + 1)), fd_sup inferInstance (finiteDimensional_cyclotomic_prime_pow _), fun g _ hg ↦ ?_⟩
  exact (hψ g).2 (NormFunctor.CyclotomicSquareCharacterKernel.sqChi_eq_one_of_mem_cyclotomicSqKernel (gal_sup_le_cyclotomicSqKernel c L hg))

end CyclotomicSquareCharacter
end Classicality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions AutomorphyLiftingStatement NormFunctor.FiniteLevelCharacter
noncomputable section
namespace Classicality
namespace ComparisonPlaces
open T
variable {l : ℕ} [Fact l.Prime]

lemma not_dvd_over {L : Fld} [NumberField L] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (c : ℕ) :
    ¬ l ^ (c + 1) ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) ^ 2 - 1 := by
  obtain ⟨f, hf, e⟩ := AutomorphyLiftingStatement.card_pow (k := L) inferInstance hP (Fact.out : l.Prime) hl
  rw [e]; intro hd
  have h1 : l ∣ (l ^ f) ^ 2 - 1 := (dvd_pow_self l (by omega : c + 1 ≠ 0)).trans hd
  have h2 : l ∣ (l ^ f) ^ 2 := dvd_pow (dvd_pow_self l (by omega)) two_ne_zero
  have pos : 1 ≤ (l ^ f) ^ 2 := Nat.one_le_pow _ _ (pow_pos (Fact.out : l.Prime).pos _)
  have h3 := Nat.dvd_sub h2 h1
  rw [Nat.sub_sub_self pos] at h3
  exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 h3)

lemma mem_cA_of_sqChi_ne_one {L : Fld} [NumberField L] [IsCMField L] {E₀ : Fld} {c : ℕ} {w : AdelicSymplecticBasics.Pl L} {φ : G}
    (hs : UnitarySimilitudeShimura.SplitE E₀ w) (hF : FrAt w φ) (hn : sqChi l (c + 1) φ ≠ 1) : w ∈ PointReducibility.cA (l := l) c E₀ L := by
  obtain ⟨P, hO, hFr⟩ := hF
  refine ⟨hs, ?_⟩
  have e : Ideal.absNorm w.asIdeal = Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := by
    rw [hO.2, Ideal.absNorm_apply]; exact Submodule.cardQuot_apply _
  rw [e]
  by_cases hl : (l : Zb) ∈ P
  · exact not_dvd_over hO.1 hl c
  · intro hd; exact NormFunctor.CyclotomicSquareCharacterKernel.not_mem_cyclotomicSquareKer hn ((frobenius_mem_cyclotomicSqKernel_iff hO.1 hl hFr).2 hd)

lemma clause (L : Fld) [NumberField L] [IsCMField L] (E₀ : Fld) (c : ℕ) (ψ : G →* (Ql l)ˣ)
    (hψ : ∀ g, ψ g = 1 ↔ sqChi l (c + 1) g = 1)
    (h1 : ∀ (Z : Finset (AdelicSymplecticBasics.Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ∉ Z ∧
      cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M) :
    ∀ (Y : Finset (AdelicSymplecticBasics.Pl L)), ∀ g ∈ Gal L, ∀ K : Fld, FiniteDimensional ℚ K → ∃ w φ, w ∉ Y ∧ cP w ≠ w ∧
      (ψ g ≠ 1 → w ∈ PointReducibility.cA (l := l) c E₀ L) ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal K := by
  intro Y g hg K hK
  have fdN : FiniteDimensional ℚ ↥(L ⊔ cyc (l ^ (c + 1))) := fd_sup inferInstance (finiteDimensional_cyclotomic_prime_pow _)
  obtain ⟨w, φ, hY, -, hc, hs, hF, hM⟩ := h1 Y g hg (K ⊔ (L ⊔ cyc (l ^ (c + 1)))) (fd_sup hK fdN)
  rw [mem_Gal_sup] at hM
  refine ⟨w, φ, hY, hc, fun hne ↦ mem_cA_of_sqChi_ne_one hs hF ?_, hF, hM.1⟩
  have h1' : sqChi l (c + 1) (g⁻¹ * φ) = 1 := NormFunctor.CyclotomicSquareCharacterKernel.sqChi_eq_one_of_mem_cyclotomicSqKernel (gal_sup_le_cyclotomicSqKernel c L hM.2)
  have : φ = g * (g⁻¹ * φ) := by group
  rw [this, map_mul, h1', mul_one]
  exact fun h ↦ hne ((hψ g).2 h)

end ComparisonPlaces
end Classicality
end
end
section
open NumberField Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions AutomorphyLiftingStatement NormFunctor.FiniteLevelCharacter
noncomputable section
namespace Classicality
namespace CyclotomicNontrivialFrobenius
open T
variable {l : ℕ} [Fact l.Prime]

lemma norm_Ol_le_one (r : Ol l) : ‖(r : Ql l)‖ ≤ 1 := by
  have := r.2
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at this
  exact this

lemma ovP_finite (L : Fld) [NumberField L] : (UnitaryTraceFormula.ovP L l).Finite := by
  have h0 : Ideal.span {((l : ℕ) : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw ↦ ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]; exact hw

lemma chi_one {L : Fld} {χ : G → (Ol l)ˣ} (h : AutomorphyLiftingStatement.IsHom (Gal L) χ) : χ 1 = 1 := by
  have e := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  have := congrArg (· * (χ 1)⁻¹) e
  simpa using this.symm

lemma not_dvd_of_norm {c q n : ℕ} (hq : q ≠ 0) (h : ‖(l : Ql l)‖ ^ (c + 1) < ‖(q : Ql l) ^ n - 1‖) :
    ¬ l ^ (c + 1) ∣ q ^ n - 1 := by
  rintro ⟨m, hm⟩
  have q1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq)
  have e : (q : Ql l) ^ n - 1 = ((q ^ n - 1 : ℕ) : Ql l) := by push_cast [Nat.cast_sub q1]; ring
  rw [e, hm] at h
  push_cast at h
  rw [norm_mul, norm_pow] at h
  have hm1 : ‖(m : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) m
  have : ‖(l : Ql l)‖ ^ (c + 1) * ‖(m : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) :=
    mul_le_of_le_one_right (by positivity) hm1
  linarith

lemma big_frob {L : Fld} [NumberField L] [IsCMField L] {E₀ : Fld} {c e : ℕ} (χ : G → (Ol l)ˣ)
    (h1 : ∀ (Z : Finset (AdelicSymplecticBasics.Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ∉ Z ∧
      cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M)
    (hH : AutomorphyLiftingStatement.IsHom (Gal L) χ) (hC : ContinuousOn (fun g ↦ (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L))
    (hN : ∀ (w : AdelicSymplecticBasics.Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    {g : G} (hg : g ∈ Gal L) (hb : ‖(l : Ql l)‖ ^ (c + 1) < ‖(((χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖) :
    ∃ φ ∈ Gal L, sqChi l (c + 1) φ ^ e ≠ 1 := by
  let x : G → Ql l := fun h ↦ ((χ h : Ol l) : Ql l)
  set δ := ‖(l : Ql l)‖ ^ (c + 1)
  have δ0 : 0 < δ := pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) _
  have hpow : ∀ h, (((χ h ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) = x h ^ (2 * e) := fun h ↦ by simp [x]
  rw [hpow] at hb
  have hca : ContinuousAt (fun h ↦ x h ^ (2 * e)) g :=
    (hC.pow (2 * e)).continuousAt ((isOpen_Gal L).mem_nhds hg)
  have hU : (fun h ↦ x h ^ (2 * e)) ⁻¹' Metric.ball (x g ^ (2 * e)) δ ∈ 𝓝 g :=
    hca.preimage_mem_nhds (Metric.ball_mem_nhds _ δ0)
  have hV : (fun k ↦ g * k) ⁻¹' ((fun h ↦ x h ^ (2 * e)) ⁻¹' Metric.ball (x g ^ (2 * e)) δ) ∈ 𝓝 (1 : G) := by
    apply (continuous_const_mul g).continuousAt.preimage_mem_nhds
    rw [mul_one]; exact hU
  obtain ⟨N, hNf, hNV⟩ := LocalLiftingRing.nhds_Gal hV
  obtain ⟨w, φ, hwZ, -, -, -, hF, hM⟩ := h1 (ovP_finite (l := l) L).toFinset g hg (N ⊔ L) (fd_sup hNf inferInstance)
  rw [mem_Gal_sup] at hM
  have hφ : φ = g * (g⁻¹ * φ) := by group
  have hφL : φ ∈ Gal L := hφ ▸ mul_mem hg hM.2
  have hφU : ‖x φ ^ (2 * e) - x g ^ (2 * e)‖ < δ := by
    have := hNV hM.1
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, mul_inv_cancel_left] at this
    exact this
  have hw : w ∉ UnitaryTraceFormula.ovP L l := fun h ↦ hwZ ((ovP_finite (l := l) L).mem_toFinset.2 h)
  set q := Ideal.absNorm w.asIdeal
  have hq := hN w φ hw hF
  have hprod : x φ * (q : Ql l) = 1 := by
    have e1 := hH φ hφL φ⁻¹ (inv_mem hφL)
    rw [mul_inv_cancel, chi_one hH] at e1
    have e2 := congrArg (fun u : (Ol l)ˣ ↦ ((u : Ol l) : Ql l)) e1.symm
    simp only [Units.val_mul, Units.val_one] at e2
    rw [hq] at e2
    simpa [x] using e2
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, mul_zero] at hprod; exact zero_ne_one hprod
  have hxle : ‖x φ‖ ≤ 1 := norm_Ol_le_one _
  have key : δ < ‖(q : Ql l) ^ (2 * e) - 1‖ := by
    have h3 : δ < ‖x φ ^ (2 * e) - 1‖ := by
      by_contra hc; replace hc := not_lt.1 hc
      have := IsUltrametricDist.norm_add_le_max (x g ^ (2 * e) - x φ ^ (2 * e)) (x φ ^ (2 * e) - 1)
      rw [sub_add_sub_cancel, norm_sub_rev (x g ^ (2 * e)) (x φ ^ (2 * e))] at this
      exact absurd (this.trans (max_le hφU.le hc)) (not_le.2 hb)
    have h4 : x φ ^ (2 * e) - 1 = -(x φ ^ (2 * e) * ((q : Ql l) ^ (2 * e) - 1)) := by
      have : x φ ^ (2 * e) * (q : Ql l) ^ (2 * e) = 1 := by rw [← mul_pow, hprod, one_pow]
      linear_combination this
    rw [h4, norm_neg, norm_mul, norm_pow] at h3
    calc δ < ‖x φ‖ ^ (2 * e) * ‖(q : Ql l) ^ (2 * e) - 1‖ := h3
      _ ≤ 1 * ‖(q : Ql l) ^ (2 * e) - 1‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) hxle
      _ = _ := one_mul _
  have nd := not_dvd_of_norm hq0 key
  obtain ⟨P, hO, hFr⟩ := hF
  have hl : (l : Zb) ∉ P := fun h ↦ hw (by
    show (l : 𝓞 L) ∈ w.asIdeal
    rw [← hO.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  have ecard : Nat.card (𝓞 L ⧸ P.under (𝓞 L)) = q := by
    rw [hO.2]; exact (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply _).symm
  refine ⟨φ, hφL, fun h ↦ nd ?_⟩
  have v : ((sqChi l (c + 1) φ ^ e : (ZMod (l ^ (c + 1)))ˣ) : ZMod (l ^ (c + 1))) =
      ((q ^ (2 * e) : ℕ) : ZMod (l ^ (c + 1))) := by
    simp only [sqChi, MonoidHom.comp_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val, cyclotomicCharModPow_frobenius hO.1 hl hFr, ecard]
    push_cast; ring
  exact (NormFunctor.CyclotomicSquareCharacterKernel.unit_eq_one _ v (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq0))).1 h

end CyclotomicNontrivialFrobenius
end Classicality
end
end
section
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open IwahoriModel (Rank)
noncomputable section
namespace Classicality
namespace PointReducibility

theorem comparisonCharacterOfRayClass_holds : ComparisonCharacterOfRayClass := by
  intro hP hR
  unfold ComparisonCharacterExists T.ForallBoundedGaloisData
  intro _ l _ E L _ _ q U _ _ F Z hFo hZo hB 𝒢 hO
  obtain ⟨ψ, hψ⟩ := CyclotomicSquareCharacter.psi_ex (l := l) 𝒢.c
  have h1 := (hP hR L 𝒢.E₀ hO.base.1).1
  refine ⟨ψ, fun a _ b _ ↦ map_mul ψ a b, CyclotomicSquareCharacter.smooth_of_ker_eq_ker_sqChi hψ L, fun e e0 eE ↦ ?_,
    ComparisonPlaces.clause L 𝒢.E₀ 𝒢.c ψ hψ h1⟩
  have r4 : Rank.r + Rank.r + (Rank.r + Rank.r) = 4 * Rank.r := by ring
  rw [r4] at eE
  obtain ⟨g, hg, hb⟩ := hO.big e e0 (by omega)
  obtain ⟨φ, hφ, hne⟩ := CyclotomicNontrivialFrobenius.big_frob 𝒢.χ h1 hO.chi.1 hO.chi.2.1 hO.chi.2.2 hg hb
  exact ⟨φ, hφ, fun h ↦ hne ((CyclotomicSquareCharacter.psi_pow hψ φ e).1 h)⟩

end PointReducibility
end Classicality

end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenericElementEnumeration
def Enum : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (ℓ : ℕ → ℕ), (∀ n, (ℓ n).Prime ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n)) →
  ∃ (d : ℕ) (w : ℕ → Fin d → Pl L) (φ : ℕ → Fin d → G), ∀ n, Function.Injective (w n) ∧
    (∀ v : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal ↔ ∃ j, w n j = v) ∧ ∀ j, FrAt (w n j) (φ n j)
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
def GenAt (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (w : Pl L) (t : ℕ → F.𝒬t.T F.I n) : Prop :=
  t 0 = 1 ∧ ∀ k, 1 ≤ k → k ≤ 2 * Rank.r → ∃ i, F.twistedPlaceIndex n i = (w, k) ∧ t k = MvPolynomial.X i
def FrobeniusEigenvalueCondition {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z) (φ : ℕ → G) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → 𝒢.χU (fun n => (φ n)⁻¹) ^ i ≠ 1) ∧ ∀ x ∈ eig (𝒢.ρ fun n => (φ n)⁻¹).val,
    (∀ y ∈ eig (𝒢.ρ fun n => (φ n)⁻¹).val, x ≠ 𝒢.χU (fun n => (φ n)⁻¹) * y) ∧
    ∀ y ∈ eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val, ∀ e : ℤ, x * y ≠ (𝒢.χU (fun n => (φ n)⁻¹) ^ e : (Ql l)ˣ)
def heckeSequenceValue {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F) (t : ∀ n, ℕ → F.𝒬t.T F.I n) (k : ℕ) : Ql l :=
  Z.ζ (cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (t n k)))
def limitCharacterInvFrobenius {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z) (φ : ℕ → G) : Ql l := 𝒢.χU fun n => (φ n)⁻¹
def rootsM {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z) (φ : ℕ → G) : Multiset (Ql l) :=
  (eig (𝒢.ρ fun n => (φ n)⁻¹).val).map (fun x => limitCharacterInvFrobenius 𝒢 φ ^ Rank.r * x) +
    (eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map (fun y => limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r - 1) / y)
def LocalHypothesesAtPlaces {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
    (𝒢 : PointGaloisData Z) (ℓ : ℕ → ℕ) (w : ℕ → Pl L) (φ : ℕ → G) (t : ∀ n, ℕ → F.𝒬t.T F.I n) : Prop :=
  ∀ n, (ℓ n).Prime ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ (∀ v : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal → v ∈ 𝒢.W n) ∧
    ((ℓ n : ℕ) : 𝓞 L) ∈ (w n).asIdeal ∧ FrAt (w n) (φ n) ∧ GenAt F n (w n) (t n)
end
def LocNz : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (ℓ : ℕ → ℕ) (w : ℕ → Pl L) (φ : ℕ → G)
  (t : ∀ n, ℕ → F.𝒬t.T F.I n), LocalHypothesesAtPlaces 𝒢 ℓ w φ t →
  (∀ (w' : ℕ → Pl L) (φ' : ℕ → G), (∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (w' n).asIdeal ∧ FrAt (w' n) (φ' n)) → FrobeniusEigenvalueCondition 𝒢 φ') →
  Z.ζ (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n)))) ≠ 0
def ZetaLim : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (a : ℕ → ℕ) (u : AutomorphyLiftingStatement.Ql l),
  (∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K) →
  Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = u
def FrConj : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (cx : G), AutomorphicRepresentationsGL.IsCx cx → ∀ (w : Pl L) (φ : G),
  FrAt w φ → FrAt (cP w) (cx * φ * cx⁻¹)
def HeckeValueEqSatakeEsymm : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (ℓ : ℕ → ℕ) (w : ℕ → Pl L) (φ : ℕ → G)
  (t : ∀ n, ℕ → F.𝒬t.T F.I n), LocalHypothesesAtPlaces 𝒢 ℓ w φ t → (∀ n, FrAt (cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹)) →
  (𝒢.χU (fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹) : Ql l) = limitCharacterInvFrobenius 𝒢 φ ∧
  ((fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) |> Z.ζ) = limitCharacterInvFrobenius 𝒢 φ ∧
  ∀ k ≤ 2 * Rank.r, limitCharacterInvFrobenius 𝒢 φ ^ (k * (k - 1) / 2) * heckeSequenceValue Z t k = (rootsM 𝒢 φ).esymm k
def HeckeValueEqSatakeEsymmOf : Prop := BoundaryPointStatements.PointFactorsThroughUltrafilter → ZetaLim → HeckeValueEqSatakeEsymm
def heckeK {K : Type} [CommRing K] (N : ℕ) (c : K) (τ : ℕ → K) : Polynomial K :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.monomial (N - j) ((-1) ^ j * c ^ (j * (j - 1) / 2) * τ j)
def ResNz : Prop := ∀ (K : Type) [Field K] (N : ℕ) (c : K) (τ : ℕ → K) (A : Multiset K), A.card = N →
  (∀ k ≤ N, c ^ (k * (k - 1) / 2) * τ k = A.esymm k) → (∀ i, 1 ≤ i → i ≤ N → c ^ i ≠ 1) → (∀ x ∈ A, ∀ y ∈ A, c * x ≠ y) →
  (∏ i ∈ Finset.Icc 1 N, (c ^ i - 1)) * Polynomial.resultant (heckeK N c τ) ((heckeK N c τ).comp (Polynomial.C c * Polynomial.X)) N N ≠ 0
def GenNVal : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (ℓ : ℕ → ℕ) (t : ∀ n, ℕ → F.𝒬t.T F.I n) (c : Ql l),
  ((fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) |> Z.ζ) = c →
  Z.ζ (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n)))) =
    (∏ i ∈ Finset.Icc 1 (2 * Rank.r), (c ^ i - 1)) * Polynomial.resultant (heckeK (2 * Rank.r) c (heckeSequenceValue Z t))
      ((heckeK (2 * Rank.r) c (heckeSequenceValue Z t)).comp (Polynomial.C c * Polynomial.X)) (2 * Rank.r) (2 * Rank.r)
theorem genVal_of (hE : Enum) (hL : LocNz) : GenericElementValue.GenVal := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 bad
  obtain ⟨ℓ, hℓ, hgen⟩ := h𝒢.ell bad
  refine ⟨ℓ, hℓ, fun g hg => ?_⟩
  choose t ht using hg
  obtain ⟨d, w, φ, hw⟩ := hE L ℓ fun n => ⟨(hℓ n).1, (hℓ n).2.2.1⟩
  have hm : ∀ n j, ((ℓ n : ℕ) : 𝓞 L) ∈ (w n j).asIdeal := fun n j => ((hw n).2.1 _).2 ⟨j, rfl⟩
  have hs : ∀ n, {v : Pl L | ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal} = Set.range (w n) := fun n => Set.ext fun v => (hw n).2.1 v
  have hg : ∀ n, g n = ∏ j, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n (w n j)) := fun n => by
    rw [(ht n).1, hs n, finprod_mem_range (hw n).1, finprod_eq_prod_of_fintype]
  have e : (cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (g n))) =
      ∏ j, cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n (w n j)))) := by
    funext n
    simp only [hg, map_prod, cR, Finset.prod_apply]
  rw [e, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun j _ => hL l E L q U F Z hF hZ hB 𝒢 h𝒢 ℓ (fun n => w n j) (fun n => φ n j)
    (fun n => t n (w n j)) (fun n => ⟨(hℓ n).1, (hℓ n).2.2.1, (hℓ n).2.2.2, hm n j, (hw n).2.2 j,
      ((ht n).2 _ (hm n j))⟩) hgen
end GenericElementEnumeration
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G)

noncomputable section
namespace Classicality
namespace FrobeniusEnumeration
theorem frAt_ex (L : Fld) [NumberField L] (w : Pl L) : ∃ φ, FrAt w φ := by
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L w
  haveI := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  exact ⟨φ, P, ⟨hP, hu⟩, hφ⟩
theorem enum_one (L : Fld) [NumberField L] {ℓ : ℕ} (hp : ℓ.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) :
    ∃ w : Fin (Module.finrank ℚ L) → Pl L, Function.Injective w ∧ ∀ v : Pl L, ((ℓ : ℕ) : 𝓞 L) ∈ v.asIdeal ↔ ∃ j, w j = v := by
  letI : IwahoriModel.Rank := ⟨1, Nat.one_pos⟩
  set T := IsDedekindDomain.primesOverFinset (Ideal.span {((ℓ : ℕ) : ℤ)}) (𝓞 L)
  have hc : T.card = Module.finrank ℚ L := IwahoriModel.PlacesOverCount.card_over hp hs
  have hg : ∀ P : T, ∃ v : Pl L, v.asIdeal = P.1 ∧ ((ℓ : ℕ) : 𝓞 L) ∈ v.asIdeal := fun P => IwahoriModel.PlacesOverCount.of_over hp P.2
  choose g hg1 hg2 using hg
  let e : Fin (Module.finrank ℚ L) ≃ T := (finCongr hc.symm).trans T.equivFin.symm
  refine ⟨fun j => g (e j), fun a b h => e.injective (Subtype.ext ?_), fun v => ⟨fun hv => ?_, ?_⟩⟩
  · have := congrArg (fun v : Pl L => v.asIdeal) h
    simpa only [hg1] using this
  · let P : T := ⟨v.asIdeal, IwahoriModel.PlacesOverCount.mem_over hp v hv⟩
    refine ⟨e.symm P, IsDedekindDomain.HeightOneSpectrum.ext ?_⟩
    simp only [Equiv.apply_symm_apply, hg1, P]
  · rintro ⟨j, rfl⟩
    exact hg2 _
end FrobeniusEnumeration
theorem FrobeniusEnumeration.enum_holds : GenericElementEnumeration.Enum := by
  intro L _ _ ℓ hℓ
  choose w hw using fun n => FrobeniusEnumeration.enum_one L (hℓ n).1 (hℓ n).2
  choose φ hφ using fun n j => FrobeniusEnumeration.frAt_ex L (w n j)
  exact ⟨_, w, φ, fun n => ⟨(hw n).1, (hw n).2, hφ n⟩⟩
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

noncomputable section
namespace Classicality
namespace UniversalHeckeEvaluation
open GenericElementEnumeration (heckeK)
def universalHeckePolynomial (N : ℕ) : Polynomial (MvPolynomial (Option ℕ) ℤ) := heckeK N (MvPolynomial.X none) fun j => MvPolynomial.X (some j)
def universalHeckeResultant (N : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  Polynomial.resultant (universalHeckePolynomial N) ((universalHeckePolynomial N).comp (Polynomial.C (MvPolynomial.X none) * Polynomial.X)) N N
theorem hpK_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c : R) (τ : ℕ → R) :
    (heckeK N c τ).map f = heckeK N (f c) (f ∘ τ) := by
  simp [heckeK, Polynomial.map_sum, Polynomial.map_monomial]
theorem aeval_universalHeckeResultant {R : Type} [CommRing R] [Algebra ℤ R] (N : ℕ) (x : Option ℕ → R) : MvPolynomial.aeval x (universalHeckeResultant N) =
    Polynomial.resultant (heckeK N (x none) (x ∘ some)) ((heckeK N (x none) (x ∘ some)).comp
      (Polynomial.C (x none) * Polynomial.X)) N N := by
  have e0 : MvPolynomial.aeval x (universalHeckeResultant N) = (MvPolynomial.aeval x).toRingHom (universalHeckeResultant N) := rfl
  rw [e0, universalHeckeResultant, ← Polynomial.resultant_map_map, Polynomial.map_comp, universalHeckePolynomial, hpK_map]
  have h1 : (MvPolynomial.aeval (R := ℤ) x).toRingHom (MvPolynomial.X none) = x none := MvPolynomial.aeval_X x none
  have h2 : ((MvPolynomial.aeval (R := ℤ) x).toRingHom ∘ fun j => MvPolynomial.X (some j)) = x ∘ some :=
    funext fun j => MvPolynomial.aeval_X x (some j)
  have h3 : (Polynomial.C (MvPolynomial.X none) * Polynomial.X).map (MvPolynomial.aeval (R := ℤ) x).toRingHom =
      Polynomial.C (x none) * Polynomial.X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, h1]
  rw [h1, h2, h3]
theorem pres_eq {R : Type} [CommRing R] (N ℓ : ℕ) (t : ℕ → R) :
    MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres N ℓ) = MvPolynomial.aeval (fun o => o.elim (ℓ : R) t) (universalHeckeResultant N) := by
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, aeval_universalHeckeResultant]
  rfl
theorem pi_aeval {ι σ K : Type} {T : ι → Type} [∀ i, CommRing (T i)] [∀ i, Algebra ℤ (T i)] [CommRing K] [Algebra ℤ K] (ψ : (∀ i, T i) →+* K)
    (x : ∀ i, σ → T i) (P : MvPolynomial σ ℤ) :
    ψ (fun i => MvPolynomial.aeval (x i) P) = MvPolynomial.aeval (fun s => ψ fun i => x i s) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e1 : ∀ i, MvPolynomial.aeval (x i) (MvPolynomial.C a) = (a : T i) := fun i => by
      rw [MvPolynomial.aeval_C, eq_intCast]
    have e2 : MvPolynomial.aeval (fun s => ψ fun i => x i s) (MvPolynomial.C a) = (a : K) := by
      rw [MvPolynomial.aeval_C, eq_intCast]
    rw [e2]
    simp only [e1]
    exact map_intCast ψ a
  | add p r hp hr =>
    simp only [map_add]
    rw [← hp, ← hr]
    exact map_add ψ (fun i => MvPolynomial.aeval (x i) p) (fun i => MvPolynomial.aeval (x i) r)
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [← hp]
    exact map_mul ψ (fun i => MvPolynomial.aeval (x i) p) (fun i => x i s)
end UniversalHeckeEvaluation
open GenericElementEnumeration in
theorem UniversalHeckeEvaluation.genNVal_holds : GenNVal := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZo hB 𝒢 h𝒢 ℓ t c hc
  let ψ : (∀ n, F.𝒬t.T F.I n) →+* Ql l := Z.ζ.comp (RingHom.pi fun n =>
    (MvPolynomial.C.comp ((Z.ρW n : F.𝒬t.WeylInvariantLevelRing F.I n →+* F.𝒬₂.WeylInvariantLevelRing F.I n).comp (F.𝒬t.tW F.I n))).comp (Pi.evalRingHom _ n))
  have hψ : ∀ b, ψ b = Z.ζ (cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (b n))) := fun b => rfl
  have hℓ : ψ (fun n => (ℓ n : F.𝒬t.T F.I n)) = c := by
    rw [hψ, ← hc]
    congr 1
    funext n
    simp [cR]
  have hX : (fun o : Option ℕ => ψ (fun n => o.elim (ℓ n : F.𝒬t.T F.I n) (t n))) = fun o => o.elim c (heckeSequenceValue Z t) := by
    funext o
    rcases o with _ | k
    · exact hℓ
    · rfl
  have hg : (fun n => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n)) = (∏ i ∈ Finset.Icc 1 (2 * Rank.r),
      ((fun n => (ℓ n : F.𝒬t.T F.I n)) ^ i - 1)) *
      fun n => MvPolynomial.aeval (fun o => o.elim (ℓ n : F.𝒬t.T F.I n) (t n)) (UniversalHeckeEvaluation.universalHeckeResultant (2 * Rank.r)) := by
    funext n
    simp only [WeightedShifting.heckeResultantGenericElement, Pi.mul_apply, Finset.prod_apply, Pi.sub_apply, Pi.pow_apply, Pi.one_apply, UniversalHeckeEvaluation.pres_eq]
    congr 1
  change ψ (fun n => WeightedShifting.heckeResultantGenericElement (2 * Rank.r) (ℓ n) (t n)) = _
  have h2 := UniversalHeckeEvaluation.pi_aeval ψ (fun n o => o.elim (ℓ n : F.𝒬t.T F.I n) (t n)) (UniversalHeckeEvaluation.universalHeckeResultant (2 * Rank.r))
  rw [hX, UniversalHeckeEvaluation.aeval_universalHeckeResultant] at h2
  rw [hg, map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_pow, map_one, hℓ]
end Classicality
end
end
section

open Polynomial

noncomputable section
namespace Classicality
namespace ResultantNonvanishing
open GenericElementEnumeration (heckeK)
theorem exists_fin {K : Type} (A : Multiset K) : ∃ α : Fin (Multiset.card A) → K, A = Finset.univ.val.map α := by
  refine ⟨fun i => A.toList.get (i.cast (Multiset.length_toList A).symm), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList A]
  congr 1
  apply List.ext_get <;> simp
theorem hpK_eq {K : Type} [Field K] (c : K) (τ : ℕ → K) (A : Multiset K)
    (hτ : ∀ k ≤ Multiset.card A, c ^ (k * (k - 1) / 2) * τ k = A.esymm k) :
    heckeK (Multiset.card A) c τ = (A.map fun t => X - C t).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, heckeK]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, hτ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ← C_mul_X_pow_eq_monomial]
  simp only [C_mul, C_pow, C_neg, C_1]
  ring
theorem res_eig {K : Type} [Field K] {N : ℕ} (c : K) (α : Fin N → K) :
    resultant (∏ i, (X - C (α i))) ((∏ i, (X - C (α i))).comp (C c * X)) N N = ∏ i, ∏ j, (c * α i - α j) := by
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin N)), (X - C (α i)).Monic := fun i _ => monic_X_sub_C _
  have hd : (∏ i, (X - C (α i))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ hm]; simp
  have hg : ((∏ i, (X - C (α i))).comp (C c * X)).natDegree ≤ N := by
    refine natDegree_comp_le.trans ?_
    rw [hd]
    calc _ ≤ N * 1 := Nat.mul_le_mul le_rfl ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = N := mul_one N
  conv_lhs => enter [3]; rw [← hd]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left (r := α i) (hg := hg), eval_comp]
  simp [eval_prod]
end ResultantNonvanishing
open GenericElementEnumeration in
theorem ResultantNonvanishing.resNz_holds : GenericElementEnumeration.ResNz := by
  intro K _ N c τ A hA hτ hc hne
  subst hA
  obtain ⟨α, hα⟩ := ResultantNonvanishing.exists_fin A
  have hmem : ∀ i, α i ∈ A := fun i => hα ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  have hp : heckeK (Multiset.card A) c τ = ∏ i, (X - C (α i)) := by
    rw [ResultantNonvanishing.hpK_eq c τ A hτ, Finset.prod_eq_multiset_prod]
    conv_lhs => rw [hα]
    rw [Multiset.map_map]
    rfl
  rw [hp, ResultantNonvanishing.res_eig]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2
    (hc i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2)) (Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hne _ (hmem i) _ (hmem j)))
end Classicality
end
end
