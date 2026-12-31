import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.UltrafilterLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.ConjugatePlaces
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical Pointwise

noncomputable section
namespace Classicality.FrobeniusSeparation
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.ClosedCharacterValues Classicality.TwistedRepFiniteCoefficients

variable {l : ℕ} [Fact l.Prime]

theorem conj_mem_gal_of_complexConj {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] {g : G} (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L := by
  have h := Subgroup.smul_mem_pointwise_smul g (MulAut.conj c) (Gal L) hg
  rw [CMBaseChange.conj_smul_gal_of_isCx hc L] at h
  simpa using h

theorem frob_ex {L : Fld} [NumberField L] (w : Pl L) : ∃ φ, FrAt w φ := by
  obtain ⟨P, hP⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ (K := L) w
  have := hP.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  exact ⟨φ, P, hP, hφ⟩

theorem frob_gal {L : Fld} {w : Pl L} {φ : G} (h : FrAt w φ) : φ ∈ Gal L := by
  obtain ⟨P, -, hφ⟩ := h; exact hφ.1

theorem norm_subfieldIntegers_unit {E : Cf l} (u : (OE E)ˣ) : ‖((u : OE E) : Ql l)‖ = 1 := by
  have h1 := ((mem_subfieldIntegers_iff₂ _).1 (u : OE E).2).2
  have h2 := ((mem_subfieldIntegers_iff₂ _).1 ((u⁻¹ : (OE E)ˣ) : OE E).2).2
  have h3 : ((u : OE E) : Ql l) * (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : OE E) : Ql l), norm_nonneg (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l)]

theorem coe_subfieldIntegers_unit_inv {E : Cf l} (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l) = ((u : OE E) : Ql l)⁻¹ := by
  have h3 : ((u : OE E) : Ql l) * (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  exact eq_inv_of_mul_eq_one_right h3

theorem coe_subfieldIntegers_unit_ne_zero {E : Cf l} (u : (OE E)ˣ) : ((u : OE E) : Ql l) ≠ 0 := fun h0 => by
  have := norm_subfieldIntegers_unit u; rw [h0, norm_zero] at this; exact zero_ne_one this

theorem coe_integerRing_unit_inv (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ := by
  have h3 : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  exact eq_inv_of_mul_eq_one_right h3

theorem mem_firstBlock_iff (m : ℕ) (a : Fin (2 * m)) : a ∈ firstBlock m ↔ a.val < m := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    simp [posB]
  · intro h
    exact Finset.mem_image.2 ⟨⟨a.val, h⟩, Finset.mem_univ _, by simp [posB]⟩

theorem inv_pow_near (x : Ql l) (N : ℕ) (hx : ‖x‖ = 1) (h : ‖x ^ N - 1‖ < 1) : ‖x⁻¹ ^ N - 1‖ < 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have e : x⁻¹ ^ N - 1 = -(x ^ N - 1) * x⁻¹ ^ N := by
    rw [inv_pow]; field_simp; ring
  rw [e, norm_mul, norm_neg, norm_pow, norm_inv, hx, inv_one, one_pow, mul_one]; exact h

section
variable [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M : Fld}

theorem th_inv (hΘ : Θ.Ok S N₀ M E₀ cx) {g : G} (hg : g ∈ Gal L) : Θ.θ g⁻¹ = (Θ.θ g)⁻¹ := by
  have h1 : Θ.θ 1 = 1 := by
    have : Θ.θ 1 * Θ.θ 1 = 1 * Θ.θ 1 := by rw [← hΘ.hom.1 1 (one_mem _) 1 (one_mem _), mul_one, one_mul]
    exact mul_right_cancel this
  rw [eq_inv_iff_mul_eq_one, ← hΘ.hom.1 _ (inv_mem hg) _ hg, inv_mul_cancel, h1]

theorem th_pow_val (hΘ : Θ.Ok S N₀ M E₀ cx) {g : G} (hg : g ∈ Gal L) : (((Θ.θ g : Ol l) : Ql l)) ^ Θ.l₂ = 1 := by
  have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hΘ.hom.2.2 g hg)
  simpa using this

theorem twisted_tau_separation (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ)
    (θ₀ θ₁ : Fin q → (OE E)ˣ)
    (hat : ∀ n i φ, FrAt (Λ.w n i) φ → (((θ₀ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ φ⁻¹ : (Ol l)ˣ) : Ol l) ∧
      (((θ₁ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ (𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l))
    (hτ : ∀ z, ‖(((τ z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1 ∧ ‖(((τc z : (OE E)ˣ) : OE E) : Ql l) ^ N₀ - 1‖ < 1) (i : Fin q) :
    ∃ a₀ a₁ : Ql l, a₀ ^ Θ.l₂ = 1 ∧ a₁ ^ Θ.l₂ = 1 ∧ a₀ ≠ a₁ ∧ ∀ a,
      ‖((((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : (OE E)ˣ) : OE E) : Ql l) / if a ∈ firstBlock Rank.r then a₀ else a₁) ^ N₀ - 1‖ < 1 := by
  obtain ⟨φ, hφ⟩ := frob_ex (Λ.w 0 i)
  have hφL := frob_gal hφ
  have hcφ : 𝒢.cx * φ * 𝒢.cx⁻¹ ∈ Gal L := conj_mem_gal_of_complexConj h.base.2.2.2 L hφL
  obtain ⟨z₁, z₂, hz, hzz⟩ := h.thetaFrobeniusValues i
  obtain ⟨e1, e2⟩ := hzz 0 φ hφ
  obtain ⟨a0, a1⟩ := hat 0 i φ hφ
  have c1 : 𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹ = (𝒢.cx * φ * 𝒢.cx⁻¹)⁻¹ := by group
  rw [th_inv hΘ hφL, e1] at a0
  rw [c1, th_inv hΘ hcφ, e2] at a1
  refine ⟨(((θ₀ i : (OE E)ˣ) : OE E) : Ql l), ((((θ₁ i : (OE E)ˣ) : OE E) : Ql l))⁻¹, ?_, ?_, ?_, fun a => ?_⟩
  · rw [a0, ← e1, ← th_inv hΘ hφL]; exact th_pow_val hΘ (inv_mem hφL)
  · rw [a1, ← e2, ← th_inv hΘ hcφ, ← c1]
    have : 𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹ ∈ Gal L := conj_mem_gal_of_complexConj h.base.2.2.2 L (inv_mem hφL)
    rw [inv_pow, th_pow_val hΘ this, inv_one]
  · rw [a0, a1, coe_integerRing_unit_inv, coe_integerRing_unit_inv, inv_inv]
    intro hc
    apply hz
    have : z₁⁻¹ = z₂ := Units.ext (Subtype.ext (by rw [coe_integerRing_unit_inv]; exact hc))
    rw [← this, mul_inv_cancel]
  · by_cases ha : a.val < Rank.r
    · rw [if_pos ((mem_firstBlock_iff _ a).2 ha)]
      have : blockRootsAtQ τ τc θ₀ θ₁ (i, a) = θ₀ i * τ (i, ⟨a.val, ha⟩) := dif_pos ha
      rw [this, Units.val_mul, Subring.coe_mul, mul_div_cancel_left₀ _ (coe_subfieldIntegers_unit_ne_zero _)]
      exact (hτ _).1
    · rw [if_neg (fun h' => ha ((mem_firstBlock_iff _ a).1 h'))]
      have : blockRootsAtQ τ τc θ₀ θ₁ (i, a) =
          (θ₁ i * τc (i, (⟨a.val - Rank.r, by have := a.isLt; omega⟩ : Fin Rank.r).rev))⁻¹ := dif_neg ha
      rw [this, coe_subfieldIntegers_unit_inv, Units.val_mul, Subring.coe_mul, div_inv_eq_mul, mul_inv, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (coe_subfieldIntegers_unit_ne_zero _), one_mul]
      exact inv_pow_near _ _ (norm_subfieldIntegers_unit _) (hτ _).2
end

end Classicality.FrobeniusSeparation
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.AuxiliaryPlaceNormLimit
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.ClosedCharacterValues Classicality.TwistedRepFiniteCoefficients Classicality.FrobeniusSeparation

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A)

theorem exists_invariant_esymm (n : ℕ) (i : Fin q) (k : ℕ) : ∃ y : 𝒬.WeylInvariantLevelRing J n, 𝒬.IsElementarySymmetricInvariant J n i k y := by
  refine ⟨⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k, ?_⟩, rfl⟩
  intro σ
  change MulSemiringAction.toRingHom _ _ σ (NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k) = _
  unfold NormFunctor.elementarySymmetricValue
  rw [map_sum]
  simp only [map_prod]
  have e : ∀ a, MulSemiringAction.toRingHom _ (𝒬.R J n) σ (𝒬.t J n (i, a) : 𝒬.R J n) = (𝒬.t J n (i, σ i a) : 𝒬.R J n) :=
    fun a => NormFunctor.DiamondLaurentRing.smul_t (W := NormFunctor.WQ q m) σ (i, a)
  simp only [e]
  exact NormFunctor.DiamondLaurentRing.esymm_comp_perm₂ (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) (σ i) k
end

variable {l : ℕ} [Fact l.Prime]

theorem nat_le (n : ℕ) : ‖(n : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) n

theorem norm_Q {L : Fld} [NumberField L] {q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData L l q U) (hU : (U : Filter ℕ) ≤ cofinite)
    (i : Fin q) : Tendsto (fun n => ((Ideal.absNorm (Λ.w n i).asIdeal : ℕ) : Ql l)) (U : Filter ℕ) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl1 : ‖(l : Ql l)‖ < 1 := by
    rw [show (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) from (map_natCast _ _).symm, PadicAlgCl.norm_extends,
      Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  have hl0 : 0 ≤ ‖(l : Ql l)‖ := norm_nonneg _
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hl1
  have hev : ∀ᶠ n in (U : Filter ℕ), K ≤ n := hU (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop K)
  filter_upwards [hev] with n hn
  rw [dist_eq_norm]
  have hN : Ideal.absNorm (Λ.w n i).asIdeal ≠ 0 := fun h0 => (Λ.w n i).ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨c, hc⟩ := (Λ.tw n i).dvd
  have e : ((Ideal.absNorm (Λ.w n i).asIdeal : ℕ) : Ql l) - 1 = (l : Ql l) ^ n * (c : Ql l) := by
    have h2 := congrArg (Nat.cast (R := Ql l)) hc
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)] at h2
    push_cast at h2; exact h2
  rw [e, norm_mul, norm_pow]
  calc ‖(l : Ql l)‖ ^ n * ‖(c : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n * 1 := mul_le_mul_of_nonneg_left (nat_le c) (pow_nonneg hl0 _)
    _ ≤ ‖(l : Ql l)‖ ^ K := by rw [mul_one]; exact pow_le_pow_of_le_one hl0 hl1.le hn
    _ < ε := hK

end Classicality.AuxiliaryPlaceNormLimit
end
end
section

open ChangeOfWeight Filter Topology NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.ConstantSequenceLimit
open Classicality.ScalarMatrixEigenvalues Classicality.IntegralCharacterApproximation Classicality.TwistedRepFiniteCoefficients Classicality.TwistedMatrixEntries Classicality.AuxiliaryPlaceNormLimit

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}

omit [IsDiscreteValuationRing (OE E)] in
theorem structureMap_eq_algebraMap (n : ℕ) : Z.Pk₂.𝒟.s n = algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) := by
  ext a
  apply Subtype.val_injective
  have h1 := Z.Pk₂.hD.hs n a
  rw [Z.Pk₂.hE.s, Z.Pk₂.hC.s] at h1
  exact h1

theorem z_const (hZ : Z.Ok) (o : OE E) :
    Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) o)) = (o : Ql l) := by
  have h := hZ.con o
  have e : Z.Pk₂.𝒟.al (IxG F.Lc.V Rank.r) o = fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) o) := by
    funext n; simp only [PrimeToPFunctor.al, RingHom.pi_apply, RingHom.comp_apply, structureMap_eq_algebraMap]
  rw [e] at h; exact h

omit [Rank] [IsDiscreteValuationRing (OE E)] in
theorem lp_lt : ‖(l : Ql l)‖ < 1 := by
  rw [show (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) from (map_natCast _ _).symm, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

def mkO (x : Ql l) (hE : x ∈ E) (h : ‖x‖ ≤ 1) : OE E := ⟨x, (mem_subfieldIntegers_iff₂ x).2 ⟨hE, h⟩⟩

theorem z_lim (hZ : Z.Ok) (hU : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0) (c : ℕ → OE E) (c₀ : Ql l)
    (hc : ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((c n : OE E) : Ql l) - c₀‖ ≤ ‖(l : Ql l)‖ ^ K) :
    Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c n))) = c₀ := by
  have hv1 : ∀ b, ‖Z.ζ b‖ ≤ 1 := fun b => ((mem_subfieldIntegers_iff₂ _).1 (hZ.val b)).2
  have hl0 : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : ∀ K : ℕ, ‖Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c n))) - c₀‖ ≤ ‖(l : Ql l)‖ ^ K := by
    intro K
    obtain ⟨n₀, hn₀⟩ := (hc K).exists
    have hlK : (l : Ql l) ^ K ≠ 0 := pow_ne_zero _ hl0
    let d : ℕ → OE E := fun n => if h : ‖((c n : OE E) : Ql l) - c₀‖ ≤ ‖(l : Ql l)‖ ^ K then
      mkO ((((c n : OE E) : Ql l) - ((c n₀ : OE E) : Ql l)) / (l : Ql l) ^ K)
        (div_mem (sub_mem ((mem_subfieldIntegers_iff₂ _).1 (c n).2).1 ((mem_subfieldIntegers_iff₂ _).1 (c n₀).2).1) (pow_mem (natCast_mem _ _) _)) (by
          rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hl0) _)]
          have : ((c n : OE E) : Ql l) - ((c n₀ : OE E) : Ql l) =
              (((c n : OE E) : Ql l) - c₀) + -(((c n₀ : OE E) : Ql l) - c₀) := by ring
          rw [this]; exact um2 _ _ _ h (by rw [norm_neg]; exact hn₀))
      else 0
    have hd : ∀ n, ‖((c n : OE E) : Ql l) - c₀‖ ≤ ‖(l : Ql l)‖ ^ K →
        ((c n : OE E) : Ql l) = ((c n₀ : OE E) : Ql l) + (l : Ql l) ^ K * ((d n : OE E) : Ql l) := by
      intro n hn
      simp only [d, dif_pos hn, mkO]
      field_simp; ring
    have hz := hU ((fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c n))) -
        (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c n₀))) -
        (l : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) ^ K *
          (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (d n)))) ((hc K).mono fun n hn => by
        have e : c n = c n₀ + (l : OE E) ^ K * d n := Subtype.ext (by rw [hd n hn]; push_cast; ring)
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
        rw [e, map_add, map_mul, map_pow, map_natCast, C_add, C_mul, C_pow, map_natCast]; ring)
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, z_const hZ, sub_sub, sub_eq_zero] at hz
    rw [hz]
    have : ((c n₀ : OE E) : Ql l) + (l : Ql l) ^ K * Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (d n))) - c₀ =
        (((c n₀ : OE E) : Ql l) - c₀) + (l : Ql l) ^ K * Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (d n))) := by ring
    rw [this]
    refine um2 _ _ _ hn₀ ?_
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hv1 _)
  by_contra hne
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hne)) (lp_lt (l := l))
  exact absurd (key K) (not_le.2 hK)

theorem ev_of_tendsto (f : ℕ → Ql l) (c₀ : Ql l) (h : Tendsto f (U : Filter ℕ) (𝓝 c₀)) (K : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ‖f n - c₀‖ ≤ ‖(l : Ql l)‖ ^ K :=
  ((Metric.tendsto_nhds.1 h) _ (lp_pos K)).mono fun n hn => by rw [dist_eq_norm] at hn; exact hn.le

theorem z_val (hZ : Z.Ok) (hU : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0) (u : ℕ → (OE E)ˣ) (t : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) (v c₀ : Ql l) (hc₀ : c₀ ≠ 0)
    (hv : Z.ζ (fun n => C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (((u n)⁻¹ : (OE E)ˣ) : OE E) * t n)) = v)
    (hu : Tendsto (fun n => (((u n : (OE E)ˣ) : OE E) : Ql l)) (U : Filter ℕ) (𝓝 c₀)) :
    Z.ζ (fun n => C (t n)) = c₀ * v := by
  have hinv : Tendsto (fun n => ((((u n)⁻¹ : (OE E)ˣ) : OE E) : Ql l)) (U : Filter ℕ) (𝓝 c₀⁻¹) := by
    have := hu.inv₀ hc₀
    refine this.congr fun n => ?_
    rw [Classicality.FrobeniusSeparation.coe_subfieldIntegers_unit_inv]
  have h1 := z_lim hZ hU (fun n => (((u n)⁻¹ : (OE E)ˣ) : OE E)) c₀⁻¹ (ev_of_tendsto _ _ hinv)
  have e : (fun n => (C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (((u n)⁻¹ : (OE E)ˣ) : OE E) * t n) :
        MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) =
      (fun n => (C (algebraMap (OE E) (F.𝒬₂.WeylInvariantLevelRing F.I n) (((u n)⁻¹ : (OE E)ˣ) : OE E)) :
        MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) *
        fun n => (C (t n) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) := by
    funext n; simp only [Pi.mul_apply, C_mul]
  rw [e, map_mul, h1] at hv
  rw [← hv, ← mul_assoc, mul_inv_cancel₀ hc₀, one_mul]

end Classicality.ConstantSequenceLimit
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

noncomputable section
namespace Classicality.TwistedGaloisDataStatements
open Classicality.UltrafilterThetaScalars

def R0P : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r)
  (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (N₀ : ℕ) (M : Fld) (j : ℤ)
  (S' : Finset (Pl L)) (J' : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt))
  (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool)
  (Pt : HeckeMonoidDatum (IwahoriModel.VH.UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)) (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt))
  (τ₂ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ) (η' : Fin q → OE E) (f : ℕ) (em : PadicHodge.Γ l → X.Lc.Emb) (T : Finset (PadicHodge.Γ l)),
  X.Ok J → IsHyperspecialOutsideLevel l J S → Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → 𝒢.Ok S ix Θ N₀ →
  ∀ g ∈ AutomorphyLiftingStatement.loc L 𝒢.V₀.P, (twistedGaloisData Z 𝒢 Θ N₀ j τ₂ η' f em T).r₀ (fun _ => g) = 𝒢.rj j g

def TwistedDeterminantCompatibility : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r)
  (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (N₀ : ℕ) (M : Fld) (j : ℤ)
  (τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ) (θ₀ θ₁ : Fin q → (OE E)ˣ),
  (U : Filter ℕ) ≤ cofinite → GeneralLinearGlobalData 𝒬 J ix → HasAllSplitOperators X ix S τ τc → Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx → 𝒢.Ok S ix Θ N₀ →
  (∀ n i φ, FrAt (Λ.w n i) φ → (((θ₀ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ φ⁻¹ : (Ol l)ˣ) : Ol l) ∧
    (((θ₁ i : (OE E)ˣ) : OE E) : Ql l) = ((Θ.θ (𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l)) →
  ∀ i (φ : ℕ → G), (∀ n, FrAt (Λ.w n i) (φ n)) →
    ‖(∏ a ∈ firstBlock Rank.r, (((blockRootsAtQ τ τc θ₀ θ₁ (i, a) : (OE E)ˣ) : OE E) : Ql l)) - (ultraTwistedRep 𝒢 Θ j fun n => (φ n)⁻¹).val.det‖ < 1

def TwistedHeckeValueIdentity : Prop := ∀ (l : ℕ) [Fact l.Prime] (r k : ℕ) (A : Matrix (Fin r) (Fin r) (Ql l)) (c χ : (Ql l)ˣ) (zk vk vr vrk : Ql l),
  0 < r → k ≤ r → A.det ≠ 0 → zk = (c : Ql l) ^ (-(k : ℤ)) * vk → vk * vr = vrk →
  (χ : Ql l) ^ (r * (r - 1) / 2) * vr = (eig A).esymm r →
  (0 < r - k → (χ : Ql l) ^ ((r - k) * (r - k - 1) / 2) * vrk = (eig A).esymm (r - k)) → (r - k = 0 → vrk = 1) →
  (χ : Ql l) ^ (k * (k - 1) / 2) * zk = ((eig ((c : Ql l) • A)).map fun x => (χ : Ql l) ^ (r - 1) / x).esymm k

end Classicality.TwistedGaloisDataStatements
end
end
section

open ChangeOfWeight Filter Topology NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.HeckeValueConvergence
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.TwistedRepFiniteCoefficients Classicality.FrobeniusSeparation Classicality.ConstantSequenceLimit

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M E₀ : Fld} {cx : G}

theorem chi_nat (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (w : Pl L) (φ : G) (hw : w ∉ UnitaryTraceFormula.ovP L l) (hφ : FrAt w φ) :
    ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) = ((𝒢.χ φ⁻¹ : Ol l) : Ql l) := by
  rw [h.chi.2.2 w φ hw hφ]; simp

theorem tendsto_character_heckeOperator (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (e : ℤ) (u : ℕ → (OE E)ˣ)
    (w : ℕ → Pl L) (φ : ℕ → G) (hw : ∀ n, w n ∉ UnitaryTraceFormula.ovP L l) (hφ : ∀ n, FrAt (w n) (φ n))
    (hu : ∀ n, (((u n : (OE E)ˣ) : OE E) : Ql l) =
      (((Θ.θ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) * ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l) ^ j) ^ e) :
    Tendsto (fun n => (((u n : (OE E)ˣ) : OE E) : Ql l)) (U : Filter ℕ)
      (𝓝 (((cU 𝒢 Θ j fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) ^ e)) := by
  have hγ : IsGaloisSequence L fun n => (φ n)⁻¹ := fun n => inv_mem (frob_gal (hφ n))
  have ht := eventually_eq_ultraTheta U Θ.θ Θ.l₂ hΘ.pr.1.pos hΘ.hom.2.2 _ hγ
  have hχ := h.chU _ hγ
  have hc : (((cU 𝒢 Θ j fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l)) =
      (thU U Θ.θ (fun n => (φ n)⁻¹) : Ql l) * (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ j := by
    rw [cU, Units.val_mul, Units.val_zpow_eq_zpow_val]
  have hne : (thU U Θ.θ (fun n => (φ n)⁻¹) : Ql l) * (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ j ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ (Units.ne_zero _))
  have hT : Tendsto (fun n => ((thU U Θ.θ (fun n => (φ n)⁻¹) : Ql l) *
      (((𝒢.χ (φ n)⁻¹ : Ol l) : Ql l)) ^ j) ^ e) (U : Filter ℕ) (𝓝 (((cU 𝒢 Θ j fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) ^ e)) := by
    rw [hc]
    refine ((continuousAt_zpow₀ _ e (Or.inl hne)).tendsto).comp (Tendsto.const_mul _ ?_)
    exact ((continuousAt_zpow₀ _ j (Or.inl (Units.ne_zero _))).tendsto).comp hχ
  refine hT.congr' (ht.mono fun n hn => ?_)
  simp only
  rw [hu n, chi_nat 𝒢 h (w n) (φ n) (hw n) (hφ n), ← hn]

theorem esymm_zero' {K : Type*} [CommRing K] (s : Multiset K) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem det_ne {k : ℕ} (A : GL (Fin k) (Ql l)) : A.val.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := (A⁻¹).val) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem eigenvalues_ultraTwistedRep (𝒢 : GaloisInput X) (j : ℤ) (γ : ℕ → G) :
    eig (ultraTwistedRep 𝒢 Θ j γ).val = (eig (𝒢.ρ γ).val).map ((cU 𝒢 Θ j γ : Ql l) * ·) := by
  rw [ultraTwistedRep, scalarGL_mul_val]; exact eig_smul _ _ (Units.ne_zero _)

theorem comparisonPlaces_anti {c : ℕ} {E₀ : Fld} {S S' : Finset (Pl L)} (hS : S ⊆ S') (wn : Fin q → Pl L) (w : Pl L)
    (hw : w ∈ WeightedShifting.ComparisonPlaces₃ l c E₀ (WeightedShifting.addTaylorWilesPlaces S' wn)) : w ∈ WeightedShifting.ComparisonPlaces₃ l c E₀ (WeightedShifting.addTaylorWilesPlaces S wn) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun h' => h1 ?_, h2, h3, h4⟩
  simp only [WeightedShifting.addTaylorWilesPlaces, Finset.mem_union] at h' ⊢
  rcases h' with (h' | h') | h'
  exacts [Or.inl (Or.inl (hS h')), Or.inl (Or.inr h'), Or.inr h']

theorem not_mem_of_mem_comparisonPlaces {c : ℕ} {E₀ : Fld} {S' : Finset (Pl L)} (wn : Fin q → Pl L) (w : Pl L)
    (hw : w ∈ WeightedShifting.ComparisonPlaces₃ l c E₀ (WeightedShifting.addTaylorWilesPlaces S' wn)) : w ∉ S' ∧ (∀ a, w ≠ wn a) ∧ cP w ≠ w := by
  obtain ⟨h1, h2, -, -⟩ := hw
  refine ⟨fun h' => h1 ?_, fun a h' => h1 ?_, h2⟩
  · simp only [WeightedShifting.addTaylorWilesPlaces, Finset.mem_union]; exact Or.inl (Or.inl h')
  · simp only [WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨a, Finset.mem_univ _, h'.symm⟩)

end Classicality.HeckeValueConvergence
end
end
section

open ChangeOfWeight Filter Topology NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality.HeckeEigenvalueField
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.TwistedRepFiniteCoefficients Classicality.FrobeniusSeparation Classicality.ConstantSequenceLimit Classicality.HeckeValueConvergence

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)]
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M : Fld} {J : LvJ L Rank.r}
  {S' : Finset (Pl L)} {J' : LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt)}
  {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {Pt : HeckeMonoidDatum (IwahoriModel.VH.UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)} {Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)}
  {χ : GLa L Rank.r →* (OE E)ˣ} {χp : X.Lc.dbl.G Rank.r →* (OE E)ˣ} {θ₀ θ₁ : Fin q → (OE E)ˣ} {τ τc : PlaceRankIndex q Rank.r → (OE E)ˣ}
  {j : ℤ} {η' : Fin q → OE E} {τ₂ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ}

theorem z_op (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (hZ : Z.Ok)
    (hU : ∀ b : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₂.WeylInvariantLevelRing X.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0)
    (hC : CharacterDeterminantTwist X 𝒢 Θ J S j S' J' χ χp θ₀ θ₁) (hR : TwRel X ix Z χ χp (shJ j) τ₂ η' θ₀)
    (hl' : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S') (w : ℕ → Pl L) (φ : ℕ → G) (k : ℕ) (b : Bool) (i : ∀ n, 𝒬.I n) (i₂ : ∀ n, 𝒬₂.I n)
    (hk : k ≤ Rank.r) (hw : ∀ n, w n ∉ S') (hφ : ∀ n, FrAt (w n) (φ n)) (hi : ∀ n, ix n (i n) = (w n, k, b))
    (hi₂ : ∀ n, ix₂ n (i₂ n) = (w n, k, b)) :
    Z.ζ (fun n => C (𝒬₂.tW X.I n (MvPolynomial.X (i₂ n)))) =
      ((cU 𝒢 Θ j fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) ^ (if b then (k : ℤ) else -k) * X.vT i := by
  have hv := hR.vT i i₂ fun n => (hi n).trans (hi₂ n).symm
  simp only [hi] at hv
  refine z_val (F := X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt) hZ hU (fun n => χ (heckeLocalElement (w n, k, b))) _ _ _
    (zpow_ne_zero _ (Units.ne_zero _)) hv ?_
  refine tendsto_character_heckeOperator 𝒢 h hΘ j _ _ w φ (fun n h' => hw n (hl' _ h')) hφ fun n => ?_
  exact hC.opT (w n) (φ n) k b (hw n) (hφ n) hk

theorem twisted_hecke_compatibility (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (hZ : Z.Ok)
    (hU : ∀ b : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬₂.WeylInvariantLevelRing X.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0)
    (hC : CharacterDeterminantTwist X 𝒢 Θ J S j S' J' χ χp θ₀ θ₁) (hR : TwRel X ix Z χ χp (shJ j) τ₂ η' θ₀)
    (hl' : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S') (hS : S ⊆ S') (hB : HasAllSplitOperators X ix S τ τc) (hr : 0 < Rank.r)
    (hgld : ∀ n i, (ix₂ n i).2.1 ≤ Rank.r)
    (hop0 : ∀ (w : ℕ → Pl L) (i : ∀ n, 𝒬.I n), (∀ n, ix n (i n) = (w n, 0, true)) → X.vT i = 1)
    (hop1 : ∀ (w : ℕ → Pl L) (k : ℕ) (i i' i'' : ∀ n, 𝒬.I n), (∀ n, ix n (i n) = (w n, k, false) ∧
      ix n (i' n) = (w n, Rank.r, true) ∧ ix n (i'' n) = (w n, Rank.r - k, true)) → X.vT i * X.vT i' = X.vT i'')
    (hHF : Classicality.TwistedGaloisDataStatements.TwistedHeckeValueIdentity) :
    ∀ (w : ℕ → Pl L) (φ : ℕ → G) (k : ℕ) (b : Bool) (i : ∀ n, 𝒬₂.I n),
      (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l 𝒢.c 𝒢.E₀ (WeightedShifting.addTaylorWilesPlaces S' (Λ.w n)) ∧ FrAt (w n) (φ n) ∧ ix₂ n (i n) = (w n, k, b)) →
      (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k * (k - 1) / 2) * Z.ζ (fun n => C (𝒬₂.tW X.I n (MvPolynomial.X (i n)))) =
        ((eig (ultraTwistedRep 𝒢 Θ j fun n => (φ n)⁻¹).val).map fun x =>
          if b then x else (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (Rank.r - 1) / x).esymm k := by
  intro w φ k b i₂ hw
  have hk : k ≤ Rank.r := by have := hgld 0 (i₂ 0); rw [(hw 0).2.2] at this; exact this
  have hoff := fun n => not_mem_of_mem_comparisonPlaces (Λ.w n) (w n) (hw n).1
  have hidx : ∀ k' b', k' ≤ Rank.r → ∃ i : ∀ n, 𝒬.I n, ∀ n, ix n (i n) = (w n, k', b') := fun k' b' hk' =>
    ⟨fun n => (hB.all n (w n) k' b' (fun h' => (hoff n).1 (hS h')) (hoff n).2.2 (hoff n).2.1 hk').choose,
      fun n => (hB.all n (w n) k' b' (fun h' => (hoff n).1 (hS h')) (hoff n).2.2 (hoff n).2.1 hk').choose_spec⟩
  obtain ⟨i, hi⟩ := hidx k b hk
  have hz := z_op 𝒢 h hΘ hZ hU hC hR hl' w φ k b i i₂ hk (fun n => (hoff n).1) (fun n => (hw n).2.1) hi
    (fun n => (hw n).2.2)
  have hρ : ∀ k' (i' : ∀ n, 𝒬.I n), 0 < k' → (∀ n, ix n (i' n) = (w n, k', true)) →
      (𝒢.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k' * (k' - 1) / 2) * X.vT i' = (eig (𝒢.ρ fun n => (φ n)⁻¹).val).esymm k' :=
    fun k' i' hk' hi' => h.hk w φ k' i' (fun n => ⟨comparisonPlaces_anti hS _ _ (hw n).1, (hw n).2.1, hi' n⟩) hk'
  rw [hz]
  cases b with
  | false =>
    obtain ⟨i', hi'⟩ := hidx Rank.r true le_rfl
    obtain ⟨i'', hi''⟩ := hidx (Rank.r - k) true (Nat.sub_le _ _)
    have h1 := hop1 w k i i' i'' fun n => ⟨hi n, hi' n, hi'' n⟩
    have key := hHF l Rank.r k (𝒢.ρ fun n => (φ n)⁻¹).val (cU 𝒢 Θ j fun n => (φ n)⁻¹) (𝒢.χU fun n => (φ n)⁻¹) _
      (X.vT i) (X.vT i') (X.vT i'') hr hk (det_ne _) rfl h1 (hρ _ i' hr hi') (fun hp => hρ _ i'' hp hi'')
      (fun h0 => hop0 w i'' fun n => by rw [hi'' n, h0])
    simp only [Bool.false_eq_true, if_false] at key ⊢
    rw [ultraTwistedRep, scalarGL_mul_val]; exact key
  | true =>
    simp only [if_true, Multiset.map_id']
    rw [eigenvalues_ultraTwistedRep, esymm_map_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hop0 w i hi]; simp [esymm_zero']
    · rw [← hρ k i hk0 hi, zpow_natCast]; ring

end Classicality.HeckeEigenvalueField
end
end
section

open ChangeOfWeight Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality.TwistedConditionAtEll
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M : Fld}

theorem twS (𝒢 : GaloisInput X) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (j : ℤ) : IsCharacterTwistOnSequences 𝒢 Θ j (ultraTwistedRep 𝒢 Θ j) := fun γ hγ =>
  (eventually_eq_ultraTheta U Θ.θ Θ.l₂ hΘ.pr.1.pos hΘ.hom.2.2 γ hγ).mono fun n hn => by
    rw [ultraTwistedRep, scalarGL_mul_val, cU, Units.val_mul, hn]

theorem ell_field (hE : T.EllEx) (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (j : ℤ)
    (hU : (U : Filter ℕ) ≤ cofinite) (hw : ∀ i (w : Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w) (hl : UnitaryTraceFormula.ovP L l ⊆ S)
    (Sn : ℕ → Finset (Pl L)) : AuxiliaryPrimesExist 𝒢 Sn (ultraTwistedRep 𝒢 Θ j) :=
  hE l E L q U Λ 𝒬 X 𝒢 S ix Θ N₀ M Sn j (ultraTwistedRep 𝒢 Θ j) hU hw hl h hΘ (twS 𝒢 hΘ j)

end Classicality.TwistedConditionAtEll
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL rationalToAdelicGL₅ prodGL)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.TwistCongruence
open NonPolarizableAndCovers.LocalComponentValuation
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m : ℕ}

theorem mem_subfieldIntegers_of_mem {z : Ol l} (h : (z : Ql l) ∈ E) : (z : Ql l) ∈ LocalLiftingRing.OE E := Subring.mem_inf.2 ⟨h, z.2⟩

def unitOfMemIntegerRing (z : (Ol l)ˣ) (h : ((z : Ol l) : Ql l) ∈ E) (h' : (((z⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) ∈ E) : (LocalLiftingRing.OE E)ˣ :=
  ⟨⟨_, mem_subfieldIntegers_of_mem h⟩, ⟨_, mem_subfieldIntegers_of_mem h'⟩, by
    apply Subtype.ext; show ((z : Ol l) : Ql l) * (((z⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1
    rw [← MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl, by
    apply Subtype.ext; show (((z⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) * ((z : Ol l) : Ql l) = 1
    rw [← MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel]; rfl⟩

theorem coe_unitOfMemIntegerRing (z : (Ol l)ˣ) (h h') : (((unitOfMemIntegerRing (E := E) z h h' : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) = ((z : Ol l) : Ql l) := rfl

def toIntegerUnitsCharacter (f : GLa L m →* (Ol l)ˣ) (hf : ∀ g, ((f g : Ol l) : Ql l) ∈ E) : GLa L m →* (LocalLiftingRing.OE E)ˣ where
  toFun g := unitOfMemIntegerRing (f g) (hf g) (by rw [← map_inv]; exact hf _)
  map_one' := by apply Units.ext; apply Subtype.ext; simp [coe_unitOfMemIntegerRing]
  map_mul' a b := by apply Units.ext; apply Subtype.ext; simp [coe_unitOfMemIntegerRing]

def zO : ℤ_[l]ˣ →* (LocalLiftingRing.OE E)ˣ := Units.map (algebraMap ℤ_[l] (LocalLiftingRing.OE E)).toMonoidHom

def integerUnitsToClosure : (LocalLiftingRing.OE E)ˣ →* (Ql l)ˣ := Units.map (LocalLiftingRing.OE E).subtype.toMonoidHom

theorem coe_oQ (u : (LocalLiftingRing.OE E)ˣ) : ((integerUnitsToClosure u : (Ql l)ˣ) : Ql l) = ((u : LocalLiftingRing.OE E) : Ql l) := rfl

theorem coe_zpow (u : (LocalLiftingRing.OE E)ˣ) (n : ℤ) : (((u ^ n : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) = (((u : LocalLiftingRing.OE E) : Ql l)) ^ n := by
  rw [← coe_oQ, map_zpow, Units.val_zpow_eq_zpow_val, coe_oQ]

theorem coe_zO (z : ℤ_[l]ˣ) : (((zO (E := E) z : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) = algebraMap ℚ_[l] (Ql l) ((z : ℤ_[l]) : ℚ_[l]) :=
  rfl

def adelicTwistCharacter (f : GLa L m →* (Ol l)ˣ) (hf : ∀ g, ((f g : Ol l) : Ql l) ∈ E) (l' : ℕ) [Fact l'.Prime] (j : ℤ) :
    GLa L m →* (LocalLiftingRing.OE E)ˣ where
  toFun g := toIntegerUnitsCharacter f hf g * zO (nuH l g) ^ j
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, map_mul, mul_zpow, mul_mul_mul_comm]

theorem coe_adelicTwistCharacter (f : GLa L m →* (Ol l)ˣ) (hf) (j : ℤ) (g : GLa L m) :
    (((adelicTwistCharacter (E := E) f hf l j g : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) =
      ((f g : Ol l) : Ql l) * algebraMap ℚ_[l] (Ql l) ((nuH l g : ℤ_[l]) : ℚ_[l]) ^ j := by
  show (((toIntegerUnitsCharacter f hf g * zO (nuH l g) ^ j : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) = _
  rw [Units.val_mul, Subring.coe_mul, coe_zpow, coe_zO]; rfl

theorem adelicTwistCharacter_local (f : GLa L m →* (Ol l)ˣ) (hf) (j : ℤ) {w : Pl L} (hw : (l : 𝓞 L) ∉ w.asIdeal)
    (h : GL (Fin m) (Fv L w)) :
    (((adelicTwistCharacter (E := E) f hf l j (localToAdelicGL w h) : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) =
      ((f (localToAdelicGL w h) : Ol l) : Ql l) *
        ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) ^ (j * vw w (Matrix.GeneralLinearGroup.det h)) := by
  rw [coe_adelicTwistCharacter, normCharacter_local, NonPolarizableAndCovers.TwistCharacterOnTorus.coe_padicInt_unit_zpow, coe_absNormUnit hw, map_zpow₀, map_natCast, ← zpow_mul, mul_comm j]

theorem vw_eq_of_norm_eq {w : Pl L} (x : (Fv L w)ˣ) {k : ℤ} (h : ‖(x : Fv L w)‖ = SymplecticTransfer.qv w ^ (-k)) : vw w x = k := by
  rw [norm_eq_residueCard_zpow_neg_valuation] at h
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' h
  omega

theorem norm_unif_pow (w : Pl L) (k : ℤ) : ‖((SymplecticTransfer.unif w ^ k : (Fv L w)ˣ) : Fv L w)‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ k := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]

theorem vw_uniformizer_zpow (w : Pl L) (k : ℤ) : vw w (SymplecticTransfer.unif w ^ k) = k :=
  vw_eq_of_norm_eq _ (by rw [SymplecticTransfer.norm_unif_zpow])

theorem det_heckeTorusElement (w : Pl L) {k : ℕ} (hk : k ≤ m) :
    Matrix.GeneralLinearGroup.det (UnitaryTraceFormula.tk w m k) = SymplecticTransfer.unif w ^ (k : ℤ) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, UnitaryTraceFormula.tk, SymplecticTransfer.tμ_det]
  congr 2
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun i : Fin m => (i : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt]; omega
  simp [this]

theorem dvd_zpow_sub {R : Type} [CommRing R] (u : Rˣ) (j : ℤ) : ((u : R) - 1) ∣ ((u ^ j : Rˣ) : R) - 1 := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact sub_one_dvd_pow_sub_one _ _
  · rw [zpow_negSucc]
    have h1 : ((u : R) - 1) ∣ ((u ^ (n + 1) : Rˣ) : R) - 1 := by
      rw [Units.val_pow_eq_pow_val]; exact sub_one_dvd_pow_sub_one _ _
    have e : (((u ^ (n + 1))⁻¹ : Rˣ) : R) - 1 = -(((u ^ (n + 1))⁻¹ : Rˣ) : R) * (((u ^ (n + 1) : Rˣ) : R) - 1) := by
      rw [neg_mul, mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; ring
    rw [e]; exact dvd_mul_of_dvd_right h1 _

theorem tw_cong (ϖ : LocalLiftingRing.OE E) (hϖ : ϖ ∣ ((l : ℕ) : LocalLiftingRing.OE E)) {κ n : ℕ} (hκ : κ ≤ n) (z : ℤ_[l]ˣ) {N : ℕ}
    (hz : ((z : ℤ_[l]) : ℚ_[l]) = N) (hN : l ^ n ∣ N - 1) (hN1 : 1 ≤ N) (j : ℤ) (θ : LocalLiftingRing.OE E) :
    ϖ ^ κ ∣ θ * ((zO (E := E) z ^ j : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - θ := by
  rw [show θ * ((zO (E := E) z ^ j : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - θ = θ * (((zO (E := E) z ^ j : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1) by ring]
  refine dvd_mul_of_dvd_right (dvd_trans ?_ (dvd_zpow_sub _ j)) θ
  obtain ⟨t, ht⟩ := hN
  have e : ((zO (E := E) z : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) - 1 = ((l : ℕ) : LocalLiftingRing.OE E) ^ n * (t : LocalLiftingRing.OE E) := by
    apply Subtype.ext
    show algebraMap ℚ_[l] (Ql l) ((z : ℤ_[l]) : ℚ_[l]) - 1 = _
    rw [hz, map_natCast]
    have : (N : Ql l) = 1 + (l : Ql l) ^ n * t := by
      have : N = 1 + l ^ n * t := by omega
      rw [this]; push_cast; ring
    rw [this]; push_cast; ring
  rw [e]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow ϖ hκ).trans (pow_dvd_pow_of_dvd hϖ n)) _

end NonPolarizableAndCovers.TwistCongruence

end
end
