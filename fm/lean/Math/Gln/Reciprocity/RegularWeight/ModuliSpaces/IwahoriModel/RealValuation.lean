import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GaloisRingAutomorphism
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.CentralMultiplier
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FamilyValuations
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Charts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrameFactors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DoubleCosetSum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LocalScalars
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GaloisTwist
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralPointUniqueness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.HyperspecialHull
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralityCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FiniteBirationalExtension
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.GenericEtaleness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.ConnectedLines
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.OrderedGroupRealValuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (γ : Γ)

def rationalExponentCut (g : Γ) : Set ℝ := {q | ∃ m : ℕ, ∃ n : ℤ, 0 < m ∧ q = (n : ℝ) / m ∧ g ^ m ≤ γ ^ n}

def nuGr (g : Γ) : ℝ := sSup (rationalExponentCut γ g)

def BdGam (g : Γ) : Prop := ∃ a b : ℤ, γ ^ a ≤ g ∧ g ≤ γ ^ b

variable {γ}

theorem zpow_pow (a : ℤ) (m : ℕ) : (γ ^ a) ^ m = γ ^ (a * m) := by
  rw [zpow_mul, zpow_natCast]

theorem bd_zpow (k : ℤ) : BdGam γ (γ ^ k) := ⟨k, k, le_rfl, le_rfl⟩

variable (h0 : 0 < γ) (h1 : γ < 1)

include h0 in
theorem bd_mul {g h : Γ} (hg : BdGam γ g) (hh : BdGam γ h) : BdGam γ (g * h) := by
  obtain ⟨a, b, ha, hb⟩ := hg
  obtain ⟨a', b', ha', hb'⟩ := hh
  exact ⟨a + a', b + b', by rw [zpow_add₀ h0.ne']; exact mul_le_mul' ha ha',
    by rw [zpow_add₀ h0.ne']; exact mul_le_mul' hb hb'⟩

include h0 in
theorem bd_inv {g : Γ} (hg : BdGam γ g) : BdGam γ g⁻¹ := by
  obtain ⟨a, b, ha, hb⟩ := hg
  have hga : 0 < g := lt_of_lt_of_le (zpow_pos h0 a) ha
  exact ⟨-b, -a, by rw [zpow_neg]; exact inv_anti₀ hga hb, by rw [zpow_neg]; exact inv_anti₀ (zpow_pos h0 a) ha⟩

include h0 h1

theorem zpow_le_zpow_iff_ge {a b : ℤ} : γ ^ a ≤ γ ^ b ↔ b ≤ a := zpow_le_zpow_iff_right_of_lt_one₀ h0 h1

theorem bdd_cut {g : Γ} (hg : BdGam γ g) : BddAbove (rationalExponentCut γ g) ∧ (rationalExponentCut γ g).Nonempty := by
  obtain ⟨a, b, ha, hb⟩ := hg
  refine ⟨⟨a, ?_⟩, ⟨b, 1, b, one_pos, by simp, by simpa using hb⟩⟩
  rintro q ⟨m, n, hm, rfl, hq⟩
  have h := (zpow_le_zpow_iff_ge h0 h1 (a := a * m) (b := n)).1 (by rw [← zpow_pow]; exact (pow_le_pow_left' ha m).trans hq)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  exact_mod_cast h

theorem le_nu {g : Γ} (hg : BdGam γ g) {m : ℕ} {n : ℤ} (hm : 0 < m) (h : g ^ m ≤ γ ^ n) :
    (n : ℝ) / m ≤ nuGr γ g := le_csSup (bdd_cut h0 h1 hg).1 ⟨m, n, hm, rfl, h⟩

theorem nu_le {g : Γ} (hg : BdGam γ g) {c : ℝ}
    (h : ∀ (m : ℕ) (n : ℤ), 0 < m → g ^ m ≤ γ ^ n → (n : ℝ) / m ≤ c) : nuGr γ g ≤ c :=
  csSup_le (bdd_cut h0 h1 hg).2 (by rintro q ⟨m, n, hm, rfl, hq⟩; exact h m n hm hq)

theorem nu_zpow (k : ℤ) : nuGr γ (γ ^ k) = k := by
  refine le_antisymm (nu_le h0 h1 (bd_zpow k) fun m n hm h => ?_) ?_
  · rw [zpow_pow, zpow_le_zpow_iff_ge h0 h1] at h
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    exact_mod_cast h
  · simpa using le_nu h0 h1 (bd_zpow k) one_pos (g := γ ^ k) (n := k) (by simp)

omit h1 in
theorem add_mem {g h : Γ} {m m' : ℕ} {n n' : ℤ} (hg : g ^ m ≤ γ ^ n) (hh : h ^ m' ≤ γ ^ n') :
    (g * h) ^ (m * m') ≤ γ ^ (n * m' + n' * m) := by
  calc (g * h) ^ (m * m') = (g ^ m) ^ m' * (h ^ m') ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m' m]
    _ ≤ (γ ^ n) ^ m' * (γ ^ n') ^ m := mul_le_mul' (pow_le_pow_left' hg _) (pow_le_pow_left' hh _)
    _ = γ ^ (n * m' + n' * m) := by rw [zpow_pow, zpow_pow, zpow_add₀ h0.ne']

theorem nu_add_le {g h : Γ} (hg : BdGam γ g) (hh : BdGam γ h) : nuGr γ g + nuGr γ h ≤ nuGr γ (g * h) := by
  have hgh := bd_mul h0 hg hh
  have key : ∀ (m : ℕ) (n : ℤ), 0 < m → g ^ m ≤ γ ^ n → ∀ (m' : ℕ) (n' : ℤ), 0 < m' → h ^ m' ≤ γ ^ n' →
      (n : ℝ) / m + (n' : ℝ) / m' ≤ nuGr γ (g * h) := by
    intro m n hm hg' m' n' hm' hh'
    have := le_nu h0 h1 hgh (Nat.mul_pos hm hm') (add_mem h0 hg' hh')
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hmR' : (m' : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
    convert this using 1
    push_cast
    rw [div_add_div _ _ hmR hmR']
    ring
  have h2 : ∀ (m' : ℕ) (n' : ℤ), 0 < m' → h ^ m' ≤ γ ^ n' → nuGr γ g ≤ nuGr γ (g * h) - (n' : ℝ) / m' :=
    fun m' n' hm' hh' => nu_le h0 h1 hg fun m n hm hg' => by linarith [key m n hm hg' m' n' hm' hh']
  have := nu_le h0 h1 hh (c := nuGr γ (g * h) - nuGr γ g) fun m' n' hm' hh' => by
    linarith [h2 m' n' hm' hh']
  linarith

theorem nu_inv_nonneg {g : Γ} (hg : BdGam γ g) : 0 ≤ nuGr γ g + nuGr γ g⁻¹ := by
  have hgi := bd_inv h0 hg
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show nuGr γ g < -nuGr γ g⁻¹ by linarith)
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℕ) := Rat.cast_def q
  rcases le_or_gt (g ^ q.den) (γ ^ q.num) with h | h
  · have := le_nu h0 h1 hg q.den_pos h
    rw [← hq] at this
    linarith
  · have h' : g⁻¹ ^ q.den ≤ γ ^ (-q.num) := by
      rw [inv_pow, zpow_neg]
      exact inv_anti₀ (zpow_pos h0 _) h.le
    have := le_nu h0 h1 hgi q.den_pos h'
    push_cast at this
    rw [neg_div, ← hq] at this
    linarith

theorem nu_mul {g h : Γ} (hg : BdGam γ g) (hh : BdGam γ h) : nuGr γ (g * h) = nuGr γ g + nuGr γ h := by
  have hi := bd_inv h0 hh
  have hne : h ≠ 0 := by
    obtain ⟨a, b, ha, hb⟩ := hh
    exact ne_of_gt (lt_of_lt_of_le (zpow_pos h0 a) ha)
  have e1 := nu_add_le h0 h1 (bd_mul h0 hg hh) hi
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one] at e1
  have e2 := nu_add_le h0 h1 hh hi
  have z0 := nu_zpow h0 h1 0
  rw [zpow_zero] at z0
  rw [mul_inv_cancel₀ hne, z0] at e2
  have e3 := nu_inv_nonneg h0 h1 hh
  have e4 := nu_add_le h0 h1 hg hh
  push_cast at e2
  linarith

theorem nu_nonneg {g : Γ} (hg : BdGam γ g) (h : g ≤ 1) : 0 ≤ nuGr γ g := by
  have := le_nu h0 h1 hg one_pos (m := 1) (n := 0) (by simpa using h)
  simpa using this

theorem nu_neg {g : Γ} (hg : BdGam γ g) {M : ℕ} (hM : 0 < M) (h : γ⁻¹ ≤ g ^ M) : nuGr γ g < 0 := by
  have hle : nuGr γ g ≤ -1 / M := nu_le h0 h1 hg fun m n hm hq => by
    have a1 : (γ⁻¹) ^ m ≤ γ ^ (n * M) := by
      rw [← zpow_pow]
      calc (γ⁻¹) ^ m ≤ (g ^ M) ^ m := pow_le_pow_left' h m
        _ = (g ^ m) ^ M := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (γ ^ n) ^ M := pow_le_pow_left' hq M
    rw [← zpow_neg_one, zpow_pow, zpow_le_zpow_iff_ge h0 h1] at a1
    rw [div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hM)]
    have : (n : ℝ) * M ≤ -1 * m := by exact_mod_cast a1
    linarith
  have : (-1 : ℝ) / M < 0 := div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hM)
  linarith

end IwahoriModel.OrderedGroupRealValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.OrderedGroupRealValuation
open UnitarySimilitudeShimura CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

abbrev valV : Valuation Qb (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P).ValueGroup := (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P).valuation

theorem toQ_map (z : Zb) : ClosureValuationRing.toQ v.P (algebraMap Zb (ClosureValuationRing v.P) z) = z := by
  unfold ClosureValuationRing.toQ
  exact IsLocalization.lift_eq _ _

theorem valuation_algebraicInt_le_one (z : Zb) : valV v z ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).2 ⟨_, toQ_map v z⟩

theorem valuation_eq_one_of_notMem_prime₂ (z : Zb) (hz : z ∉ v.P) : valV v z = 1 := by
  have hu : IsUnit (algebraMap Zb (ClosureValuationRing v.P) z) := (IsLocalization.AtPrime.isUnit_to_map_iff _ v.P z).2 hz
  have := (ValuationSubring.valuation_eq_one_iff _ (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P (algebraMap Zb (ClosureValuationRing v.P) z))).1 (hu.map _)
  rwa [UnitaryShimuraModels.GenericFibreUniqueness.coe_valuationSubringEquiv, toQ_map] at this

theorem valuation_lt_one_of_mem_prime₂ (z : Zb) (hz : z ∈ v.P) : valV v z < 1 := by
  have hm : algebraMap Zb (ClosureValuationRing v.P) z ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.P z).2 hz
  have hm' : UnitaryShimuraModels.GenericFibreUniqueness.opE v.P (algebraMap Zb (ClosureValuationRing v.P) z) ∈ IsLocalRing.maximalIdeal (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
    exact fun h => hm ((isUnit_map_iff (UnitaryShimuraModels.GenericFibreUniqueness.opE v.P) _).1 h)
  have := (ValuationSubring.valuation_lt_one_iff _ _).1 hm'
  rwa [UnitaryShimuraModels.GenericFibreUniqueness.coe_valuationSubringEquiv, toQ_map] at this

theorem mem_P_iff (x : 𝓞 k) : algebraMap (𝓞 k) Zb x ∈ v.P ↔ x ∈ w.asIdeal := by
  rw [v.ov, Ideal.mem_comap]

theorem coe_eq (x : 𝓞 k) : ((algebraMap (𝓞 k) Zb x : Zb) : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k x) := rfl

theorem k_dec (a : k) (ha : w.valuation k a ≤ 1) : ∃ n d : 𝓞 k, d ∉ w.asIdeal ∧
    valV v (algebraMap k Qb a) * valV v (algebraMap (𝓞 k) Zb d) = valV v (algebraMap (𝓞 k) Zb n) ∧
    w.valuation k (algebraMap (𝓞 k) k n) = w.valuation k a := by
  obtain ⟨n, d, h⟩ := w.exists_primeCompl_mul_eq_of_integer a ha
  refine ⟨n, d, d.2, ?_, ?_⟩
  · have := congrArg (fun t => valV v (algebraMap k Qb t)) h
    rw [coe_eq, coe_eq]; simpa only [map_mul] using this
  · rw [← h, map_mul, (w.valuation_eq_one_iff_notMem (K := k)).2 d.2, mul_one]

theorem k_le (a : k) (ha : w.valuation k a ≤ 1) : valV v (algebraMap k Qb a) ≤ 1 := by
  obtain ⟨n, d, hd, h, -⟩ := k_dec v a ha
  rw [valuation_eq_one_of_notMem_prime₂ v _ (by rwa [mem_P_iff]), mul_one] at h
  rw [h]; exact valuation_algebraicInt_le_one v _

theorem k_lt (a : k) (ha : w.valuation k a < 1) : valV v (algebraMap k Qb a) < 1 := by
  obtain ⟨n, d, hd, h, hn⟩ := k_dec v a ha.le
  rw [valuation_eq_one_of_notMem_prime₂ v _ (by rwa [mem_P_iff]), mul_one] at h
  rw [h]
  refine valuation_lt_one_of_mem_prime₂ v _ ((mem_P_iff v n).2 ?_)
  rw [← w.valuation_lt_one_iff_mem (K := k), hn]; exact ha

def piUnif (k : Fld) [NumberField k] (w : HeightOneSpectrum (𝓞 k)) : k := (w.valuation_exists_uniformizer k).choose

theorem valuation_uniformiser_eq_exp_neg_one : w.valuation k (piUnif k w) = WithZero.exp (-1) := (w.valuation_exists_uniformizer k).choose_spec

theorem placeUniformiser_ne_zero : piUnif k w ≠ 0 := fun h => by
  have := valuation_uniformiser_eq_exp_neg_one (w := w); rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

def uniformiserValue : (UnitaryShimuraModels.GenericFibreUniqueness.opV v.P).ValueGroup := valV v (algebraMap k Qb (piUnif k w))

theorem gam_pos : 0 < uniformiserValue v := by
  rw [zero_lt_iff, uniformiserValue, Ne, map_eq_zero, map_eq_zero]; exact placeUniformiser_ne_zero

theorem gam_lt : uniformiserValue v < 1 := k_lt v _ (by rw [valuation_uniformiser_eq_exp_neg_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

theorem k_val (a : k) (n : ℤ) (ha : w.valuation k a = WithZero.exp (-n)) :
    valV v (algebraMap k Qb a) = uniformiserValue v ^ n := by
  set u : k := a * piUnif k w ^ (-n) with hu
  have hwu : w.valuation k u = 1 := by
    rw [hu, map_mul, map_zpow₀, valuation_uniformiser_eq_exp_neg_one, ha, ← WithZero.exp_zsmul, ← WithZero.exp_add]; simp
  have h1 := k_le v u hwu.le
  have h2 := k_le v u⁻¹ (by rw [map_inv₀, hwu, inv_one])
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hwu; exact zero_ne_one hwu
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < valV v (algebraMap k Qb u) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero]; exact hu0
  have hone : valV v (algebraMap k Qb u) = 1 := le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
  have hau : a = u * piUnif k w ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ placeUniformiser_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  rw [hau, map_mul, map_mul, hone, one_mul, map_zpow₀, map_zpow₀]; rfl

theorem k_exp (a : k) (ha : a ≠ 0) : ∃ n : ℤ, w.valuation k a = WithZero.exp (-n) :=
  ⟨-WithZero.log (w.valuation k a), by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 ha)]⟩

theorem k_le_gam (a : k) (ha : w.valuation k a < 1) : valV v (algebraMap k Qb a) ≤ uniformiserValue v := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  obtain ⟨n, hn⟩ := k_exp a h0
  rw [k_val v a n hn]
  rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  have := (zpow_le_zpow_iff_ge (gam_pos v) (gam_lt v) (a := n) (b := 1)).2 (by omega)
  simpa using this

theorem int_val (c : ℤ) : valV v (c : Qb) = 1 ∨ valV v (c : Qb) ≤ uniformiserValue v := by
  have e : (c : Qb) = algebraMap k Qb (algebraMap (𝓞 k) k (c : 𝓞 k)) := by simp
  by_cases hc : (c : 𝓞 k) ∈ w.asIdeal
  · right; rw [e]; exact k_le_gam v _ ((w.valuation_lt_one_iff_mem (K := k) _).2 hc)
  · left
    have := valuation_eq_one_of_notMem_prime₂ v (algebraMap (𝓞 k) Zb (c : 𝓞 k)) (by rwa [mem_P_iff])
    rw [e]; exact this

end IwahoriModel.OrderedGroupRealValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.OrderedGroupRealValuation
open UnitarySimilitudeShimura CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

theorem int_le (t : Qb) (ht : IsIntegral ℤ t) : valV v t ≤ 1 :=
  valuation_algebraicInt_le_one v ⟨t, (mem_integralClosure_iff _ _).2 ht⟩

theorem bd_up (x : Qb) : ∃ b : ℤ, valV v x ≤ uniformiserValue v ^ b := by
  have hA : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hyi⟩ := hA.exists_integral_multiple
  have h1 := int_le v _ hyi
  rw [zsmul_eq_mul, map_mul] at h1
  have hyk : (y : k) ≠ 0 := by exact_mod_cast hy0
  obtain ⟨j, hj⟩ := k_exp (y : k) hyk
  have hv := k_val v _ j hj
  rw [map_intCast] at hv
  rw [hv] at h1
  refine ⟨-j, ?_⟩
  calc valV v x = uniformiserValue v ^ (-j) * (uniformiserValue v ^ j * valV v x) := by
        rw [← mul_assoc, ← zpow_add₀ (gam_pos v).ne', neg_add_cancel, zpow_zero, one_mul]
    _ ≤ uniformiserValue v ^ (-j) * 1 := mul_le_mul' le_rfl h1
    _ = uniformiserValue v ^ (-j) := mul_one _

theorem bd_val (x : Qb) (hx : x ≠ 0) : BdGam (uniformiserValue v) (valV v x) := by
  obtain ⟨b, hb⟩ := bd_up v x
  obtain ⟨b', hb'⟩ := bd_up v x⁻¹
  have hpos : 0 < valV v x := by rw [zero_lt_iff, Ne, map_eq_zero]; exact hx
  refine ⟨-b', b, ?_, hb⟩
  rw [map_inv₀] at hb'
  have := inv_anti₀ (zero_lt_iff.2 (inv_ne_zero hpos.ne')) hb'
  rwa [inv_inv, ← zpow_neg] at this

theorem exists_pow_valuation_le_uniformiserValue (z : Zb) (hz : valV v (z : Qb) < 1) : ∃ M : ℕ, 0 < M ∧ valV v (z : Qb) ^ M ≤ uniformiserValue v := by
  by_contra hc
  simp only [not_exists, not_and, not_le] at hc
  have hρ0 : 0 < valV v (z : Qb) := lt_trans (gam_pos v) (by simpa using hc 1 one_pos)
  obtain ⟨p, hpm, hpz⟩ := RingOfIntegers.isIntegral_coe z
  have hdegv : valV v (algebraMap ℤ Qb (p.coeff p.natDegree)) = 1 := by simp [hpm.coeff_natDegree]
  have ex : ∃ i, valV v (((p.coeff i : ℤ) : Qb)) = 1 := ⟨p.natDegree, hdegv⟩
  obtain ⟨i0, hi0, hmin, hdeg⟩ : ∃ i0, valV v (((p.coeff i0 : ℤ) : Qb)) = 1 ∧
      (∀ i < i0, valV v (((p.coeff i : ℤ) : Qb)) ≠ 1) ∧ i0 ≤ p.natDegree :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi, Nat.find_min' ex hdegv⟩
  have hlow : ∀ i < i0, valV v (((p.coeff i : ℤ) : Qb)) ≤ uniformiserValue v := fun i hi => by
    have hne := hmin i hi
    exact (int_val v _).resolve_left hne
  have hle1 : ∀ i, valV v (((p.coeff i : ℤ) : Qb)) ≤ 1 := fun i => by
    rcases int_val v (p.coeff i) with h | h
    · exact h.le
    · exact h.trans (gam_lt v).le
  simp only [eval₂_eq_sum_range, eq_intCast] at hpz
  rw [ ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hdeg))] at hpz
  have hpos0 : 0 < valV v (z : Qb) ^ i0 := pow_pos hρ0 _
  have hlt : valV v (∑ i ∈ (Finset.range (p.natDegree + 1)).erase (i0),
      ((p.coeff i : ℤ) : Qb) * (z : Qb) ^ i) < valV v (z : Qb) ^ i0 := by
    refine Valuation.map_sum_lt _ hpos0.ne' fun i hi => ?_
    have hii := Finset.ne_of_mem_erase hi
    rw [map_mul, map_pow]
    rcases lt_or_gt_of_ne hii with h | h
    · calc valV v (((p.coeff i : ℤ) : Qb)) * valV v (z : Qb) ^ i ≤ uniformiserValue v * valV v (z : Qb) ^ i :=
            mul_le_mul' (hlow i h) le_rfl
        _ < valV v (z : Qb) ^ (i0 - i) * valV v (z : Qb) ^ i :=
            mul_lt_mul_of_pos_right (hc _ (Nat.sub_pos_of_lt h)) (pow_pos hρ0 _)
        _ = valV v (z : Qb) ^ i0 := by rw [← pow_add, Nat.sub_add_cancel h.le]
    · calc valV v (((p.coeff i : ℤ) : Qb)) * valV v (z : Qb) ^ i ≤ 1 * valV v (z : Qb) ^ i :=
            mul_le_mul' (hle1 i) le_rfl
        _ = valV v (z : Qb) ^ i := one_mul _
        _ < valV v (z : Qb) ^ i0 := pow_lt_pow_right_of_lt_one₀ hρ0 hz h
  have heq := congrArg (valV v) (eq_neg_of_add_eq_zero_left hpz)
  rw [Valuation.map_neg, map_mul, map_pow, hi0, one_mul] at heq
  exact lt_irrefl _ (lt_of_eq_of_lt heq hlt)

theorem arch (x : Qb) (hx : 1 < valV v x) : ∃ M : ℕ, 0 < M ∧ (uniformiserValue v)⁻¹ ≤ valV v x ^ M := by
  have hpos : 0 < valV v x := lt_trans zero_lt_one hx
  have hy : x⁻¹ ∈ (ClosureValuationRing.toQ v.P).range := by
    rw [← UnitaryShimuraModels.GenericFibreUniqueness.mem_valuationSubring_iff_mem_range, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ hpos).2 hx.le
  obtain ⟨t, ht⟩ := hy
  obtain ⟨⟨z, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.P.primeCompl t
  have hs : valV v ((s : Zb) : Qb) = 1 := valuation_eq_one_of_notMem_prime₂ v _ s.2
  have hzs : x⁻¹ * ((s : Zb) : Qb) = z := by
    rw [← ht, ← toQ_map v (s : Zb), ← map_mul, IsLocalization.mk'_spec, toQ_map]
  have hzv : valV v (z : Qb) = (valV v x)⁻¹ := by rw [← hzs, map_mul, hs, mul_one, map_inv₀]
  have hzl : valV v (z : Qb) < 1 := by rw [hzv]; exact (inv_lt_one₀ hpos).2 hx
  obtain ⟨M, hM, hMle⟩ := exists_pow_valuation_le_uniformiserValue v z hzl
  refine ⟨M, hM, ?_⟩
  rw [hzv, inv_pow] at hMle
  have := inv_anti₀ (zero_lt_iff.2 (inv_ne_zero (pow_pos hpos M).ne')) hMle
  rwa [inv_inv] at this

end IwahoriModel.OrderedGroupRealValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel
open UnitarySimilitudeShimura CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain

namespace OrderedGroupRealValuation

def nuVal {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) (x : Qb) : ℝ := nuGr (uniformiserValue v) (valV v x)

end OrderedGroupRealValuation

open OrderedGroupRealValuation in
theorem IwahoriLevelModel₂.nuEx_holds₂ : IwahoriLevelModel₂.NuEx := by
  intro k _ w
  refine ⟨nuVal, ⟨?_, ?_, ?_⟩⟩
  · intro v a b ha hb
    simp only [nuVal, map_mul]
    exact nu_mul (gam_pos v) (gam_lt v) (bd_val v a ha) (bd_val v b hb)
  · intro v a ha
    constructor
    · intro h
      by_contra hn
      have h1 : 1 < valV v a := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff, UnitaryShimuraModels.GenericFibreUniqueness.mem_valuationSubring_iff_mem_range]; exact hn
      obtain ⟨M, hM, hle⟩ := arch v a h1
      exact absurd h (not_le.2 (nu_neg (gam_pos v) (gam_lt v) (bd_val v a ha) hM hle))
    · intro h
      exact nu_nonneg (gam_pos v) (gam_lt v) (bd_val v a ha) ((ValuationSubring.valuation_le_one_iff _ _).2 h)
  · intro v a n hn
    have hw : w.valuation k a = WithZero.exp (-n) := by
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) a
      rw [show (algebraMap k (Ew k w) a) = (a : w.adicCompletion k) from rfl, this] at hn
      exact hn
    simp only [nuVal]
    rw [show ((a : Qb)) = algebraMap k Qb a from rfl, k_val v a n hw, nu_zpow (gam_pos v) (gam_lt v)]

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem towerHeckeSum_eq_sum_of_finite (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) (g : Fin (N + 1) × Bool) (S : Set (UnitarySimilitudeGroupType B C))
    (hU : ∀ x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 x = if x ∈ S then 1 else 0)
    (hf : {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ S}.Finite) (p : T.Pt) :
    towerHeckeSum T KI ψ c g p = ∑ y ∈ hf.toFinset, Finsupp.single (T.act p y.out) (1 : ℤ) := by
  unfold towerHeckeSum
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) ?_]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [hU, if_pos (show y.out ∈ S from (Set.Finite.mem_toFinset hf).1 hy), one_smul]
  · intro y hy
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hy (by show EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 y.out • _ = 0; rw [hU, if_neg (show ¬ y.out ∈ S from h), zero_smul])

theorem towerHeckeSum_eq_zero_of_infinite (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) (g : Fin (N + 1) × Bool) (S : Set (UnitarySimilitudeGroupType B C))
    (hU : ∀ x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 x = if x ∈ S then 1 else 0)
    (hf : ¬ {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ S}.Finite) (p : T.Pt) : towerHeckeSum T KI ψ c g p = 0 := by
  unfold towerHeckeSum
  apply finsum_of_infinite_support
  intro hfin; apply hf; refine hfin.subset ?_
  intro y hy
  have hy' : y.out ∈ S := hy
  simp only [Function.mem_support, hU, if_pos hy', one_smul]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem heckeSumsCommute_holds (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) : HeckeSumsCommute (E₀ := E₀) (K := K) T KI ψ c := by
  intro hS α q hq g g' p
  obtain ⟨⟨-, hK, hI, -, hC⟩, hcz⟩ := hS
  have hc : ∀ h, c * h = h * c := by
    intro h
    obtain ⟨z, hz, -⟩ := hcz
    apply Subtype.ext; apply Units.ext
    show (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    rw [hz]; exact cen z _
  by_cases hex : ∃ ϖ : Ew k w, Valued.v ϖ = WithZero.exp (-1 : ℤ)
  swap
  · have hU0 : ∀ (g : Fin (N + 1) × Bool) x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 x = 0 := by
      intro g x
      unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW
      rw [ite_eq_right_iff]; intro _
      exact Set.indicator_of_notMem (fun h => by obtain ⟨-, -, -, -, ϖ, hϖ, -⟩ := h; exact hex ⟨ϖ, hϖ⟩) _
    have hinf : ∀ (g : Fin (N + 1) × Bool), towerHeckeSum T KI ψ c g = 0 := fun g => by
      funext p
      unfold towerHeckeSum
      simp [hU0]
    simp [hinf g, hinf g']
  obtain ⟨ϖ, hv⟩ := hex
  have hϖ : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have hz : ∀ (b : Bool) h, c ^ (if b then 1 else 0) * h = h * c ^ (if b then 1 else 0) :=
    fun b h => Commute.pow_left (hc h) _
  set sg : Fin (N + 1) × Bool → UnitarySimilitudeGroupType B C := fun g => iota ψ hC (cocharacterGL ϖ hϖ g.1) * c ^ (if g.2 then 1 else 0) with hsg
  have hU : ∀ (g : Fin (N + 1) × Bool) x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 x = if x ∈ doubleCosetSet KI (sg g) then 1 else 0 :=
    fun g x => uf_eq_indicator_doubleCoset ψ hK hI hC ϖ hv hϖ c hc g.1 g.2 x
  have hswap : ∀ g g' : Fin (N + 1) × Bool, ∃ r ∈ KI, sg g * sg g' = sg g' * sg g * r := by
    intro g g'
    obtain ⟨r, hr, e⟩ := exists_eq_mul_of_localComponentGL_eq ψ hK hI hC (x := iota ψ hC (cocharacterGL ϖ hϖ g.1) * iota ψ hC (cocharacterGL ϖ hϖ g'.1))
      (y := iota ψ hC (cocharacterGL ϖ hϖ g'.1) * iota ψ hC (cocharacterGL ϖ hϖ g.1))
      (mul_concentratedAt (concentratedAt_iota ψ hC _) (concentratedAt_iota ψ hC _)) (mul_concentratedAt (concentratedAt_iota ψ hC _) (concentratedAt_iota ψ hC _))
      (by rw [map_mul, map_mul, localComponentGL_iota, localComponentGL_iota, cocharacterGL_comm])
    refine ⟨r, hr, ?_⟩
    have A : ∀ {L L' z z' : UnitarySimilitudeGroupType B C}, (∀ h, z * h = h * z) → (∀ h, z' * h = h * z') →
        (L * z) * (L' * z') = L * L' * (z * z') := by
      intro L L' z z' hz hz'
      rw [mul_central_mul_comm hz L (L' * z'), ← mul_assoc, mul_assoc (L * L') z' z, hz' z]
    simp only [hsg]
    rw [A (hz g.2) (hz g'.2), A (hz g'.2) (hz g.2), e, hz g'.2 (c ^ _), mul_assoc _ r,
      show r * (c ^ (if g.2 then 1 else 0) * c ^ (if g'.2 then 1 else 0)) =
        c ^ (if g.2 then 1 else 0) * c ^ (if g'.2 then 1 else 0) * r by
        rw [← mul_assoc, ← hz g.2 r, mul_assoc, ← hz g'.2 r, ← mul_assoc], ← mul_assoc]
  have hprod : ∀ g g' : Fin (N + 1) × Bool, ∀ a ∈ doubleCosetSet KI (sg g), ∀ b ∈ doubleCosetSet KI (sg g'),
      a * b ∈ doubleCosetSet KI (sg g * sg g') := by
    intro g g' a ha b hb
    obtain ⟨h₁, h1m, h₂, h2m, rfl⟩ := ha
    obtain ⟨h₃, h3m, h₄, h4m, rfl⟩ := hb
    obtain ⟨k₁, hk1, k₂, hk2, e⟩ := mul_mem_doubleCosetSet_cocharacter_mul ψ hK hI hC ϖ hv hϖ g.1 g'.1 (hz g.2) (hz g'.2) (mul_mem h2m h3m)
    refine ⟨h₁ * k₁, mul_mem h1m hk1, k₂ * h₄, mul_mem hk2 h4m, ?_⟩
    calc h₁ * sg g * h₂ * (h₃ * sg g' * h₄) = h₁ * (sg g * (h₂ * h₃) * sg g') * h₄ := by group
      _ = _ := by simp only [hsg] at e ⊢; rw [e]; group
  have hfq : ∀ x, ∀ h ∈ KI, Finsupp.single (q (T.act p (x * h))) (1 : ℤ) = Finsupp.single (q (T.act p x)) 1 :=
    fun x h hh => by rw [((hq _ _).2 ⟨h, hh, T.act_mul p x h⟩).symm]
  by_cases hf : {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ doubleCosetSet KI (sg g)}.Finite
  swap
  · have h0 : towerHeckeSum T KI ψ c g = 0 := funext fun p => towerHeckeSum_eq_zero_of_infinite KI c g _ (hU g) hf p
    rw [h0]; simp
  by_cases hf' : {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ doubleCosetSet KI (sg g')}.Finite
  swap
  · have h0 : towerHeckeSum T KI ψ c g' = 0 := funext fun p => towerHeckeSum_eq_zero_of_infinite KI c g' _ (hU g') hf' p
    rw [h0]; simp
  have expand : ∀ (g g' : Fin (N + 1) × Bool) (hf : {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ doubleCosetSet KI (sg g)}.Finite)
      (hf' : {y : UnitarySimilitudeGroupType B C ⧸ KI | y.out ∈ doubleCosetSet KI (sg g')}.Finite),
      ((Finsupp.linearCombination ℤ (towerHeckeSum T KI ψ c g)) (towerHeckeSum T KI ψ c g' p)).mapDomain q =
        ∑ y ∈ hf'.toFinset, ∑ z ∈ hf.toFinset, Finsupp.single (q (T.act p (y.out * z.out))) (1 : ℤ) := by
    intro g g' hf hf'
    rw [towerHeckeSum_eq_sum_of_finite KI c g' _ (hU g') hf' p, map_sum, Finsupp.mapDomain_finset_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finsupp.linearCombination_single, one_smul, towerHeckeSum_eq_sum_of_finite KI c g _ (hU g) hf, Finsupp.mapDomain_finset_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finsupp.mapDomain_single, T.act_mul]
  rw [expand g g' hf hf', expand g' g hf' hf]
  obtain ⟨r, hr, er⟩ := hswap g' g
  exact conv_comm KI (biInvariant_doubleCosetSet KI (sg g')) (biInvariant_doubleCosetSet KI (sg g)) hf'.toFinset hf.toFinset
    (fun y => Set.Finite.mem_toFinset hf') (fun y => Set.Finite.mem_toFinset hf) (sg g') (sg g)
    ⟨1, one_mem _, 1, one_mem _, by group⟩ ⟨1, one_mem _, 1, one_mem _, by group⟩ (P := doubleCosetSet KI (sg g' * sg g))
    (hprod g' g) (fun a ha b hb => by
      obtain ⟨h₁, h1m, h₂, h2m, e⟩ := hprod g g' a ha b hb
      obtain ⟨r', hr', er'⟩ := hswap g g'
      exact ⟨h₁, h1m, r' * h₂, mul_mem hr' h2m, by rw [e, er']; group⟩)
    (fun x hx => hx) (fun x hx => by
      obtain ⟨h₁, h1m, h₂, h2m, e⟩ := hx
      exact ⟨h₁, h1m, r * h₂, mul_mem hr h2m, by rw [e, er]; group⟩) (α →₀ ℤ)
    (fun x => Finsupp.single (q (T.act p x)) (1 : ℤ)) hfq
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace TorsionDegreeIdentity
open UnitarySimilitudeShimura IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

def IsIwahoriMatrix (X : Matrix (Fin N) (Fin N) (Ew k w)) : Prop := IsIntegralLocalMatrix₂ X ∧ ∀ i j : Fin N, j < i → Valued.v (X i j) < 1

theorem mulVec_apply' (X : Matrix (Fin N) (Fin N) (Ew k w)) (y : Fin N → Ew k w) (l : Fin N) :
    (X *ᵥ y) l = ∑ m, X l m * y m := rfl

theorem integralVector_mulVec₂ {X : Matrix (Fin N) (Fin N) (Ew k w)} (hX : IsIntegralLocalMatrix₂ X) {y : Fin N → Ew k w} (hy : IsIntegralVector₆ y) :
    IsIntegralVector₆ (X *ᵥ y) := fun l => by
  rw [mulVec_apply']
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [map_mul]; exact mul_le_one' (hX l m) (hy m)

def torsionPointMap (X : Matrix (Fin N) (Fin N) (Ew k w)) (hX : IsIntegralLocalMatrix₂ X) : TorsionPointQuotient k w N →+ TorsionPointQuotient k w N :=
  QuotientAddGroup.map (standardLattice k w N) (standardLattice k w N) X.mulVecLin.toAddMonoidHom (fun y hy => by
    show IsIntegralVector₆ (X *ᵥ y); exact integralVector_mulVec₂ hX hy)

theorem tmap_coe_eq_mulVec (X : Matrix (Fin N) (Fin N) (Ew k w)) (hX : IsIntegralLocalMatrix₂ X) (y : Fin N → Ew k w) :
    torsionPointMap X hX (y : TorsionPointQuotient k w N) = ((X *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N) := rfl

theorem tmap_mem_torsionFlagSubgroup {X : Matrix (Fin N) (Fin N) (Ew k w)} (hX : IsIwahoriMatrix X) (i : ℕ) {x : TorsionPointQuotient k w N}
    (hx : x ∈ TorsionFlagSubgroup k w N i) : torsionPointMap X hX.1 x ∈ TorsionFlagSubgroup k w N i := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨fun l => if l.val < i then (X *ᵥ y) l else 0, fun l => ⟨fun h => by simp [not_lt.2 h], ?_⟩, ?_⟩
  · show Valued.v (if l.val < i then (X *ᵥ y) l else 0) ≤ _
    split_ifs
    · rw [mulVec_apply']
      refine Valuation.map_sum_le _ fun m _ => ?_
      rw [map_mul]
      calc Valued.v (X l m) * Valued.v (y m) ≤ 1 * WithZero.exp (1 : ℤ) := by
            gcongr
            · exact hX.1 l m
            · exact (hy m).2
        _ = _ := one_mul _
    · simp
  · rw [tmap_coe_eq_mulVec]
    apply mk_eq
    intro l
    simp only [Pi.add_apply, Pi.neg_apply]
    by_cases hl : l.val < i
    · simp [hl]
    · simp only [hl, if_false, add_zero, Valuation.map_neg]
      rw [mulVec_apply']
      refine Valuation.map_sum_le _ fun m _ => ?_
      rw [map_mul]
      by_cases hm : m.val < i
      · have hlm : m < l := by rw [Fin.lt_iff_val_lt_val]; omega
        calc Valued.v (X l m) * Valued.v (y m) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := by
              gcongr
              · exact le_exp_neg_one (hX.2 l m hlm)
              · exact (hy m).2
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · rw [(hy m).1 (not_lt.1 hm)]; simp

theorem le_of_act (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) (ρ : UnitarySimilitudeGroupType B C) (hI : IsIntegralLocalMatrix₂ (cw ψ ρ⁻¹))
    {S : Set (TorsionPointQuotient k w N)} (e : TorsionPointQuotient k w N → TorsionPointQuotient k w N) (he : Set.BijOn e S S)
    (hrep : ∀ x ∈ S, ∃ y : Fin N → Ew k w, x = (y : TorsionPointQuotient k w N) ∧
      e x = ((cw ψ ρ⁻¹ *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N) ∧ (IsIntegralVector₆ (cw ψ ρ⁻¹ *ᵥ y) → IsIntegralVector₆ y))
    (hf : (S ∩ Function.support (D.val v (T.act q ρ))).Finite) :
    torsionSetDegree D v q S ≤ torsionSetDegree D v (T.act q ρ) S := by
  refine le_of_bij D v q _ e he (fun x hx => ?_) hf
  obtain ⟨y, rfl, he', hiv⟩ := hrep x hx
  rw [he']
  by_cases h : IsIntegralVector₆ (cw ψ ρ⁻¹ *ᵥ y)
  · rw [show ((y : Fin N → Ew k w) : TorsionPointQuotient k w N) = 0 from (QuotientAddGroup.eq_zero_iff _).2 (hiv h), D.val_zero]
    exact D.val_nn _ _ _
  · exact D.val_act v q ρ y hI h

theorem torsionSetDegree_le_act_iwahori (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) (ρ : UnitarySimilitudeGroupType B C) (h1 : IsIwahoriMatrix (cw ψ ρ)) (h2 : IsIwahoriMatrix (cw ψ ρ⁻¹))
    (i : ℕ) (hf : (TorsionFlagSubgroup k w N i ∩ Function.support (D.val v (T.act q ρ))).Finite) :
    torsionSetDegree D v q (TorsionFlagSubgroup k w N i) ≤ torsionSetDegree D v (T.act q ρ) (TorsionFlagSubgroup k w N i) := by
  have hinv : ∀ x, torsionPointMap (cw ψ ρ) h1.1 (torsionPointMap (cw ψ ρ⁻¹) h2.1 x) = x := fun x => by
    refine QuotientAddGroup.induction_on x fun y => ?_
    rw [tmap_coe_eq_mulVec, tmap_coe_eq_mulVec, Matrix.mulVec_mulVec, cw_mul_cw_inv_eq_one, Matrix.one_mulVec]
  have hinv' : ∀ x, torsionPointMap (cw ψ ρ⁻¹) h2.1 (torsionPointMap (cw ψ ρ) h1.1 x) = x := fun x => by
    refine QuotientAddGroup.induction_on x fun y => ?_
    rw [tmap_coe_eq_mulVec, tmap_coe_eq_mulVec, Matrix.mulVec_mulVec, cw_inv_mul_cw, Matrix.one_mulVec]
  refine le_of_act D v q ρ h2.1 (torsionPointMap (cw ψ ρ⁻¹) h2.1)
    ⟨fun x hx => tmap_mem_torsionFlagSubgroup h2 i hx, fun x _ x' _ hxx => by rw [← hinv x, hxx, hinv x'],
      fun x hx => ⟨_, tmap_mem_torsionFlagSubgroup h1 i hx, hinv' x⟩⟩ (fun x hx => ?_) hf
  obtain ⟨y, -, rfl⟩ := hx
  refine ⟨y, rfl, rfl, fun h => ?_⟩
  have := integralVector_mulVec₂ h1.1 h
  rwa [Matrix.mulVec_mulVec, cw_mul_cw_inv_eq_one, Matrix.one_mulVec] at this

theorem diag_hi (D : TorsionValuationDeterminantData M) (v : Over k w) (q : T.Pt) (Δ : UnitarySimilitudeGroupType B C) {u : Ew k w} (hu : Valued.v u ≤ 1)
    (j' i : ℕ) (hij : i ≤ j') (hΔ : cw ψ Δ⁻¹ = Matrix.diagonal (fun l : Fin N => if l.val < j' then 1 else u))
    (hf : (TorsionFlagSubgroup k w N i ∩ Function.support (D.val v (T.act q Δ))).Finite) :
    torsionSetDegree D v q (TorsionFlagSubgroup k w N i) ≤ torsionSetDegree D v (T.act q Δ) (TorsionFlagSubgroup k w N i) := by
  have hI : IsIntegralLocalMatrix₂ (cw ψ Δ⁻¹) := fun r t => by
    rw [hΔ, Matrix.diagonal_apply]
    split_ifs <;> simp [hu]
  refine le_of_act D v q Δ hI id (Set.bijOn_id _) (fun x hx => ?_) hf
  obtain ⟨y, hy, rfl⟩ := hx
  have hyy : cw ψ Δ⁻¹ *ᵥ y = y := by
    funext l
    rw [hΔ, Matrix.mulVec_diagonal]
    by_cases hl : l.val < j'
    · simp [hl]
    · rw [(hy l).1 (by omega)]; simp
  exact ⟨y, rfl, by rw [hyy]; rfl, fun h => by rwa [hyy] at h⟩

end TorsionDegreeIdentity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace TorsionDegreeIdentity
open UnitarySimilitudeShimura IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem cw_inv_eq_diagonal {u : Ew k w} (hu0 : u ≠ 0) (P : Fin N → Prop) [DecidablePred P] {ρ : UnitarySimilitudeGroupType B C}
    (h : cw ψ ρ = Matrix.diagonal (fun l => if P l then u⁻¹ else 1)) :
    cw ψ ρ⁻¹ = Matrix.diagonal (fun l => if P l then u else 1) := by
  have e : cw ψ ρ * Matrix.diagonal (fun l => if P l then u else 1) = 1 := by
    rw [h, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext l; split_ifs <;> simp [hu0]
  calc cw ψ ρ⁻¹ = cw ψ ρ⁻¹ * (cw ψ ρ * Matrix.diagonal (fun l => if P l then u else 1)) := by
        rw [e, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, cw_inv_mul_cw, Matrix.one_mul]

theorem integralMatrix_diagonal_ite {u : Ew k w} (hu : Valued.v u ≤ 1) (P : Fin N → Prop) [DecidablePred P] :
    IsIntegralLocalMatrix₂ (Matrix.diagonal (fun l : Fin N => if P l then u else 1)) := fun r t => by
  rw [Matrix.diagonal_apply]; split_ifs <;> simp [hu]

theorem diag_prod {u : Ew k w} (hu0 : u ≠ 0) (j' i : ℕ) (hji : j' ≤ i) :
    Matrix.diagonal (fun l : Fin N => if ¬ l.val < j' then u⁻¹ else 1) *
      Matrix.diagonal (fun l : Fin N => if l.val < i then u⁻¹ else 1) * (u • (1 : Matrix (Fin N) (Fin N) (Ew k w))) =
    Matrix.diagonal (fun l : Fin N => if l.val < i ∧ ¬ l.val < j' then u⁻¹ else 1) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext l
  by_cases h1 : l.val < j'
  · have h2 : l.val < i := by omega
    rw [if_neg (not_not.2 h1), if_pos h2, if_neg (fun h : l.val < i ∧ ¬ l.val < j' => h.2 h1), one_mul, inv_mul_cancel₀ hu0]
  · by_cases h2 : l.val < i
    · rw [if_pos h1, if_pos h2, if_pos ⟨h2, h1⟩, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h : l.val < i ∧ ¬ l.val < j' => h2 h.1), mul_one, inv_mul_cancel₀ hu0]

set_option maxHeartbeats 1000000 in
theorem diag_lo (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (Δ δH s : UnitarySimilitudeGroupType B C) {u : Ew k w}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (hs : cw ψ s⁻¹ = u • (1 : Matrix (Fin N) (Fin N) (Ew k w)))
    (j' i : ℕ) (hji : j' ≤ i)
    (hΔ : cw ψ Δ = Matrix.diagonal (fun l : Fin N => if ¬ l.val < j' then u⁻¹ else 1))
    (hH : cw ψ δH = Matrix.diagonal (fun l : Fin N => if l.val < i then u⁻¹ else 1)) :
    torsionSetDegree D v p (TorsionFlagSubgroup k w N i) ≤ torsionSetDegree D v (T.act p Δ) (TorsionFlagSubgroup k w N i) := by
  have hu0 : u ≠ 0 := (Valued.v.ne_zero_iff).1 (by rw [hu]; exact WithZero.exp_ne_zero)
  have hu1 : Valued.v u ≤ 1 := by
    rw [hu]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  have hεc : cw ψ (Δ * δH * s⁻¹) =
      Matrix.diagonal (fun l : Fin N => if l.val < i ∧ ¬ l.val < j' then u⁻¹ else 1) := by
    rw [cw_map_mul, cw_map_mul, hΔ, hH, hs]
    exact diag_prod hu0 j' i hji
  have hL := kerS_diag hu (fun l : Fin N => ¬ l.val < j') hΔ
  have hHk := kerS_diag hu (fun l : Fin N => l.val < i) hH
  have hεk := kerS_diag hu (fun l : Fin N => l.val < i ∧ ¬ l.val < j') hεc
  rw [← torsionFlagSubgroup_eq] at hHk
  have iΔ : IsIntegralLocalMatrix₂ (cw ψ Δ⁻¹) := by rw [cw_inv_eq_diagonal hu0 _ hΔ]; exact integralMatrix_diagonal_ite hu1 _
  have iH : IsIntegralLocalMatrix₂ (cw ψ δH⁻¹) := by rw [cw_inv_eq_diagonal hu0 _ hH]; exact integralMatrix_diagonal_ite hu1 _
  have iε : IsIntegralLocalMatrix₂ (cw ψ (Δ * δH * s⁻¹)⁻¹) := by rw [cw_inv_eq_diagonal hu0 _ hεc]; exact integralMatrix_diagonal_ite hu1 _
  have c1 := torsionSetDegree_ker_mul D v p Δ δH iΔ iH
  have c2 := torsionSetDegree_ker_mul D v p (Δ * δH * s⁻¹) s iε (integralMatrix_of_uniformizer_scalar hs hu)
  rw [inv_mul_cancel_right, torsionSetDegree_ker_uniformizer_eq_one D v _ hs hu] at c2
  rw [hHk] at c1
  have hsub : ∀ P : Fin N → Prop, basisTorsionSpan k w N P ⊆ kerS ψ s := fun P =>
    (basisTorsionSpan_mono (Q := fun l : Fin N => l.val < N) (fun l _ => l.isLt)).trans
      (by rw [← torsionFlagSubgroup_eq]; exact IntegralTowerCharts.hf_sub hs hu N)
  have hHs : TorsionFlagSubgroup k w N i ⊆ kerS ψ s := by rw [torsionFlagSubgroup_eq]; exact hsub _
  have hLs : kerS ψ Δ ⊆ kerS ψ s := by rw [hL]; exact hsub _
  have hUI := torsionSetDegree_union_add_inter D v p (fin_sub D v p hs hu hHs) (fin_sub D v p hs hu hLs)
  have hU : torsionSetDegree D v p (TorsionFlagSubgroup k w N i ∪ kerS ψ Δ) ≤ 1 := by
    rw [← torsionSetDegree_ker_uniformizer_eq_one D v p hs hu]
    exact torsionSetDegree_mono D v p (Set.union_subset hHs hLs) (fin_sub D v p hs hu subset_rfl)
  have hI : torsionSetDegree D v p (TorsionFlagSubgroup k w N i ∩ kerS ψ Δ) ≤ torsionSetDegree D v p (kerS ψ (Δ * δH * s⁻¹)) := by
    refine torsionSetDegree_mono D v p ?_ (fin_sub D v p hs hu (by rw [hεk]; exact hsub _))
    rw [hεk, hL, torsionFlagSubgroup_eq]; exact basisTorsionSpan_inter_subset _ _
  linarith only [c1, c2, hUI, hU, hI]

end TorsionDegreeIdentity
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace TorsionDegreeIdentity
open UnitarySimilitudeShimura IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def glDiag (d : Fin N → Ew k w) (hd : ∀ l, d l ≠ 0) : GL (Fin N) (Ew k w) :=
  ⟨Matrix.diagonal d, Matrix.diagonal (fun l => (d l)⁻¹),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l; exact mul_inv_cancel₀ (hd l),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext l; exact inv_mul_cancel₀ (hd l)⟩

theorem isIwahoriMatrix_localComponent_and_inv (a : GL (Fin N) (Ew k w)) (ha : a ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (α : UnitarySimilitudeGroupType B C) (hα : cw ψ α = a.val) :
    IsIwahoriMatrix (cw ψ α) ∧ IsIwahoriMatrix (cw ψ α⁻¹) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  have e : cw ψ α⁻¹ = (a⁻¹).val := by
    calc cw ψ α⁻¹ = cw ψ α⁻¹ * (a.val * (a⁻¹).val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]
      _ = (a⁻¹).val := by rw [← Matrix.mul_assoc, ← hα, cw_inv_mul_cw, Matrix.one_mul]
  refine ⟨⟨hα ▸ h1, hα ▸ h3⟩, ⟨e ▸ h2, e ▸ ?_⟩⟩
  exact IwahoriModelAssembly.low_inv Valued.v a.val (a⁻¹).val h1 h2 (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) h3

theorem isIwahoriMatrix_one : IsIwahoriMatrix (1 : Matrix (Fin N) (Fin N) (Ew k w)) :=
  ⟨fun r t => by rw [Matrix.one_apply]; split_ifs <;> simp,
    fun r t h => by rw [Matrix.one_apply, if_neg (ne_of_gt h)]; simp⟩

end TorsionDegreeIdentity
namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura TorsionDegreeIdentity
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M)

set_option maxHeartbeats 1000000 in
theorem sumMono_holds : SumMono KI c D := by
  intro hA v p δ g j _ hne
  obtain ⟨⟨-, -, -, -, hCw⟩, hcz⟩ := hA
  have hG : cwG ψ (δ * (c ^ (if g.2 then 1 else 0))⁻¹) ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N g.1 := by
    unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW at hne
    generalize c ^ (if g.2 = true then 1 else 0) = c' at hne ⊢
    by_contra hc
    apply hne
    split_ifs
    · exact Set.indicator_apply_eq_zero.2 fun h => absurd h hc
    · rfl
  have hc1 : cwG ψ c = 1 := by
    apply Units.ext
    show cw ψ c = 1
    have hn : ¬ Opp E₀ w w := fun h => by obtain ⟨x, hx, -, hx'⟩ := h.2; exact hx' hx
    obtain ⟨z, e, hz⟩ := hcz
    have hp : ∀ (a : Ad k) (b : B), pr B w (a ⊗ₜ b) = a w ⊗ₜ b := fun _ _ => rfl
    rw [UnitarySimilitudeShimura.cw, e, hp, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]
  rw [map_mul, map_inv, map_pow, hc1, one_pow, inv_one, mul_one] at hG
  obtain ⟨a, ha, b, hb, ϖ, hϖ, hab⟩ := hG
  have hϖ0 : ϖ ≠ 0 := (Valued.v.ne_zero_iff).1 (by rw [hϖ]; exact WithZero.exp_ne_zero)
  have hϖi : ϖ⁻¹ ≠ 0 := inv_ne_zero hϖ0
  obtain ⟨α, -, hα⟩ := hCw a
  obtain ⟨β, -, hβ⟩ := hCw b
  obtain ⟨Δ, -, hΔ⟩ := hCw (glDiag (fun l : Fin N => if ¬ l.val < g.1 then ϖ⁻¹ else 1)
    (fun l => by split_ifs <;> simp [hϖ0]))
  obtain ⟨δH, -, hH⟩ := hCw (glDiag (fun l : Fin N => if l.val < j + 1 then ϖ⁻¹ else 1)
    (fun l => by split_ifs <;> simp [hϖ0]))
  obtain ⟨s, -, hs0⟩ := hCw (glDiag (fun _ : Fin N => ϖ⁻¹) (fun _ => hϖi))
  simp only [glDiag] at hΔ hH hs0
  have hs : cw ψ s⁻¹ = ϖ • (1 : Matrix (Fin N) (Fin N) (Ew k w)) := by
    rw [cw_inv_eq_diagonal hϖ0 (fun _ : Fin N => True) (by rw [hs0]; simp), Matrix.smul_one_eq_diagonal]; simp
  have ⟨iα1, iα2⟩ := isIwahoriMatrix_localComponent_and_inv a ha α hα
  have ⟨iβ1, iβ2⟩ := isIwahoriMatrix_localComponent_and_inv b hb β hβ
  generalize hγ : δ * β⁻¹ * Δ⁻¹ * α⁻¹ = γ
  have hδ : γ * α * Δ * β = δ := by
    rw [← hγ]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hX : cw ψ (α * Δ * β) = cw ψ δ := by
    rw [cw_map_mul, cw_map_mul, hα, hΔ, hβ]
    show _ = (cwG ψ δ).val
    rw [hab]; congr 3; funext l; exact ite_not _ _ _
  have eγ : cw ψ γ = 1 := by
    have h1 : cw ψ γ * cw ψ (α * Δ * β) = cw ψ (α * Δ * β) := by
      rw [← cw_map_mul, show γ * (α * Δ * β) = δ by rw [← hδ, ← mul_assoc, ← mul_assoc], hX]
    calc cw ψ γ = cw ψ γ * (cw ψ (α * Δ * β) * cw ψ (α * Δ * β)⁻¹) := by rw [cw_mul_cw_inv_eq_one, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, h1, cw_mul_cw_inv_eq_one]
  have eγ' : cw ψ γ⁻¹ = 1 := by
    have := cw_inv_mul_cw (ψ := ψ) γ
    rwa [eγ, Matrix.mul_one] at this
  have hfin : ∀ q : T.Pt, (TorsionFlagSubgroup k w N (j + 1) ∩ Function.support (D.val v q)).Finite := fun q =>
    fin_sub D v q hs hϖ (IntegralTowerCharts.hf_sub hs hϖ (j + 1))
  show torsionSetDegree D v p (TorsionFlagSubgroup k w N (j + 1)) ≤ torsionSetDegree D v (T.act p δ) (TorsionFlagSubgroup k w N (j + 1))
  rw [← hδ, T.act_mul, T.act_mul, T.act_mul]
  have s1 := torsionSetDegree_le_act_iwahori D v p γ (eγ ▸ isIwahoriMatrix_one) (eγ' ▸ isIwahoriMatrix_one) (j + 1) (hfin _)
  have s2 := torsionSetDegree_le_act_iwahori D v (T.act p γ) α iα1 iα2 (j + 1) (hfin _)
  have s4 := torsionSetDegree_le_act_iwahori D v (T.act (T.act (T.act p γ) α) Δ) β iβ1 iβ2 (j + 1) (hfin _)
  have s3 : torsionSetDegree D v (T.act (T.act p γ) α) (TorsionFlagSubgroup k w N (j + 1)) ≤
      torsionSetDegree D v (T.act (T.act (T.act p γ) α) Δ) (TorsionFlagSubgroup k w N (j + 1)) := by
    by_cases hij : j + 1 ≤ g.1
    · refine diag_hi D v _ Δ (u := ϖ) (le_of_lt (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        g.1 (j + 1) hij ?_ (hfin _)
      rw [cw_inv_eq_diagonal hϖ0 _ hΔ]; congr 1; funext l; exact ite_not _ _ _
    · exact diag_lo D v _ Δ δH s hϖ hs g.1 (j + 1) (by omega) hΔ hH
  linarith

end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
namespace TorsionFlagValuationIntegrality

theorem localComponent_mul₂ (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  show (cwG ψ (a * b)).val = (cwG ψ a).val * (cwG ψ b).val
  rw [map_mul, Units.val_mul]

theorem localComponent_inv_mul_inv (δ δ₀ : UnitarySimilitudeGroupType B C) : cw ψ (δ⁻¹ * δ₀)⁻¹ = cw ψ δ₀⁻¹ * cw ψ δ := by
  rw [_root_.mul_inv_rev, _root_.inv_inv, localComponent_mul₂]

theorem kerS_sub {δ δ₀ : UnitarySimilitudeGroupType B C} (h : IsIntegralLocalMatrix₂ (cw ψ δ₀⁻¹ * cw ψ δ)) : kerS ψ δ ⊆ kerS ψ δ₀ := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨(cw ψ δ₀⁻¹ * cw ψ δ) *ᵥ y, isIntegralVector_mulVec h hy, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, IntegralTowerCharts.cw_mul_cw_inv, Matrix.one_mul]

theorem sum_G (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) {δ₀ : UnitarySimilitudeGroupType B C} {c : Ew k w}
    (h0 : cw ψ δ₀⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hc : Valued.v c = WithZero.exp (-1 : ℤ)) :
    ∑ᶠ x ∈ kerS ψ δ₀, D.val v p x = 1 := by
  obtain ⟨a, ha⟩ := IntegralTowerCharts.chart D (M.red v p).1
  obtain ⟨a', ha'⟩ := IntegralTowerCharts.chart D (M.red v (T.act p δ₀)).1
  have hint : IsIntegralLocalMatrix₂ (cw ψ δ₀⁻¹) := fun r s => by
    rw [h0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, hc]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    · simp
  have e1 := D.θ_val v p δ₀ a a' hint ha ha'
  have e2 := D.θ_pi v p δ₀ a a' c 1 h0 hc ha ha'
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [e1] at e2
  exact mul_left_cancel₀ hN (by rw [e2]; simp)


theorem integralMatrix_smul_diagonal {n : ℕ} {ϖ u : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) : IsIntegralLocalMatrix₂ (u • dgM (N := N) n ϖ⁻¹) := by
  intro a b
  rw [Matrix.smul_apply, smul_eq_mul, dgM, Matrix.diagonal_apply]
  by_cases hab : a = b
  · rw [if_pos hab]
    by_cases ha : a.val < n
    · rw [if_pos ha, mul_one, hu]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    · rw [if_neg ha, map_mul, hu, v_inv hϖ, ← WithZero.exp_add]; simp
  · rw [if_neg hab, mul_zero, map_zero]; exact zero_le

theorem integralMatrix_smul_mul_diagonal_inv_mul {A Bm : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N) {n : ℕ}
    {ϖ u : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hu : Valued.v u = WithZero.exp (-1 : ℤ)) :
    IsIntegralLocalMatrix₂ (u • (A.val * dgM n ϖ⁻¹ * Bm.val)) := by
  have e : u • (A.val * dgM n ϖ⁻¹ * Bm.val) = A.val * (u • dgM n ϖ⁻¹) * Bm.val := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact integralMatrix_mul_completion (integralMatrix_mul_completion hA.1.1 (integralMatrix_smul_diagonal hϖ hu)) hB.1.1

theorem integralMatrix_inv_mul_diagonal_mul_inv {A Bm : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N) {n : ℕ}
    {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) :
    IsIntegralLocalMatrix₂ ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val) := by
  refine integralMatrix_mul_completion (integralMatrix_mul_completion hB.1.2 (integralMatrix_diagonal₃ fun i => ?_)) hA.1.2
  by_cases h : i.val < n
  · rw [if_pos h, map_one]
  · rw [if_neg h, hϖ]; exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

theorem integral_inv_and_integral_inv_mul {δ δ₀ : UnitarySimilitudeGroupType B C} {n : ℕ} {A Bm : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N)
    {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
    (einv : cw ψ δ⁻¹ = (Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val)
    (hI0 : IsIntegralLocalMatrix₂ (cw ψ δ₀⁻¹ * cw ψ δ)) : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) ∧ IsIntegralLocalMatrix₂ (cw ψ (δ⁻¹ * δ₀)⁻¹) := by
  constructor
  · rw [einv]; exact integralMatrix_inv_mul_diagonal_mul_inv hA hB hϖ
  · rw [localComponent_inv_mul_inv]; exact hI0

set_option maxHeartbeats 400000 in
theorem core (D : TorsionValuationDeterminantData M) (v : Over k w) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (n : ℕ) {A Bm : GL (Fin N) (Ew k w)}
    (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N) {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
    (ecw : cw ψ δ = A.val * dgM n ϖ⁻¹ * Bm.val) (hcw : LocalComponentSurjective C ψ)
    (heq : ∑ᶠ x ∈ TorsionFlagSubgroup k w N n, D.val v (T.act p δ) x = ∑ᶠ x ∈ TorsionFlagSubgroup k w N n, D.val v p x) :
    ∃ m : ℕ, ∑ᶠ x ∈ TorsionFlagSubgroup k w N n, D.val v p x = m := by
  obtain ⟨δ₀, u, h0, hu⟩ := scalar_exists_of_localComponentSurjective hcw
  have hϖ0 := ne_zero_of_v hϖ
  have hu0 := ne_zero_of_v hu
  have einv : cw ψ δ⁻¹ = (Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val := by
    have h1 : cw ψ δ⁻¹ * cw ψ δ = 1 := by simpa using IntegralTowerCharts.cw_mul_cw_inv (ψ := ψ) δ⁻¹
    have hd : dgM (N := N) n ϖ⁻¹ * dgM n ϖ = 1 := by
      have := uniformiserDiagonal_mul (N := N) (n := n) (inv_ne_zero hϖ0); rwa [inv_inv] at this
    have h2 : cw ψ δ * ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val) = 1 := by
      rw [ecw]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bm.val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc (dgM n ϖ⁻¹), hd,
        Matrix.one_mul, Units.mul_inv]
    calc cw ψ δ⁻¹ = cw ψ δ⁻¹ * (cw ψ δ * ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ *
          (A⁻¹ : GL (Fin N) (Ew k w)).val)) := by rw [h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have ecw0 : cw ψ δ₀ = u⁻¹ • (1 : Matrix (Fin N) (Fin N) (Ew k w)) := by
    have h1 := IntegralTowerCharts.cw_mul_cw_inv (ψ := ψ) δ₀
    rw [h0, Matrix.mul_smul, Matrix.mul_one] at h1
    have h3 : (u⁻¹ : Ew k w) • ((u : Ew k w) • (cw ψ δ₀ : Matrix (Fin N) (Fin N) (Ew k w))) = cw ψ δ₀ := by
      rw [smul_smul, inv_mul_cancel₀ hu0, one_smul]
    rw [← h3, h1]
  have hI0 : IsIntegralLocalMatrix₂ (cw ψ δ₀⁻¹ * cw ψ δ) := by
    rw [h0, ecw, Matrix.smul_mul, Matrix.one_mul]; exact integralMatrix_smul_mul_diagonal_inv_mul hA hB hϖ hu
  obtain ⟨hI1, hI2⟩ := integral_inv_and_integral_inv_mul (δ₀ := δ₀) hA hB hϖ einv hI0
  have hC : kerS ψ δ = imS (A.val * dgM n ϖ⁻¹ * Bm.val) := by
    show imS (cw ψ δ) = _; rw [ecw]
  have hH : kerS ψ (δ⁻¹ * δ₀) = TorsionFlagSubgroup k w N n := by
    show imS (cw ψ (δ⁻¹ * δ₀)) = _
    rw [localComponent_mul₂, einv, ecw0, Matrix.mul_smul, Matrix.mul_one]
    exact torsionImage_eq_torsionFlagSubgroup hA hB hϖ hu
  have hCG : kerS ψ δ ⊆ kerS ψ δ₀ := kerS_sub hI0
  have hHG : TorsionFlagSubgroup k w N n ⊆ kerS ψ δ₀ := IntegralTowerCharts.hf_sub h0 hu n
  have hinter : ∀ x ∈ TorsionFlagSubgroup k w N n, x ∈ kerS ψ δ → x = 0 := fun x hx hx' =>
    eq_zero_of_mem_torsionImage_flag hA hB (by rw [← hC]; exact hx') hx
  have hG := sum_G D v p h0 hu
  have hsum := theta_sum D v p δ δ₀ u h0 hu hI1 hI2
  rw [hH, heq] at hsum
  have hfin : (kerS ψ δ₀ ∩ Function.support (D.val v p)).Finite := by
    by_contra h
    rw [finsum_mem_eq_zero_of_infinite h] at hG
    exact zero_ne_one hG
  have fH := hfin.subset (Set.inter_subset_inter_left _ hHG)
  have fC := hfin.subset (Set.inter_subset_inter_left _ hCG)
  have hHC0 : ∑ᶠ x ∈ TorsionFlagSubgroup k w N n ∩ kerS ψ δ, D.val v p x = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun x hx => by rw [hinter x hx.1 hx.2]; exact D.val_zero v p
  have hUI := finsum_mem_union_inter' fH fC
  have hoff : ∀ x ∈ kerS ψ δ₀, x ∉ TorsionFlagSubgroup k w N n → x ∉ kerS ψ δ → D.val v p x = 0 := by
    intro x hx h1 h2
    have hxU : x ∉ TorsionFlagSubgroup k w N n ∪ kerS ψ δ := fun h => h.elim h1 h2
    have fU : ((TorsionFlagSubgroup k w N n ∪ kerS ψ δ) ∩ Function.support (D.val v p)).Finite := by
      rw [Set.union_inter_distrib_right]; exact fH.union fC
    have hsubU : insert x (TorsionFlagSubgroup k w N n ∪ kerS ψ δ) ⊆ kerS ψ δ₀ :=
      Set.insert_subset hx (Set.union_subset hHG hCG)
    have hsplit : kerS ψ δ₀ = insert x (TorsionFlagSubgroup k w N n ∪ kerS ψ δ) ∪ (kerS ψ δ₀ \ insert x (TorsionFlagSubgroup k w N n ∪ kerS ψ δ)) :=
      (Set.union_diff_cancel hsubU).symm
    rw [hsplit, finsum_mem_union' Set.disjoint_sdiff_right
      (hfin.subset (Set.inter_subset_inter_left _ hsubU))
      (hfin.subset (Set.inter_subset_inter_left _ Set.diff_subset)),
      finsum_mem_insert' _ hxU fU] at hG
    have h0' : 0 ≤ ∑ᶠ y ∈ kerS ψ δ₀ \ insert x (TorsionFlagSubgroup k w N n ∪ kerS ψ δ), D.val v p y :=
      finsum_nonneg fun y => finsum_nonneg fun _ => D.val_nn v p y
    have := D.val_nn v p x
    linarith
  have h0H : (0 : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N n := ⟨0, fun l => ⟨fun _ => rfl, by simp⟩, by simp⟩
  have hgrp : ∀ h ∈ TorsionFlagSubgroup k w N n, ∀ c' ∈ kerS ψ δ, D.val v p h = 0 ∨ D.val v p c' = 0 := by
    intro h hh c' hc'
    by_contra hne2
    push_neg at hne2
    have hh0 : h ≠ 0 := fun e => hne2.1 (by rw [e]; exact D.val_zero v p)
    have hc0 : c' ≠ 0 := fun e => hne2.2 (by rw [e]; exact D.val_zero v p)
    obtain ⟨a, ha, rfl⟩ := (D.val_pos v p h hh0).1 (lt_of_le_of_ne (D.val_nn v p h) (Ne.symm hne2.1))
    obtain ⟨b, hb, rfl⟩ := (D.val_pos v p c' hc0).1 (lt_of_le_of_ne (D.val_nn v p c') (Ne.symm hne2.2))
    have hmemHC : ((a : Fin N → Ew k w) : TorsionPointQuotient k w N) + (b : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N n ∪ kerS ψ δ := by
      by_cases hz : ((a : Fin N → Ew k w) : TorsionPointQuotient k w N) + (b : TorsionPointQuotient k w N) = 0
      · rw [hz]; exact Or.inl h0H
      · by_contra hnot
        have hG' : ((a : Fin N → Ew k w) : TorsionPointQuotient k w N) + (b : TorsionPointQuotient k w N) ∈ kerS ψ δ₀ :=
          torsionImage_add_mem (hHG hh) (hCG hc')
        have hv := hoff _ hG' (fun h' => hnot (Or.inl h')) (fun h' => hnot (Or.inr h'))
        have hpos := (D.val_pos v p _ hz).2 ⟨a + b, (M.W v p).add_mem ha hb, by simp⟩
        linarith
    rcases hmemHC with h' | h'
    · have hcH : ((b : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ TorsionFlagSubgroup k w N n := by
        have := hf_sub_mem h' hh; rwa [add_sub_cancel_left] at this
      exact hc0 (hinter _ hcH hc')
    · have hhC : ((a : Fin N → Ew k w) : TorsionPointQuotient k w N) ∈ kerS ψ δ := by
        have := torsionImage_sub_mem h' hc'; rwa [add_sub_cancel_right] at this
      exact hh0 (hinter _ hh hhC)
  by_cases hex : ∃ h ∈ TorsionFlagSubgroup k w N n, D.val v p h ≠ 0
  · obtain ⟨h, hh, hv⟩ := hex
    have hC0 : ∑ᶠ x ∈ kerS ψ δ, D.val v p x = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun x hx => (hgrp h hh x hx).resolve_left hv
    exact ⟨1, by push_cast; linarith⟩
  · push_neg at hex
    exact ⟨0, by push_cast; exact finsum_mem_eq_zero_of_forall_eq_zero hex⟩

end TorsionFlagValuationIntegrality
open TorsionFlagValuationIntegrality

variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] in
theorem sumStr_holds (KI : Subgroup (UnitarySimilitudeGroupType B C)) (c : UnitarySimilitudeGroupType B C) (D : TorsionValuationDeterminantData M) : SumStr KI c D := by
  intro hs v p δ j hne heq
  have hne' : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c (j.val + 1) false δ ≠ 0 := hne
  have hmem : cwG ψ δ ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N (j.val + 1) := by
    by_contra hc
    apply hne'
    simp [EichlerShimuraIwahori.V.IwahoriHeckeFunction, upW, Set.indicator_apply, hc]
  obtain ⟨A, hA, Bm, hB, ϖ, hϖ, e⟩ := hmem
  exact core D v p δ (j.val + 1) hA hB hϖ e hs.1.2.2.2.2 heq

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped NumberField TensorProduct
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura
noncomputable section
namespace IwahoriModel.SplitPlaceLocalElements
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} (C : AdConj k) {w : Pl k}

theorem cPl_ne_of_splitE {E₀ : Fld} (h : SplitE E₀ w) : conjPlace k w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e
  rw [e] at hx'
  exact hx' hx

theorem sim_one (g : FiniteAdelicUnitaryGroup₄ B C) : Sim C (1 : B) g.1 1 := by
  have h : dag B (adc C) g.1.1 * g.1.1 = 1 := g.2
  simp only [Sim, ← Algebra.TensorProduct.one_def, mul_one, Units.val_one, OneMemClass.coe_one]
  exact h

def unitaryToSimilitude (g : FiniteAdelicUnitaryGroup₄ B C) : UnitarySimilitudeGroupType B C := ⟨g.1, 1, sim_one C g⟩

theorem exists_localComponent_eq_of_split (hw : conjPlace k w ≠ w) (ψ : Spl B N w) :
    ∀ Y : GL (Fin N) (Ew k w), ∃ δ : UnitarySimilitudeGroupType B C, AtW w δ ∧ cw ψ δ = Y.val := by
  obtain ⟨ι, -, hr, hpr, -⟩ := exists_iota (B := B) C hw
  intro Y
  let y : (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom Y
  have hg : ι y ∈ LocalUnitarySubgroup₂ B C w := hr ▸ ⟨y, rfl⟩
  refine ⟨unitaryToSimilitude C (ι y), ⟨ι y, hg, rfl⟩, ?_⟩
  have h1 : pr B w ((ι y).1 : Ad k ⊗[k] B) = (y : LocalAlgebraAt B w) := by
    rw [← coe_unitaryComponent, hpr]
  change ψ (pr B w ((ι y).1 : Ad k ⊗[k] B)) = Y.val
  rw [h1]
  simp [y]

end IwahoriModel.SplitPlaceLocalElements
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂

theorem localComponentSurjectiveSplit_holds : LocalComponentSurjectiveSplit := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C w ψ hsp
  exact SplitPlaceLocalElements.exists_localComponent_eq_of_split C (SplitPlaceLocalElements.cPl_ne_of_splitE hsp) ψ

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical TensorProduct
noncomputable section
namespace IwahoriModel.ConjugatedTower
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw
open UnitaryShimuraModels (cj)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}

theorem conjCont (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : Continuous (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => h * x * h⁻¹) := by
  have : IsModuleTopology (Ad k) (Ad k ⊗[k] B) := ⟨rfl⟩
  have : ContinuousAdd (Ad k ⊗[k] B) := IsModuleTopology.toContinuousAdd (Ad k) _
  let a : Ad k ⊗[k] B := ((h : UnitaryTraceComparison.FiniteAdelicUnits k B) : Ad k ⊗[k] B)
  let b : Ad k ⊗[k] B := (((h⁻¹ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : UnitaryTraceComparison.FiniteAdelicUnits k B) : Ad k ⊗[k] B)
  let L : (Ad k ⊗[k] B) →ₗ[Ad k] (Ad k ⊗[k] B) := (LinearMap.mulLeft (Ad k) a).comp (LinearMap.mulRight (Ad k) b)
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hv : Continuous (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => ((x : UnitaryTraceComparison.FiniteAdelicUnits k B) : Ad k ⊗[k] B)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hi : Continuous (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => (((x : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B) : Ad k ⊗[k] B)) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · refine (hL.comp hv).congr fun x => ?_
    simp [L, a, b, mul_assoc]
  · refine (hL.comp hi).congr fun x => ?_
    simp [L, a, b, mul_assoc]

theorem lvC {K J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (H : IwahoriModel.IwahoriLevelModel₂.IsOpenCompactConjugateInto K J) : IwahoriModel.IwahoriLevelModel₂.IsOpenCompactConjugateInto (cj h K) (cj h J) := by
  obtain ⟨ho, hc, g, hg⟩ := H
  refine ⟨?_, ?_, h * g * h⁻¹, fun a ha => mem_conjSubgroup_iff₉.2 ?_⟩
  · have e : ((cj h J : Subgroup _) : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = (fun x => h⁻¹ * x * h⁻¹⁻¹) ⁻¹' (J : Set _) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_preimage, mem_conjSubgroup_iff₉, inv_inv]
    rw [e]; exact ho.preimage (conjCont h⁻¹)
  · have e : ((cj h J : Subgroup _) : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = (fun x => h * x * h⁻¹) '' (J : Set _) := by
      ext x; constructor
      · intro hx; exact ⟨h⁻¹ * x * h, mem_conjSubgroup_iff₉.1 hx, by group⟩
      · rintro ⟨y, hy, rfl⟩; exact mem_conjSubgroup_iff₉.2 (by show h⁻¹ * (h * y * h⁻¹) * h ∈ J; rwa [UnitaryShimuraModels.Tw.conj_conj])
    rw [e]; exact hc.image (conjCont h)
  · have := hg _ (mem_conjSubgroup_iff₉.1 ha)
    have e : h⁻¹ * ((h * g * h⁻¹)⁻¹ * a * (h * g * h⁻¹)) * h = g⁻¹ * (h⁻¹ * a * h) * g := by group
    rw [e]; exact this

theorem conj_mem_conjSubgroup {J' J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (h₃ : ∀ a ∈ J', g⁻¹ * a * g ∈ J) :
    ∀ a ∈ cj h J', (h * g * h⁻¹)⁻¹ * a * (h * g * h⁻¹) ∈ cj h J := fun a ha => mem_conjSubgroup_iff₉.2 (by
  have e : h⁻¹ * ((h * g * h⁻¹)⁻¹ * a * (h * g * h⁻¹)) * h = g⁻¹ * (h⁻¹ * a * h) * g := by group
  rw [e]; exact h₃ _ (mem_conjSubgroup_iff₉.1 ha))

theorem conjSubgroup_normalises {J' J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (hn : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J') :
    ∀ a ∈ cj h J, ∀ b ∈ cj h J', a * b * a⁻¹ ∈ cj h J' := fun a ha b hb => mem_conjSubgroup_iff₉.2 (by
  have e : h⁻¹ * (a * b * a⁻¹) * h = (h⁻¹ * a * h) * (h⁻¹ * b * h) * (h⁻¹ * a * h)⁻¹ := by group
  rw [e]; exact hn _ (mem_conjSubgroup_iff₉.1 ha) _ (mem_conjSubgroup_iff₉.1 hb))

theorem conj_mem_conjLevel {J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : ∀ a ∈ J, h⁻¹⁻¹ * a * h⁻¹ ∈ cj h J :=
  fun a ha => mem_conjSubgroup_iff₉.2 (by rwa [inv_inv, UnitaryShimuraModels.Tw.conj_conj])

theorem conj_mem_of_mem_conjLevel {J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : ∀ a ∈ cj h J, h⁻¹ * a * h⁻¹⁻¹ ∈ J :=
  fun a ha => by rw [inv_inv]; exact mem_conjSubgroup_iff₉.1 ha

theorem conj_conj_inv_subgroup₂ (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) : cj h (cj h⁻¹ J) = J := by
  ext x; rw [mem_conjSubgroup_iff₉, mem_conjSubgroup_iff₉, inv_inv]
  constructor <;> intro hx <;> simpa [mul_assoc] using hx

variable (T : UnitarySimilitudeShimura.Tower C I)
theorem act_inv_act_conj (p : T.Pt) (h g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act p h⁻¹) (h * g * h⁻¹) = T.act (T.act p g) h⁻¹ := by
  simp only [← T.act_mul]; congr 1; group
theorem act_act_inv_cancel (p : T.Pt) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act p h) h⁻¹ = p := by
  rw [← T.act_mul, mul_inv_cancel, T.act_one]
theorem act_conj_act_inv (p : T.Pt) (h a : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act p (h⁻¹ * a * h)) h⁻¹ = T.act (T.act p h⁻¹) a := by
  simp only [← T.act_mul]; congr 1; group
theorem act_act_conj_act_inv (p : T.Pt) (h a : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : T.act (T.act (T.act p h) (h⁻¹ * a * h)) h⁻¹ = T.act p a := by
  simp only [← T.act_mul]; congr 1; group

variable {T} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}

theorem tauEq {M : UnitarySimilitudeShimura.Model T E₀ K ψ} (Z : IwahoriModel.IwahoriLevelModel₂.ITower M) {g g' : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (e : g = g')
    {J' J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (h₁ h₂) (h₃ : ∀ a ∈ J', g⁻¹ * a * g ∈ J) (h₃' : ∀ a ∈ J', g'⁻¹ * a * g' ∈ J) :
    Z.τ g J' J h₁ h₂ h₃ = Z.τ g' J' J h₁ h₂ h₃' := by subst e; rfl

theorem exists_section_descent_of_invariant {M : UnitarySimilitudeShimura.Model T E₀ K ψ} (Z : IwahoriModel.IwahoriLevelModel₂.ITower M) {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (e : g = 1)
    (J' J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (h₁ h₂) (h₃ : ∀ a ∈ J', g⁻¹ * a * g ∈ J) (v : Over k w) (U : (Z.Z J).Opens)
    (s : Γ(Z.Z J', Z.τ g J' J h₁ h₂ h₃ ⁻¹ᵁ U)) (hn : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J')
    (hs : ∀ p, ∀ a ∈ J, ∀ h h', (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt J' v p).1).appLE _ ⊤ h s =
      (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt J' v (T.act p a)).1).appLE _ ⊤ h' s) :
    ∃ s₀ : Γ(Z.Z J, U), (Z.τ g J' J h₁ h₂ h₃).app U s₀ = s := by
  subst e; exact Z.desc J' J h₁ h₂ h₃ v U s hn hs
end IwahoriModel.ConjugatedTower
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel.ConjugatedTower
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw
open UnitaryShimuraModels (cj)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}
  {T : UnitarySimilitudeShimura.Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}

def integralTowerOfConj (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
    (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) (Z : IwahoriModel.IwahoriLevelModel₂.ITower (conjModel₂ M hK hc hc')) : IwahoriModel.IwahoriLevelModel₂.ITower M where
  Z J := Z.Z (cj h J)
  f J := Z.f (cj h J)
  flat J hl := Z.flat _ (lvC h hl)
  proj J hl := Z.proj _ (lvC h hl)
  red J hl := Z.red _ (lvC h hl)
  norm J hl := Z.norm _ (lvC h hl)
  τ g J' J h₁ h₂ h₃ := Z.τ (h * g * h⁻¹) (cj h J') (cj h J) (lvC h h₁) (lvC h h₂) (conj_mem_conjSubgroup h h₃)
  τ_over g J' J h₁ h₂ h₃ := Z.τ_over _ _ _ _ _ _
  τ_fin g J' J h₁ h₂ h₃ := Z.τ_fin _ _ _ _ _ _
  transition_finiteEtale g J' J h₁ h₂ h₃ := Z.transition_finiteEtale _ _ _ _ _ _
  τ_comp g g' J'' J' J h₀ h₁ h₂ h₃ h₄ h₅ := by
    have e : h * g * h⁻¹ * (h * g' * h⁻¹) = h * (g * g') * h⁻¹ := by group
    have c5 : ∀ a ∈ cj h J'', (h * g * h⁻¹ * (h * g' * h⁻¹))⁻¹ * a * (h * g * h⁻¹ * (h * g' * h⁻¹)) ∈ cj h J := by
      rw [e]; exact conj_mem_conjSubgroup h h₅
    exact (Z.τ_comp _ _ _ _ _ _ _ _ _ _ c5).trans (tauEq Z e _ _ _ _)
  τ_mem g J h₁ h₃ hg := Z.τ_mem _ _ _ _ (conj_mem_conjSubgroup₃ g hg)
  e := Z.e
  e_over := Z.e_over
  j J s hl := T.t h⁻¹ J (cj h J) s (T.sm_conj J h s) (conj_mem_conjLevel h) ≫ Z.j (cj h J) (T.sm_conj J h s) (lvC h hl)
  j_isPullback J s hl := by
    have := t_iso T h⁻¹ J (cj h J) s (T.sm_conj J h s) (conj_mem_conjLevel h) (conj_mem_of_mem_conjLevel h)
    exact isPullback_iso_comp₂ (Z.j_isPullback _ _ _) _ (T.t_over _ _ _ _ _ _)
  j_t g J' J s₁ s₂ h₁ h₂ h₃ := by
    have c5 : ∀ a ∈ J', (g * h⁻¹)⁻¹ * a * (g * h⁻¹) ∈ cj h J := fun a ha => mem_conjSubgroup_iff₉.2 (by
      have e : h⁻¹ * ((g * h⁻¹)⁻¹ * a * (g * h⁻¹)) * h = g⁻¹ * a * g := by group
      rw [e]; exact h₃ a ha)
    rw [Category.assoc, Z.j_t _ _ _ _ (T.sm_conj J h s₂), ← Category.assoc,
      t_comp' T (by group : h⁻¹ * (h * g * h⁻¹) = g * h⁻¹) s₁ _ _ _ _ c5, ← Category.assoc,
      t_comp' T rfl s₁ s₂ _ h₃ _ c5]
  j_K s hl := by
    have o1 : ∀ a ∈ K, (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := by simp
    have H2 : T.t h⁻¹ K (cj h K) s (T.sm_conj K h s) (conj_mem_conjLevel h) ≫ conjugatedModelMap M h hK = M.j := by
      rw [conjugatedModelMap, ← Category.assoc, t_comp' T (inv_mul_cancel h) s _ hK _ _ o1, T.t_mem 1 K s o1 (one_mem _),
        Category.id_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (fun x => T.t h⁻¹ K (cj h K) s (T.sm_conj K h s) (conj_mem_conjLevel h) ≫ x)
      (Z.j_K (T.sm_conj K h s) (lvC h hl))).trans H2)
  pt J v p := Z.pt (cj h J) v (T.act p h⁻¹)
  pt_j J s hl v p := by
    rw [Z.pt_j (cj h J) (T.sm_conj J h s) (lvC h hl), ← Category.assoc, T.pt_t]
  pt_τ g J' J h₁ h₂ h₃ v p := by
    rw [Z.pt_τ, act_inv_act_conj]
  pt_surj J v hl := fun q => by
    obtain ⟨p, hp⟩ := Z.pt_surj _ v (lvC h hl) q
    exact ⟨T.act p h, by beta_reduce; rw [act_act_inv_cancel]; exact hp⟩
  pt_eq J v p p' hl := by
    rw [Z.pt_eq _ v _ _ (lvC h hl)]
    constructor
    · rintro ⟨a, ha, e⟩
      refine ⟨h⁻¹ * a * h, mem_conjSubgroup_iff₉.1 ha, ?_⟩
      calc p' = T.act (T.act p' h⁻¹) h := (act_back T p' h).symm
        _ = _ := by rw [e, ← T.act_mul, ← T.act_mul]; congr 1; group
    · rintro ⟨a, ha, rfl⟩
      exact ⟨h * a * h⁻¹, conj_mem_conjSubgroup₃ a ha, by rw [← T.act_mul, ← T.act_mul]; congr 1; group⟩
  lift J v hl z := by
    obtain ⟨p, hp⟩ := Z.lift _ v (lvC h hl) z
    exact ⟨T.act p h, by rw [act_act_inv_cancel]; exact hp⟩
  orb J' J h₁ h₂ h₃ v hn z p hz := by
    have c1 : ∀ a ∈ cj h J', (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ cj h J := by
      have := conj_mem_conjSubgroup h h₃; simpa using this
    rw [tauEq Z (by group : h * 1 * h⁻¹ = 1) _ _ _ c1] at hz
    obtain ⟨a, ha, e⟩ := Z.orb _ _ _ _ c1 v (conjSubgroup_normalises h hn) z _ hz
    exact ⟨h⁻¹ * a * h, mem_conjSubgroup_iff₉.1 ha, by rw [act_conj_act_inv]; exact e⟩
  desc J' J h₁ h₂ h₃ v U s hn hs := exists_section_descent_of_invariant Z (by group) _ _ _ _ _ v U s (conjSubgroup_normalises h hn) (fun p a ha hh hh' => by
    have H := hs (T.act p h) (h⁻¹ * a * h) (mem_conjSubgroup_iff₉.1 ha)
    rw [act_act_inv_cancel, act_act_conj_act_inv] at H
    exact H hh hh')
end IwahoriModel.ConjugatedTower
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel.ConjugatedPrincipalLevel
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw IwahoriModel.ConjugatedTower
open UnitaryShimuraModels (cj)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}
  {T : UnitarySimilitudeShimura.Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}

theorem principal_level_conj (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) {J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {m : ℕ}
    (hJ : (J : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = IwahoriModel.IwahoriLevelModel₂.PrincipalLevelAt (cj h K) ψ' m) :
    ((cj h⁻¹ J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = IwahoriModel.IwahoriLevelModel₂.PrincipalLevelAt K ψ m := by
  ext x
  have e1 := Set.ext_iff.1 hJ (h * x * h⁻¹)
  simp only [SetLike.mem_coe] at e1
  simp only [SetLike.mem_coe, mem_conjSubgroup_iff₉, inv_inv]
  rw [e1]
  simp only [IwahoriModel.IwahoriLevelModel₂.PrincipalLevelAt, Set.mem_ofPred_eq, hc', mem_conjSubgroup_iff₉, UnitaryShimuraModels.Tw.conj_conj]

theorem reduction_eq_conj_iff (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
    (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) (Z : IwahoriModel.IwahoriLevelModel₂.ITower (conjModel₂ M hK hc hc'))
    (J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (v : Over k w) (p p' : T.Pt) :
    (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p h) = (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p' h) ↔
      Z.rd J v p = Z.rd J v p' := by
  show spectrumMap₂ _ ≫ (Z.pt (cj h (cj h⁻¹ J)) v (T.act (T.act p h) h⁻¹)).1 =
      spectrumMap₂ _ ≫ (Z.pt (cj h (cj h⁻¹ J)) v (T.act (T.act p' h) h⁻¹)).1 ↔ spectrumMap₂ _ ≫ (Z.pt J v p).1 = spectrumMap₂ _ ≫ (Z.pt J v p').1
  rw [act_act_inv_cancel, act_act_inv_cancel, conj_conj_inv_subgroup₂]
end IwahoriModel.ConjugatedPrincipalLevel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw ConjugatedTower ConjugatedPrincipalLevel
open UnitaryShimuraModels (cj)

theorem matching_at_place_conj : IwahoriModel.IwahoriLevelModel₂.XMatWConj := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ ψ' h M hK hc hc' hX Z m J v p p' hJ hr
  have hrd : (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p h) =
      (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p' h) := by
    exact (reduction_eq_conj_iff M hK hc hc' Z J v p p').2 hr
  obtain ⟨j, hj, e⟩ := hX (integralTowerOfConj M hK hc hc' Z) m (cj h⁻¹ J) v (T.act p h) (T.act p' h) (principal_level_conj hc' hJ) hrd
  have hj' : h * j * h⁻¹ ∈ J := by
    have := mem_conjSubgroup_iff₉.1 hj
    rwa [inv_inv] at this
  refine ⟨h * j * h⁻¹, hj', ?_⟩
  show M.W v (T.act p' h) = M.W v (T.act (T.act p (h * j * h⁻¹)) h)
  rw [e]
  simp only [← T.act_mul]
  congr 1
  group
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw ConjugatedTower
open UnitaryShimuraModels (cj)

theorem matching_conj : IwahoriModel.IwahoriLevelModel₂.XMatConj := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ ψ' h M hK hc hc' hX Z m a J v p p' d c σ hJ hI hI' hσ hr hA hd1 hd2 hd3 hz
  have hKP : ((cj h⁻¹ J : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = IwahoriModel.IwahoriLevelModel₂.PrincipalLevelAt K ψ m := by
    ext x
    have e1 := Set.ext_iff.1 hJ (h * x * h⁻¹)
    simp only [SetLike.mem_coe] at e1
    simp only [SetLike.mem_coe, mem_conjSubgroup_iff₉, inv_inv]
    rw [e1]
    simp only [IwahoriModel.IwahoriLevelModel₂.PrincipalLevelAt, Set.mem_ofPred_eq, hc', mem_conjSubgroup_iff₉, UnitaryShimuraModels.Tw.conj_conj]
  have hrd : (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p' h) =
      spectrumMap₂ σ ≫ (integralTowerOfConj M hK hc hc' Z).rd (cj h⁻¹ J) v (T.act p h) := by
    show spectrumMap₂ _ ≫ (Z.pt (cj h (cj h⁻¹ J)) v (T.act (T.act p' h) h⁻¹)).1 =
      spectrumMap₂ σ ≫ spectrumMap₂ _ ≫ (Z.pt (cj h (cj h⁻¹ J)) v (T.act (T.act p h) h⁻¹)).1
    rw [act_act_inv_cancel, act_act_inv_cancel, conj_conj_inv_subgroup₂]
    exact hr
  obtain ⟨b, hb, hP, hL, hIg⟩ := hX (integralTowerOfConj M hK hc hc' Z) m a (cj h⁻¹ J) v (T.act p h) (T.act p' h)
    (h⁻¹ * d * h) c σ hKP hI hI' hσ hrd (atPlace_conj₂ h d hA)
    (fun i j hij => by rw [hc]; exact hd1 i j hij) (fun i hi => by rw [hc]; exact hd2 i hi) (by rw [hc]; exact hd3) hz
  refine ⟨h * b * h⁻¹, conj_mem_conjSubgroup₃ b hb, (inP_conj_iff hc _).1 (by rwa [UnitaryShimuraModels.Tw.conj_conj]), fun i j hi hj => ?_, ?_⟩
  · rw [hc']; exact hL i j hi hj
  · have hch := mul_comm_of_isCz hz h
    have e : T.act (T.act (T.act p (d * c)) (h * b * h⁻¹)) h = T.act (T.act (T.act p h) (h⁻¹ * d * h * c)) b := by
      simp only [← T.act_mul]; congr 1
      calc d * c * (h * b * h⁻¹) * h = d * (c * h) * b := by group
        _ = d * (h * c) * b := by rw [hch]
        _ = _ := by group
    show M.Ig v (T.act (T.act (T.act p (d * c)) (h * b * h⁻¹)) h) (T.act p' h)
    rw [e]; exact hIg
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem degreeCellsExist_holds (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (D : TorsionValuationDeterminantData M) : DegreeCellsExist Z KI v D := by
  intro h0 het hic hX hW b ν Δ Cl hD hFZ hCl
  have h1 : ∀ d : Fin (N - 1) → ℕ, ∃ Y : b.X.M.Opens, d ∈ Cl → Δ.Lim (N - 1) d Y := by
    intro d
    by_cases hd : d ∈ Cl
    · obtain ⟨Y, hY⟩ := DegreeCellExistence.exists_cell_of_degree_vector h0 het hic hX hW b ν Δ hD hFZ d (hCl d hd)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨⊤, fun h => absurd h hd⟩
  choose Y hY using h1
  exact ⟨Y, fun d hd => hY d hd⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.Top
def rankOne : IwahoriModel.Rank := ⟨1, Nat.one_pos⟩
attribute [local instance] rankOne
def CellFrobeniusMatchingAll : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (_ : ∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb) (Z : ITower M)
  (D : TorsionValuationDeterminantData M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C), CellFrobeniusMatching₂ Z KI v c D
theorem parts (hm : CellFrobeniusMatchingAll) : Parts := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ M htr Z D KI v c
  exact ⟨iwahoriBaseExists_holds Z KI v, opEx_holds Z KI v c, degreeFunctionsExist_holds Z KI v D, sumMono_holds KI c D, sumStr_holds KI c D, hfLeP_holds D,
    degreeCellsExist_holds Z KI v D, heckeSumsCommute_holds KI c, twEx_holds₂ Z KI v c D, frobeniusCount_of_cellFrobeniusMatching Z KI v c D (hm k E₀ B N C I T K w ψ M htr Z D KI v c)⟩
theorem shVarI (ft : FamilyFrameDeterminants) (ts : TorSec) (fa : FrobAdj) (fw : FamMatW) (hm : CellFrobeniusMatchingAll) : EichlerShimuraIwahori.J.ShVarI :=
  shVarI_of (ShimuraVarietyModelAssembly.shVarX_of'' (ModelExistenceWithDegree.modelExistsWithDegreeData_of' nuEx_holds₂ zeroSectionValuationPos_holds
      (TorsionValuationIsogeny.famValA_of_isogOf_factor_bcEx zeroSectionValuationPos_holds UnitaryShimuraModels.modelUniquenessDescent_holds UnitaryShimuraModels.isogOf_holds UnitaryShimuraModels.factor_holds UnitaryShimuraModels.bcEx_holds) ft
      (famMat_of_tor_adj ts (UnitaryShimuraModels.isogenyReduction_of_ordCalc UnitaryShimuraModels.ordCalc_holds) UnitaryShimuraModels.Done.relCalc UnitaryShimuraModels.Done.isogenyDeterminedByVisibleKernel_holds fa) fw) matching_conj matching_at_place_conj)
    UnitaryCusps.NormalisationTower.integralTower_exists (intCrit UnitaryShimuraModels.specL_holds) etOne trAll_holds (parts hm) hullEx_holds iwSub_holds localComponentSurjectiveSplit_holds
end IwahoriModel.IwahoriLevelModel₂.Top
end
end
section
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.Top
attribute [local instance] rankOne
theorem shVarI₂ (ft : FamilyFrameDeterminants) (hm : CellFrobeniusMatchingAll) : EichlerShimuraIwahori.J.ShVarI := shVarI ft ReciprocityAssembly.torSec ReciprocityAssembly.frobAdj ReciprocityAssembly.famMatW hm
end IwahoriModel.IwahoriLevelModel₂.Top
end
end
