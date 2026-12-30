import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.ThirdPlaceOverSplitPrime
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L]

abbrev sg (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] : 𝓞 L ≃+* 𝓞 L := (IsCMField.ringOfIntegersComplexConj L).toRingEquiv

theorem mem_conjPlace_iff {w : Pl L} {x : 𝓞 L} : x ∈ (cP w).asIdeal ↔ sg L x ∈ w.asIdeal := Iff.rfl

theorem integerConj_integerConj₂ (x : 𝓞 L) : sg L (sg L x) = x := by
  apply RingOfIntegers.ext
  show ((IsCMField.ringOfIntegersComplexConj L) ((IsCMField.ringOfIntegersComplexConj L) x) : L) = x
  rw [IsCMField.coe_ringOfIntegersComplexConj, IsCMField.coe_ringOfIntegersComplexConj,
    IsCMField.complexConj_apply_apply]

theorem natCast_mem_conjPlace_iff₂ {w : Pl L} {n : ℕ} : (n : 𝓞 L) ∈ (cP w).asIdeal ↔ (n : 𝓞 L) ∈ w.asIdeal := by
  rw [mem_conjPlace_iff, map_natCast]

theorem int_mem_iff {w : Pl L} {r : ℕ} (hr : r.Prime) (hw : (r : 𝓞 L) ∈ w.asIdeal) (b : ℤ) :
    (b : 𝓞 L) ∈ w.asIdeal ↔ (r : ℤ) ∣ b := by
  constructor
  · intro hb
    by_contra hn
    have hi : Irreducible (r : ℤ) := (Nat.prime_iff_prime_int.1 hr).irreducible
    obtain ⟨u, v, huv⟩ := (hi.coprime_iff_not_dvd).2 hn
    have h1 : ((u * r + v * b : ℤ) : 𝓞 L) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ (by exact_mod_cast hw)) (w.asIdeal.mul_mem_left _ hb)
    rw [huv, Int.cast_one] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ (by exact_mod_cast hw)

theorem prime_uniq {w : Pl L} {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h1 : (p : 𝓞 L) ∈ w.asIdeal)
    (h2 : (r : 𝓞 L) ∈ w.asIdeal) : p = r := by
  have := (int_mem_iff hr h2 p).1 (by exact_mod_cast h1)
  have h3 : r ∣ p := by exact_mod_cast this
  exact ((Nat.prime_dvd_prime_iff_eq hr hp).1 h3).symm

theorem exists_prime (w : Pl L) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := by
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  haveI := w.isMaximal
  obtain ⟨p, hc⟩ := CharP.exists (𝓞 L ⧸ w.asIdeal)
  have h0 := CharP.char_ne_zero_of_finite (𝓞 L ⧸ w.asIdeal) p
  haveI : NeZero p := ⟨h0⟩
  have hp := CharP.char_is_prime_of_pos (𝓞 L ⧸ w.asIdeal) p
  refine ⟨p, hp.out, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem conj_root {δ : L} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : L)) : IsCMField.complexConj L δ = -δ := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace L))
  let φ := v.embedding
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj, map_neg]
  have hz : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, h, map_neg, map_natCast]
  have hre : (φ δ).re = 0 := by
    have e1 := congrArg Complex.re hz
    have e2 := congrArg Complex.im hz
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
      Complex.natCast_im, neg_zero] at e1 e2
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rcases mul_eq_zero.1 (show 2 * ((φ δ).re * (φ δ).im) = 0 by linarith) with h0 | h0
    · norm_num at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · rw [h1] at e1; nlinarith [sq_nonneg (φ δ).re]
  apply Complex.ext <;> simp [hre]

def qd {δ : CharactersWithLocalConditions.Qb} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : CharactersWithLocalConditions.Qb)) : IntermediateField ℚ CharactersWithLocalConditions.Qb where
  carrier := {y | ∃ p q : ℚ, y = p + q * δ}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨a * c - d * b * e, a * e + b * c, ?_⟩
    push_cast
    linear_combination (b * e : CharactersWithLocalConditions.Qb) * h
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    exact ⟨a + c, b + e, by push_cast; ring⟩
  algebraMap_mem' t := ⟨t, 0, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    by_cases hn : a ^ 2 + d * b ^ 2 = 0
    · have hb : b = 0 := by
        have : (d : ℚ) * b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, (show (0 : ℚ) < d by exact_mod_cast hd)]
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd h1 (by exact_mod_cast hd.ne')
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
      have ha : a = 0 := by rw [hb] at hn; simpa using hn
      exact ⟨0, 0, by simp [ha, hb]⟩
    · refine ⟨a / (a ^ 2 + d * b ^ 2), -b / (a ^ 2 + d * b ^ 2), ?_⟩
      have hn' : ((a ^ 2 + d * b ^ 2 : ℚ) : CharactersWithLocalConditions.Qb) ≠ 0 := by exact_mod_cast hn
      have hm : ((a : CharactersWithLocalConditions.Qb) + b * δ) * (a - b * δ) = ((a ^ 2 + d * b ^ 2 : ℚ) : CharactersWithLocalConditions.Qb) := by
        push_cast; linear_combination (-(b : CharactersWithLocalConditions.Qb) ^ 2) * h
      have h0 : (a : CharactersWithLocalConditions.Qb) + b * δ ≠ 0 := fun e => hn' (by rw [← hm, e, zero_mul])
      apply inv_eq_of_mul_eq_one_right
      rw [Rat.cast_div, Rat.cast_div, Rat.cast_neg]
      rw [show ((a : CharactersWithLocalConditions.Qb) + b * δ) * ((a : CharactersWithLocalConditions.Qb) / ((a ^ 2 + d * b ^ 2 : ℚ) : CharactersWithLocalConditions.Qb) +
        -(b : CharactersWithLocalConditions.Qb) / ((a ^ 2 + d * b ^ 2 : ℚ) : CharactersWithLocalConditions.Qb) * δ) =
        (((a : CharactersWithLocalConditions.Qb) + b * δ) * (a - b * δ)) / ((a ^ 2 + d * b ^ 2 : ℚ) : CharactersWithLocalConditions.Qb) by ring, hm, div_self hn']

theorem exists_rat_coords_of_mem_quadratic {δ : CharactersWithLocalConditions.Qb} {d : ℕ} (hd : 0 < d) (h : δ ^ 2 = -(d : CharactersWithLocalConditions.Qb)) {y : CharactersWithLocalConditions.Qb}
    (hy : y ∈ IntermediateField.adjoin ℚ {δ}) : ∃ p q : ℚ, y = p + q * δ :=
  (IntermediateField.adjoin_simple_le_iff.2 (show δ ∈ qd hd h from ⟨0, 1, by simp⟩)) hy

theorem rat_int {t : ℚ} {y : 𝓞 L} (h : (y : L) = t) : ∃ a : ℤ, y = a := by
  have hi : IsIntegral ℤ (algebraMap ℚ L t) := by
    rw [show algebraMap ℚ L t = (y : L) by rw [h]; rfl]; exact RingOfIntegers.isIntegral_coe y
  rw [CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ L).injective] at hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨a, RingOfIntegers.ext ?_⟩
  rw [h, ← ha]; simp

theorem coe_integerConj (x : 𝓞 L) : ((sg L x : 𝓞 L) : L) = IsCMField.complexConj L (x : L) :=
  IsCMField.coe_ringOfIntegersComplexConj L x

theorem exists_int_trace_norm_of_mem_quadratic {E₀ : CharactersWithLocalConditions.Fld} (hE : AutomorphyLiftingStatement.ImaginaryQuadratic E₀) (hle : E₀ ≤ L) {x : 𝓞 L} (hx : (((x : L) : CharactersWithLocalConditions.Qb)) ∈ E₀) :
    ∃ a b : ℤ, x + sg L x = a ∧ x * sg L x = b := by
  obtain ⟨d, δ, hd, hδ, rfl⟩ := hE
  have hδL : δ ∈ L := hle (IntermediateField.mem_adjoin_simple_self ℚ δ)
  let δL : L := ⟨δ, hδL⟩
  have hsq : δL ^ 2 = -(d : L) := Subtype.ext (by simpa [δL] using hδ)
  have hc := conj_root hd hsq
  obtain ⟨p, q, hpq⟩ := exists_rat_coords_of_mem_quadratic hd hδ hx
  have hxL : (x : L) = p + q * δL := Subtype.ext (by simpa [δL] using hpq)
  have hs : ((sg L x : 𝓞 L) : L) = p - q * δL := by
    rw [coe_integerConj, hxL, map_add, map_mul, map_ratCast, map_ratCast, hc]; ring
  obtain ⟨a, ha⟩ := rat_int (y := x + sg L x) (t := 2 * p) (by
    rw [show ((x + sg L x : 𝓞 L) : L) = (x : L) + (sg L x : L) from rfl, hs, hxL]; push_cast; ring)
  obtain ⟨b, hb⟩ := rat_int (y := x * sg L x) (t := p ^ 2 + d * q ^ 2) (by
    rw [show ((x * sg L x : 𝓞 L) : L) = (x : L) * (sg L x : L) from rfl, hs, hxL]; push_cast; linear_combination (-(q : L) ^ 2) * hsq)
  exact ⟨a, b, ha, hb⟩

theorem splitE_of {E₀ : CharactersWithLocalConditions.Fld} (hE : AutomorphyLiftingStatement.ImaginaryQuadratic E₀) (hle : E₀ ≤ L) {r : ℕ} (hr : r.Prime) {q w : Pl L}
    (hq : (r : 𝓞 L) ∈ q.asIdeal) (hw : (r : 𝓞 L) ∈ w.asIdeal) (hs : UnitarySimilitudeShimura.SplitE E₀ q) : UnitarySimilitudeShimura.SplitE E₀ w := by
  obtain ⟨x, hxq, hxE, hxc⟩ := hs
  obtain ⟨a, b, ha, hb⟩ := exists_int_trace_norm_of_mem_quadratic hE hle hxE
  have hxc' : sg L x ∉ q.asIdeal := fun h => hxc (mem_conjPlace_iff.2 h)
  have hsx : sg L x = a - x := by rw [← ha]; ring
  have haq : (a : 𝓞 L) ∉ q.asIdeal := fun h => hxc' (by rw [hsx]; exact q.asIdeal.sub_mem h hxq)
  have haw : (a : 𝓞 L) ∉ w.asIdeal := fun h => haq ((int_mem_iff hr hq a).2 ((int_mem_iff hr hw a).1 h))
  have hbw : (b : 𝓞 L) ∈ w.asIdeal := (int_mem_iff hr hw b).2 ((int_mem_iff hr hq b).1 (by
    rw [← hb]; exact q.asIdeal.mul_mem_right _ hxq))
  rw [← hb] at hbw
  have hsE : (((sg L x : 𝓞 L) : L) : CharactersWithLocalConditions.Qb) ∈ E₀ := by
    rw [hsx]
    have : (((a - x : 𝓞 L) : L) : CharactersWithLocalConditions.Qb) = (a : CharactersWithLocalConditions.Qb) - ((x : L) : CharactersWithLocalConditions.Qb) := by push_cast; rfl
    rw [this]
    exact E₀.sub_mem (E₀.intCast_mem a) hxE
  rcases w.isPrime.mem_or_mem hbw with h1 | h1
  · refine ⟨x, h1, hxE, fun h2 => haw ?_⟩
    rw [← ha]; exact w.asIdeal.add_mem h1 (mem_conjPlace_iff.1 h2)
  · refine ⟨sg L x, h1, hsE, fun h2 => haw ?_⟩
    rw [mem_conjPlace_iff, integerConj_integerConj₂] at h2
    rw [← ha]; exact w.asIdeal.add_mem h2 h1

theorem exists_third [IwahoriModel.Rank] {r : ℕ} (hr : r.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L r) (h3 : 3 ≤ Module.finrank ℚ L) (a b : Pl L) :
    ∃ w : Pl L, (r : 𝓞 L) ∈ w.asIdeal ∧ w ≠ a ∧ w ≠ b := by
  set T := IsDedekindDomain.primesOverFinset (Ideal.span {((r : ℕ) : ℤ)}) (𝓞 L)
  have hc : T.card = Module.finrank ℚ L := IwahoriModel.PlacesOverCount.card_over hr hs
  have h1 : 0 < ((T.erase a.asIdeal).erase b.asIdeal).card := by
    have e1 := Finset.pred_card_le_card_erase (s := T) (a := a.asIdeal)
    have e2 := Finset.pred_card_le_card_erase (s := T.erase a.asIdeal) (a := b.asIdeal)
    omega
  obtain ⟨P, hP⟩ := Finset.card_pos.1 h1
  have hPb := Finset.ne_of_mem_erase hP
  have hPa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hP)
  obtain ⟨w, hw, hrw⟩ := IwahoriModel.PlacesOverCount.of_over hr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP))
  exact ⟨w, hrw, fun e => hPa (by rw [← hw, e]), fun e => hPb (by rw [← hw, e])⟩

theorem three_le (h2 : 2 ≤ Fintype.card (AutomorphicRepresentationsGL.CP L)) : 3 ≤ Module.finrank ℚ L := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank L
  have e : InfinitePlace.nrComplexPlaces L = Nat.card (AutomorphicRepresentationsGL.CP L) := by
    unfold InfinitePlace.nrComplexPlaces; rw [Fintype.card_eq_nat_card]
  rw [Fintype.card_eq_nat_card] at h2
  omega

end NonPolarizableAndCovers.ThirdPlaceOverSplitPrime

end
end
section

open NumberField IsDedekindDomain CharactersWithLocalConditions
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open scoped Pointwise

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.ConjugateFrobeniusElements
open NonPolarizableAndCovers.ThirdPlaceOverSplitPrime
variable {L : Fld} [NumberField L] [IsCMField L]

theorem frAt_ex (w : Pl L) : ∃ φ, Classicality.FrAt w φ := by
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L w
  haveI := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  exact ⟨φ, P, ⟨hP, hu⟩, hφ⟩

theorem complexConj_inv₂ {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := inv_eq_of_mul_eq_one_left (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)

theorem complexConj_apply {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (x : L) : c (x : Qb) = (IsCMField.complexConj L x : Qb) :=
  (AutomorphicRepresentationsGL.La.cc_eq hc x).symm

theorem complexConj_conj_mem_gal₄ {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ Gal L) : c * g * c⁻¹ ∈ Gal L := by
  rw [complexConj_inv₂ hc]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  show c (g (c x)) = x
  have h1 : c x = (IsCMField.complexConj L ⟨x, hx⟩ : Qb) := complexConj_apply hc ⟨x, hx⟩
  rw [h1, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (SetLike.coe_mem _), ← h1]
  have := DFunLike.congr_fun (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) x
  simpa using this

theorem card_quotient_conjPlace (w : Pl L) : Nat.card (𝓞 L ⧸ (cP w).asIdeal) = Nat.card (𝓞 L ⧸ w.asIdeal) := by
  have h := UnitaryLift.residueCard_conjPlace₅ w
  simp only [SymplecticTransfer.qv, Nat.cast_inj] at h
  rwa [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at h

theorem under_conj {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w : Pl L} {P : Ideal Zb} (h : P.under (𝓞 L) = w.asIdeal) :
    (c • P).under (𝓞 L) = (cP w).asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_conjPlace_iff, ← h, Ideal.under,
    Ideal.mem_comap]
  have e : c⁻¹ • algebraMap (𝓞 L) Zb x = algebraMap (𝓞 L) Zb (sg L x) := by
    apply RingOfIntegers.ext
    show c⁻¹ (((x : L) : Qb)) = (((sg L x : 𝓞 L) : L) : Qb)
    rw [complexConj_inv₂ hc, complexConj_apply hc, coe_integerConj]
  rw [e]

theorem frAt_conj {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w : Pl L} {φ : G} (h : Classicality.FrAt w φ) : Classicality.FrAt (cP w) (c * φ * c⁻¹) := by
  obtain ⟨P, ⟨hP, hu⟩, hf⟩ := h
  refine ⟨c • P, ⟨AutomorphicRepresentationsGL.max_smul c hP, under_conj hc hu⟩, complexConj_conj_mem_gal₄ hc hf.1, fun x => ?_⟩
  rw [under_conj hc hu, card_quotient_conjPlace, ← hu, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul, smul_pow'] using hf.2 (c⁻¹ • x)

end NonPolarizableAndCovers.ConjugateFrobeniusElements

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.DeepCongruenceLevel
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m : ℕ}

def jp (J : LvJ L m) (q₂ w₀ : Pl L) : LvJ L m := fun w =>
  if w = q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else if w = w₀ ∨ w = cP w₀ then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 2 else J w

theorem principalCongruenceSubgroup_le_Km (w : Pl L) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 1 ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 := fun g hg => by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff] at hg
  exact Subgroup.subset_closure ⟨hg.1, fun i j => by simpa using hg.2 i j⟩

theorem principalCongruence_le_integral (w : Pl L) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem isOpen_principalCongruence₂ (w : Pl L) : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 : Set (GL (Fin m) (Fv L w))) :=
  Subgroup.isOpen_mono (principalCongruenceSubgroup_le_Km w) (SymplecticTransfer.principalCongruenceSubgroupGL_open 1)

theorem jp_le_integralGL {J : LvJ L m} (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (q₂ w₀ w : Pl L) : jp J q₂ w₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  unfold jp; split_ifs
  · exact principalCongruence_le_integral w
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 2
  · exact hJ w

theorem isOpen_jp {J : LvJ L m} (hJ : ∀ w, IsOpen (J w : Set (GL (Fin m) (Fv L w)))) (q₂ w₀ w : Pl L) :
    IsOpen (jp J q₂ w₀ w : Set (GL (Fin m) (Fv L w))) := by
  unfold jp; split_ifs
  · exact isOpen_principalCongruence₂ w
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open 2
  · exact hJ w

theorem jp_eq_of_ne {J : LvJ L m} {q₂ w₀ w : Pl L} (h1 : w ≠ q₂) (h2 : w ≠ w₀) (h3 : w ≠ cP w₀) : jp J q₂ w₀ w = J w := by
  unfold jp; rw [if_neg h1, if_neg (by tauto)]

theorem jp_self_eq_Km {J : LvJ L m} {q₂ w₀ : Pl L} : jp J q₂ w₀ q₂ = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ q₂ m 1 := by
  unfold jp; rw [if_pos rfl]

theorem jp_eq_principalCongruenceSubgroup {J : LvJ L m} {q₂ w₀ w : Pl L} (h1 : w ≠ q₂) (h2 : w = w₀ ∨ w = cP w₀) : jp J q₂ w₀ w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 2 := by
  unfold jp; rw [if_neg h1, if_pos h2]

theorem jp_le_of_goodJ {l : ℕ} {J : LvJ L m} {S : Finset (Pl L)} {q₂ w₀ : Pl L} (hJ : IsHyperspecialOutsideLevel l J S) (hq : q₂ ∉ S)
    (h₀ : w₀ ∉ S) (hc : cP w₀ ∉ S) (w : Pl L) : jp J q₂ w₀ w ≤ J w := by
  by_cases h1 : w = q₂
  · subst h1; rw [jp_self_eq_Km, hJ.off _ hq]; exact principalCongruence_le_integral w
  by_cases h2 : w = w₀ ∨ w = cP w₀
  · rw [jp_eq_principalCongruenceSubgroup h1 h2]
    rcases h2 with rfl | rfl
    · rw [hJ.off _ h₀]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 2
    · rw [hJ.off _ hc]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 2
  · rw [jp_eq_of_ne h1 (by tauto) (by tauto)]

theorem goodJ_jp {l : ℕ} {J : LvJ L m} {S S' : Finset (Pl L)} {q₂ w₀ : Pl L} (hJ : IsHyperspecialOutsideLevel l J S) (hS : S ⊆ S')
    (hq : q₂ ∈ S') (hw : w₀ ∈ S') (hcw : cP w₀ ∈ S') (hle : ∀ w, jp J q₂ w₀ w ≤ J w) : IsHyperspecialOutsideLevel l (jp J q₂ w₀) S' where
  lev := by
    refine ⟨fun w => ⟨isOpen_jp (fun w => (hJ.lev.1 w).1) q₂ w₀ w, jp_le_integralGL (fun w => (hJ.lev.1 w).2) q₂ w₀ w⟩, ?_⟩
    refine (hJ.lev.2.union (Set.toFinite ({q₂, w₀, cP w₀} : Set (Pl L)))).subset fun w hw' => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    exact hw' (by rw [jp_eq_of_ne hn.2.1 hn.2.2.1 hn.2.2.2]; exact not_not.1 hn.1)
  neat := fun g γ h hf => hJ.neat g γ ((iInf_mono fun w => Subgroup.comap_mono (hle w)) h) hf
  off := fun w hw' => by
    have h1 : w ≠ q₂ := fun e => hw' (e ▸ hq)
    have h2 : w ≠ w₀ := fun e => hw' (e ▸ hw)
    have h3 : w ≠ cP w₀ := fun e => hw' (e ▸ hcw)
    rw [jp_eq_of_ne h1 h2 h3]; exact hJ.off w fun e => hw' (hS e)
  ell := fun w hw' => hS (hJ.ell w hw')

theorem val_le_of_norm {w : Pl L} {y : Fv L w} {k : ℤ} (h : ‖y‖ ≤ SymplecticTransfer.qv w ^ k) : Valued.v y ≤ WithZero.exp k := by
  by_cases hy : y = 0
  · rw [hy, map_zero]; exact zero_le
  have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have e := SymplecticTransfer.norm_of_val w (WithZero.exp_log h0).symm
  rw [e, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w)] at h
  rw [← WithZero.exp_log h0]; exact WithZero.exp_le_exp.2 h

theorem valuation_sub_one_le_of_mem_jp {J : LvJ L m} {q₂ w₀ : Pl L} {p₀ : ℕ} (hq : w₀ ≠ q₂) (hcq : cP w₀ ≠ q₂)
    (hv : ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), Valued.v ((p₀ : Fv L w)) = WithZero.exp (-1 : ℤ)) :
    ∀ w ∈ ({w₀, cP w₀} : Set (Pl L)), ∀ g ∈ jp J q₂ w₀ w, ∀ i j,
      Valued.v (g.val i j - (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j) ≤ Valued.v ((p₀ : Fv L w) ^ 2) := by
  intro w hw g hg i j
  have h1 : w ≠ q₂ := by rcases hw with rfl | rfl <;> assumption
  rw [jp_eq_principalCongruenceSubgroup h1 (by simpa using hw), SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff] at hg
  rw [map_pow, hv w hw, ← WithZero.exp_nsmul]
  apply val_le_of_norm
  have := hg.2 i j
  rw [Matrix.sub_apply] at this
  simpa [zpow_neg, inv_pow] using this

end NonPolarizableAndCovers.DeepCongruenceLevel

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL)

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.LocalComponentValuation
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m : ℕ}

theorem cmp_loc_self (w : Pl L) (h : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w h) = h := by
  apply Units.ext; funext a b
  show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd w ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) a b) (h.val a b)) = h.val a b
  exact AutomorphicRepresentationsGL.ev_update_self _ _ _

theorem cmp_loc_ne {u w : Pl L} (hu : u ≠ w) (h : GL (Fin m) (Fv L w)) : localComponentGL u (localToAdelicGL w h) = 1 := by
  apply Units.ext; funext a b
  show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w ((1 : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) a b) (h.val a b)) = (1 : Matrix (Fin m) (Fin m) (Fv L u)) a b
  rw [AutomorphicRepresentationsGL.ev_update_ne hu]
  by_cases e : a = b
  · subst e; simp
  · simp [Matrix.one_apply_ne e]

def vw (w : Pl L) (x : (Fv L w)ˣ) : ℤ := -WithZero.log (Valued.v (x : Fv L w))

theorem v_ne (w : Pl L) (x : (Fv L w)ˣ) : Valued.v (x : Fv L w) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero

theorem vw_mul_eq_add (w : Pl L) (x y : (Fv L w)ˣ) : vw w (x * y) = vw w x + vw w y := by
  simp only [vw, Units.val_mul, map_mul, WithZero.log_mul (v_ne w x) (v_ne w y)]; ring

theorem vw_one_eq_zero (w : Pl L) : vw w 1 = 0 := by simp [vw]

theorem norm_eq_residueCard_zpow_neg_valuation (w : Pl L) (x : (Fv L w)ˣ) : ‖(x : Fv L w)‖ = SymplecticTransfer.qv w ^ (-vw w x) := by
  rw [vw, neg_neg]; exact SymplecticTransfer.norm_of_val w (WithZero.exp_log (v_ne w x)).symm

theorem vw_eq_zero_iff_norm_eq_one (w : Pl L) (x : (Fv L w)ˣ) : vw w x = 0 ↔ ‖(x : Fv L w)‖ = 1 := by
  rw [norm_eq_residueCard_zpow_neg_valuation]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have := (zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ w).le (SymplecticTransfer.one_lt_residueCard₇ w).ne').1 h
    omega

def dw (w : Pl L) : GLa L m →* (Fv L w)ˣ := Matrix.GeneralLinearGroup.det.comp (localComponentGL w)

theorem coe_localDet (w : Pl L) (g : GLa L m) : ((dw w g : (Fv L w)ˣ) : Fv L w) = AutomorphicRepresentationsGL.ev w (g.val.det) := by
  show ((localComponentGL w g).val).det = _
  rw [show (localComponentGL w g).val = (AutomorphicRepresentationsGL.ev w).mapMatrix g.val from rfl, ← RingHom.map_det]

theorem finite_support_vw_dw (g : GLa L m) : (Function.support fun w : Pl L => vw w (dw w g)).Finite := by
  let a : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ := Matrix.GeneralLinearGroup.det g
  refine (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev a).subset fun w hw => ?_
  simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
  rwa [Ne, vw_eq_zero_iff_norm_eq_one, coe_localDet] at hw

theorem absNorm_cop {l : ℕ} [Fact l.Prime] {w : Pl L} (hw : (l : 𝓞 L) ∉ w.asIdeal) :
    l.Coprime (Ideal.absNorm w.asIdeal) := by
  obtain ⟨p, hp, hpw⟩ := NonPolarizableAndCovers.ThirdPlaceOverSplitPrime.exists_prime (L := L) w
  have hpl : p ≠ l := fun e => hw (e ▸ hpw)
  have h1 : Ideal.absNorm w.asIdeal ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 L)}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hpw)
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 L) = algebraMap ℤ (𝓞 L) (p : ℤ) by simp, Algebra.norm_algebraMap,
    Int.natAbs_pow] at h1
  have hc : l.Coprime (p : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact (Nat.coprime_primes (Fact.out) hp).2 (Ne.symm hpl)
  exact Nat.Coprime.coprime_dvd_right h1 (Nat.Coprime.pow_right _ hc)

theorem norm_absNorm {l : ℕ} [Fact l.Prime] {w : Pl L} (hw : (l : 𝓞 L) ∉ w.asIdeal) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : ℚ_[l])‖ = 1 := by
  rw [← PadicInt.coe_natCast, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_natCast_eq_one_iff.2 (absNorm_cop hw)

open scoped Classical in
def nuU (l : ℕ) [Fact l.Prime] (w : Pl L) : (ℤ_[l])ˣ :=
  if h : (l : 𝓞 L) ∈ w.asIdeal then 1 else PadicInt.mkUnits (norm_absNorm h)

theorem coe_absNormUnit {l : ℕ} [Fact l.Prime] {w : Pl L} (hw : (l : 𝓞 L) ∉ w.asIdeal) :
    ((nuU l w : ℤ_[l]) : ℚ_[l]) = (Ideal.absNorm w.asIdeal : ℚ_[l]) := by
  rw [nuU, dif_neg hw]; rfl

theorem absNormUnit_eq_one_of_mem {l : ℕ} [Fact l.Prime] {w : Pl L} (hw : (l : 𝓞 L) ∈ w.asIdeal) : nuU l w = 1 := by
  rw [nuU, dif_pos hw]

theorem nu_fin (l : ℕ) [Fact l.Prime] (g : GLa L m) :
    Function.HasFiniteMulSupport fun w : Pl L => nuU l w ^ vw w (dw w g) :=
  (finite_support_vw_dw g).subset fun w hw => by
    simp only [Function.mem_mulSupport, Function.mem_support] at hw ⊢
    exact fun e => hw (by rw [e, zpow_zero])

def nuH (l : ℕ) [Fact l.Prime] : GLa L m →* (ℤ_[l])ˣ where
  toFun g := ∏ᶠ w, nuU l w ^ vw w (dw w g)
  map_one' := by simp [vw_one_eq_zero]
  map_mul' a b := by
    rw [← finprod_mul_distrib (nu_fin l a) (nu_fin l b)]
    exact finprod_congr fun w => by rw [map_mul, vw_mul_eq_add, zpow_add]

theorem normCharacter_apply (l : ℕ) [Fact l.Prime] (g : GLa L m) : nuH l g = ∏ᶠ w, nuU l w ^ vw w (dw w g) := rfl

theorem dw_locGL_self_eq_det (w : Pl L) (h : GL (Fin m) (Fv L w)) : dw w (localToAdelicGL w h) = Matrix.GeneralLinearGroup.det h := by
  rw [dw, MonoidHom.comp_apply, cmp_loc_self]

theorem dw_locGL_of_ne {u w : Pl L} (hu : u ≠ w) (h : GL (Fin m) (Fv L w)) : dw u (localToAdelicGL w h) = 1 := by
  rw [dw, MonoidHom.comp_apply, cmp_loc_ne hu, map_one]

theorem normCharacter_local (l : ℕ) [Fact l.Prime] (w : Pl L) (h : GL (Fin m) (Fv L w)) :
    nuH l (localToAdelicGL w h) = nuU l w ^ vw w (Matrix.GeneralLinearGroup.det h) := by
  rw [normCharacter_apply, finprod_eq_single _ w, dw_locGL_self_eq_det]
  intro u hu
  rw [dw_locGL_of_ne hu, vw_one_eq_zero, zpow_zero]

theorem vw_det_eq_zero_of_mem_integralGL {w : Pl L} {h : GL (Fin m) (Fv L w)} (hk : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) :
    vw w (Matrix.GeneralLinearGroup.det h) = 0 :=
  (vw_eq_zero_iff_norm_eq_one w _).2 (SymplecticTransfer.norm_det_integralGLSubgroup hk)

theorem normCharacter_eq_one_of_integral (l : ℕ) [Fact l.Prime] {g : GLa L m}
    (hg : ∀ w : Pl L, (l : 𝓞 L) ∉ w.asIdeal → localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : nuH l g = 1 := by
  rw [normCharacter_apply]
  refine finprod_eq_one_of_forall_eq_one fun w => ?_
  by_cases hw : (l : 𝓞 L) ∈ w.asIdeal
  · rw [absNormUnit_eq_one_of_mem hw, one_zpow]
  · rw [show vw w (dw w g) = 0 from vw_det_eq_zero_of_mem_integralGL (hg w hw), zpow_zero]

end NonPolarizableAndCovers.LocalComponentValuation

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL rationalToAdelicGL₅ prodGL)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.RationalPointApproximation
open NonPolarizableAndCovers.LocalComponentValuation
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m : ℕ}

theorem cmp_rat (w : Pl L) (γ : GL (Fin m) L) (i j : Fin m) : (localComponentGL w (rationalToAdelicGL₅ L m γ)).val i j = toV w (γ.val i j) := rfl

theorem cmp_inv (w : Pl L) (g : GLa L m) : (localComponentGL w g)⁻¹ = localComponentGL w g⁻¹ := (map_inv _ _).symm

theorem bad_fin (g : GLa L m) : Set.Finite {w : Pl L | localComponentGL w g ∉ SymplecticTransfer.IntegralGLSubgroup w (Fin m)} := by
  have h : ∀ᶠ w in Filter.cofinite, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (g.val i j)‖ ≤ 1 ∧ ‖AutomorphicRepresentationsGL.ev w ((g⁻¹).val i j)‖ ≤ 1 := by
    simp only [Filter.eventually_all]
    exact fun i j => (AutomorphicRepresentationsGL.ev_int _).and (AutomorphicRepresentationsGL.ev_int _)
  refine (Filter.eventually_cofinite.1 h).subset fun w hw => ?_
  simp only [Set.mem_setOf_eq] at hw ⊢
  refine fun h' => hw (SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (h' i j).1, ?_⟩)
  rw [cmp_inv]; exact fun i j => (h' i j).2

def k0 (l : ℕ) (q₂ : Pl L) (w : Pl L) : Subgroup (GL (Fin m) (Fv L w)) :=
  if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else if w = q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else SymplecticTransfer.IntegralGLSubgroup w (Fin m)

theorem pow_of_loc {M : Type} [CommGroup M] (θA : GLa L m →* M) (l : ℕ) (q₂ : Pl L) (e : ℕ)
    (hlev : ∀ g ∈ prodGL (k0 l q₂), θA g = 1) (hloc : ∀ w, w ≠ q₂ → ∀ h, θA (localToAdelicGL w h) ^ e = 1) :
    ∀ (T : Finset (Pl L)) (g : GLa L m), (∀ w ∉ T, localComponentGL w g ∈ k0 l q₂ w) → q₂ ∉ T → θA g ^ e = 1 := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro g hg _
    rw [hlev g (Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 (hg w (Finset.notMem_empty w))), one_pow]
  | insert w T hwT ih =>
    intro g hg hq
    have hwq : w ≠ q₂ := fun e => hq (e ▸ Finset.mem_insert_self w T)
    set g' := g * (localToAdelicGL w (localComponentGL w g))⁻¹
    have h1 : θA g' ^ e = 1 := by
      refine ih g' (fun u hu => ?_) (fun h => hq (Finset.mem_insert_of_mem h))
      by_cases hu' : u = w
      · subst hu'
        rw [map_mul, map_inv, cmp_loc_self, mul_inv_cancel]; exact one_mem _
      · rw [map_mul, map_inv, cmp_loc_ne hu', inv_one, mul_one]
        exact hg u (by simp [hu', hu])
    have h2 : g = g' * localToAdelicGL w (localComponentGL w g) := by simp [g']
    rw [h2, map_mul, mul_pow, h1, one_mul]
    exact hloc w hwq _

theorem approx (w : Pl L) (h : GL (Fin m) (Fv L w)) :
    ∃ γ : GL (Fin m) L, (localComponentGL w (rationalToAdelicGL₅ L m γ))⁻¹ * h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin m) 1 := by
  set B : ℝ := 1 + ∑ i, ∑ j, ‖h.val i j‖ with hB
  have hs : 0 ≤ ∑ i, ∑ j, ‖h.val i j‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB1 : 0 < B := by linarith
  have hhB : ∀ i j, ‖h.val i j‖ ≤ B := fun i j => by
    have e1 : ‖h.val i j‖ ≤ ∑ j', ‖h.val i j'‖ :=
      Finset.single_le_sum (f := fun j' => ‖h.val i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have e2 : ∑ j', ‖h.val i j'‖ ≤ ∑ i', ∑ j', ‖h.val i' j'‖ :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖h.val i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    linarith
  set ε : ℝ := (SymplecticTransfer.qv w)⁻¹ / B with hε'
  have hε : 0 < ε := div_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) hB1
  have hd := Metric.denseRange_iff.1 (SymplecticTransfer.denseRange_toCompletion₃ w)
  choose a ha using fun i j => hd ((h⁻¹).val i j) ε hε
  let A : Matrix (Fin m) (Fin m) L := Matrix.of a
  have hX : SymplecticTransfer.Cong w 1 ((A.map (toV w)) * h.val) := by
    intro i j
    have e : A.map (toV w) * h.val - 1 = (A.map (toV w) - (h⁻¹).val) * h.val := by
      rw [sub_mul, Units.inv_mul]
    rw [e, Matrix.mul_apply, pow_one]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).le fun k _ => ?_
    rw [norm_mul]
    have hak : ‖(A.map (toV w) - (h⁻¹).val) i k‖ ≤ ε := by
      have := ha i k
      rw [dist_comm, dist_eq_norm] at this
      simpa [A] using this.le
    calc ‖(A.map (toV w) - (h⁻¹).val) i k‖ * ‖h.val k j‖ ≤ ε * B :=
          mul_le_mul hak (hhB k j) (norm_nonneg _) hε.le
      _ = (SymplecticTransfer.qv w)⁻¹ := by rw [hε']; field_simp
  obtain ⟨k, hk, hkv⟩ := hX.exists_gl one_pos
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (toV w) * h.val).det = 0 := by
      rw [Matrix.det_mul, show A.map (toV w) = (toV w).mapMatrix A from rfl, ← RingHom.map_det, h0, map_zero, zero_mul]
    rw [← hkv] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 k.isUnit).ne_zero h1
  let A' : GL (Fin m) L := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
  refine ⟨A'⁻¹, ?_⟩
  have : (localComponentGL w (rationalToAdelicGL₅ L m A'⁻¹))⁻¹ * h = k := by
    apply Units.ext
    rw [map_inv, map_inv, inv_inv, Units.val_mul, hkv]
    congr 1
  rw [this]; exact hk

theorem pow_all {M : Type} [CommGroup M] (θA : GLa L m →* M) (l : ℕ) (q₂ : Pl L) (e : ℕ)
    (hrat : ∀ γ, θA (rationalToAdelicGL₅ L m γ) = 1) (hlev : ∀ g ∈ prodGL (k0 l q₂), θA g = 1)
    (hloc : ∀ w, w ≠ q₂ → ∀ h, θA (localToAdelicGL w h) ^ e = 1) (g : GLa L m) : θA g ^ e = 1 := by
  obtain ⟨γ, hγ⟩ := approx q₂ (localComponentGL q₂ g)
  set g' := (rationalToAdelicGL₅ L m γ)⁻¹ * g with hg'
  have hq : localComponentGL q₂ g' ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ q₂ m 1 := by
    rw [hg', map_mul, map_inv]; exact NonPolarizableAndCovers.DeepCongruenceLevel.principalCongruenceSubgroup_le_Km q₂ hγ
  have hfin := bad_fin g'
  have h1 : θA g' ^ e = 1 := by
    refine pow_of_loc θA l q₂ e hlev hloc hfin.toFinset g' (fun w hw => ?_) ?_
    · have hk : localComponentGL w g' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
        by_contra hn; exact hw (hfin.mem_toFinset.2 hn)
      unfold k0; split_ifs with h1 h2
      · exact Subgroup.mem_top _
      · subst h2; exact hq
      · exact hk
    · intro h; exact (hfin.mem_toFinset.1 h) (NonPolarizableAndCovers.DeepCongruenceLevel.principalCongruence_le_integral q₂ hq)
  have h2 : g = rationalToAdelicGL₅ L m γ * g' := by rw [hg', mul_inv_cancel_left]
  rw [h2, map_mul, hrat, one_mul, h1]

end NonPolarizableAndCovers.RationalPointApproximation

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa)

noncomputable section
namespace NonPolarizableAndCovers.UniformiserNorm

def hat {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
    {L : CharactersWithLocalConditions.Fld} [NumberField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L} (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (y : L) :
    ∀ v, Lc.K v :=
  fun v => (κ v).symm (algebraMap L _ y)

def vx {L : CharactersWithLocalConditions.Fld} [NumberField L] (w : Pl L) (x : L) : ℤ := -WithZero.log (Valued.v (algebraMap L (Fv L w) x))

def NormHat : Prop := ∀ (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (Lc : Classicality.LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)),
  Classicality.IsLoc Lc pv κ → ∀ x : L, x ≠ 0 →
    ∏ v, Algebra.norm ℚ_[l] (hat κ (x * star x) v) = algebraMap ℚ ℚ_[l] (Algebra.norm ℚ x)

def NormPos : Prop := ∀ (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (x : L), x ≠ 0 → 0 < Algebra.norm ℚ x

def NormProd : Prop := ∀ (L : CharactersWithLocalConditions.Fld) [NumberField L] (x : L), x ≠ 0 →
  Function.HasFiniteMulSupport (fun w : Pl L => (Ideal.absNorm w.asIdeal : ℚ) ^ vx w x) ∧
    |Algebra.norm ℚ x| = ∏ᶠ w : Pl L, (Ideal.absNorm w.asIdeal : ℚ) ^ vx w x

def BlockDeterminants : Prop := ∀ [IwahoriModel.Rank] (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (Lc : Classicality.LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
  (Gl : Classicality.Glob Lc pv κ) (g : GLa L IwahoriModel.Rank.r) (v : Lc.V),
  (Gl.jG g (v, false)).val.det = (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) g.val.det) ∧
    (Gl.jG g (v, true)).val.det * (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (star g.val.det)) = 1

def UnifNorm : Prop := ∀ (l : ℕ) [Fact l.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (Lc : Classicality.LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)),
  Classicality.IsLoc Lc pv κ → ∀ v, ‖Algebra.norm ℚ_[l] (Lc.ϖ v : Lc.K v)‖ = ((Ideal.absNorm (pv v).asIdeal : ℕ) : ℝ)⁻¹

def UnifNormOf : Prop := NormHat → NormProd → UnifNorm

end NonPolarizableAndCovers.UniformiserNorm

end
end
section

open NumberField
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.UnitPartCharacter
variable {p : ℕ} [Fact p.Prime]

theorem uP_norm {q : ℚ_[p]} (hq : q ≠ 0) : ‖q * (p : ℚ_[p]) ^ (-q.valuation)‖ = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hq, Padic.norm_p, _root_.inv_zpow]
  exact mul_inv_cancel₀ (zpow_ne_zero _ hp.ne')

def uPart : ℚ_[p]ˣ →* ℤ_[p]ˣ where
  toFun q := PadicInt.mkUnits (uP_norm q.ne_zero)
  map_one' := by
    apply Units.ext; apply Subtype.ext
    simp
  map_mul' a b := by
    apply Units.ext; apply Subtype.ext
    simp only [PadicInt.mkUnits_eq, Units.val_mul, PadicInt.coe_mul, Padic.valuation_mul a.ne_zero b.ne_zero]
    rw [neg_add, zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    ring

theorem uPart_val (q : ℚ_[p]ˣ) : ((uPart q : ℤ_[p]) : ℚ_[p]) = q * (p : ℚ_[p]) ^ (-(q : ℚ_[p]).valuation) := rfl

theorem val_zero {q : ℚ_[p]} (hq : ‖q‖ = 1) : q.valuation = 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [Padic.norm_eq_zpow_neg_valuation hq0] at hq
  have := (zpow_right_injective₀ (by linarith : (0 : ℝ) < p) hp.ne') (hq.trans (zpow_zero _).symm)
  omega

theorem uPart_one {q : ℚ_[p]ˣ} (hq : ‖(q : ℚ_[p])‖ = 1) : ((uPart q : ℤ_[p]) : ℚ_[p]) = q := by
  rw [uPart_val, val_zero hq, neg_zero, zpow_zero, mul_one]

theorem det_int {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ_[p]) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let M' : Matrix n n ℤ_[p] := fun i j => ⟨M i j, h i j⟩
  have : M.det = PadicInt.Coe.ringHom M'.det := by
    rw [RingHom.map_det]; rfl
  rw [this]
  exact (M'.det).2

section loc
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : Classicality.LocalDataAtPrime p O E)

theorem basis_mem_integers (v : L.V) (k : Fin (L.d v)) : L.bs v k ∈ L.Ov v := by
  rw [L.int]; intro i
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem norm_int {v : L.V} {x : L.K v} (hx : x ∈ L.Ov v) : ‖Algebra.norm ℚ_[p] x‖ ≤ 1 := by
  rw [Algebra.norm_eq_matrix_det (L.bs v)]
  refine det_int _ fun i j => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact (L.int v _).mp (mul_mem hx (basis_mem_integers L v j)) i

theorem norm_unit {v : L.V} {x : (L.K v)ˣ} (hx : (x : L.K v) ∈ L.Ov v) (hx' : ((x⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    ‖Algebra.norm ℚ_[p] (x : L.K v)‖ = 1 := by
  have h1 := norm_int L hx
  have h2 := norm_int L hx'
  have h3 : ‖Algebra.norm ℚ_[p] (x : L.K v)‖ * ‖Algebra.norm ℚ_[p] ((x⁻¹ : (L.K v)ˣ) : L.K v)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have h4 := norm_nonneg (Algebra.norm ℚ_[p] (x : L.K v))
  have h5 := norm_nonneg (Algebra.norm ℚ_[p] ((x⁻¹ : (L.K v)ˣ) : L.K v))
  nlinarith

theorem det_mem {K : Type} [Field K] (S : ValuationSubring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => h _ _) _

theorem det_mem_integers_and_inv_of_iwahori {N : ℕ} {g : L.G N} (hg : g ∈ L.SemilocalIwahoriSubgroup N) (v : L.V) :
    ((Matrix.GeneralLinearGroup.det (g v) : (L.K v)ˣ) : L.K v) ∈ L.Ov v ∧
      (((Matrix.GeneralLinearGroup.det (g v))⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply]; exact det_mem _ _ fun i j => (hx v i j).1
    · rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]; exact det_mem _ _ fun i j => (hx v i j).2.1
  | one => simp
  | mul x y _ _ hx hy =>
    simp only [Pi.mul_apply, map_mul, mul_inv, Units.val_mul]
    exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
  | inv x _ hx =>
    simp only [Pi.inv_apply, map_inv, inv_inv]
    exact ⟨hx.2, hx.1⟩

def nmV (m : ℕ) (v : L.V) : L.G m →* ℚ_[p]ˣ :=
  (Units.map (Algebra.norm ℚ_[p] : L.K v →* ℚ_[p])).comp
    (Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom (fun w : L.V => GL (Fin m) (L.K w)) v))

theorem coe_normDet (m : ℕ) (v : L.V) (h : L.G m) : ((nmV L m v h : ℚ_[p]ˣ) : ℚ_[p]) = Algebra.norm ℚ_[p] (h v).val.det := rfl

def unitNormDetCharacter (m : ℕ) (s : L.V → ℤ) : L.G m →* ℤ_[p]ˣ where
  toFun h := ∏ v, uPart (nmV L m v h) ^ s v
  map_one' := by simp
  map_mul' a b := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun v _ => by rw [map_mul, map_mul, mul_zpow]

theorem unitNormDetCharacter_apply (m : ℕ) (s : L.V → ℤ) (h : L.G m) : unitNormDetCharacter L m s h = ∏ v, uPart (nmV L m v h) ^ s v := rfl

def cQ : ℤ_[p]ˣ →* ℚ_[p]ˣ := Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom

theorem coe_cQ (u : ℤ_[p]ˣ) : ((cQ u : ℚ_[p]ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := rfl

theorem coe_unitNormDetCharacter (m : ℕ) (s : L.V → ℤ) (h : L.G m) :
    ((unitNormDetCharacter L m s h : ℤ_[p]) : ℚ_[p]) = ∏ v, ((uPart (nmV L m v h) : ℤ_[p]) : ℚ_[p]) ^ s v := by
  rw [← coe_cQ, unitNormDetCharacter_apply, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, coe_cQ]

theorem unitNormDetCharacter_of_mem_iwahori (m : ℕ) (s : L.V → ℤ) {k : L.G m} (hk : k ∈ L.SemilocalIwahoriSubgroup m) :
    ((unitNormDetCharacter L m s k : ℤ_[p]) : ℚ_[p]) = ∏ v, Algebra.norm ℚ_[p] (k v).val.det ^ s v := by
  rw [coe_unitNormDetCharacter]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hn := norm_unit L (det_mem_integers_and_inv_of_iwahori L hk v).1 (det_mem_integers_and_inv_of_iwahori L hk v).2
  rw [uPart_one (by rw [coe_normDet]; simpa [Matrix.GeneralLinearGroup.val_det_apply] using hn), coe_normDet]

end loc
end NonPolarizableAndCovers.UnitPartCharacter

end
end
section

open NumberField
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.TwistCharacterOnTorus
open NonPolarizableAndCovers.UnitPartCharacter
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

def localTwistCharacter (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) (m : ℕ) (j : ℤ) : Lc.dbl.G m →* (LocalLiftingRing.OE E)ˣ :=
  (Units.map (algebraMap ℤ_[l] (LocalLiftingRing.OE E)).toMonoidHom).comp (unitNormDetCharacter Lc.dbl m (Classicality.shJ j))

theorem coe_localTwistCharacter (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) (m : ℕ) (j : ℤ) (h : Lc.dbl.G m) :
    (((localTwistCharacter Lc m j h : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) ((unitNormDetCharacter Lc.dbl m (Classicality.shJ j) h : ℤ_[l]) : ℚ_[l]) :=
  rfl

theorem algebraMap_integers_algebraMap_padicInt (z : ℤ_[l]) : algebraMap (LocalLiftingRing.OE E) E (algebraMap ℤ_[l] (LocalLiftingRing.OE E) z) = algebraMap ℚ_[l] E (z : ℚ_[l]) := rfl

theorem localTwistCharacter_of_mem_iwahori (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) (m : ℕ) (j : ℤ) {k : Lc.dbl.G m} (hk : k ∈ Lc.dbl.SemilocalIwahoriSubgroup m) :
    algebraMap (LocalLiftingRing.OE E) E (localTwistCharacter Lc m j k : LocalLiftingRing.OE E) =
      ∏ e, Lc.dbl.τ e (k (Lc.dbl.pl e)).val.det ^ Classicality.shJ j e := by
  show algebraMap (LocalLiftingRing.OE E) E (algebraMap ℤ_[l] (LocalLiftingRing.OE E) (unitNormDetCharacter Lc.dbl m (Classicality.shJ j) k : ℤ_[l])) = _
  rw [algebraMap_integers_algebraMap_padicInt, unitNormDetCharacter_of_mem_iwahori _ m _ hk, map_prod]
  simp only [map_zpow₀]
  have hn := fun v => Lc.dbl.nrm v (fun v => (k v).val.det)
  simp only at hn
  rw [Finset.prod_congr rfl fun v _ => by rw [hn v, ← Finset.prod_zpow]]
  rw [← Finset.prod_fiberwise Finset.univ Lc.dbl.pl (fun e => Lc.dbl.τ e (k (Lc.dbl.pl e)).val.det ^ Classicality.shJ j e)]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e he => ?_
  rw [(Finset.mem_filter.1 he).2.symm]
  rfl

theorem prod_zpow' {G ι : Type} [CommGroup G] (x : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem det_tor {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[l] E'] (L : Classicality.LocalDataAtPrime l O E') {m : ℕ}
    (a : L.V → Fin m → ℤ) (v : L.V) : Matrix.GeneralLinearGroup.det (L.tor a v) = L.ϖ v ^ (∑ i, a v i) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  show (Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v)).det = _
  rw [Matrix.det_diagonal, ← Units.coe_prod, prod_zpow']

theorem sum_ex {V : Type} [DecidableEq V] {m : ℕ} (x : V × Bool) (k : Fin (m + 1)) (v : V × Bool) :
    ∑ i : Fin m, Classicality.exG (.inr (.inl (x, k)) : Classicality.IxG V m) v i = if v = x then (k.val : ℤ) else 0 := by
  simp only [Classicality.exG]
  split_ifs with h
  · subst h
    simp only [true_and]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun i : Fin m => i.val < k.val).card = k.val := by
      rw [Fin.card_filter_val_lt]; omega
    simp [this]
  · simp [h]

theorem unitNormDetCharacter_torus (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) {m : ℕ} (s : Lc.dbl.V → ℤ) (v : Lc.V) (k : Fin (m + 1)) :
    unitNormDetCharacter Lc.dbl m s (Lc.dbl.tor (Classicality.exG (.inr (.inl ((v, false), k))))) =
      uPart (Units.map (Algebra.norm ℚ_[l] : Lc.K v →* ℚ_[l]) (Lc.ϖ v)) ^ ((k.val : ℤ) * s (v, false)) := by
  rw [unitNormDetCharacter_apply, Finset.prod_eq_single (v, false)]
  · show uPart (Units.map _ (Matrix.GeneralLinearGroup.det (Lc.dbl.tor _ (v, false)))) ^ _ = _
    rw [det_tor, sum_ex, if_pos rfl, zpow_mul, map_zpow, map_zpow]
  · intro w _ hw
    show uPart (Units.map _ (Matrix.GeneralLinearGroup.det (Lc.dbl.tor _ w))) ^ _ = 1
    rw [det_tor, sum_ex, if_neg hw, zpow_zero, map_one, map_one, one_zpow]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pow_val {q : ℚ_[l]} (hq : q ≠ 0) {N : ℕ} (h : ‖q‖ = (N : ℝ)⁻¹) : (l : ℚ_[l]) ^ q.valuation = (N : ℚ_[l]) := by
  rw [Padic.norm_eq_zpow_neg_valuation hq, zpow_neg] at h
  have h1 : ((l : ℝ)) ^ q.valuation = (N : ℝ) := inv_inj.1 h
  have h2 : (((l : ℚ) ^ q.valuation : ℚ) : ℝ) = ((N : ℚ) : ℝ) := by push_cast; exact h1
  have h3 := Rat.cast_injective h2
  have h4 := congrArg (fun t : ℚ => (t : ℚ_[l])) h3
  push_cast at h4
  exact h4

theorem coe_padicInt_unit_zpow (u : ℤ_[l]ˣ) (n : ℤ) : (((u ^ n : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = ((u : ℤ_[l]) : ℚ_[l]) ^ n := by
  rw [← coe_cQ, map_zpow, Units.val_zpow_eq_zpow_val, coe_cQ]

theorem localTwistCharacter_torus (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) {m : ℕ} (j : ℤ) (v : Lc.V) (k : Fin (m + 1)) {N : ℕ}
    (hU : ‖Algebra.norm ℚ_[l] (Lc.ϖ v : Lc.K v)‖ = (N : ℝ)⁻¹) :
    (((localTwistCharacter Lc m j (Lc.dbl.tor (Classicality.exG (.inr (.inl ((v, false), k))))) : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) =
      ((N : AutomorphyLiftingStatement.Ql l) / ∏ e ∈ Finset.univ.filter (Lc.pl · = v), Classicality.piE Lc e) ^ (j * k.val) := by
  set q : ℚ_[l]ˣ := Units.map (Algebra.norm ℚ_[l] : Lc.K v →* ℚ_[l]) (Lc.ϖ v) with hq
  have hq0 : (q : ℚ_[l]) ≠ 0 := q.ne_zero
  have hN := pow_val hq0 hU
  have hN0 : (N : ℚ_[l]) ≠ 0 := by rw [← hN]; exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hpi : ∏ e ∈ Finset.univ.filter (Lc.pl · = v), Classicality.piE Lc e = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (q : ℚ_[l]) := by
    have := Lc.nrm v (fun v => (Lc.ϖ v : Lc.K v))
    have h2 := congrArg E.val this
    rw [map_prod] at h2
    exact h2.symm
  rw [coe_localTwistCharacter, unitNormDetCharacter_torus, coe_padicInt_unit_zpow, uPart_val, zpow_neg, hN, hpi]
  have hs : Classicality.shJ j (v, false) = -j := by simp [Classicality.shJ]
  rw [hs, map_zpow₀, map_mul, map_inv₀, map_natCast]
  rw [show ((k.val : ℤ) * -j) = -(j * k.val) by ring, zpow_neg, ← inv_zpow]
  congr 1
  rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

end NonPolarizableAndCovers.TwistCharacterOnTorus

end
end
