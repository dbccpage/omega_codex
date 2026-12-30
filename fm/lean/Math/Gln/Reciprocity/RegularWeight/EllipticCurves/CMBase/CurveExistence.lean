import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements.PrimeConjugatesJInvariant
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem prime_uniq {P : Ideal Zb} (hP : P.IsMaximal) {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (h1 : (r : Zb) ∈ P) (h2 : (q : Zb) ∈ P) : r = q := by
  by_contra hne
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hr hq).2 hne)
  have e' : (a : Zb) * (r : Zb) + (b : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  have : (1 : Zb) ∈ P := e' ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem same_of_under {F : Fld} {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (h : P.under (𝓞 F) = Q.under (𝓞 F)) : Same F P Q := by
  have := hP.isPrime; have := hQ.isPrime
  obtain ⟨g, hg, e⟩ := trans_primes F P Q h
  exact ⟨g, hg, e⟩

theorem not_jIntegral_of_conjugate {F : Fld} {W : WeierstrassCurve Qb} {P P' : Ideal Zb} (hW : EllipticTateModule.IsEllipticCurveOver F W) (hP : P.IsMaximal)
    (hS : Same F P P') (h : ¬ TotallyRealModularity.IsJIntegralAt W P) : ¬ TotallyRealModularity.IsJIntegralAt W P' := by
  obtain ⟨g, hg, rfl⟩ := hS
  intro hJ
  apply h
  intro O hO
  obtain ⟨O', hO'⟩ := EllipticTateModule.GoodReductionValuationRing.exO (WeilDeligneTheory.smul_max hP g)
  have m := EllipticTateModule.GoodReductionValuationRing.weierstrassCurve_map_gal_eq hW hg
  have e4 : (g : Qb →+* Qb) W.c₄ = W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ m; rwa [WeierstrassCurve.map_c₄] at this
  have eΔ : (g : Qb →+* Qb) W.Δ = W.Δ := by
    have := congrArg WeierstrassCurve.Δ m; rwa [WeierstrassCurve.map_Δ] at this
  have ej : g (W.c₄ ^ 3 / W.Δ) = W.c₄ ^ 3 / W.Δ := by
    change (g : Qb →+* Qb) (W.c₄ ^ 3 / W.Δ) = _
    rw [map_div₀, map_pow, e4, eΔ]
  exact (EllipticTateModule.GoodReductionValuationRing.smul_mem_valuationSubring_iff hP hO hO').1 (by rw [ej]; exact hJ O' hO')

end DeRhamReciprocity.F.BlockFamilyStatements.PrimeConjugatesJInvariant
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.BlockFamilyStatements.CurveOverRealSubfield
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements.PrimeConjugatesJInvariant

theorem prescribedCurveExists_of (hC : EllipticCurveWithReduction) : PrescribedCurveExists := by
  intro p _ M _ B₀ Un P₀ hM hD hU hp hP₀ hpP₀ hoff
  have tF : TR (kp M) := hM.1.tr
  obtain ⟨r₀, hr₀, hr₀P⟩ := EllipticTateModule.GoodReductionValuationRing.exp hP₀
  have pp : p.Prime := Fact.out
  let Am : Ideal Zb → Prop := fun P => P.IsMaximal ∧ ((∃ Q ∈ Un, P.under (𝓞 (kp M)) = Q.under (𝓞 (kp M))) ∨
    P.under (𝓞 (kp M)) = P₀.under (𝓞 (kp M)))
  let Ag : Ideal Zb → Prop := fun P => P.IsMaximal ∧ (¬ Off B₀ P ∨ ¬ Far P₀ P) ∧
    (∀ Q ∈ Un, P.under (𝓞 (kp M)) ≠ Q.under (𝓞 (kp M))) ∧ P.under (𝓞 (kp M)) ≠ P₀.under (𝓞 (kp M))
  have offB : ∀ P : Ideal Zb, ¬ Off B₀ P → ∃ r ∈ B₀, r.Prime ∧ (r : Zb) ∈ P := fun P h => by
    simp only [Off, not_forall, not_not] at h
    obtain ⟨r, h1, h2, h3⟩ := h; exact ⟨r, h1, h2, h3⟩
  have hAm : ∀ P, Am P → P.IsMaximal ∧ ¬ Off (B₀ ∪ {r₀}) P := by
    rintro P ⟨hP, ⟨Q, hQ, e⟩ | e⟩
    · obtain ⟨r, h1, h2, h3⟩ := offB Q (hU Q hQ)
      have s := same_of_under (hD.max Q hQ) hP e.symm
      exact ⟨hP, fun h => h r (Finset.mem_union_left _ h1) h2 (s.nat h3)⟩
    · have s := same_of_under hP₀ hP e.symm
      exact ⟨hP, fun h => h r₀ (by simp) hr₀ (s.nat hr₀P)⟩
  have farP : ∀ P : Ideal Zb, ¬ Far P₀ P → (r₀ : Zb) ∈ P := fun P h => by
    simp only [Far, not_forall, not_not] at h
    obtain ⟨r, h1, h2, h3⟩ := h
    rwa [prime_uniq hP₀ h1 hr₀ h2 hr₀P] at h3
  have hAg : ∀ P, Ag P → P.IsMaximal ∧ ¬ Off (B₀ ∪ {r₀}) P := by
    rintro P ⟨hP, h | h, -, -⟩
    · obtain ⟨r, h1, h2, h3⟩ := offB P h
      exact ⟨hP, fun h => h r (Finset.mem_union_left _ h1) h2 h3⟩
    · exact ⟨hP, fun h' => h' r₀ (by simp) hr₀ (farP P h)⟩
  obtain ⟨Tm, m1, -, m3⟩ := reps tF.1 Am (B₀ ∪ {r₀}) hAm
  obtain ⟨Tg, g1, -, g3⟩ := reps tF.1 Ag (B₀ ∪ {r₀}) hAg
  have pm : ∀ P, Am P → (p : Zb) ∉ P := by
    rintro P ⟨hP, ⟨Q, hQ, e⟩ | e⟩ h
    · exact hD.ne Q hQ ((same_of_under hP (hD.max Q hQ) e).nat h)
    · exact hpP₀ ((same_of_under hP hP₀ e).nat h)
  have pg : ∀ P, Ag P → (p : Zb) ∉ P := by
    rintro P ⟨hP, h | h, -, -⟩ hpP
    · obtain ⟨r, h1, h2, h3⟩ := offB P h
      rw [prime_uniq hP h2 pp h3 hpP] at h1; exact hp h1
    · have := prime_uniq hP hr₀ pp (farP P h) hpP
      rw [this] at hr₀P; exact hpP₀ hr₀P
  obtain ⟨W, w1, w2, w3, w4⟩ := hC p (kp M) Tm Tg tF (by
      intro P hP
      rcases Finset.mem_union.1 hP with h | h
      · exact ⟨(m1 P h).1, pm P (m1 P h)⟩
      · exact ⟨(g1 P h).1, pg P (g1 P h)⟩) (by
      intro P hP Q hQ e
      obtain ⟨-, -, n1, n2⟩ := g1 Q hQ
      rcases (m1 P hP).2 with ⟨Q', hQ', e'⟩ | e'
      · exact n1 Q' hQ' (e.symm.trans e')
      · exact n2 (e.symm.trans e'))
  refine ⟨W, w1, fun P hP h => ?_, fun P hP h1 h2 h3 => ?_, w4⟩
  · obtain ⟨P', hP', s⟩ := m3 P ⟨hP, h⟩
    exact not_jIntegral_of_conjugate w1 (m1 P' hP').1 s (w2 P' hP')
  · obtain ⟨P', hP', ⟨g, hg, rfl⟩⟩ := g3 P ⟨hP, h1, h2, h3⟩
    obtain ⟨a, ha⟩ := w3 P' hP'
    exact EllipticTateModule.GoodReductionValuationRing.conj w1 (g1 P' hP').1 ha hg

end DeRhamReciprocity.F.BlockFamilyStatements.CurveOverRealSubfield
end
end
section

namespace DeRhamReciprocity.F.BlockFamilyStatements

theorem prescribedCurveExists_holds : PrescribedCurveExists := CurveOverRealSubfield.prescribedCurveExists_of DeRhamReciprocity.F.ellipticCurveWithReduction_holds

end DeRhamReciprocity.F.BlockFamilyStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements
namespace GoodReductionOverRealSubfield
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements

variable {p : ℕ} [Fact p.Prime]

theorem nz_up {n : ℕ} {K K' : Fld} [FiniteDimensional ℚ K'] {P : Ideal Zb} {E : Rep n (Ol p)} (h : InertiaImageInfinite K P E) :
    InertiaImageInfinite (K ⊔ K') P E := by
  intro N hN
  haveI := hN
  obtain ⟨g, hg, hne⟩ := h (N ⊔ K') inferInstance
  have h12 := Subgroup.mem_inf.1 hg
  have h1 := Subgroup.mem_inf.1 h12.1
  exact ⟨g, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨h1.1, mem_Gal_sup.2 ⟨h1.2, (mem_Gal_sup.1 h12.2).2⟩⟩,
    (mem_Gal_sup.1 h12.2).1⟩, hne⟩

theorem primeSetCondition_mono {M K : Fld} {Un : Set (Ideal Zb)} (hM : Fd M) (hK : Fd K) (h : M ≤ K) (hD : IsSplitPlaceSetAwayFromEll p M Un) :
    IsSplitPlaceSetAwayFromEll p K Un :=
  ⟨hD.max, fun P hP => PolarisedDeformation.hu.spl_mono hM hK h (hD.spl P hP), hD.ne, hD.fin,
    fun P hP g hg => hD.inv P hP g (Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono h) hg)⟩

theorem weightCondition_one_mono {M K : Fld} {w : HodgeTateWeightFamily p} (hM : Fd M) (hK : Fd K) (h : M ≤ K) (hW : AutomorphyLifting.X.IsConjugateSymmetricWeights M 1 w) :
    AutomorphyLifting.X.IsConjugateSymmetricWeights K 1 w := fun τ =>
  ⟨fun g hg => (hW τ).1 g (Gal_anti h hg), fun s hs hn =>
    (hW τ).2 s (Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono h) hs) fun hm => hn (PolarisedDeformation.hu.cm_key hM hK h ⟨hs, hm⟩)⟩

theorem strIrr_up {n : ℕ} {M K : Fld} {E : Rep n (Ol p)} (h : M ≤ K) (hS : StrIrr M E) : StrIrr K E :=
  fun K' hK' hf => hS K' (h.trans hK') hf

theorem polarised_of_le {n : ℕ} {M K : Fld} {e : ℤ} {E : Rep n (Ol p)} (h : M ≤ K) (hS : IsSymmetricallyPolarised M e E) : IsSymmetricallyPolarised K e E := by
  intro c hc
  obtain ⟨J, a, b, hJ⟩ := hS c hc
  exact ⟨J, a, b, fun g hg => hJ g (Gal_anti h hg)⟩

theorem mem_smul_nat {P : Ideal Zb} (g : G) {q : ℕ} (h : (q : Zb) ∈ P) : (q : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ChebotarevPlaceExistence.gal_smul_natCast]
  exact h

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (g : G) (h : Off B P) : Off B (g • P) := fun q hq hqp hm =>
  h q hq hqp (by rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ChebotarevPlaceExistence.gal_smul_natCast] at hm; exact hm)

theorem under_ne {F : Fld} {B : Finset ℕ} {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (h : ¬ Off B P) (h' : Off B P') : P.under (𝓞 F) ≠ P'.under (𝓞 F) := by
  intro e
  obtain ⟨g, -, rfl⟩ := PrimeConjugatesJInvariant.same_of_under hP hP' e
  exact h fun q hq hqp hm => h' q hq hqp (mem_smul_nat g hm)

theorem good_of {M : Fld} {B₀ : Finset ℕ} {Un : Set (Ideal Zb)} {P₀ P : Ideal Zb} {W : WeierstrassCurve Qb}
    (hW : HasPrescribedReduction p M B₀ Un P₀ W) (hD : IsSplitPlaceSetAwayFromEll p M Un) (h0 : P₀.IsMaximal) (hoff : Off B₀ P₀) (hP : P.IsMaximal)
    (hB : ¬ Off B₀ P) (hU : P ∉ Un) : ∃ a, EllipticTateModule.GoodAt (kp M) W P a := by
  refine hW.2.2.1 P hP (Or.inl hB) (fun Q hQ e => hU ?_) (under_ne hP h0 hB hoff)
  obtain ⟨g, hg, rfl⟩ := PrimeConjugatesJInvariant.same_of_under (hD.max Q hQ) hP e.symm
  exact hD.inv Q hQ g hg

end GoodReductionOverRealSubfield
end DeRhamReciprocity.F.TateModuleStatements

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.TateModuleStatements
namespace ConjugateUnramifiedInertia
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyStatements DeRhamReciprocity.F.TateModuleStatements.GoodReductionOverRealSubfield

variable {p : ℕ} [Fact p.Prime]

theorem unramified_conjRep_at_auxiliaryPlace {L M K : Fld} {B₀ : Finset ℕ} {Un : Set (Ideal Zb)} {P₀ : Ideal Zb} {W : WeierstrassCurve Qb}
    {E : Rep 2 (Ol p)} (hL : Fd L) (hM : Fd M) (hLM : GalOver L M) (hMK : M ≤ K) (hW : HasPrescribedReduction p M B₀ Un P₀ W)
    (hD : IsSplitPlaceSetAwayFromEll p M Un) (hUn : ∀ P ∈ Un, ¬ Off B₀ P) (h0 : P₀.IsMaximal) (hp0 : (p : Zb) ∉ P₀)
    (hoff : Off B₀ P₀) (hdec : Dec P₀ ≤ Gal M)
    (hE : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∃ a, EllipticTateModule.GoodAt (kp M) W P a) → Unram (kp M) P E) :
    ∀ x ∈ Gal L, x ∉ Gal M → Unram K P₀ (cjR x E) := by
  intro x hx hxM g hg
  have h1 : (x⁻¹ • P₀).IsMaximal := WeilDeligneTheory.smul_max h0 _
  obtain ⟨q, hq, hqP⟩ : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P₀ := by
    haveI := h0
    exact CharactersWithLocalConditions.exists_prime_under P₀
  have hfar : ¬ Far P₀ (x⁻¹ • P₀) := fun hf => hf q hq hqP (mem_smul_nat _ hqP)
  have hkM : Gal M ≤ Gal (kp M) := Gal_anti (inf_le_left : kp M ≤ M)
  have hne : (x⁻¹ • P₀).under (𝓞 (kp M)) ≠ P₀.under (𝓞 (kp M)) := by
    intro e
    obtain ⟨y, hy, hyP⟩ := PrimeConjugatesJInvariant.same_of_under h1 h0 e
    have hd : y * x⁻¹ ∈ Dec P₀ := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, ← hyP])
    have hm : x⁻¹ ∈ Gal (kp M) := by simpa using mul_mem (inv_mem hy) (hkM (hdec hd))
    exact hxM (PolarisedDeformation.hu.cm_key hL hM hLM.1 ⟨by simpa using inv_mem hm, hx⟩)
  have hgood := hW.2.2.1 (x⁻¹ • P₀) h1 (Or.inr hfar)
    (fun Q hQ e => under_ne (hD.max Q hQ) h1 (hUn Q hQ) (off_smul _ hoff) e.symm) hne
  have hp1 : (p : Zb) ∉ x⁻¹ • P₀ := fun hm => hp0 (by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ChebotarevPlaceExistence.gal_smul_natCast] at hm
    exact hm)
  have h3 : x⁻¹ * g * x ∈ Ine (x⁻¹ • P₀) := mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1)
  have h4 : x⁻¹ * g * x ∈ Gal M := by simpa using hLM.2 x⁻¹ (inv_mem hx) g (Gal_anti hMK hg.2)
  exact hE _ h1 hp1 hgood _ ⟨h3, hkM h4⟩

theorem inertia_inf_gal_le_decomposition {K : Fld} {P : Ideal Zb} : Ine P ⊓ Gal K ≤ AutomorphyLiftingStatement.loc K P :=
  fun _ hg => ⟨CharactersWithLocalConditions.Ine_le_Dec P hg.1, hg.2⟩

end ConjugateUnramifiedInertia
end DeRhamReciprocity.F.TateModuleStatements

end
end
