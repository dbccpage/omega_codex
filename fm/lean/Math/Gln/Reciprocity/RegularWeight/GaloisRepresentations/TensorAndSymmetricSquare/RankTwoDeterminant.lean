import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AbelianDescent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DualSemisimplePolarisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace RankTwoDeterminantWeight
open RegularReciprocity RegularReciprocity.St

variable {p : ℕ} [Fact p.Prime]

def jMat : Matrix (Fin 2) (Fin 2) (Ql p) := !![0, 1; -1, 0]
def jInv : Matrix (Fin 2) (Fin 2) (Ql p) := !![0, -1; 1, 0]

def jUnit : GL (Fin 2) (Ql p) := ⟨jMat, jInv, by
  rw [jMat, jInv, Matrix.mul_fin_two, Matrix.one_fin_two]; simp, by
  rw [jMat, jInv, Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩

theorem inv_tr (M : Matrix (Fin 2) (Fin 2) (Ql p)) : (M⁻¹)ᵀ = (M.det)⁻¹ • (jMat * M * jInv) := by
  have e : jMat * M * jInv = !![M 1 1, -M 1 0; -M 0 1, M 0 0] := by
    conv_lhs => rw [Matrix.eta_fin_two M]
    simp [jMat, jInv, Matrix.mul_fin_two]
  rw [e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

theorem chRep_dual (H : Subgroup AbsGaloisRat) (δ : AbsGaloisRat → (Ql p)ˣ) : IsDual H (chRep δ) (chRep fun g => (δ g)⁻¹) := by
  intro g _
  ext i k
  fin_cases i; fin_cases k
  simp [chRep]

theorem diag_inv_mul (u : (Ql p)ˣ) (M : Matrix (Fin 2) (Fin 2) (Ql p)) :
    (Matrix.diagonal fun _ : Fin 2 => (u : Ql p))⁻¹ * M = (u : Ql p)⁻¹ • M := by
  rw [Matrix.inv_eq_left_inv (B := Matrix.diagonal fun _ => ((u⁻¹ : (Ql p)ˣ) : Ql p))
    (by rw [Matrix.diagonal_mul_diagonal]; simp)]
  ext i k; simp [Matrix.diagonal_mul]

def dualOf (δ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p 2) : Rep p 2 := fun g => jUnit * twRep (fun g => (δ g)⁻¹) ρ g * jUnit⁻¹

theorem dualOf_dual (H : Subgroup AbsGaloisRat) {δ : AbsGaloisRat → (Ql p)ˣ} {ρ : Rep p 2} (hδ : ∀ g, (δ g : Ql p) = (ρ g).val.det) :
    IsDual H ρ (dualOf δ ρ) := by
  intro g _
  rw [Matrix.coe_units_inv, inv_tr, ← hδ g]
  simp [dualOf, twRep, jUnit]
  rw [diag_inv_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem det_wt (H : Hodge) {F : Fld} (hFd : IsFiniteOverRat F) {μ : HTw p} {ρ : Rep p 2} (hgeo : Geo .pcr F μ ρ)
    {δ : AbsGaloisRat → (Ql p)ˣ} (hδ : ∀ g, (δ g : Ql p) = (ρ g).val.det) {d : HTw p} (hd : Geo .pcr F d (chRep δ)) :
    ∀ j, d j = {(μ j).sum} := by
  choose e he using fun j => Multiset.card_eq_one.1 (hd.card j)
  have hd' : Geo .pcr F (fun j => {e j}) (chRep δ) := (funext he : d = fun j => {e j}) ▸ hd
  have g1 := H.dual p 1 .pcr F _ (chRep δ) _ hFd (chRep_dual (Gal F) δ) hd'
  have g1' : Geo .pcr F (fun j => {-e j}) (chRep fun g => (δ g)⁻¹) := by simpa using g1
  have g2 := (H.twist p).1 2 .pcr F μ (fun j => -e j) (fun g => (δ g)⁻¹) ρ hFd g1' hgeo
  have g3 := H.iso p 2 .pcr F _ (twRep (fun g => (δ g)⁻¹) ρ) (dualOf δ ρ) hFd ⟨jUnit, fun g _ => rfl⟩ g2
  have g4 := H.dual p 2 .pcr F μ ρ (dualOf δ ρ) hFd (dualOf_dual _ hδ) hgeo
  have hu := (H.uniq p 2 .pcr .pcr F _ _ _ hFd g4 g3).1
  intro j
  have h1 := congrArg Multiset.sum (congrFun hu j)
  have hc := hgeo.card j
  simp [Multiset.sum_map_add, hc] at h1
  have hn : ((μ j).map fun x => -x).sum = -(μ j).sum := Multiset.sum_map_neg' _
  rw [hn] at h1
  rw [he j]
  congr 1
  linarith

end RankTwoDeterminantWeight
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisedTrace
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

variable {W : World} {k : Fld} {p n : ℕ} [Fact p.Prime]

theorem polTr_pt (B : Basic) (hk : IsFiniteOverRat k) {c : AbsGaloisRat} (hmv : Moves c k k) (hcc : c * c = 1) {ι : Ql p ≃+* ℂ} {A : W.I k}
    {w : ℤ} {ρ : Rep p n} {η : AbsGaloisRat → ℂˣ} (hρ : IsRep k ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (h1 : AlmostEverywherePowerSumMatching.PS ι A w ρ P) (h2 : AlmostEverywherePowerSumMatching.PS ι A w ρ (c • P)) (hA : 0 ∉ satI A P) {f : AbsGaloisRat} (hf : IsFrob k P f)
    (hpf : satI A (c • P) = (satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹) :
    ι (trc ρ (c * f⁻¹ * c)) = ι (eps p f⁻¹ ^ (-w) * ι.symm (η f⁻¹) * trc ρ f⁻¹⁻¹) := by
  have hq := AlmostEverywherePowerSumMatching.q_gt B hk hP
  have hc := AlmostEverywherePowerSumMatching.sq_ne hq
  have hw : (Real.sqrt (qN k P) : ℂ) ^ w ≠ 0 := zpow_ne_zero _ hc
  have hfc := AlmostEverywherePowerSumMatching.frob_move B hk hP hmv hf
  have e := h2 _ hfc 1 one_pos
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_left hcc
  have e0 : (c * f * c⁻¹)⁻¹ ^ 1 = c * f⁻¹ * c := by
    rw [pow_one]; simp only [mul_inv_rev, inv_inv, hcinv, mul_assoc]
  rw [AlmostEverywherePowerSumMatching.q_move B hk hP hmv, hpf, e0] at e
  have e5 := AlmostEverywherePowerSumMatching.ps_neg B hρ hq hA h1 hf 1
  rw [pow_one] at e5
  have ee : eps p f⁻¹ = (eps p f)⁻¹ := by simpa using AlmostEverywherePowerSumMatching.eps_inv_pow B (p := p) (f := f) 1
  have e3 : ι (eps p f⁻¹ ^ (-w)) = (Real.sqrt (qN k P) : ℂ) ^ w * (Real.sqrt (qN k P) : ℂ) ^ w := by
    rw [ee, AlmostEverywherePowerSumMatching.eps_frob B hk hP hp hf, map_zpow₀, map_inv₀, map_natCast, inv_zpow', neg_neg,
      AlmostEverywherePowerSumMatching.sq_sq (a := qN k P), ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hc]
    congr 1; push_cast; ring
  rw [e, inv_inv, map_mul, map_mul, ι.apply_symm_apply, e3, e5, Multiset.map_map,
    ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp, pow_one, zpow_neg]
  field_simp

theorem polTr_of (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    {η : AbsGaloisRat → ℂˣ} (hρ : IsRep k ρ) (hm : FrobeniusSatakeMatch ι A w ρ) (hη : IsConstantSignCharacter k η) (hpf : IsConjugateSelfDualTwist A η) : PolTr k ι w η ρ := by
  intro c hc
  have hF := AlmostEverywherePowerSumMatching.fin_of_nice hk
  have hmv := AlmostEverywhereUntwisting.cc_moves B hk hc
  have hcc := (B.cm.2.1 c hc).1
  have hcinv : c⁻¹ = c := AlmostEverywhereUntwisting.cc_inv B hc
  have hps := (AlmostEverywherePowerSumMatching.ps_iff B a hk ι A w hρ).2 hm
  have hps' := ((B.frob k hF).2.2 _ hps).2
  have hmap : ∀ g ∈ Gal k, c * g * c ∈ Gal k := fun g hg => by
    have := (hmv g).1 hg; rwa [hcinv] at this
  intro g hg
  refine AlmostEverywherePowerSumMatching.tr_dense B hF (ι := ι) (u := fun g => trc ρ (c * g * c))
    (u' := fun g => eps p g ^ (-w) * ι.symm (η g) * trc ρ g⁻¹) ?_ ?_ ?_ g hg
  · exact (AlmostEverywherePowerSumMatching.trc_continuousOn hρ).comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      fun g hg => hmap g hg
  · exact (((B.ab.2 p).2.2.2.2.1.continuousOn.zpow₀ _ fun a _ => Or.inl (AlmostEverywhereUntwisting.eps_ne B a)).mul
      (AlmostEverywhereUntwisting.sgn_cont B ι hη)).mul ((AlmostEverywherePowerSumMatching.trc_continuousOn hρ).comp continuous_inv.continuousOn fun g hg => inv_mem hg)
  · refine RegularReciprocity.AlmostEverywhereDual.almostAll_mono (RegularReciprocity.AlmostEverywhereDual.almostEvery_and₂ (RegularReciprocity.AlmostEverywhereDual.almostEvery_and₂ hps hps')
      (RegularReciprocity.AlmostEverywhereDual.almostEvery_and₂ (AlmostEverywherePowerSumMatching.almostEvery_spherical_card_satake a hk A) (RegularReciprocity.AlmostEverywhereDual.almostEvery_and₂ (hpf c hc) (AlmostEverywherePowerSumMatching.almostEvery_prime_notMem p))))
      fun P hP H f hf => ?_
    obtain ⟨⟨h1, h2⟩, ⟨-, -, hA⟩, hyp469, hp⟩ := H
    exact polTr_pt B hF hmv hcc hρ hP hp h1 (h2 c) hA hf (hyp469 f hf)

end PolarisedTrace
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace EndomorphismWeights
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p n : ℕ} [Fact p.Prime] {k : Fld}

theorem semisimple_of_irreducible_rep {ρ : Rep p n} (h : Irr k ρ) : IsSemisimpleOver k ρ := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun g _ v _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [(Submodule.mem_bot _).1 hv]; simp, isCompl_top_bot⟩

theorem algebraic_of_weights_singleton {ι : Ql p ≃+* ℂ} {π : W.C k} {w : ℤ} {ν : HTw p} (h : WtI ι ({π} : W.I k) w ν) :
    Alg ({π} : W.I k) w := by
  intro J z hz
  have := h (ι.symm.toRingHom.comp J)
  have e : ι.toRingHom.comp (ι.symm.toRingHom.comp J) = J := by ext; simp
  rw [e] at this
  rw [this] at hz
  obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨m, rfl⟩

theorem infinityType_sum {I : Type} [Fintype I] (A : I → W.I k) (J : Qb →+* ℂ) : isobaricInfinityType (∑ i, A i) J = ∑ i, isobaricInfinityType (A i) J := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [isobaricInfinityType]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [isobaricInfinityType, Multiset.add_bind]

theorem map_sum' {I : Type} [Fintype I] (ν : I → Multiset ℤ) (f : ℤ → ℂ) :
    (∑ i, ν i).map f = ∑ i, (ν i).map f := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, ih]

theorem endWeightsOfSymmetricCase_proof : EndWeightsOfSymmetricCase := by
  intro W ⟨B, H, HPc, L, Kc⟩ hSym hFM p _ n F ι π w μ ρ _ hF hrk hAlg hReg hPolA hSS hMt hGeo hSep
  obtain ⟨hnf, hcm⟩ := hF
  have hN : Nice F := ⟨hnf, Or.inr hcm⟩
  have hfd := AlmostEverywhereUntwisting.nice_fin hN
  have hρ := hGeo.rep
  obtain ⟨η, hη, hpf⟩ := hPolA trivial
  have polarization_condition := AlmostEverywhereUntwisting.polTr_of B Kc hN hρ hMt hη hpf
  have hμ : ∀ c, IsComplexConjugationElement c → ∀ j, μ (j.comp (c : Qb →+* Qb)) = (μ j).map (w - ·) :=
    fun c hc j => PolarisedWeightSummands.wPol B H hN hGeo hSS hη polarization_condition hc j
  have hsep : ∀ j, IsSeparatedMultiset (μ j) := by
    intro j
    obtain ⟨c, hc⟩ := B.cm.1
    rcases hSep c hc j with h | h
    · exact h
    · rw [hμ c hc j] at h
      have := PolarisedWeightSummands.separatedMultiset_map_sub h w
      rwa [PolarisedWeightSummands.map_sub_invol] at this
  have hnd : ∀ j, (μ j).Nodup := fun j => (hsep j).1
  obtain ⟨K0, hK0f, hFK, hK0s, I, _, d, σ, hsum, hσ⟩ := CliffordDecomposition.cliffDec B hN hρ hSS
  obtain ⟨hNK, hKF, -, -, -⟩ := CyclotomicIrreducibleReduction.intermediate_cyclotomic_field_props B p hN hK0f hFK hK0s
  have hNCK : IsCMNumberField₂ K0 := ((B.cm.2.2.2.2 K0 hK0f).2.2.1).2
    ⟨hNK, fun c hc hcK => (((B.cm.2.2.2.2 F hfd).2.2.1).1 ⟨hnf, hcm⟩).2 c hc (hKF hcK)⟩
  have hGeoK := H.res p n .pcr F K0 μ ρ hK0f hFK hGeo
  obtain ⟨ν, hν⟩ := HPc p n K0 I d μ ρ σ hK0f hsum hGeoK
  have hsumGeo := H.sum p n .pcr K0 I d ν ρ σ hK0f hsum hν
  have hνμ : ∀ j, ∑ i, ν i j = μ j := fun j => congrFun (H.uniq p n .pcr .pcr K0 _ _ ρ hK0f hsumGeo hGeoK).1 j
  have hρK := hGeoK.rep
  obtain ⟨A', hBC⟩ := L.bc F K0 hN hNK hFK {π}
  have hmtK : FrobeniusSatakeMatch ι A' w ρ := (((Kc.m F hN p ι n {π} w ρ hρ hGeo.unr).2 hMt).2.2.2.1 K0 A' hNK hFK).1 hBC
  have hinf : ∀ J, isobaricInfinityType A' J = isobaricInfinityType ({π} : W.I F) J := L.baseChangeInput F K0 hN hNK hFK {π} A' hBC
  have halgA : Alg A' w := fun J z hz => hAlg J z (by rw [← hinf J]; exact hz)
  have htA := AlmostEverywhereUntwisting.tempered_of_algebraic Kc hNK halgA
  have hpure : ∀ i c, IsComplexConjugationElement c → ∀ j, ν i (j.comp (c : Qb →+* Qb)) = (ν i j).map (w - ·) :=
    fun i c hc j => SummandWeightPurity.pureAll B H L Kc hNK hρK hμ hsep hsum hν hνμ hmtK htA i hc j
  have hηK := ExtensionStableClasses.sgnUp B hη hFK hK0f
  have hpolK := ExtensionStableClasses.polTrUp polarization_condition hFK
  have hirr : ∀ i, Irr K0 (σ i) := fun i => CyclotomicIrreducibleReduction.irr_of_irrInf (hσ i).2.2
  have hpolS : ∀ i, PolTr K0 ι w η (σ i) := fun i =>
    PolarisedSummands.polSum B H hNK hηK hρK hpolK hnd hsum (fun i => ⟨(hσ i).1, (hσ i).2.1, hirr i⟩) hν hνμ hpure i
  have hsym : ∀ i, SymMon K0 (σ i) := fun i =>
    hSym p (d i) K0 ι w η (σ i) hNCK (hσ i).2.1 (semisimple_of_irreducible_rep (hirr i)) hηK (hpolS i)
  have haut : ∀ i, W.Aut K0 ι (ν i) (σ i) := fun i => by
    refine hFM p (d i) K0 ι (ν i) (σ i) hNCK (hσ i).1 (regGeom_iff.2 ⟨hν i, fun j => ?_⟩)
      ⟨(hσ i).2.2, SummandWeightPurity.pure_of B (hpure i), hsym i⟩
    have : ν i j ≤ μ j := by rw [← hνμ]; exact PolarisedWeightSummands.part_le (fun i => ν i j) i
    exact Multiset.nodup_of_le this (hnd j)
  choose πi wi hmti hwti using haut
  have hwi : ∀ i, wi i = w := fun i =>
    DeterminantFrobeniusWeight.wtSummand B Kc hNK hρK hsum hmtK htA i (hσ i).1 (hmti i) (algebraic_of_weights_singleton (hwti i))
  have hS : FrobeniusSatakeMatch ι (∑ i, ({πi i} : W.I K0)) w ρ := by
    refine (Kc.s K0 hNK p ι n w ρ I d σ (fun i => {πi i}) hρK hGeoK.unr fun i =>
      ⟨(hσ i).2.1, (hν i).unr, hwi i ▸ hmti i⟩).2 fun g hg => ?_
    exact (((B.bn p n K0 ρ hK0f hρK).2.2.2.2 I d σ hsum).2.2.1 g hg).1
  have hA'eq : A' = ∑ i, ({πi i} : W.I K0) :=
    ((((Kc.m K0 hNK p ι n A' w ρ hρK hGeoK.unr).2 hmtK).2.2.1 _ w hS).1 rfl)
  intro j
  rw [← hinf (ι.toRingHom.comp j), hA'eq, infinityType_sum]
  rw [Finset.sum_congr rfl fun i _ => (show isobaricInfinityType ({πi i} : W.I K0) (ι.toRingHom.comp j) =
    (ν i j).map fun m : ℤ => (w : ℂ) / 2 - m by rw [hwti i j, hwi i])]
  rw [← map_sum', hνμ]

end EndomorphismWeights
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SumOfCharactersCase
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual

theorem summand_weight_eq_of_tempered {W : World} (B : Basic) (L : W.Laws) (K : W.Calc) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F)
    (ι : Ql p ≃+* ℂ) {n : ℕ} {I : Type} [Fintype I] {d : I → ℕ} {ρ : Rep p n} {σ : ∀ i, Rep p (d i)}
    (hsum : IsSum (Gal F) ρ σ) (hrep : IsRep F ρ) {A : W.I F} {w : ℤ} (temperedAtOfKFiniteVector_holds : IsTemperedAlmostEverywhere₂ A) (hmt : FrobeniusSatakeMatch ι A w ρ)
    {π : W.C F} {w' : ℤ} (i : I) (hd : 0 < d i) (hmts : FrobeniusSatakeMatch ι {π} w' (σ i)) (has : Alg {π} w') : w' = w := by
  have hFd := isFiniteOverRat_of_nice hF
  have temperedFromInduction_of_halfIntegral := (((K.a F hF).1 {π}).2.2.2.2.2.1 w' has).1
  have crd := ((K.a F hF).1 {π}).1
  obtain ⟨P, hP, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩⟩ := exists_maximal_of_almostEvery B hFd
    (almostEvery_and₂ (almostEvery_and₂ (almostEvery_and₂ hmt hmts) (almostEvery_and₂ temperedAtOfKFiniteVector_holds temperedFromInduction_of_halfIntegral)) crd)
  have hfr := (B.frob F hFd).1 P hP
  obtain ⟨f, hf⟩ := hfr.2.2.2.1
  have hprod := ((B.bn p n F ρ hFd hrep).2.2.2.2 I d σ hsum).2.2.1 f⁻¹ (inv_mem hf.1)
  have hdvd : (σ i f⁻¹).val.charpoly ∣ (ρ f⁻¹).val.charpoly := by
    rw [hprod.2]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hne : satI ({π} : W.I F) P ≠ 0 := by
    intro h0; have := h5.2.1; rw [h0, rank_single] at this; simp at this
    exact absurd this.symm (ne_of_gt ((L.bas F hF π).1))
  obtain ⟨z', hz'⟩ := Multiset.exists_mem_of_ne_zero hne
  set c : ℂ := (Real.sqrt (qN F P) : ℂ)
  have root : ∀ (s : Multiset ℂ) (u : ℂ) (x : ℂ), ((s.map fun z => X - Polynomial.C (u * z)).prod).eval x = 0 ↔ ∃ z ∈ s, x = u * z := by
    intro s u x
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have e1 : ((((satI ({π} : W.I F) P).map fun z => X - Polynomial.C (c ^ w' * z)).prod).map ι.symm.toRingHom).eval
      (ι.symm (c ^ w' * z')) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ ι.symm.toRingHom (ι.symm.toRingHom (c ^ w' * z')) _ = 0
    rw [Polynomial.eval₂_at_apply, (root _ _ _).2 ⟨z', hz', rfl⟩, map_zero]
  rw [← h2 f hf] at e1
  have e2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd e1
  rw [h1 f hf, Polynomial.eval_map] at e2
  change Polynomial.eval₂ ι.symm.toRingHom (ι.symm.toRingHom (c ^ w' * z')) _ = 0 at e2
  rw [Polynomial.eval₂_at_apply] at e2
  have e3 := (map_eq_zero_iff _ ι.symm.injective).1 e2
  obtain ⟨z, hz, hx⟩ := (root _ _ _).1 e3
  have n1 := h3 z hz
  have n2 := h4 z' hz'
  have hn := congrArg norm hx
  rw [norm_mul, norm_mul, n1, n2, mul_one, mul_one, norm_zpow, norm_zpow] at hn
  have hc : ‖c‖ = Real.sqrt (qN F P) := by simp [c, Real.sqrt_nonneg]
  rw [hc] at hn
  have hs1 : 1 < Real.sqrt (qN F P) := by
    have : 1 < qN F P := by rw [hfr.2.1]; exact Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hfr.2.2.1) hfr.1
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast this
  exact zpow_right_injective₀ (by linarith) (ne_of_gt hs1) hn

theorem chars_case {W : World} (B : Basic) (H : Hodge) (HP : GeometricSummands .pcr) (L : W.Laws) (K : W.Calc) {p : ℕ} [Fact p.Prime]
    {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ) {π : W.C F} {w : ℤ} {n : ℕ} {μ : HTw p} {ρ : Rep p n}
    (ha : Alg {π} w) (hgeo : Geo .pcr F μ ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) {r : ℕ} {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)}
    (hsum : IsSum (Gal F) ρ σ) (hd : ∀ i, d i = 1) : r = 1 ∧ WtI ι {π} w μ := by
  have hFd := isFiniteOverRat_of_nice hF
  have hrep := hgeo.rep
  have hunr := hgeo.unr
  obtain rfl : d = fun _ => 1 := funext hd
  obtain ⟨ν, hν⟩ := HP p n F (Fin r) _ μ ρ σ hFd hsum hgeo
  have hμ : μ = fun j => ∑ i, ν i j := (H.uniq p n .pcr .pcr F μ _ ρ hFd hgeo (H.sum p n .pcr F (Fin r) _ ν ρ σ hFd hsum hν)).1
  have haut : ∀ i, W.Aut F ι (ν i) (σ i) := fun i => L.char F hF p ι (ν i) (σ i) ((H.kind p 1 .pcr F (ν i) (σ i) hFd).2 (hν i))
  choose πs ws hmts hwts using haut
  have hw : ∀ i, ws i = w := QuadraticBaseChangeMembers.weight_eq B L K hF ι hsum hrep (fun i => ⟨Nat.one_pos, (hν i).rep⟩) ha hmt hmts
    (fun i => QuadraticBaseChangeMembers.alg_of_wt ι (hwts i))
  have hsumI := (B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) _ σ hsum
  have hmtS : FrobeniusSatakeMatch ι (∑ i, ({πs i} : W.I F)) w ρ := by
    refine (K.s F hF p ι n w ρ (Fin r) _ σ (fun i => {πs i}) hrep hunr fun i => ⟨(hν i).rep, (hν i).unr, ?_⟩).2
      fun g hg => (hsumI.2.2.1 g hg).1
    rw [← hw i]; exact hmts i
  have hπ : ({π} : W.I F) = ∑ i, ({πs i} : W.I F) := ((((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.1 _ w hmtS).1 rfl)
  have hr : r = 1 := by
    have := congrArg Multiset.card hπ
    rw [map_sum_card] at this; simpa using this.symm
  subst hr
  refine ⟨rfl, ?_⟩
  have hπ0 : π = πs 0 := by simpa using hπ
  subst hπ0
  have hμ0 : μ = ν 0 := by rw [hμ]; simp
  rw [hμ0, ← hw 0]; exact hwts 0

end SumOfCharactersCase
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace DihedralCase
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual

theorem nice_of_niceC {k : Fld} (h : IsCMNumberField₂ k) : Nice k := by
  obtain ⟨i, hc⟩ := h
  exact ⟨i, Or.inr hc⟩

theorem moves_two (B : Basic) {F K : Fld} {h : AbsGaloisRat} (hFK : F ≤ K) (hh : h ∈ Gal F) (hhK : h ∉ Gal K)
    (hidx : ∀ g ∈ Gal F, g ∈ Gal K ∨ h⁻¹ * g ∈ Gal K) : Moves h K K := by
  have hKF : Gal K ≤ Gal F := (B.gal.1 F K).1.2 hFK
  have h2 : h * h ∈ Gal K := by
    rcases hidx (h * h) (mul_mem hh hh) with h1 | h1
    · exact h1
    · exfalso; apply hhK; simpa [← mul_assoc] using h1
  intro g
  constructor
  · intro hg
    rcases hidx (h⁻¹ * g * h) (mul_mem (mul_mem (inv_mem hh) (hKF hg)) hh) with h1 | h1
    · exact h1
    · exfalso; apply hhK
      have e1 := mul_mem h2 h1
      have e2 : h * h * (h⁻¹ * (h⁻¹ * g * h)) = g * h := by group
      rw [e2] at e1
      have e3 := mul_mem (inv_mem hg) e1
      simpa using e3
  · intro hg
    have hgF : g ∈ Gal F := by
      have e : g = h * (h⁻¹ * g * h) * h⁻¹ := by group
      rw [e]; exact mul_mem (mul_mem hh (hKF hg)) (inv_mem hh)
    rcases hidx g hgF with h1 | h1
    · exact h1
    · exfalso; apply hhK
      have e1 := mul_mem (inv_mem h1) hg
      have e2 : (h⁻¹ * g)⁻¹ * (h⁻¹ * g * h) = h := by group
      rwa [e2] at e1

theorem weights_of_isSum_of_moves (H : Hodge) (HP : GeometricSummands .pcr) {p : ℕ} [Fact p.Prime] {F Kf : Fld} (hK : IsFiniteOverRat Kf) (hFK : F ≤ Kf)
    {h : AbsGaloisRat} (hmv : Moves h Kf Kf) {μ : HTw p} {ρ : Rep p 2} (hgeo : Geo .pcr F μ ρ) {θ : AbsGaloisRat → (Ql p)ˣ}
    (hsum : IsSum (I := Bool) (d := fun _ => 1) (Gal Kf) ρ fun b => cond b (chRep θ) (conjugateRep h (chRep θ))) :
    ∃ a : (Qb →+* Ql p) → ℤ, Geo .pcr Kf (fun j => {a j}) (chRep θ) ∧
      Geo .pcr Kf (fun j => {a (j.comp (h : Qb →+* Qb))}) (conjugateRep h (chRep θ)) ∧
      ∀ j, μ j = {a j, a (j.comp (h : Qb →+* Qb))} := by
  have hgK := H.res p 2 .pcr F Kf μ ρ hK hFK hgeo
  obtain ⟨ν, hν⟩ := HP p 2 Kf Bool (fun _ => 1) μ ρ _ hK hsum hgK
  have hμ := (H.uniq p 2 .pcr .pcr Kf μ _ ρ hK hgK (H.sum p 2 .pcr Kf Bool (fun _ => 1) ν ρ _ hK hsum hν)).1
  choose a ha using fun j => Multiset.card_eq_one.1 ((hν true).card j)
  have g1 : Geo .pcr Kf (fun j => {a j}) (chRep θ) := by
    have e : ν true = fun j => {a j} := funext ha
    have := hν true
    rw [e] at this
    exact this
  have g2 := H.conj p 1 .pcr Kf Kf h _ (chRep θ) hK hK hmv g1
  have e2 := (H.uniq p 1 .pcr .pcr Kf (ν false) _ (conjugateRep h (chRep θ)) hK (hν false) g2).1
  refine ⟨a, g1, g2, fun j => ?_⟩
  rw [hμ]
  simp only [Fintype.sum_bool]
  rw [ha j, e2]
  rfl

theorem comp_mul {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (s t : AbsGaloisRat) :
    j.comp ((s * t : AbsGaloisRat) : Qb →+* Qb) = (j.comp (s : Qb →+* Qb)).comp (t : Qb →+* Qb) := RingHom.ext fun _ => rfl

theorem emb_ex (p : ℕ) [Fact p.Prime] : Nonempty (Qb →+* Ql p) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom⟩

theorem nice_of_dihedral_nodup_weights (B : Basic) (H : Hodge) (hPC : DeRhamCharacterPure) {p : ℕ} [Fact p.Prime] {F Kf : Fld} (hF : Nice F) (hK : IsFiniteOverRat Kf)
    {h : AbsGaloisRat} (hidx : ∀ g ∈ Gal F, g ∈ Gal Kf ∨ h⁻¹ * g ∈ Gal Kf) {θ : AbsGaloisRat → (Ql p)ˣ} {a : (Qb →+* Ql p) → ℤ}
    (g1 : Geo .pcr Kf (fun j => {a j}) (chRep θ))
    (hnd : ∀ j, ({a j, a (j.comp (h : Qb →+* Qb))} : Multiset ℤ).Nodup) : Nice Kf := by
  have hFd := isFiniteOverRat_of_nice hF
  have hFc := ((B.cm.2.2.2.2 F hFd).1).1 hF
  rw [(B.cm.2.2.2.2 Kf hK).1]
  intro c c' hc hc'
  by_contra hn
  rcases hidx _ (hFc c c' hc hc') with h1 | h1
  · exact hn h1
  obtain ⟨w0, hw0⟩ := hPC p Kf a θ hK ((H.kind p 1 .pcr Kf _ _ hK).2 g1)
  obtain ⟨j0⟩ := emb_ex p
  have e1 : a (j0.comp ((c * c' : AbsGaloisRat) : Qb →+* Qb)) = a j0 := by
    rw [comp_mul, hw0 c' hc' _, hw0 c hc j0]; ring
  have e2 : a (j0.comp ((c * c' : AbsGaloisRat) : Qb →+* Qb)) = a (j0.comp (h : Qb →+* Qb)) := by
    have ek : c * c' = h * (h⁻¹ * (c * c')) := by group
    rw [ek, comp_mul]
    have := (H.uniq p 1 .pcr .pcr Kf _ _ (chRep θ) hK g1 g1).2 ((j0.comp (h : Qb →+* Qb)).comp ((h⁻¹ * (c * c') : AbsGaloisRat) : Qb →+* Qb))
      (j0.comp (h : Qb →+* Qb)) (fun x hx => by
        have hx' := (mem_fixingSubgroup_iff _).1 h1 x hx
        simp only [RingHom.comp_apply]
        congr 2)
    exact Multiset.singleton_inj.1 this
  have := hnd j0
  rw [← e2, e1] at this
  simp at this

theorem infinityType_add {W : World} {k : Fld} (A C : W.I k) (j : Qb →+* ℂ) : isobaricInfinityType (A + C) j = isobaricInfinityType A j + isobaricInfinityType C j := by
  simp [isobaricInfinityType]

theorem dihedral_case {W : World} (B : Basic) (H : Hodge) (HP : GeometricSummands .pcr) (L : W.Laws) (K : W.Calc) (hPC : DeRhamCharacterPure)
    {p : ℕ} [Fact p.Prime] {F : Fld} (hF : IsCMNumberField₂ F) (ι : Ql p ≃+* ℂ) {π : W.C F} {w : ℤ} {μ : HTw p} {ρ : Rep p 2}
    (ha : Alg {π} w) (hgeo : Geo .pcr F μ ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hnd : ∀ j, (μ j).Nodup)
    {Kf : Fld} {h : AbsGaloisRat} {θ : AbsGaloisRat → (Ql p)ˣ} (hK : IsFiniteOverRat Kf) (hFK : F ≤ Kf) (hh : h ∈ Gal F) (hhK : h ∉ Gal Kf)
    (hidx : ∀ g ∈ Gal F, g ∈ Gal Kf ∨ h⁻¹ * g ∈ Gal Kf)
    (hsum : IsSum (I := Bool) (d := fun _ => 1) (Gal Kf) ρ fun b => cond b (chRep θ) (conjugateRep h (chRep θ))) :
    WtI ι {π} w μ := by
  have hFn := nice_of_niceC hF
  have hmv := moves_two B hFK hh hhK hidx
  obtain ⟨a, g1, g2, hμ⟩ := weights_of_isSum_of_moves H HP hK hFK hmv hgeo hsum
  have hnd' : ∀ j, ({a j, a (j.comp (h : Qb →+* Qb))} : Multiset ℤ).Nodup := fun j => hμ j ▸ hnd j
  have hKn := nice_of_dihedral_nodup_weights B H hPC hFn hK hidx g1 hnd'
  have hrep := hgeo.rep
  have hunr := hgeo.unr
  have hgK := H.res p 2 .pcr F Kf μ ρ hK hFK hgeo
  obtain ⟨π1, w1, hm1, hw1⟩ := L.char Kf hKn p ι _ (chRep θ) ((H.kind p 1 .pcr Kf _ _ hK).2 g1)
  obtain ⟨π2, w2, hm2, hw2⟩ := L.char Kf hKn p ι _ (conjugateRep h (chRep θ)) ((H.kind p 1 .pcr Kf _ _ hK).2 g2)
  obtain ⟨A', hbc⟩ := L.bc F Kf hFn hKn hFK {π}
  have hmtK : FrobeniusSatakeMatch ι A' w ρ := (((K.m F hFn p ι 2 {π} w ρ hrep hunr).2 hmt).2.2.2.1 Kf A' hKn hFK).1 hbc
  have hinf : ∀ j, isobaricInfinityType A' j = isobaricInfinityType {π} j := L.baseChangeInput F Kf hFn hKn hFK {π} A' hbc
  have halg' : Alg A' w := fun j z hz => ha j z (hinf j ▸ hz)
  have htemperedA : IsTemperedAlmostEverywhere₂ A' := (((K.a Kf hKn).1 A').2.2.2.2.2.1 w halg').1
  have e1 : w1 = w := SumOfCharactersCase.summand_weight_eq_of_tempered B L K hKn ι hsum hgK.rep htemperedA hmtK true Nat.one_pos hm1
    (QuadraticBaseChangeMembers.alg_of_wt ι hw1)
  have e2 : w2 = w := SumOfCharactersCase.summand_weight_eq_of_tempered B L K hKn ι hsum hgK.rep htemperedA hmtK false Nat.one_pos hm2
    (QuadraticBaseChangeMembers.alg_of_wt ι hw2)
  have hsumI := (B.bn p 2 Kf ρ hK hgK.rep).2.2.2.2 Bool _ _ hsum
  have hmtS : FrobeniusSatakeMatch ι (∑ b, (cond b {π1} {π2} : W.I Kf)) w ρ := by
    refine (K.s Kf hKn p ι 2 w ρ Bool _ _ (fun b => cond b {π1} {π2}) hgK.rep hgK.unr fun b => ?_).2
      fun g hg => (hsumI.2.2.1 g hg).1
    cases b
    · exact ⟨g2.rep, g2.unr, e2 ▸ hm2⟩
    · exact ⟨g1.rep, g1.unr, e1 ▸ hm1⟩
  have hA : A' = ∑ b, (cond b {π1} {π2} : W.I Kf) :=
    (((K.m Kf hKn p ι 2 A' w ρ hgK.rep hgK.unr).2 hmtK).2.2.1 _ w hmtS).1 rfl
  intro j
  rw [← hinf, hA, Fintype.sum_bool]
  simp only [cond_true, cond_false]
  rw [infinityType_add, hw1 j, hw2 j, e1, e2, hμ j]
  simp

end DihedralCase
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace SymmetricSquareCase
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual

theorem pairwiseSums_pair {A : Type} [AddCommMonoid A] (u v : A) :
    pairwiseSums ({u, v} : Multiset A) {u, v} = {u + u, u + v, v + u, v + v} := by
  simp [pairwiseSums]
  exact Multiset.cons_swap _ _ _

theorem pairwiseSums_self_inj {s t : Multiset ℂ} (hs : Multiset.card s = 2) (ht : Multiset.card t = 2)
    (H : pairwiseSums s s = pairwiseSums t t) : s = t := by
  obtain ⟨u, v, rfl⟩ := Multiset.card_eq_two.1 hs
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 ht
  rw [pairwiseSums_pair, pairwiseSums_pair] at H
  have h1 := congrArg Multiset.sum H
  have h2 := congrArg (fun m : Multiset ℂ => (m.map (· ^ 2)).sum) H
  simp at h1 h2
  have e1 : u + v = a + b := by linear_combination h1 / 4
  have e2 : u * v = a * b := by linear_combination (-1 / 8 : ℂ) * h2 + (3 / 4 : ℂ) * (u + v + a + b) * e1
  have e3 : (u - a) * (u - b) = 0 := by linear_combination u * e1 - e2
  rcases mul_eq_zero.1 e3 with h | h
  · have hu : u = a := sub_eq_zero.1 h
    have hv : v = b := by linear_combination e1 - hu
    rw [hu, hv]
  · have hu : u = b := sub_eq_zero.1 h
    have hv : v = a := by linear_combination e1 - hu
    rw [hu, hv, Multiset.pair_comm]

theorem pairwiseSums_map {s t : Multiset ℤ} (f g : ℤ → ℂ) (hfg : ∀ a b, f a + f b = g (a + b)) :
    pairwiseSums (s.map f) (t.map f) = (pairwiseSums s t).map g := by
  simp only [pairwiseSums, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  congr 1; funext a; congr 1; funext b; exact hfg a b

theorem nodup_three {x y : ℤ} (h : x ≠ y) : ({x + x, x + y, y + y} : Multiset ℤ).Nodup := by
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.nodup_singleton, and_true, not_or]
  omega

theorem pair_three (x y : ℤ) : ({x + x, x + y, y + x, y + y} : Multiset ℤ) = {x + x, x + y, y + y} + {x + y} := by
  rw [add_comm y x]
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  ext a
  simp only [Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

theorem algebraic_of_infinityType_pairwiseSums {W : World} {F : Fld} {A T : W.I F} {w : ℤ} (ha : Alg A w)
    (hT : ∀ j, isobaricInfinityType T j = pairwiseSums (isobaricInfinityType A j) (isobaricInfinityType A j)) : Alg T (w + w) := by
  intro j z hz
  rw [hT j] at hz
  simp only [pairwiseSums, Multiset.mem_bind, Multiset.mem_map] at hz
  obtain ⟨a, ha', b, hb', rfl⟩ := hz
  obtain ⟨m, rfl⟩ := ha j a ha'
  obtain ⟨m', rfl⟩ := ha j b hb'
  exact ⟨m + m', by push_cast; ring⟩

theorem sym_case {W : World} (B : Basic) (H : Hodge) (HP : GeometricSummands .pcr) (L : W.Laws) (K : W.Calc)
    {p : ℕ} [Fact p.Prime] {F : Fld} (hF : IsCMNumberField₂ F) (ι : Ql p ≃+* ℂ) {π : W.C F} {w : ℤ} {μ : HTw p} {ρ : Rep p 2}
    (ha : Alg {π} w) (hgeo : Geo .pcr F μ ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hnd : ∀ j, (μ j).Nodup)
    (hFM : W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => Odd n ∧ St.Irr F ρ ∧ PolAny F ρ)
    {S : Rep p 3} {δ : AbsGaloisRat → (Ql p)ˣ}
    (htens : ∀ τ, IsTens (Gal F) ρ ρ τ → IsSum (I := Bool) (d := fun b => cond b 3 1) (Gal F) τ
      fun b => match b with | true => S | false => chRep δ)
    (hSpol : PolAny F S) (hSirr : St.Irr F S)
    (hdet : ∀ d : HTw p, Geo .pcr F d (chRep δ) → ∀ j, d j = {(μ j).sum}) : WtI ι {π} w μ := by
  have hFn := DihedralCase.nice_of_niceC hF
  have hFd := isFiniteOverRat_of_nice hFn
  have hrep := hgeo.rep
  have hunr := hgeo.unr
  have ops := B.ops p 2 F ρ hFd hrep
  obtain ⟨τ, hτ⟩ := (ops.1 2 ρ hrep).1
  have hτp := (ops.1 2 ρ hrep).2 τ hτ
  have hτrep := hτp.1
  have hτunr := hτp.2.2 hunr hunr
  have hsum := htens τ hτ
  have gτ := H.tens p 2 2 .pcr F μ μ ρ ρ τ hFd hτ hgeo hgeo
  obtain ⟨ν, hν⟩ := HP p (2 * 2) F Bool _ _ τ _ hFd hsum gτ
  have hμτ := (H.uniq p (2 * 2) .pcr .pcr F _ _ τ hFd gτ (H.sum p (2 * 2) .pcr F Bool _ ν τ _ hFd hsum hν)).1
  have hj : ∀ j, pairwiseSums (μ j) (μ j) = ν true j + ν false j := fun j => by
    have := congrFun hμτ j; simpa [Fintype.sum_bool] using this
  have hdf := hdet (ν false) (hν false)
  have hS3 : ∀ j, ∃ x y : ℤ, μ j = {x, y} ∧ x ≠ y ∧ ν true j = {x + x, x + y, y + y} := fun j => by
    obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 (hgeo.card j)
    have hne : x ≠ y := by
      have := hnd j; rw [hxy] at this; simpa using this
    refine ⟨x, y, hxy, hne, ?_⟩
    have e := hj j
    rw [hdf j, hxy, show ({x, y} : Multiset ℤ).sum = x + y by simp, pairwiseSums_pair, pair_three] at e
    exact (add_right_cancel e).symm
  have regS : RegGeom .pcr F (ν true) S := regGeom_iff.2 ⟨hν true, fun j => by
    obtain ⟨x, y, -, hne, e⟩ := hS3 j; rw [e]; exact nodup_three hne⟩
  obtain ⟨πS, wS, hmS, hwS⟩ := hFM p 3 F ι (ν true) S hF (by norm_num) regS ⟨by decide, hSirr, hSpol⟩
  obtain ⟨πd, wd, hmd, hwd⟩ := L.char F hFn p ι (ν false) (chRep δ) ((H.kind p 1 .pcr F _ _ hFd).2 (hν false))
  have tmpπ : IsTemperedAlmostEverywhere₂ ({π} : W.I F) := (((K.a F hFn).1 {π}).2.2.2.2.2.1 w ha).1
  obtain ⟨T, hT⟩ := L.ten F hFn {π} {π} tmpπ
  have hKm := (K.m F hFn p ι 2 {π} w ρ hrep hunr).2 hmt
  have hmT : FrobeniusSatakeMatch ι T (w + w) τ := (hKm.2.2.2.2.1 2 {π} T w ρ τ hrep hunr hmt hτ).1 hT
  have hTinf := L.tensorInfinityType₂ F hFn {π} {π} T hT
  have algT := algebraic_of_infinityType_pairwiseSums ha hTinf
  have htemperedT : IsTemperedAlmostEverywhere₂ T := (((K.a F hFn).1 T).2.2.2.2.2.1 _ algT).1
  have eS : wS = w + w := SumOfCharactersCase.summand_weight_eq_of_tempered B L K hFn ι hsum hτrep htemperedT hmT true (by decide) hmS
    (QuadraticBaseChangeMembers.alg_of_wt ι hwS)
  have ed : wd = w + w := SumOfCharactersCase.summand_weight_eq_of_tempered B L K hFn ι hsum hτrep htemperedT hmT false (by decide) hmd
    (QuadraticBaseChangeMembers.alg_of_wt ι hwd)
  have hsumI := (B.bn p (2 * 2) F τ hFd hτrep).2.2.2.2 Bool _ _ hsum
  have hmtS : FrobeniusSatakeMatch ι (∑ b, (cond b {πS} {πd} : W.I F)) (w + w) τ := by
    refine (K.s F hFn p ι (2 * 2) (w + w) τ Bool _ _ (fun b => cond b {πS} {πd}) hτrep hτunr fun b => ?_).2
      fun g hg => (hsumI.2.2.1 g hg).1
    cases b
    · exact ⟨(hν false).rep, (hν false).unr, ed ▸ hmd⟩
    · exact ⟨(hν true).rep, (hν true).unr, eS ▸ hmS⟩
  have hTA : T = ∑ b, (cond b {πS} {πd} : W.I F) :=
    (((K.m F hFn p ι (2 * 2) T (w + w) τ hτrep hτunr).2 hmT).2.2.1 _ _ hmtS).1 rfl
  intro j
  have hrk : rank ({π} : W.I F) = 2 := hKm.1
  have cs : Multiset.card (isobaricInfinityType ({π} : W.I F) (ι.toRingHom.comp j)) = 2 := by
    rw [((K.a F hFn).1 {π}).2.1, hrk]
  refine pairwiseSums_self_inj cs (by rw [Multiset.card_map, hgeo.card j]) ?_
  rw [← hTinf, hTA, Fintype.sum_bool]
  simp only [cond_true, cond_false]
  rw [DihedralCase.infinityType_add, hwS j, hwd j, eS, ed, pairwiseSums_map (fun m : ℤ => (w : ℂ) / 2 - m)
    (fun m : ℤ => ((w + w : ℤ) : ℂ) / 2 - m) (fun a b => by push_cast; ring), hj j, Multiset.map_add]

end SymmetricSquareCase
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisedSquareDimensions
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual

theorem dims {r n : ℕ} (d : Fin r → ℕ) (hpos : ∀ i, 0 < d i) (hs : n = ∑ i, d i) (hn : n ≤ 2) {i0 : Fin r}
    (h0 : d i0 ≠ 1) : r = 1 ∧ d i0 = n ∧ n = 2 := by
  have e := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i0)
  have e2 : (Finset.univ.erase i0).card • 1 ≤ ∑ i ∈ Finset.univ.erase i0, d i :=
    Finset.card_nsmul_le_sum _ _ _ fun i _ => hpos i
  have hc : (Finset.univ.erase i0).card = r - 1 := by simp [Finset.card_erase_of_mem]
  have h1 := hpos i0
  rw [hc, smul_eq_mul, mul_one] at e2
  have hr : 0 < r := Fin.pos i0
  omega

theorem polAny_sq {p : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p 2} {S : Rep p 3} (h : PolAny F ρ)
    (hX : ∀ (χ : AbsGaloisRat → Ql p) (c : AbsGaloisRat) (X : GL (Fin 2) (Ql p)), (∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) →
      ∃ X' : GL (Fin 3) (Ql p), ∀ g ∈ Gal F, (S g).valᵀ * X'.val * (S (c * g * c)).val = χ g ^ 2 • X'.val) :
    PolAny F S := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨fun g => χ g ^ 2, fun c hc => ⟨fun g hg => by simp only [(hχ c hc).1 g hg], ?_⟩⟩
  obtain ⟨X, hX0⟩ := (hχ c hc).2
  exact hX χ c X hX0

end PolarisedSquareDimensions

open RegularReciprocity RegularReciprocity.St RegularReciprocity.World RegularReciprocity.AlmostEverywhereDual in
theorem endWeightsOfOddRank_holds : EndWeightsOfOddRank := by
  intro W ⟨B, H, HP, L, K⟩ hPC hSA hFM p _ n F ι π w μ ρ hn hF hrk ha hreg hpolA hss hmt hgeo hsep
  have hFn := DihedralCase.nice_of_niceC hF
  have hFd := isFiniteOverRat_of_nice hFn
  have hrep := hgeo.rep
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exfalso
    have := (L.bas F hFn π).1
    omega
  obtain ⟨r, d, σ, hsum, hσ⟩ := (B.bn p n F ρ hFd hrep).2.2.2.1 hss
  have hsumI := (B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) d σ hsum
  by_cases hall : ∀ i, d i = 1
  · exact (SumOfCharactersCase.chars_case B H HP L K hFn ι ha hgeo hmt hsum hall).2
  push_neg at hall
  obtain ⟨i0, hi0⟩ := hall
  obtain ⟨hr, hd0, hn2⟩ := PolarisedSquareDimensions.dims d (fun i => (hσ i).1) hsumI.2.1 hn hi0
  subst hr
  obtain rfl : i0 = 0 := Subsingleton.elim _ _
  have hirr : St.Irr F ρ := QuadraticBaseChangeMembers.irr_of_trace B hFd hd0 ρ (σ 0) hrep (hσ 0).2.1 (hσ 0).2.2 fun g hg => by
    have := (hsumI.2.2.1 g hg).1
    rw [this, Fin.sum_univ_one]
  subst hn2
  obtain ⟨η, hη, hpf⟩ := hpolA trivial
  have polarization_condition := PolarisedTrace.polTr_of B K.a hFn hrep hmt hη hpf
  obtain ⟨c0, hc0⟩ := B.cm.1
  have hnd : ∀ j, (μ j).Nodup := fun j => by
    rcases hsep c0 hc0 j with h | h
    · exact h.1
    · exact ConjugateWeightsPolarised.nodup_conj B H hFn hgeo hss hη polarization_condition hc0 j h.1
  have hpa := ConjugateWeightsPolarised.polAny_of B hFn hrep hss hη polarization_condition
  obtain ⟨S, δ, hδ, hSrep, htens, hX, hcase⟩ := hSA p F ρ hFd hrep hirr
  rcases hcase with hSirr | ⟨Kf, h, θ, hK, hFK, hh, hhK, hidx, hsumK⟩
  · exact SymmetricSquareCase.sym_case B H HP L K hF ι ha hgeo hmt hnd hFM htens (PolarisedSquareDimensions.polAny_sq hpa hX) hSirr
      fun dd hdd => RankTwoDeterminantWeight.det_wt H hFd hgeo hδ hdd
  · exact DihedralCase.dihedral_case B H HP L K hPC hF ι ha hgeo hmt hnd hK hFK hh hhK hidx hsumK

end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace PureSummands
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem rep_pow {k : Fld} {ρ : Rep p n} (hρ : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) (m : ℕ) :
    ρ (g ^ m) = ρ g ^ m := by
  induction m with
  | zero =>
    have h1 := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h1
    simpa using (mul_eq_left.1 h1.symm)
  | succ m ih => rw [pow_succ, hρ.1 _ (pow_mem hg m) _ hg, ih, pow_succ]

theorem sqrt_pow (a : ℕ) (m : ℕ) : Real.sqrt (a : ℝ) ^ m = Real.sqrt ((a ^ m : ℕ) : ℝ) := by
  push_cast
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by positivity)]

theorem zpow_npow (x : ℝ) (w : ℤ) (m : ℕ) : (x ^ w) ^ m = (x ^ m) ^ w := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem frobenius_purity_of_finite_extension (B : Basic) {F k : Fld} (hF : IsFiniteOverRat F) (hk : IsFiniteOverRat k) (hFk : F ≤ k) {ι : Ql p ≃+* ℂ} {w : ℤ}
    {ρ : Rep p n} (hρ : IsRep F ρ) (hu : IsUnramifiedAlmostEverywhere F ρ)
    (h : AEv fun P => ∀ f, IsFrob F P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN F P) ^ w) :
    AEv fun P => ∀ f, IsFrob k P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN k P) ^ w := by
  refine AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.ae_and h hu) fun P hP ⟨h1, h2⟩ f' hf' z hz => ?_
  obtain ⟨_, hqF, hdF, ⟨f, hf⟩, hext, -⟩ := (B.frob F hF).1 P hP
  obtain ⟨_, hqk, hdk, -⟩ := (B.frob k hk).1 P hP
  obtain ⟨hdiv, hfr⟩ := hext k hk hFk
  set m := resDeg k P / resDeg F P with hmdef
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hdk hdiv) hdF
  have hi := hfr f f' hf hf'
  have hf'F : f' ∈ Gal F := (B.gal.1 F k).1.2 hFk hf'.1
  have hiF : f'⁻¹ * f ^ m ∈ Gal F := mul_mem (inv_mem hf'F) (pow_mem hf.1 m)
  have hρi : ρ (f'⁻¹ * f ^ m) = 1 := h2 _ (Subgroup.mem_inf.2 ⟨hi, hiF⟩)
  have e1 : f'⁻¹ = (f'⁻¹ * f ^ m) * (f⁻¹) ^ m := by group
  have hρf : ρ f'⁻¹ = ρ f⁻¹ ^ m := by
    rw [e1, hρ.1 _ hiF _ (pow_mem (inv_mem hf.1) m), hρi, one_mul, rep_pow hρ (inv_mem hf.1)]
  rw [hρf, Units.val_pow_eq_pow_val, ← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.map_pow_of_pos _ hm] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hx
  rw [map_pow, norm_pow, h1 f hf x hx, zpow_npow, sqrt_pow, hqk, hqF, ← pow_mul, Nat.mul_div_cancel' hdiv]

theorem detPure (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {w : ℤ} {ρ : Rep p n} (hρ : IsRep k ρ)
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (h : AEv fun P => ∀ f, IsFrob k P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN k P) ^ w)
    (x : I) : AEv fun P => ∀ f, IsFrob k P f → ‖ι (σ x f⁻¹).val.det‖ = Real.sqrt (qN k P) ^ ((d x : ℤ) * w) := by
  refine AlmostEverywhereUntwisting.ae_mono h fun P hP h1 f hf => ?_
  have hg : f⁻¹ ∈ Gal k := inv_mem hf.1
  have hcp := (((B.bn p n k ρ hk hρ).2.2.2.2 I d σ hsum).2.2.1 _ hg).2
  have hr : ∀ z ∈ (σ x f⁻¹).val.charpoly.roots, ‖ι z‖ = Real.sqrt (qN k P) ^ w := by
    intro z hz
    refine h1 f hf z ?_
    have hz' := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hz
    rw [hcp, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x) hz'
  have hcard : (σ x f⁻¹).val.charpoly.roots.card = d x := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hn : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m => by
    simpa using map_multiset_prod (normHom (α := ℂ)) m
  have hm : (σ x f⁻¹).val.charpoly.roots.map (norm ∘ ι) = Multiset.replicate (d x) (Real.sqrt (qN k P) ^ w) := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, hcard], fun b hb => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
    exact hr z hz
  rw [Matrix.det_eq_prod_roots_charpoly, map_multiset_prod, hn, Multiset.map_map, hm, Multiset.prod_replicate,
    ← zpow_natCast, ← zpow_mul, mul_comm]

theorem wt_eq (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) (X : AbsGaloisRat → ℝ) {a b : ℤ}
    (ha : AEv fun P => ∀ f, IsFrob k P f → X f = Real.sqrt (qN k P) ^ a)
    (hb : AEv fun P => ∀ f, IsFrob k P f → X f = Real.sqrt (qN k P) ^ b) : a = b := by
  obtain ⟨P, hP, h1, h2⟩ := ((B.frob k hk).2.2 _ (AlmostEverywhereUntwisting.ae_and ha hb)).1
  obtain ⟨f, hf⟩ := ((B.frob k hk).1 P hP).2.2.2.1
  have e := (h1 f hf).symm.trans (h2 f hf)
  exact (zpow_right_strictMono₀ (DeterminantFrobeniusWeight.sqrt_gt B hk hP)).injective e

theorem sumPure (B : Basic) (hP2 : PureC2) {k : Fld} (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (h : AEv fun P => ∀ f, IsFrob k P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN k P) ^ w)
    (x : I) {ν : HTw p} (hg : Geo .dR k ν (σ x)) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) (j : Qb →+* Ql p) :
    (ν (j.comp (c : Qb →+* Qb))).sum = d x * w - (ν j).sum := by
  obtain ⟨w0, h1, h2⟩ := hP2 p k ι (fun j => (ν j).sum) (DeterminantHodgeTateWeights.detCharacter (σ x)) hk (DeterminantHodgeTateWeights.detGeo hg)
  have e := wt_eq B hk (fun f => ‖ι (σ x f⁻¹).val.det‖) h2 (detPure B hk hρ hsum h x)
  rw [h1 c hc j, e]

end PureSummands
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace SummandTraceInjectivity
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem rep_mono {F k : Fld} {m : ℕ} {ρ : Rep p m} (hρ : IsRep F ρ) (hle : Gal k ≤ Gal F) : IsRep k ρ :=
  ⟨fun a ha b hb => hρ.1 a (hle ha) b (hle hb), hρ.2.mono hle⟩

theorem cc_mem' (B : Basic) {k : Fld} (hmv : ∀ c, IsComplexConjugationElement c → Moves c k k) {c g : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hg : g ∈ Gal k) :
    c * g * c ∈ Gal k := by
  have e : c * (c * g * c) * c = g := by
    have hcc := (B.cm.2.1 c hc).1
    calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
      _ = g := by rw [hcc, one_mul, mul_one]
  exact (hmv c hc (c * g * c)).2 (by rw [AlmostEverywhereUntwisting.cc_inv B hc, e]; exact hg)

theorem deRham_weights_of_trace_eq (B : Basic) (H : Hodge) {k : Fld} (hk : IsFiniteOverRat k) : ∀ {m m' : ℕ} (_ : m = m') {σ : Rep p m}
    {τ : Rep p m'} {ν : HTw p}, IsRep k σ → Irr k σ → IsRep k τ → Geo .dR k ν τ → (∀ g ∈ Gal k, trc σ g = trc τ g) →
    Geo .dR k ν σ := by
  intro m m' h
  subst h
  intro σ τ ν hσ hirr hτ hg htr
  have iso := (B.bn p m k σ hk hσ).2.1 τ hτ hirr htr
  have iso' := ((B.ops p m k σ hk hσ).2.2.2.2.1 τ iso).2.1
  exact H.iso p m .dR k ν τ σ hk iso' hg

theorem eq_of_summand_trace_eq (B : Basic) (H : Hodge) {k : Fld} (hk : IsFiniteOverRat k) {μ : HTw p} (hnd : ∀ j, (μ j).Nodup)
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)}
    (hσ : ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i)) {ν : I → HTw p} (hgeo : ∀ i, Geo .dR k (ν i) (σ i))
    (hν : ∀ j, ∑ i, ν i j = μ j) {a b : I} (hd : d a = d b) (htr : ∀ g ∈ Gal k, trc (σ a) g = trc (σ b) g) : a = b := by
  have hga : Geo .dR k (ν b) (σ a) := deRham_weights_of_trace_eq B H hk hd (hσ a).2.1 (hσ a).2.2 (hσ b).2.1 (hgeo b) htr
  have e := (H.uniq p (d a) .dR .dR k (ν a) (ν b) (σ a) hk (hgeo a) hga).1
  let j0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have hne : ν a j0 ≠ 0 := by
    intro h0; have := (hgeo a).card j0; rw [h0] at this; simp at this; have := (hσ a).1; omega
  exact PolarisedWeightSummands.idx_eq (fun i => ν i j0) (by rw [hν]; exact hnd j0) hne (congrFun e j0)

theorem summand_polarised (B : Basic) (H : Hodge) (hP2 : PureC2) {F k : Fld} (hF : Nice F) (hk : IsFiniteOverRat k) (hFk : F ≤ k)
    (hmv : ∀ c, IsComplexConjugationElement c → Moves c k k) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter F η)
    {ρ : Rep p n} (hρ : IsRep F ρ) (polarization_condition : PolTr F ι w η ρ) {μ : HTw p} (hsep : ∀ j, IsSeparatedMultiset (μ j))
    (hpur : AEv fun P => ∀ f, IsFrob k P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN k P) ^ w)
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (hσ : ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i)) {ν : I → HTw p} (hgeo : ∀ i, Geo .dR k (ν i) (σ i))
    (hν : ∀ j, ∑ i, ν i j = μ j) (x : I) : PolTr k ι w η (σ x) := by
  intro c hc
  have hFd := AlmostEverywhereUntwisting.nice_fin hF
  have hle : Gal k ≤ Gal F := (B.gal.1 F k).1.2 hFk
  have hρk := rep_mono hρ hle
  set χ := PolarisationCharacter.polarisationChar ι w η
  have hχr : IsRep k (chRep χ) := rep_mono (PolarisationCharacter.polarisationChar_rep B ι w hη) hle
  have hmv' := hmv c hc
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have hcj : ∀ i, IsRep k (conjugateRep c (σ i)) ∧ Irr k (conjugateRep c (σ i)) := fun i => by
    have h := (B.ops p (d i) k (σ i) hk (hσ i).2.1).2.2.2.1 c k hmv'
    exact ⟨h.1, h.2.1 (hσ i).2.2⟩
  have hdex : ∀ i, ∃ τ, IsDual (Gal k) (conjugateRep c (σ i)) τ := fun i => (B.ops p (d i) k _ hk (hcj i).1).2.1.1
  choose τ hτ using hdex
  have hτp : ∀ i, IsRep k (τ i) ∧ (∀ g ∈ Gal k, trc (τ i) g = trc (conjugateRep c (σ i)) g⁻¹) ∧ Irr k (τ i) := fun i => by
    have h := (B.ops p (d i) k _ hk (hcj i).1).2.1.2 (τ i) (hτ i)
    exact ⟨h.1, h.2.1, h.2.2.1 (hcj i).2⟩
  have htw : ∀ i, IsRep k (twRep χ (τ i)) ∧ (∀ g, trc (twRep χ (τ i)) g = χ g * trc (τ i) g) ∧
      Irr k (twRep χ (τ i)) := fun i => by
    have h := (B.ops p (d i) k (τ i) hk (hτp i).1).2.2.1 χ hχr
    exact ⟨h.1, h.2.2.1, h.2.2.2.1 (hτp i).2.2⟩
  have htr'' : ∀ i, ∀ g ∈ Gal k, trc (twRep χ (τ i)) g = χ g * trc (σ i) (c * g⁻¹ * c) := by
    intro i g hg
    rw [(htw i).2.1, (hτp i).2.1 g hg]
    simp [trc, conjugateRep, AlmostEverywhereUntwisting.cc_inv B hc]
  have hsumtr := fun g hg => (((B.bn p n k ρ hk hρk).2.2.2.2 I d σ hsum).2.2.1 g hg).1
  have hall : ∀ g ∈ Gal k, ∑ i, trc (σ i) g = ∑ i, trc (twRep χ (τ i)) g := by
    intro g hg
    have hg' : c * g⁻¹ * c ∈ Gal k := cc_mem' B hmv hc (inv_mem hg)
    rw [Finset.sum_congr rfl fun i _ => htr'' i g hg, ← Finset.mul_sum, ← hsumtr _ hg', ← hsumtr g hg,
      polarization_condition c hc g⁻¹ (hle (inv_mem hg)), inv_inv, PolarisationCharacter.polarisationChar_val B, AlmostEverywhereUntwisting.eps_inv B,
      AlmostEverywhereUntwisting.sgn_inv hη (AlmostEverywhereUntwisting.gal_le F (hle hg))]
    have h1 : eps p g ≠ 0 := AlmostEverywhereUntwisting.eps_ne B g
    have h2 : ι.symm (η g : ℂ) ≠ 0 := (map_ne_zero ι.symm).2 (η g).ne_zero
    simp only [Units.val_inv_eq_inv_val, map_inv₀, inv_zpow', neg_neg]
    field_simp
    rw [mul_assoc, ← zpow_add₀ h1]; simp
  obtain ⟨i, hdi, htri⟩ := (B.jh p k I I d d σ (fun i => twRep χ (τ i)) hk (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
    (fun i => ⟨(hσ i).1, (htw i).1, (htw i).2.2⟩) hall).2 le_rfl x
  have hc1 := H.conj p (d x) .dR k k c (ν x) (σ x) hk hk hmv' (hgeo x)
  have hd1 := H.dual p (d x) .dR k _ (conjugateRep c (σ x)) (τ x) hk (hτ x) hc1
  have hχg : Geo .pcr k (fun _ => {w}) (chRep χ) := H.res p 1 .pcr F k _ _ hk hFk (PolarisedSummands.polarisationChar_geo B H hFd ι w hη)
  have ht1 := (H.twist p).1 (d x) .dR k _ (fun _ => w) χ (τ x) hk hχg hd1
  have hgi := deRham_weights_of_trace_eq B H hk hdi (hσ i).2.1 (hσ i).2.2 (htw x).1 ht1 htri
  have e := (H.uniq p (d i) .dR .dR k (ν i) _ (σ i) hk (hgeo i) hgi).1
  have hj : ∀ j, ν i j = ν x j := by
    intro j
    have hs : (ν i j).sum = (ν x j).sum := by
      rw [congrFun e j, Multiset.map_map]
      have : (ν x (j.comp (c : Qb →+* Qb))).map ((· + w) ∘ (-·)) = (ν x (j.comp (c : Qb →+* Qb))).map (w - ·) := by
        congr 1; funext m; simp; ring
      rw [this, PolarisedWeightSummands.sum_map_sub, (hgeo x).card, PureSummands.sumPure B hP2 hk hρk hsum hpur x (hgeo x) hc j]
      ring
    refine (hsep j).2 _ _ (hν j ▸ PolarisedWeightSummands.part_le (fun i => ν i j) i) (hν j ▸ PolarisedWeightSummands.part_le (fun i => ν i j) x)
      (by rw [(hgeo i).card, (hgeo x).card, hdi]) hs
  let j0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have hne : ν i j0 ≠ 0 := by
    intro h0; have := (hgeo i).card j0; rw [h0] at this; simp at this; have := (hσ i).1; omega
  have hix : i = x := PolarisedWeightSummands.idx_eq (fun i => ν i j0) (by rw [hν]; exact (hsep j0).1) hne (hj j0)
  subst hix
  intro g hg
  have hcg := cc_mem' B hmv hc hg
  have hinv : c * (c * g * c)⁻¹ * c = g⁻¹ := by
    have hci : c⁻¹ = c := AlmostEverywhereUntwisting.cc_inv B hc
    have e1 : (c * g * c)⁻¹ = c * g⁻¹ * c := by rw [mul_inv_rev, mul_inv_rev, hci, mul_assoc]
    rw [e1]
    calc c * (c * g⁻¹ * c) * c = (c * c) * g⁻¹ * (c * c) := by simp only [mul_assoc]
      _ = g⁻¹ := by rw [hcc, one_mul, mul_one]
  rw [htri _ hcg, htr'' i _ hcg, hinv, PolarisedSummands.polarisationChar_cc B ι w hη hc (hle hg), PolarisationCharacter.polarisationChar_val B]

end SummandTraceInjectivity
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace MaximalDecomposition
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

def IsSumOfIrreducibles (k : Fld) (ρ : Rep p n) (r : ℕ) : Prop := ∃ (d : Fin r → ℕ) (σ : ∀ i, Rep p (d i)),
  IsSum (Gal k) ρ σ ∧ ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i)

theorem isSum_mono {H H' : Subgroup AbsGaloisRat} {ρ : Rep p n} {I : Type} {d : I → ℕ} {σ : ∀ i, Rep p (d i)}
    (h : IsSum H ρ σ) (hle : H' ≤ H) : IsSum H' ρ σ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g hg => he g (hle hg)⟩

theorem isSum_equiv {H : Subgroup AbsGaloisRat} {ρ : Rep p n} {I J : Type} {d : I → ℕ} {σ : ∀ i, Rep p (d i)}
    (h : IsSum H ρ σ) (f : J ≃ I) : IsSum H ρ (d := fun j => d (f j)) fun j => σ (f j) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.trans (LinearEquiv.piCongrLeft (Ql p) (fun i => Fin (d i) → Ql p) f).symm, fun g hg v j => ?_⟩
  exact he g hg v (f j)

theorem irr_of_one {k : Fld} {ρ : Rep p n} {I : Type} {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (h : IsSum (Gal k) ρ σ)
    (hI : ∀ i j : I, i = j) (i0 : I) (hirr : Irr k (σ i0)) : Irr k ρ := by
  intro V hV
  obtain ⟨e, he⟩ := h
  let φ : (Fin n → Ql p) →ₗ[Ql p] (Fin (d i0) → Ql p) := (LinearMap.proj i0).comp e.toLinearMap
  have hφ : ∀ v, φ v = e v i0 := fun v => rfl
  have inj : ∀ v, e v i0 = 0 → v = 0 := by
    intro v hv
    have : e v = 0 := funext fun i => by cases hI i i0; exact hv
    simpa using congrArg e.symm this
  have st : Stab k (σ i0) (V.map φ) := by
    rintro g hg _ ⟨v, hv, rfl⟩
    exact ⟨(ρ g).val *ᵥ v, hV g hg v hv, by rw [hφ, hφ, he g hg]⟩
  rcases hirr _ st with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have : φ v ∈ V.map φ := ⟨v, hv, rfl⟩
    rw [h0, Submodule.mem_bot, hφ] at this
    exact (Submodule.mem_bot _).2 (inj v this)
  · right
    rw [eq_top_iff]
    intro v _
    have : φ v ∈ V.map φ := h1 ▸ Submodule.mem_top
    obtain ⟨v', hv', he'⟩ := this
    have : v' - v = 0 := inj _ (by rw [map_sub, Pi.sub_apply, ← hφ, ← hφ, he', sub_self])
    rwa [sub_eq_zero.1 this] at hv'

theorem semisimple_of_irreducible_over {k : Fld} {m : ℕ} {ρ : Rep p m} (h : Irr k ρ) : IsSemisimpleOver k ρ := by
  intro V hV
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun g _ v _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, Matrix.mulVec_zero], isCompl_top_bot⟩

theorem refineDec (B : Basic) {L L' : Fld} (hL : IsFiniteOverRat L) (hL' : IsFiniteOverRat L') (hLL : L ≤ L') {ρ : Rep p n} {r : ℕ}
    {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal L) ρ σ) (hσ : ∀ i, 0 < d i ∧ IsRep L (σ i) ∧ Irr L (σ i)) :
    ∃ r', IsSumOfIrreducibles L' ρ r' ∧ r ≤ r' ∧ ((∃ a, ¬ Irr L' (σ a)) → r < r') := by
  have hle : Gal L' ≤ Gal L := (B.gal.1 L L').1.2 hLL
  have hdec : ∀ i, ∃ (s : ℕ) (e : Fin s → ℕ) (τ : ∀ x, Rep p (e x)), IsSum (Gal L') (σ i) τ ∧
      ∀ x, 0 < e x ∧ IsRep L' (τ x) ∧ Irr L' (τ x) := fun i =>
    (B.bn p (d i) L' (σ i) hL' (SummandTraceInjectivity.rep_mono (hσ i).2.1 hle)).2.2.2.1
      ((B.bn p (d i) L (σ i) hL (hσ i).2.1).2.2.1 L' hL' hLL (semisimple_of_irreducible_over (hσ i).2.2))
  choose s e τ hτs hτ using hdec
  have hsum' := CliffordDecomposition.isSum_comp (isSum_mono hsum hle) hτs
  let f := (Fintype.equivFin (Σ i, Fin (s i))).symm
  have hs1 : ∀ i, 1 ≤ s i := by
    intro i
    by_contra h0
    have hd := ((B.bn p (d i) L' (σ i) hL' (SummandTraceInjectivity.rep_mono (hσ i).2.1 hle)).2.2.2.2 _ (e i) (τ i) (hτs i)).2.1
    have : s i = 0 := by omega
    have h1 := (hσ i).1
    have : IsEmpty (Fin (s i)) := ⟨fun x => by have := x.2; omega⟩
    simp at hd
    omega
  have hs2 : ∀ a, ¬ Irr L' (σ a) → 2 ≤ s a := by
    intro a ha
    by_contra h0
    have h1 : s a = 1 := by have := hs1 a; omega
    exact ha (irr_of_one (hτs a) (fun x y => Fin.ext (by omega)) ⟨0, by omega⟩ (hτ a _).2.2)
  have hcard : Fintype.card (Σ i, Fin (s i)) = ∑ i, s i := by simp
  refine ⟨Fintype.card (Σ i, Fin (s i)), ⟨_, _, isSum_equiv hsum' f, fun j => hτ _ _⟩, ?_, ?_⟩
  · rw [hcard]
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => hs1 i
  · rintro ⟨a, ha⟩
    rw [hcard]
    calc r = ∑ _i : Fin r, 1 := by simp
      _ < ∑ i, s i := Finset.sum_lt_sum (fun i _ => hs1 i) ⟨a, Finset.mem_univ a, by have := hs2 a ha; omega⟩

theorem exists_finite_galois_closure (B : Basic) {K : Fld} (hK : IsFiniteOverRat K) : ∃ M : Fld, IsFiniteOverRat M ∧ K ≤ M ∧ ∀ s, Moves s M M := by
  obtain ⟨M, hM, hKM, hst⟩ := ((B.gal.1 ⊥ K).2.2.2 hK bot_le).2.2.2
  have hall : ∀ s : AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    simp [Gal, IntermediateField.fixingSubgroup_bot]
  exact ⟨M, hM, hKM, fun s => (((B.gal.1 ⊥ M).2.2.2 hM bot_le).2.2.1.1 hst) s (hall s)⟩

theorem isSumOfIrreducibles_le_rank (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) {ρ : Rep p n} (hρ : IsRep k ρ) {r : ℕ} (h : IsSumOfIrreducibles k ρ r) : r ≤ n := by
  obtain ⟨d, σ, hsum, hσ⟩ := h
  have hn := ((B.bn p n k ρ hk hρ).2.2.2.2 _ d σ hsum).2.1
  rw [hn]
  calc r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => (hσ i).1

theorem exMax (B : Basic) {F : Fld} (hF : IsFiniteOverRat F) {ρ : Rep p n} (hρ : IsRep F ρ) (hs : IsSemisimpleOver F ρ) :
    ∃ (L : Fld) (r : ℕ) (d : Fin r → ℕ) (σ : ∀ i, Rep p (d i)), IsFiniteOverRat L ∧ F ≤ L ∧ (∀ s, Moves s L L) ∧
      IsSum (Gal L) ρ σ ∧ ∀ i, 0 < d i ∧ IsRep L (σ i) ∧ StrIrr L (σ i) := by
  let P : ℕ → Prop := fun r => ∃ L : Fld, IsFiniteOverRat L ∧ F ≤ L ∧ (∀ s, Moves s L L) ∧ IsSumOfIrreducibles L ρ r
  have hle : ∀ {L : Fld}, F ≤ L → Gal L ≤ Gal F := fun h => (B.gal.1 F _).1.2 h
  have bound : ∀ r, P r → r ≤ n := by
    rintro r ⟨L, hL, hFL, -, h⟩
    exact isSumOfIrreducibles_le_rank B hL (SummandTraceInjectivity.rep_mono hρ (hle hFL)) h
  obtain ⟨M, hM, hFM, hmvM⟩ := exists_finite_galois_closure B hF
  obtain ⟨r0, hr0⟩ := (B.bn p n M ρ hM (SummandTraceInjectivity.rep_mono hρ (hle hFM))).2.2.2.1
    ((B.bn p n F ρ hF hρ).2.2.1 M hM hFM hs)
  have hP0 : P r0 := ⟨M, hM, hFM, hmvM, hr0⟩
  have hPm : P (Nat.findGreatest P n) := Nat.findGreatest_spec (bound r0 hP0) hP0
  obtain ⟨L, hL, hFL, hmv, d, σ, hsum, hσ⟩ := hPm
  refine ⟨L, _, d, σ, hL, hFL, hmv, hsum, fun i => ⟨(hσ i).1, (hσ i).2.1, ?_⟩⟩
  intro L' hLL' hL'
  by_contra hni
  obtain ⟨r', ⟨d', σ', hsum', hσ'⟩, -, hlt⟩ := refineDec B hL hL' hLL' hsum hσ
  have h1 := hlt ⟨i, hni⟩
  obtain ⟨M', hM', hL'M', hmv'⟩ := exists_finite_galois_closure B hL'
  obtain ⟨r'', hdec'', hle'', -⟩ := refineDec B hL' hM' hL'M' hsum' hσ'
  have hP'' : P r'' := ⟨M', hM', le_trans hFL (le_trans hLL' hL'M'), hmv', hdec''⟩
  have := Nat.le_findGreatest (bound r'' hP'') hP''
  omega

end MaximalDecomposition
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace TraceFixingBlocks
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

def FixTr {r : ℕ} {d : Fin r → ℕ} (L : Fld) (σ : ∀ i, Rep p (d i)) (s : AbsGaloisRat) : Prop :=
  ∀ a, ∀ h ∈ Gal L, trc (σ a) (s⁻¹ * h * s) = trc (σ a) h

section blocks
variable {F L : Fld} {ρ : Rep p n} {r : ℕ} {d : Fin r → ℕ} {σ : ∀ i, Rep p (d i)}
  (e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p)

def blockM (ρ : Rep p n) (g : AbsGaloisRat) (a b : Fin r) : (Fin (d a) → Ql p) →ₗ[Ql p] (Fin (d b) → Ql p) :=
  (LinearMap.proj b).comp (e.toLinearMap.comp ((Matrix.toLin' (ρ g).val).comp
    (e.symm.toLinearMap.comp (LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) a))))

theorem blockM_apply (g : AbsGaloisRat) (a b : Fin r) (w : Fin (d a) → Ql p) :
    blockM e ρ g a b w = e ((ρ g).val *ᵥ e.symm (Pi.single a w)) b := rfl

theorem e_single (he : ∀ g ∈ Gal L, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i) {g : AbsGaloisRat} (hg : g ∈ Gal L)
    (a : Fin r) (w : Fin (d a) → Ql p) :
    (ρ g).val *ᵥ e.symm (Pi.single a w) = e.symm (Pi.single a ((σ a g).val *ᵥ w)) := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [he g hg]
  by_cases hi : i = a
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

theorem mulVec_block_intertwines (hρ : IsRep F ρ) (hle : Gal L ≤ Gal F) (hmv : ∀ s, Moves s L L)
    (he : ∀ g ∈ Gal L, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i) {s : AbsGaloisRat} (hsF : s ∈ Gal F) {h : AbsGaloisRat}
    (hh : h ∈ Gal L) (a b : Fin r) (w : Fin (d a) → Ql p) :
    (σ b h).val *ᵥ blockM e ρ s a b w = blockM e ρ s a b ((σ a (s⁻¹ * h * s)).val *ᵥ w) := by
  have hg' : s⁻¹ * h * s ∈ Gal L := (hmv s h).1 hh
  have hm : (ρ h).val * (ρ s).val = (ρ s).val * (ρ (s⁻¹ * h * s)).val := by
    rw [← Units.val_mul, ← Units.val_mul, ← hρ.1 _ (hle hh) _ hsF, ← hρ.1 _ hsF _ (hle hg')]
    congr 2; group
  rw [blockM_apply, blockM_apply, ← he h hh, ← e_single e he hg', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

theorem offDiag (hρ : IsRep F ρ) (hle : Gal L ≤ Gal F) (hmv : ∀ s, Moves s L L)
    (he : ∀ g ∈ Gal L, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i) (hσ : ∀ i, Irr L (σ i))
    (hinj : ∀ a b, d a = d b → (∀ g ∈ Gal L, trc (σ a) g = trc (σ b) g) → a = b)
    {s : AbsGaloisRat} (hsF : s ∈ Gal F) (hs : FixTr L σ s) {a b : Fin r} (hab : a ≠ b) : blockM e ρ s a b = 0 := by
  by_contra hT
  have hI : ∀ h ∈ Gal L, ∀ w, (σ b h).val *ᵥ blockM e ρ s a b w = blockM e ρ s a b ((σ a (s⁻¹ * h * s)).val *ᵥ w) :=
    fun h hh w => mulVec_block_intertwines e hρ hle hmv he hsF hh a b w
  have hker : Stab L (σ a) (LinearMap.ker (blockM e ρ s a b)) := by
    intro g hg w hw
    have e1 : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    have hh : s * g * s⁻¹ ∈ Gal L := (hmv s _).2 (by rw [e1]; exact hg)
    rw [LinearMap.mem_ker] at hw ⊢
    have := hI _ hh w
    rw [e1, hw, Matrix.mulVec_zero] at this
    exact this.symm
  rcases hσ a _ hker with h0 | h0
  · have hinjT : Function.Injective (blockM e ρ s a b) := LinearMap.ker_eq_bot.1 h0
    have hrange : Stab L (σ b) (LinearMap.range (blockM e ρ s a b)) := by
      rintro h hh _ ⟨w, rfl⟩
      exact ⟨_, (hI h hh w).symm⟩
    rcases hσ b _ hrange with h1 | h1
    · exact hT (LinearMap.range_eq_bot.1 h1)
    · let E := LinearEquiv.ofBijective (blockM e ρ s a b) ⟨hinjT, LinearMap.range_eq_top.1 h1⟩
      have hd : d a = d b := by have := E.finrank_eq; simpa using this
      refine hab (hinj a b hd fun h hh => ?_)
      rw [← hs a h hh]
      simp only [trc]
      rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, ← LinearMap.trace_conj' _ E]
      congr 1
      refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := E.surjective x
      rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
      exact (hI h hh y).symm
  · exact hT (LinearMap.ker_eq_top.1 h0)

theorem decomp (g : AbsGaloisRat) (v : Fin n → Ql p) (b : Fin r) :
    e ((ρ g).val *ᵥ v) b = ∑ a, blockM e ρ g a b (e v a) := by
  conv_lhs => rw [← e.symm_apply_apply v, ← Finset.univ_sum_single (e v)]
  rw [map_sum, Matrix.mulVec_sum, map_sum, Finset.sum_apply]
  rfl

theorem blkDiag {g : AbsGaloisRat} (h0 : ∀ a b, a ≠ b → blockM e ρ g a b = 0) (v : Fin n → Ql p) (b : Fin r) :
    e ((ρ g).val *ᵥ v) b = blockM e ρ g b b (e v b) := by
  rw [decomp, Finset.sum_eq_single b]
  · intro a _ hab; rw [h0 a b hab, LinearMap.zero_apply]
  · simp

def diagonalBlockRep (ρ : Rep p n) (b : Fin r) : Rep p (d b) := fun g =>
  if h : IsUnit (LinearMap.toMatrix' (blockM e ρ g b b)) then h.unit else 1

theorem sig_val (hρ : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) (h0 : ∀ a b, a ≠ b → blockM e ρ g a b = 0)
    (b : Fin r) : (diagonalBlockRep e ρ b g).val = LinearMap.toMatrix' (blockM e ρ g b b) := by
  have h1 : ρ 1 = 1 := by
    have := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hid : (blockM e ρ g b b).comp (blockM e ρ g⁻¹ b b) = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, blockM_apply e g⁻¹, ← blkDiag e h0, Matrix.mulVec_mulVec, ← Units.val_mul,
      ← hρ.1 _ hg _ (inv_mem hg), mul_inv_cancel, h1, Units.val_one, Matrix.one_mulVec, LinearEquiv.apply_symm_apply,
      Pi.single_eq_same, LinearMap.id_apply]
  have hmul : LinearMap.toMatrix' (blockM e ρ g b b) * LinearMap.toMatrix' (blockM e ρ g⁻¹ b b) = 1 := by
    rw [← LinearMap.toMatrix'_comp, hid, LinearMap.toMatrix'_id]
  have hu : IsUnit (LinearMap.toMatrix' (blockM e ρ g b b)) := ⟨⟨_, _, hmul, mul_eq_one_comm.1 hmul⟩, rfl⟩
  simp [diagonalBlockRep, hu]

theorem sig_sum (hρ : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) (h0 : ∀ a b, a ≠ b → blockM e ρ g a b = 0)
    (v : Fin n → Ql p) (b : Fin r) : e ((ρ g).val *ᵥ v) b = (diagonalBlockRep e ρ b g).val *ᵥ e v b := by
  rw [sig_val e hρ hg h0, LinearMap.toMatrix'_mulVec, blkDiag e h0]

theorem sig_eq (he : ∀ g ∈ Gal L, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i) (hρ : IsRep F ρ) {g : AbsGaloisRat}
    (hg : g ∈ Gal F) (hgL : g ∈ Gal L) (h0 : ∀ a b, a ≠ b → blockM e ρ g a b = 0) (b : Fin r) : diagonalBlockRep e ρ b g = σ b g := by
  ext1
  rw [sig_val e hρ hg h0]
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply, blockM_apply, e_single e he hgL, LinearEquiv.apply_symm_apply,
    Pi.single_eq_same]

end blocks

end TraceFixingBlocks
end NonPolarizableAndCovers
end
end
