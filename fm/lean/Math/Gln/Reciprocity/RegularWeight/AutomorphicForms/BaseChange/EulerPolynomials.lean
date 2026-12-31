import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.InducedSatakePowerSums
def pwS (d : ℕ) (s : Multiset ℂ) (N : ℕ) : ℂ := if d ∣ N then (s.map (· ^ (N / d))).sum else 0
theorem powerSum_finset_sum₂ {ι : Type} (T : Finset ι) (r : ι → Multiset ℂ) (M : ℕ) :
    ((∑ w ∈ T, r w).map (· ^ M)).sum = ∑ w ∈ T, ((r w).map (· ^ M)).sum := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
theorem roots_all {ι : Type} (T : Finset ι) (f : ι → ℕ) (f0 : ∀ w ∈ T, 0 < f w) (t : ι → Multiset ℂ)
    (ht : ∀ w ∈ T, 0 ∉ t w) : ∃ R : Multiset ℂ, 0 ∉ R ∧ AutomorphicTensorProduct.eulerPolynomial₂ R = ∏ w ∈ T, expand ℂ (f w) (AutomorphicTensorProduct.eulerPolynomial₂ (t w)) ∧
      ∀ M : ℕ, (R.map (· ^ M)).sum = ∑ w ∈ T, (f w : ℂ) * (if f w ∣ M then ((t w).map (· ^ (M / f w))).sum else 0) := by
  have : ∀ w ∈ T, ∃ r : Multiset ℂ, 0 ∉ r ∧ AutomorphicTensorProduct.eulerPolynomial₂ r = expand ℂ (f w) (AutomorphicTensorProduct.eulerPolynomial₂ (t w)) ∧ ∀ M : ℕ,
      (r.map (· ^ M)).sum = (f w : ℂ) * (if f w ∣ M then ((t w).map (· ^ (M / f w))).sum else 0) := fun w hw => by
    obtain ⟨r, r0, re, rs⟩ := SolubleTowers.InductionMatching.roots_S (t w) (fun a ha e => ht w hw (e ▸ ha)) (f w) (f0 w hw)
    refine ⟨r, r0, re, fun M => ?_⟩
    have e := rs (-(M : ℤ))
    simp only [neg_neg, zpow_natCast, dvd_neg, Int.natCast_dvd_natCast] at e
    rw [e]
    by_cases hd : f w ∣ M
    · rw [if_pos hd, if_pos hd, Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.2 hd), neg_neg,
        ← Int.natCast_div]
      simp only [zpow_natCast]
    · rw [if_neg hd, if_neg hd]
  choose! r r0 re rs using this
  refine ⟨∑ w ∈ T, r w, ?_, ?_, fun M => ?_⟩
  · rw [Multiset.mem_sum]; rintro ⟨w, hw, m⟩; exact r0 w hw m
  · rw [BaseChangeAndInduction.Ai.eulerPoly_sum₂]; exact Finset.prod_congr rfl re
  · rw [powerSum_finset_sum₂]; exact Finset.sum_congr rfl fun w hw => rs w hw M
theorem sum_mul_powerSum_eq {ι : Type} (T : Finset ι) (f : ι → ℕ) (t : ι → Multiset ℂ) (R : Multiset ℂ) (d : ℕ) (d0 : 0 < d)
    (rs : ∀ M : ℕ, (R.map (· ^ M)).sum = ∑ w ∈ T, (f w : ℂ) * (if f w ∣ M then ((t w).map (· ^ (M / f w))).sum else 0))
    (N : ℕ) : ∑ w ∈ T, (f w : ℂ) * pwS (d * f w) (t w) N = pwS d R N := by
  unfold pwS
  by_cases hd : d ∣ N
  · obtain ⟨M, rfl⟩ := hd
    rw [if_pos (dvd_mul_right d M), Nat.mul_div_cancel_left M d0, rs M]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hf : f w ∣ M
    · rw [if_pos hf, if_pos (Nat.mul_dvd_mul_left d hf), Nat.mul_div_mul_left _ _ d0]
    · rw [if_neg hf, if_neg fun e => hf ((Nat.mul_dvd_mul_iff_left d0).1 e)]
  · rw [if_neg hd]
    exact Finset.sum_eq_zero fun w _ => by rw [if_neg fun e => hd (dvd_trans (dvd_mul_right d _) e), mul_zero]
theorem core (ms : ∀ s t : Multiset ℂ, 0 ∉ s → 0 ∉ t → (∀ N : ℕ, 0 < N → (s.map (· ^ N)).sum = (t.map (· ^ N)).sum) → s = t)
    {ι : Type} (T : Finset ι) (f : ι → ℕ) (f0 : ∀ w ∈ T, 0 < f w) (t : ι → Multiset ℂ) (ht : ∀ w ∈ T, 0 ∉ t w)
    (s : Multiset ℂ) (hs : 0 ∉ s) (d : ℕ) (d0 : 0 < d) :
    (∀ N : ℕ, 0 < N → pwS d s N = ∑ w ∈ T, (f w : ℂ) * pwS (d * f w) (t w) N) ↔
      AutomorphicTensorProduct.eulerPolynomial₂ s = ∏ w ∈ T, expand ℂ (f w) (AutomorphicTensorProduct.eulerPolynomial₂ (t w)) := by
  obtain ⟨R, R0, Re, Rs⟩ := roots_all T f f0 t ht
  simp only [sum_mul_powerSum_eq T f t R d d0 Rs]
  rw [← Re]
  constructor
  · intro e
    have : s = R := ms s R hs R0 fun M M0 => by
      have := e (d * M) (Nat.mul_pos d0 M0)
      simpa [pwS, Nat.mul_div_cancel_left M d0] using this
    rw [this]
  · intro e
    have : s = R := BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (fun a ha z => hs (z ▸ ha)) (fun a ha z => R0 (z ▸ ha)) e
    intro N _; rw [this]
end RegularReciprocity.InducedSatakePowerSums
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InducedSatakePowerSums
open DworkFamily.St (Fld Zb Qb Off AbsGaloisRat)
open World TensorDualLaws
def CosetDecompositionByPlaces : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (J : Type) [Fintype J] (x : J → AbsGaloisRat), Reps k K x →
  AEv fun P => ∀ hP : P.IsMaximal, ∃ σ : J → AutomorphicTensorProduct.Pl K, (∀ i, σ i ∈ BaseChangeAndInduction.ov h (pl k P hP) ∧
    ∃ hQ : ((x i)⁻¹ • P).IsMaximal, pl K _ hQ = σ i ∧ resDeg K ((x i)⁻¹ • P) = resDeg k P * AutomorphicTensorProduct.fd h (σ i)) ∧
    ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP), (Finset.univ.filter fun i => σ i = w).card = AutomorphicTensorProduct.fd h w
variable {k K : Fld} [NumberField k] [NumberField K]
theorem powerSum_eq_powerSum_satake (A : W0.I k) (P : Ideal Zb) (hP : P.IsMaximal) (N : ℕ) :
    pw A P N = pwS (resDeg k P) (AutomorphicTensorProduct.satI (toI A) (pl k P hP)) N := by
  unfold pw pwS; rw [satake_eq_satake_toI A P hP]
theorem sum_group {J : Type} [Fintype J] (T : Finset (AutomorphicTensorProduct.Pl K)) (σ : J → AutomorphicTensorProduct.Pl K) (hσ : ∀ i, σ i ∈ T)
    (fd : AutomorphicTensorProduct.Pl K → ℕ) (hc : ∀ w ∈ T, (Finset.univ.filter fun i => σ i = w).card = fd w) (F : AutomorphicTensorProduct.Pl K → ℂ) :
    ∑ i, F (σ i) = ∑ w ∈ T, (fd w : ℂ) * F w := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := σ) (fun i _ => hσ i)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, hc w hw, nsmul_eq_mul]
theorem at_P (ms : ∀ s t : Multiset ℂ, 0 ∉ s → 0 ∉ t → (∀ N : ℕ, 0 < N → (s.map (· ^ N)).sum = (t.map (· ^ N)).sum) → s = t)
    (h : k ≤ K) {J : Type} [Fintype J] (x : J → AbsGaloisRat) (Bw : W0.I K) (A : W0.I k) (P : Ideal Zb) (hP : P.IsMaximal)
    (σ : J → AutomorphicTensorProduct.Pl K) (hσ : ∀ i, σ i ∈ BaseChangeAndInduction.ov h (pl k P hP) ∧
      ∃ hQ : ((x i)⁻¹ • P).IsMaximal, pl K _ hQ = σ i ∧ resDeg K ((x i)⁻¹ • P) = resDeg k P * AutomorphicTensorProduct.fd h (σ i))
    (hc : ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP), (Finset.univ.filter fun i => σ i = w).card = AutomorphicTensorProduct.fd h w)
    (d0 : 0 < resDeg k P) (sA : 0 ∉ AutomorphicTensorProduct.satI (toI A) (pl k P hP)) (sB : ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP), 0 ∉ AutomorphicTensorProduct.satI (toI Bw) w) :
    (∀ N : ℕ, 0 < N → pw A P N = ∑ i, pw Bw ((x i)⁻¹ • P) N) ↔
      AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.satI (toI A) (pl k P hP)) = ∏ᶠ w ∈ {w | AutomorphicTensorProduct.und h w = pl k P hP},
        expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.satI (toI Bw) w)) := by
  have e1 : ∀ N, ∑ i, pw Bw ((x i)⁻¹ • P) N = ∑ w ∈ BaseChangeAndInduction.ov h (pl k P hP),
      (AutomorphicTensorProduct.fd h w : ℂ) * pwS (resDeg k P * AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.satI (toI Bw) w) N := fun N => by
    rw [← sum_group _ σ (fun i => (hσ i).1) (AutomorphicTensorProduct.fd h) hc
      (fun w => pwS (resDeg k P * AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.satI (toI Bw) w) N)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨-, hQ, e, r⟩ := hσ i
    rw [powerSum_eq_powerSum_satake Bw _ hQ, e, r]
  simp only [powerSum_eq_powerSum_satake A P hP, e1]
  rw [core ms _ (AutomorphicTensorProduct.fd h) (fun w _ => BaseChangeAndInduction.fd_pos h w) _ sB _ sA _ d0]
  have es : {w | AutomorphicTensorProduct.und h w = pl k P hP} = ↑(BaseChangeAndInduction.ov h (pl k P hP)) := Set.ext fun w => BaseChangeAndInduction.mem_placesOver₆.symm
  rw [es, finprod_mem_coe_finset]
end InducedSatakePowerSums
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InducedSatakePowerSums
open DworkFamily.St (Fld Zb Qb Off AbsGaloisRat)
open World TensorDualLaws
variable {k K : Fld} [NumberField k] [NumberField K]
theorem off_l {B C : Finset ℕ} {P : Ideal Zb} (o : Off (B ∪ C) P) : Off B P := fun p m => o p (Finset.mem_union_left _ m)
theorem off_r {B C : Finset ℕ} {P : Ideal Zb} (o : Off (B ∪ C) P) : Off C P := fun p m => o p (Finset.mem_union_right _ m)
theorem good (I : AutomorphicTensorProduct.In) (h : k ≤ K) (Bw : W0.I K) (A : W0.I k) : ∃ B : Finset ℕ, ∀ P hP, Off B P →
    0 ∉ AutomorphicTensorProduct.satI (toI A) (pl k P hP) ∧ ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP), 0 ∉ AutomorphicTensorProduct.satI (toI Bw) w := by
  obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev ((AutomorphicTensorProduct.sph_ev I (toI A)).and ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I (toI Bw))))
  refine ⟨B, fun P hP o => ⟨fun z => LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I (hB P hP o).1 0 z rfl,
    fun w hw z => LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I ((hB P hP o).2 w hw) 0 z rfl⟩⟩
theorem predicate_iff_characterization (I : AutomorphicTensorProduct.In) (D : CosetDecompositionByPlaces)
    (ms : ∀ s t : Multiset ℂ, 0 ∉ s → 0 ∉ t → (∀ N : ℕ, 0 < N → (s.map (· ^ N)).sum = (t.map (· ^ N)).sum) → s = t)
    (dpos : ∀ P : Ideal Zb, P.IsMaximal → 0 < resDeg k P) (h : k ≤ K) (hr : ∃ (r : ℕ) (x : Fin r → AbsGaloisRat), Reps k K x)
    (Bw : W0.I K) (A : W0.I k) : IsAutomorphicInduction Bw A ↔ AutomorphicTensorProduct.IsWeakAutomorphicInduction h (toI Bw) (toI A) := by
  obtain ⟨Bg, hg⟩ := good I h Bw A
  constructor
  · intro H
    obtain ⟨r, x, hx⟩ := hr
    obtain ⟨B1, h1⟩ := H (Fin r) x hx
    obtain ⟨B2, h2⟩ := D k K h (Fin r) x hx
    refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Bg ∪ (B1 ∪ B2)) fun P hP o => ?_
    obtain ⟨σ, hσ, hc⟩ := h2 P hP (off_r (off_r o)) hP
    exact (at_P ms h x Bw A P hP σ hσ hc (dpos P hP) (hg P hP (off_l o)).1 (hg P hP (off_l o)).2).1
      (h1 P hP (off_l (off_r o)))
  · intro H J _ x hx
    obtain ⟨B1, h1⟩ := LocalLanglandsCorrespondence.pg.off_of_ev H
    obtain ⟨B2, h2⟩ := D k K h J x hx
    refine ⟨Bg ∪ (B1 ∪ B2), fun P hP o => ?_⟩
    obtain ⟨σ, hσ, hc⟩ := h2 P hP (off_r (off_r o)) hP
    exact (at_P ms h x Bw A P hP σ hσ hc (dpos P hP) (hg P hP (off_l o)).1 (hg P hP (off_l o)).2).2
      (h1 P hP (off_l (off_r o)))
end InducedSatakePowerSums
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Filter Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InducedSatakePowerSums
open DworkFamily.St (Fld Zb Qb Off AbsGaloisRat)
open World TensorDualLaws
theorem isobaricInnerProduct_cons {k : Fld} [NumberField k] (a : AutomorphicTensorProduct.CF k) (X Y : AutomorphicTensorProduct.Isob k) :
    BaseChangeAndInduction.ipI Y (a ::ₘ X) = BaseChangeAndInduction.ipI Y X + Y.count a := by
  unfold BaseChangeAndInduction.ipI
  simp only [Multiset.count_cons, Multiset.sum_map_add]
  congr 1
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons b Y ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases e : b = a
    · subst e; simp [add_comm]
    · simp [e, Ne.symm e]
theorem isobaricInnerProduct_comm {k : Fld} [NumberField k] (X Y : AutomorphicTensorProduct.Isob k) : BaseChangeAndInduction.ipI X Y = BaseChangeAndInduction.ipI Y X := by
  induction X using Multiset.induction_on generalizing Y with
  | empty => simp [BaseChangeAndInduction.ipI]
  | cons a X ih => rw [isobaricInnerProduct_cons, ← ih]; unfold BaseChangeAndInduction.ipI; simp [add_comm]
variable {k K : Fld} [NumberField k] [NumberField K]
theorem dpos (B : Basic) : ∀ P : Ideal Zb, P.IsMaximal → 0 < resDeg k P := fun P hP =>
  ((B.frob k inferInstance).1 P hP).2.2.1
theorem reps (B : Basic) (h : k ≤ K) : ∃ (r : ℕ) (x : Fin r → AbsGaloisRat), Reps k K x :=
  ((B.gal.1 k K).2.2.2 inferInstance h).2.1
theorem base_change_law_of_weak_base_change (B : Basic) (bc : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) : W0.BaseChangeExists₂ := by
  rintro k K ⟨_, ck⟩ ⟨_, cK⟩ h A
  obtain ⟨A'', u, hW⟩ := bc k K h ck cK (toI A) (toI_unitary A)
  obtain ⟨A', rfl⟩ := exists_toI_eq_of_unitary A'' u
  exact ⟨A', (isBaseChange_iff_weakBaseChange B h A A').2 hW⟩
theorem automorphic_induction_exists_of_weak_induction (B : Basic) (I : AutomorphicTensorProduct.In) (D : CosetDecompositionByPlaces) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) : W0.AutomorphicInductionExists := by
  rintro k K ⟨_, ck⟩ ⟨_, cK⟩ h Bw
  obtain ⟨A'', u, hW⟩ := ai k K h ck cK (toI Bw) (toI_unitary Bw)
  obtain ⟨A, rfl⟩ := exists_toI_eq_of_unitary A'' u
  exact ⟨A, (predicate_iff_characterization I D B.ms.1 (dpos B) h (reps B h) Bw A).2 hW⟩
theorem poleCountFrobeniusReciprocity_of (B : Basic) (I : AutomorphicTensorProduct.In) (D : CosetDecompositionByPlaces) (adj : CyclicBaseChange.Adj) : W0.PoleCountFrobeniusReciprocity := by
  rintro k K ⟨_, ck⟩ ⟨_, cK⟩ h A B' A' Bw hbc hai
  rw [innerProduct_eq_innerProduct_toI, innerProduct_eq_innerProduct_toI]
  have := adj k K h (toI A) (toI B') (toI A') (toI Bw) (toI_unitary _) (toI_unitary _) (toI_unitary _) (toI_unitary _)
    ((isBaseChange_iff_weakBaseChange B h A A').1 hbc) ((predicate_iff_characterization I D B.ms.1 (dpos B) h (reps B h) Bw B').1 hai)
  rw [isobaricInnerProduct_comm (toI A'), ← this, isobaricInnerProduct_comm]
end InducedSatakePowerSums
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace InducedSatakePowerSums
open DworkFamily.St (Fld Zb Qb Off AbsGaloisRat Gal)
open World TensorDualLaws
variable {k K : Fld} [NumberField k] [NumberField K]
theorem moves_inv (g : AbsGaloisRat) (hg : g ∈ Gal k) : Moves g⁻¹ k k := fun u => by
  rw [inv_inv]
  constructor
  · intro hu; exact mul_mem (mul_mem hg hu) (inv_mem hg)
  · intro hu
    have := mul_mem (mul_mem (inv_mem hg) hu) hg
    simpa [mul_assoc] using this
theorem at_conj (B : Basic) (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (g : AbsGaloisRat) (hg : g ∈ Gal k) :
    ∃ hQ : (g⁻¹ • P).IsMaximal, pl K _ hQ ∈ BaseChangeAndInduction.ov h (pl k P hP) ∧
      resDeg K (g⁻¹ • P) = resDeg k P * AutomorphicTensorProduct.fd h (pl K _ hQ) := by
  obtain ⟨-, -, -, -, -, mv, -⟩ := (B.frob k inferInstance).1 P hP
  obtain ⟨hQ, qk, q0, -⟩ := mv g⁻¹ k (moves_inv g hg)
  have eu : (g⁻¹ • P).under (𝓞 k) = P.under (𝓞 k) := LocalLanglandsCorrespondence.ml.under_smul (inv_mem hg)
  have rk : resDeg k (g⁻¹ • P) = resDeg k P := by unfold resDeg; rw [qk, q0]
  refine ⟨hQ, ?_, ?_⟩
  · rw [BaseChangeAndInduction.mem_placesOver₆, under_place_eq_place]
    exact IsDedekindDomain.HeightOneSpectrum.ext eu
  · obtain ⟨-, -, r0, -, hK, -⟩ := (B.frob k inferInstance).1 _ hQ
    obtain ⟨dv, -⟩ := hK K inferInstance h
    rw [← fd_eq B h _ hQ, rk.symm, Nat.mul_div_cancel' dv]
theorem reps_card {J : Type} [Fintype J] {x : J → AbsGaloisRat} (hx : Reps k K x) : (Gal K).relIndex (Gal k) = Fintype.card J := by
  let e := Fintype.equivFin J
  have : Reps k K (x ∘ e.symm) := ⟨fun i => hx.1 _, fun g hg => by
    obtain ⟨i, hi, u⟩ := hx.2 g hg
    exact ⟨e i, by simpa using hi, fun i' hi' => by
      have := u (e.symm i') hi'
      rw [← this]; simp⟩⟩
  exact AlmostEverywhereDual.reps_index this
theorem place_smul_eq₂ (u : AbsGaloisRat) (hu : u ∈ Gal K) (Q : Ideal Zb) (hQ : Q.IsMaximal) (hQ' : (u • Q).IsMaximal) :
    pl K (u • Q) hQ' = pl K Q hQ := IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul hu)
theorem frob_dec (B : Basic) (P : Ideal Zb) (hP : P.IsMaximal) (φ : AbsGaloisRat) (hf : DworkFamily.St.IsFrob k P φ) : φ • P = P := by
  obtain ⟨q1, qk, r0, -, -, mv, -⟩ := (B.frob k inferInstance).1 P hP
  have mo : Moves φ k k := by simpa using moves_inv φ⁻¹ (inv_mem hf.1)
  obtain ⟨hm, -⟩ := mv φ k mo
  have qpos : 0 < DworkFamily.St.qN k P := by rw [qk]; exact Nat.pow_pos (by omega)
  refine hm.eq_of_le hP.ne_top fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Ideal.mem_map_iff_of_surjective _ (MulSemiringAction.toRingEquiv _ _ φ).surjective |>.1 hy
  have e := hf.2 x
  have : φ • x = (φ • x - x ^ DworkFamily.St.qN k P) + x ^ DworkFamily.St.qN k P := by ring
  show φ • x ∈ P
  rw [this]; exact P.add_mem e (P.pow_mem_of_mem hx _ qpos)
theorem conj_mem_inertia₄ (g ι : AbsGaloisRat) (P : Ideal Zb) (hg : g • P = P) (hι : ι ∈ DworkFamily.St.Ine P) : g * ι * g⁻¹ ∈ DworkFamily.St.Ine P := by
  unfold DworkFamily.St.Ine at hι ⊢
  have hι' : ∀ x : Zb, ι • x - x ∈ P := hι
  show ∀ x : Zb, (g * ι * g⁻¹) • x - x ∈ P
  intro x
  have e : (g * ι * g⁻¹) • x - x = g • (ι • (g⁻¹ • x) - g⁻¹ • x) := by
    rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
  rw [e, ← hg]
  exact Ideal.smul_mem_pointwise_smul _ _ _ (hι' _)
theorem pow_inv_mul_pow_mem_Ine (Q : Ideal Zb) (a b : AbsGaloisRat) (ha : a • Q = Q) (hab : a⁻¹ * b ∈ DworkFamily.St.Ine Q) (n : ℕ) :
    (a ^ n)⁻¹ * b ^ n ∈ DworkFamily.St.Ine Q := by
  have ha' : a⁻¹ • Q = Q := by rw [inv_smul_eq_iff, ha]
  induction n with
  | zero => simp only [pow_zero, inv_one, one_mul]; exact one_mem _
  | succ n ih =>
    have e : (a ^ (n + 1))⁻¹ * b ^ (n + 1) = (a⁻¹ * ((a ^ n)⁻¹ * b ^ n) * a⁻¹⁻¹) * (a⁻¹ * b) := by group
    rw [e]; exact mul_mem (conj_mem_inertia₄ a⁻¹ _ Q ha' ih) hab
theorem frob_pow (B : Basic) (h : k ≤ K) (Q : Ideal Zb) (hQ : Q.IsMaximal)
    (gk : ∀ f, DworkFamily.St.IsFrob ⊥ Q f → DworkFamily.St.IsFrob k Q (f ^ resDeg k Q))
    (gK : DworkFamily.St.Ine Q ≤ Gal K ∧ ∀ f, DworkFamily.St.IsFrob ⊥ Q f → ∀ N : ℕ, f ^ N ∈ Gal K ↔ resDeg K Q ∣ N)
    (ψ : AbsGaloisRat) (hψ : DworkFamily.St.IsFrob k Q ψ) (n : ℕ) (hn : ψ ^ n ∈ Gal K) : resDeg K Q ∣ resDeg k Q * n := by
  obtain ⟨f, hf⟩ := ((B.frob ⊥ inferInstance).1 Q hQ).2.2.2.1
  obtain ⟨-, -, r0, -, hK, -⟩ := (B.frob k inferInstance).1 Q hQ
  have ha := gk f hf
  have d1 := (hK k inferInstance le_rfl).2 ψ _ hψ ha
  rw [Nat.div_self r0, pow_one] at d1
  have hi := gK.1 (pow_inv_mul_pow_mem_Ine Q _ ψ (frob_dec B Q hQ _ ha) d1 n)
  have : (f ^ resDeg k Q) ^ n ∈ Gal K := by
    have := mul_mem hn (inv_mem hi)
    simpa using this
  rw [← pow_mul] at this
  exact (gK.2 f hf _).1 this
theorem rk_conj (B : Basic) (P : Ideal Zb) (hP : P.IsMaximal) (g : AbsGaloisRat) (hg : g ∈ Gal k) :
    resDeg k (g⁻¹ • P) = resDeg k P := by
  obtain ⟨-, -, -, -, -, mv, -⟩ := (B.frob k inferInstance).1 P hP
  obtain ⟨hQ, qk, q0, -⟩ := mv g⁻¹ k (moves_inv g hg)
  unfold resDeg; rw [qk, q0]
theorem lower (B : Basic) (h : k ≤ K) (J : Type) [Fintype J] (x : J → AbsGaloisRat) (hx : Reps k K x) :
    AEv fun P => ∀ (hP : P.IsMaximal) (hQ : ∀ i, ((x i)⁻¹ • P).IsMaximal), ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP),
      AutomorphicTensorProduct.fd h w ≤ (Finset.univ.filter fun i => pl K _ (hQ i) = w).card := by
  obtain ⟨Ck, hk⟩ := ((B.frob K inferInstance).2.2 _ ((B.frob k inferInstance).2.1)).2
  obtain ⟨CK, hK⟩ := ((B.frob K inferInstance).2.2 _ ((B.frob K inferInstance).2.1)).2
  refine ⟨Ck ∪ CK, fun P hP o _ hQ w hw => ?_⟩
  choose ι hι _ using hx.2
  have hpl : ∀ (g : AbsGaloisRat) (hg : g ∈ Gal k) (hg' : (g⁻¹ • P).IsMaximal), pl K _ (hQ (ι g hg)) = pl K _ hg' := fun g hg hg' => by
    have hu := hι g hg
    have e : (x (ι g hg))⁻¹ • P = ((x (ι g hg))⁻¹ * g) • (g⁻¹ • P) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
    exact IsDedekindDomain.HeightOneSpectrum.ext (by
      show ((x (ι g hg))⁻¹ • P).under (𝓞 K) = (g⁻¹ • P).under (𝓞 K)
      rw [e]; exact LocalLanglandsCorrespondence.ml.under_smul hu)
  have := hP.isPrime
  have hQ'm : (WeilDeligneTheory.ptV K w).P.IsMaximal := (WeilDeligneTheory.ptV K w).max
  have plQ' : pl K _ hQ'm = w := LocalLanglandsCorrespondence.pg.place_point_of_placePoint w
  have eu : P.under (𝓞 k) = (WeilDeligneTheory.ptV K w).P.under (𝓞 k) :=
    (congrArg (·.asIdeal) ((under_place_eq_place h _ hQ'm).symm.trans ((congrArg (AutomorphicTensorProduct.und h) plQ').trans (BaseChangeAndInduction.mem_placesOver₆.1 hw)))).symm
  have := hQ'm.isPrime
  obtain ⟨s, hs, es⟩ := CharactersWithLocalConditions.trans_primes k P _ eu
  obtain ⟨φ, hφ⟩ := ((B.frob k inferInstance).1 P hP).2.2.2.1
  have hφP := frob_dec B P hP φ hφ
  have hpow : ∀ m : ℕ, (φ ^ m)⁻¹ • P = P := fun m => by
    rw [inv_smul_eq_iff]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, hφP]; exact ih
  have hg : ∀ m : ℕ, φ ^ m * s⁻¹ ∈ Gal k := fun m => mul_mem (pow_mem hφ.1 m) (inv_mem hs)
  have hgP : ∀ m : ℕ, (φ ^ m * s⁻¹)⁻¹ • P = (WeilDeligneTheory.ptV K w).P := fun m => by
    rw [mul_inv_rev, inv_inv, mul_smul, hpow m, es]
  have hQg : ∀ m : ℕ, ((φ ^ m * s⁻¹)⁻¹ • P).IsMaximal := fun m => by rw [hgP m]; exact hQ'm
  have inf : ∀ m : ℕ, ι _ (hg m) ∈ Finset.univ.filter fun i => pl K _ (hQ i) = w := fun m => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpl _ (hg m) (hQg m)).trans (Eq.trans ?_ plQ')⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (by
      show ((φ ^ m * s⁻¹)⁻¹ • P).under (𝓞 K) = (WeilDeligneTheory.ptV K w).P.under (𝓞 K)
      rw [hgP m])
  obtain ⟨-, -, -, -, -, mv, -⟩ := (B.frob k inferInstance).1 P hP
  have mo : Moves s k k := by simpa using moves_inv s⁻¹ (inv_mem hs)
  have hψ := (mv s k mo).2.2.2.1 φ hφ
  rw [← es] at hψ
  have gk := hk P hP (off_l o) s
  have gK := hK P hP (off_r o) s
  rw [← es] at gk gK
  obtain ⟨-, -, r0, -, hK', -⟩ := (B.frob k inferInstance).1 _ hQ'm
  have fdq := fd_eq B h _ hQ'm
  rw [plQ'] at fdq
  have rK : resDeg K (WeilDeligneTheory.ptV K w).P = resDeg k (WeilDeligneTheory.ptV K w).P * AutomorphicTensorProduct.fd h w := by
    rw [← fdq, Nat.mul_div_cancel' (hK' K inferInstance h).1]
  have key : ∀ a b : ℕ, a < b → b < AutomorphicTensorProduct.fd h w → ι _ (hg a) = ι _ (hg b) → False := fun a b hab hb e => by
    have h1 := hι _ (hg a)
    have h2 := hι _ (hg b)
    rw [e] at h1
    have h3 : (φ ^ a * s⁻¹)⁻¹ * (φ ^ b * s⁻¹) ∈ Gal K := by
      have := mul_mem (inv_mem h1) h2
      simpa [mul_assoc] using this
    have e3 : (φ ^ a * s⁻¹)⁻¹ * (φ ^ b * s⁻¹) = (s * φ * s⁻¹) ^ (b - a) := by
      have : φ ^ b = φ ^ a * φ ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
      rw [conj_pow, this]; group
    rw [e3] at h3
    have dv := frob_pow B h _ hQ'm (fun f hf => (gk.2 f hf).1) ⟨gK.1, fun f hf => (gK.2 f hf).2⟩ _ hψ (b - a) h3
    rw [rK] at dv
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left r0 dv)
    omega
  have inj : Set.InjOn (fun m : ℕ => ι _ (hg m)) (Finset.range (AutomorphicTensorProduct.fd h w) : Set ℕ) := by
    intro a ha b hb e
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with l | l | l
    · exact (key a b l hb e).elim
    · exact l
    · exact (key b a l ha e.symm).elim
  have := Finset.card_le_card_of_injOn (fun m : ℕ => ι _ (hg m)) (fun m _ => inf m) inj
  simpa using this
theorem count (B : Basic) (h : k ≤ K) (J : Type) [Fintype J] (x : J → AbsGaloisRat) (hx : Reps k K x) :
    AEv fun P => ∀ (hP : P.IsMaximal) (hQ : ∀ i, ((x i)⁻¹ • P).IsMaximal), ∀ w ∈ BaseChangeAndInduction.ov h (pl k P hP),
      (Finset.univ.filter fun i => pl K _ (hQ i) = w).card = AutomorphicTensorProduct.fd h w := by
  obtain ⟨C1, h1⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae h)
  obtain ⟨C2, h2⟩ := lower B h J x hx
  refine ⟨C1 ∪ C2, fun P hP o hP' hQ w hw => ?_⟩
  have hov : ∀ i, pl K _ (hQ i) ∈ BaseChangeAndInduction.ov h (pl k P hP) := fun i => by
    obtain ⟨hQ', m, -⟩ := at_conj B h P hP (x i) (hx.1 i)
    exact m
  have hl := h2 P hP (off_r o) hP hQ
  have tot : ∑ w ∈ BaseChangeAndInduction.ov h (pl k P hP), (Finset.univ.filter fun i => pl K _ (hQ i) = w).card = Fintype.card J := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => hov i)]; rfl
  have sf : ∑ w ∈ BaseChangeAndInduction.ov h (pl k P hP), AutomorphicTensorProduct.fd h w = Fintype.card J := by
    rw [AbelianSurfaceModularity.ModularSumsAndInduction.sum_fd h (h1 P hP (off_l o))]; exact reps_card hx
  exact ((Finset.sum_eq_sum_iff_of_le hl).1 (sf.trans tot.symm) w hw).symm
theorem coset_decomposition_by_places (B : Basic) : CosetDecompositionByPlaces := by
  intro k K _ _ h J _ x hx
  obtain ⟨C, hC⟩ := count B h J x hx
  refine ⟨C, fun P hP o _ => ?_⟩
  have d := fun i => at_conj (K := K) B h P hP (x i) (hx.1 i)
  choose hQ hov hr using d
  exact ⟨fun i => pl K _ (hQ i), fun i => ⟨hov i, hQ i, rfl, hr i⟩, hC P hP o hP hQ⟩
end InducedSatakePowerSums
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RegularReciprocity
namespace InductionInfinityType
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Gal)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem card_fib (h : k ≤ K) (τ : k →+* ℂ) :
    (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (AutomorphicRepresentationsGL.incl h) = τ).card = (Gal K).relIndex (Gal k) := by
  letI : Algebra k K := (AutomorphicRepresentationsGL.incl h).toAlgebra
  letI : Algebra k ℂ := τ.toAlgebra
  haveI : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  rw [show (Gal K).relIndex (Gal k) = (CharactersWithLocalConditions.Gal K).relIndex (CharactersWithLocalConditions.Gal k) from rfl, ← BaseChangeAndInduction.Q.finrank_eq h]
  rw [← AlgHom.card k K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }
def emb (K : Fld) (j : Qb →+* ℂ) (g : AbsGaloisRat) : K →+* ℂ := (j.comp (g : Qb →+* Qb)).comp (algebraMap K Qb)
theorem emb_mem (h : k ≤ K) (j : Qb →+* ℂ) {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    (emb K j g).comp (AutomorphicRepresentationsGL.incl h) = j.comp (algebraMap k Qb) := by
  ext a
  show j (g (a : Qb)) = j a
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a a.2]
theorem emb_inj {J : Type} {x : J → AbsGaloisRat} (hx : Reps k K x) (j : Qb →+* ℂ) :
    Function.Injective fun i => emb K j (x i) := by
  intro i i' e
  have hK : (x i)⁻¹ * x i' ∈ Gal K := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
    have e1 : j (x i y) = j (x i' y) := DFunLike.congr_fun e ⟨y, hy⟩
    have e2 : x i y = x i' y := j.injective e1
    show (x i)⁻¹ (x i' y) = y
    rw [← e2]; simp
  obtain ⟨i0, -, u⟩ := hx.2 (x i') (hx.1 i')
  rw [u i hK, u i' (by simp)]
theorem sum_reps {M : Type*} [AddCommMonoid M] (h : k ≤ K) {J : Type} [Fintype J] {x : J → AbsGaloisRat} (hx : Reps k K x)
    (j : Qb →+* ℂ) (f : (K →+* ℂ) → M) :
    ∑ i, f (emb K j (x i)) = ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (AutomorphicRepresentationsGL.incl h) = j.comp (algebraMap k Qb)), f φ' := by
  have inj := emb_inj hx j
  rw [← Finset.sum_image (s := Finset.univ) (g := fun i => emb K j (x i)) (fun a _ b _ hab => inj hab)]
  congr 1
  refine Finset.eq_of_subset_of_card_le (fun φ hφ => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hφ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, emb_mem h j (hx.1 i)⟩
  · rw [card_fib h, Finset.card_image_of_injective _ inj, Finset.card_univ, InducedSatakePowerSums.reps_card hx]
end InductionInfinityType
end RegularReciprocity
end
end
