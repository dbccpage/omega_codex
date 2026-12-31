import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.SchurNondegeneratePairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PotentiallyIwahori
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SphericityStatement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open NumberField
open scoped Classical
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
noncomputable section
namespace EichlerShimuraIwahori.SphericalOfUnramifiedCharacter

theorem sph_of_const (S : SupercuspidalCorrespondenceExists) (x : Pt) {n : ℕ} (hn : 0 < n) (π : Cusp x.k (Fin n)) (α : ℂ) (hα : α ≠ 0)
    (e : ∀ g ∈ x.W, LocalLanglandsCorrespondence.wI x {cf π hn} g = n * α ^ (-deg x.k x.P g)) : (π.loc x.v).Sph := by
  have q1 := AutomorphicRepresentationsGL.Gl.one_lt_q x
  have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
  have q0 : (x.q : ℂ) ≠ 0 := by
    have : (x.q : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  set z : ℂ := -(Complex.log α / (Real.log x.q : ℂ)) with hz
  have hf : (x.q : ℂ) ^ (-z) = α := by
    rw [hz, neg_neg, Complex.cpow_def_of_ne_zero q0, ← Complex.natCast_log, mul_div_cancel₀ _ l, Complex.exp_log hα]
  set Y : Multiset ℂ := Multiset.replicate n z with hY
  have hW : LocalLanglandsCorrespondence.wI x {cf π hn} = (Y.map fun z => chQ x (nu x z)).sum := funext fun g => by
    rw [ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.sum_ap]
    by_cases hg : g ∈ x.W
    · rw [e g hg, hY, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, SolubleTowers.UnramifiedConstituents.character_normPow_eq_pow_neg_deg _ hg, hf]
    · rw [ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.wI_eq_zero_of_notMem₂ S x _ hg]
      exact (Multiset.sum_eq_zero fun c m => by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 m
        exact dif_neg hg).symm
  have sI : isobaricSupport {cf π hn} x.v = Y.map fun z => ch (nu x z) := by
    refine CMBaseChange.weilCharacter_injective LocalLanglandsCorrespondence.galA S (x := x) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds _ x.v) (fun a m => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      exact cuspidal_charClass (nu_cont z)
    · exact (ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.weilCharacter_eq_cuspidalSupport S x _).symm.trans (hW.trans (ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.weilCharacter_map_nu_eq_sum S x Y).symm)
  have sp : supp (localComponentClass π x.v) = Y.map fun z => ch (nu (ptV x.k x.v) z) := by
    rw [← support_singleton_eq_local_support (cf π hn) x.v, sI]
    exact (ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.map_character_nu_point_eq x Y).symm
  refine ((AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds x.k n π x.v hn).2.2.2.2.2.2.2.2.2.2.1 Y sp fun a ha b hb => ?_).1
  rw [Multiset.eq_of_mem_replicate ha, Multiset.eq_of_mem_replicate hb, sub_self]
  simp

end EichlerShimuraIwahori.SphericalOfUnramifiedCharacter
end
end
section
open NumberField
open scoped Classical
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
noncomputable section
namespace EichlerShimuraIwahori.WeilCharacterLocalLanglands

theorem weilCharacter_eq_rec_character (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) {n : ℕ}
    (hn : 0 < n) (P : Cusp k (Fin n)) (sc : AutomorphicRepresentationsGL.SC (P.loc v)) {s} (hs : IsSch (ptV k v) s) :
    LocalLanglandsCorrespondence.wI (ptV k v) {cf P hn} = WeilDeligneTheory.ch (s n (P.loc v)) := by
  have cu : Cu (localComponentClass P v) := ⟨n, P.loc v, sc, rfl⟩
  have e : isobaricSupport ({cf P hn} : Isob k) v = {localComponentClass P v} := by rw [support_singleton_eq_local_support, cu.supp]
  rw [ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.weilCharacter_eq_cuspidalSupport S (ptV k v)]
  show LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum (ptV k v) (isobaricSupport ({cf P hn} : Isob k) v) = _
  rw [e]
  simp only [LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_singleton, Multiset.sum_singleton]
  exact LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_cl_eq_ch S hs sc

end EichlerShimuraIwahori.WeilCharacterLocalLanglands
end
end
section
open NumberField
open scoped Classical Pointwise
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
noncomputable section
namespace EichlerShimuraIwahori.PotentiallyUnramifiedWeilCharacter

theorem loc_const (S : SupercuspidalCorrespondenceExists) (RT : LocalLanglandsCorrespondence.ReciprocityTransport) {k : Fld} [NumberField k] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k))
    {n : ℕ} (hn : 0 < n) (P : Cusp k (Fin n)) (sc : AutomorphicRepresentationsGL.SC (P.loc v)) :
    ∃ M0 : Fld, FiniteDimensional ℚ M0 ∧ ∀ M : Fld, M0 ≤ M → (∀ g h : G, h ∈ Gal M → g * h * g⁻¹ ∈ Gal M) →
      ∀ (K : Fld) [NumberField K], k ≤ K → ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), (PolarisedDeformation.pt k Q hQ).v = v →
        loc K Q ≤ Gal M → ∃ α : ℂ, α ≠ 0 ∧ ∀ g ∈ (PolarisedDeformation.pt K Q hQ).W,
          LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k Q hQ) {cf P hn} g = n * α ^ (-deg K Q g) := by
  obtain ⟨s, hs⟩ := S (ptV k v)
  obtain ⟨⟨M0, fM0, sm⟩, ir⟩ := hs.irr n (P.loc v) sc
  have hx := WeilCharacterLocalLanglands.weilCharacter_eq_rec_character S v hn P sc hs
  refine ⟨M0, fM0, fun M le nM K _ hle Q hQ hv lK => ?_⟩
  have cen := SchurInertiaCentral.central (ptV k v) (s n (P.loc v)) ir (fun g a b => sm g a (Gal_anti le b)) nM
  obtain ⟨ht, eP⟩ := WeilDeligneTheory.weil.mv (ptV k v) (PolarisedDeformation.pt k Q hQ) le_rfl (by rw [← hv]; rfl)
  generalize WeilDeligneTheory.mv (ptV k v) (PolarisedDeformation.pt k Q hQ) = t at ht eP
  subst hv
  have ho : Q.under (𝓞 k) = (PolarisedDeformation.pt k Q hQ).v.asIdeal := rfl
  have key : ∀ g ∈ WW k Q, g ∈ Gal M → t⁻¹ * g * t ∈ (ptV k (PolarisedDeformation.pt k Q hQ).v).W ∧ t⁻¹ * g * t ∈ Gal M ∧
      LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k Q hQ) {cf P hn} g = n * ScalarUnitCharacter.scal (s n (P.loc (PolarisedDeformation.pt k Q hQ).v)) hn (t⁻¹ * g * t) := by
    intro g hg hM
    obtain ⟨m, e⟩ := AutomorphyLifting.UnramifiedCharacterSupport₂.conj_mem_and_wI_eq S RT (ptV k (PolarisedDeformation.pt k Q hQ).v) ht Q eP hQ ho {cf P hn} hg
    have tM : t⁻¹ * g * t ∈ Gal M := by simpa using nM t⁻¹ g hM
    refine ⟨m, tM, ?_⟩
    have e' : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k Q hQ) {cf P hn} g = LocalLanglandsCorrespondence.wI (ptV k (PolarisedDeformation.pt k Q hQ).v) {cf P hn} (t⁻¹ * g * t) := e
    rw [e', hx, ScalarUnitCharacter.character_eq_dim_mul_scalar cen m tM]
  have hsub := (WeilDeligneTheory.weil.sub (PolarisedDeformation.pt k Q hQ) (PolarisedDeformation.pt K Q hQ) ⟨hle, rfl⟩).1
  have mem : ∀ g ∈ (PolarisedDeformation.pt K Q hQ).W, g ∈ WW k Q ∧ g ∈ Gal M := fun g hg =>
    ⟨(Subgroup.mem_inf.1 (hsub ▸ hg)).1, lK ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt K Q hQ)).2 hg)⟩
  have hΦ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K Q hQ)
  obtain ⟨Φm, Φd, -⟩ := hΦ
  have kΦ := key _ (mem _ Φm).1 (mem _ Φm).2
  obtain ⟨a1, a2, -⟩ := kΦ
  refine ⟨ScalarUnitCharacter.scal (s n (P.loc (PolarisedDeformation.pt k Q hQ).v)) hn (t⁻¹ * Phi K Q * t), ScalarUnitCharacter.scal_ne cen a1 a2, fun g hg => ?_⟩
  have kg := key g (mem g hg).1 (mem g hg).2
  obtain ⟨-, -, g3⟩ := kg
  refine g3.trans (congrArg _ ?_)
  have im : Phi K Q ^ deg K Q g * g ∈ (PolarisedDeformation.pt K Q hQ).W := mul_mem (zpow_mem Φm _) hg
  have hdeg : deg K Q (Phi K Q ^ deg K Q g * g) = 0 := by
    have e1 := congrArg Multiplicative.toAdd
      (map_mul (SchurInertiaCentral.weilDegreeHom (PolarisedDeformation.pt K Q hQ)) (⟨Phi K Q, Φm⟩ ^ deg K Q g) ⟨g, hg⟩)
    have e2 := congrArg Multiplicative.toAdd (map_zpow (SchurInertiaCentral.weilDegreeHom (PolarisedDeformation.pt K Q hQ)) ⟨Phi K Q, Φm⟩ (deg K Q g))
    simp only [SchurInertiaCentral.weilDegreeHom, MonoidHom.mk'_apply, toAdd_ofAdd, toAdd_mul, toAdd_zpow, smul_eq_mul] at e1 e2
    have e3 : deg K Q (Phi K Q ^ deg K Q g * g) = deg K Q (Phi K Q ^ deg K Q g) + deg K Q g := e1
    have e4 : deg K Q (Phi K Q ^ deg K Q g) = deg K Q g * deg K Q (Phi K Q) := e2
    have e5 : deg K Q (Phi K Q) = -1 := Φd
    rw [e3, e4, e5]; ring
  have iK : Phi K Q ^ deg K Q g * g ∈ LocalInertiaGroup K Q := ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt K Q hQ) _ im).1).1 hdeg
  have ik : Phi K Q ^ deg K Q g * g ∈ LocalInertiaGroup k Q :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 iK).1, Gal_anti hle (Subgroup.mem_inf.1 iK).2⟩
  have dk : deg k Q (Phi K Q ^ deg K Q g * g) = 0 := ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k Q hQ) _ (mem _ im).1).1).2 ik
  have ki := key _ (mem _ im).1 (mem _ im).2
  obtain ⟨i1, i2, -⟩ := ki
  have dx : deg k (ptV k (PolarisedDeformation.pt k Q hQ).v).P (t⁻¹ * (Phi K Q ^ deg K Q g * g) * t) = 0 := by
    have c := (WeilDeligneTheory.weil.conj (ptV k (PolarisedDeformation.pt k Q hQ).v) t (Phi K Q ^ deg K Q g * g) ht).2
    have eQ : Q = t • (ptV k (PolarisedDeformation.pt k Q hQ).v).P := eP
    rw [← eQ] at c
    exact c.symm.trans dk
  have iX := ((WeilDeligneTheory.weil.ker (ptV k (PolarisedDeformation.pt k Q hQ).v) _ i1).1).1 dx
  have l1 := ScalarUnitCharacter.scal_one_of (hn := hn) i1 (sm ⟨_, i1⟩ iX (Gal_anti le i2))
  have hc : (t⁻¹ * Phi K Q * t) ^ (-deg K Q g) = t⁻¹ * Phi K Q ^ (-deg K Q g) * t := by
    simpa using conj_zpow (a := t⁻¹) (b := Phi K Q) (i := -deg K Q g)
  have ge : t⁻¹ * g * t = (t⁻¹ * Phi K Q * t) ^ (-deg K Q g) * (t⁻¹ * (Phi K Q ^ deg K Q g * g) * t) := by
    rw [hc]; group
  rw [ge]
  refine (ScalarUnitCharacter.scal_mul cen (zpow_mem a1 _) i1 (zpow_mem a2 _) i2).trans ?_
  exact (congrArg₂ (· * ·) (ScalarUnitCharacter.scal_zpow cen a1 a2 _) l1).trans (mul_one _)

end EichlerShimuraIwahori.PotentiallyUnramifiedWeilCharacter
end
end
section
open NumberField
open scoped Classical Pointwise
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
noncomputable section
namespace EichlerShimuraIwahori.PlacesOverPFinite

def LocalConstancyField {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (P : Cusp k (Fin n))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)) (M0 : Fld) : Prop :=
  ∀ M : Fld, M0 ≤ M → (∀ g h : G, h ∈ Gal M → g * h * g⁻¹ ∈ Gal M) →
    ∀ (K : Fld) [NumberField K], k ≤ K → ∀ (Q : Ideal Zb) (hQ : Q.IsMaximal), (PolarisedDeformation.pt k Q hQ).v = v →
      loc K Q ≤ Gal M → ∃ α : ℂ, α ≠ 0 ∧ ∀ g ∈ (PolarisedDeformation.pt K Q hQ).W,
        LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt k Q hQ) {cf P hn} g = n * α ^ (-deg K Q g)

theorem pt_mem_placesOver {k : Fld} [NumberField k] {p : ℕ} {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) :
    (PolarisedDeformation.pt k Q hQ).v ∈ UnitaryTraceFormula.ovP k p := by
  show (p : 𝓞 k) ∈ Q.under (𝓞 k)
  rw [Ideal.under, Ideal.mem_comap, map_natCast]
  exact hp

theorem placesOver_finite {k : Fld} [NumberField k] (p : ℕ) (hp : p.Prime) : (UnitaryTraceFormula.ovP k p).Finite := by
  have h0 : Ideal.span {(p : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

end EichlerShimuraIwahori.PlacesOverPFinite

namespace EichlerShimuraIwahori
open PlacesOverPFinite in
theorem sphUp : EichlerShimuraIwahori.SphericalAfterBaseChange.SphUp := by
  intro k _ N p _ hN P un sc
  have S : SupercuspidalCorrespondenceExists := _root_.LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have fin : (UnitaryTraceFormula.ovP k p).Finite := placesOver_finite p Fact.out
  have H := PolarisedDeformation.kb4.ex_big fin.toFinset (fun v M => ∃ M0 : Fld, M0 ≤ M ∧ LocalConstancyField hN P v M0)
    (fun v M M' l ⟨M0, a, b⟩ => ⟨M0, a.trans l, b⟩) fun v hv => by
      have L := PotentiallyUnramifiedWeilCharacter.loc_const S _root_.LocalLanglandsCorrespondence.M.rt v hN P (sc v (fin.mem_toFinset.1 hv))
      obtain ⟨M0, fM0, hM0⟩ := L
      have C := PolarisedDeformation.kb.gal_closure M0
      obtain ⟨L, l, fL, gL⟩ := C
      exact ⟨L, fL, gL, M0, l, hM0⟩
  obtain ⟨N₀, fN₀, gN₀, hN₀⟩ := H
  refine ⟨N₀, fN₀, fun K _ hle π uπ rw Q hQ hp lK => ?_⟩
  have hv := pt_mem_placesOver (k := k) hQ hp
  obtain ⟨M0, le, Pr⟩ := hN₀ _ (fin.mem_toFinset.2 hv)
  have nrm : ∀ g h : G, h ∈ Gal N₀ → g * h * g⁻¹ ∈ Gal N₀ := fun g h hh => gN₀.2 g (PolarisedDeformation.kb4.mem_bot g) h hh
  obtain ⟨α, hα, he⟩ := Pr N₀ le nrm K hle Q hQ rfl lK
  refine ⟨hQ, SphericalOfUnramifiedCharacter.sph_of_const S (PolarisedDeformation.pt K Q hQ) hN π α hα fun g hg => ?_⟩
  refine (congrFun (rw Q hQ) g).trans ((restrictConjCharacter_of_mem hg).trans ?_)
  have e : (1 : G)⁻¹ * g * 1 = g := by group
  rw [e]
  exact he g hg

end EichlerShimuraIwahori
end
end
