import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Induction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AbelianDescent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.RegularAlgebraicCuspForm
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SignCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.TensorIrreducible
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.IntegralModelGeometric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.WeightGapEstimate
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.DeterminantTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Existence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.DualTateModulePairing
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.PolarisedForms
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CMCompositumTwist
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem cm_sup (B : Basic) {F E : Fld} (hF : Nice F) (hE : IsCMNumberField₂ E) : IsCMNumberField₂ (F ⊔ E) ∧ IsFiniteOverRat (F ⊔ E) ∧ Nice (F ⊔ E) := by
  have hfF := CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hF
  have hfE : IsFiniteOverRat E := CyclotomicIrreducibleReduction.finiteDimensional_of_niceC hE
  have hG := B.gal.1 F E
  have hfL : IsFiniteOverRat (F ⊔ E) := hG.2.2.1 hfF hfE
  have hGL : Gal (F ⊔ E) = Gal F ⊓ Gal E := hG.2.1
  obtain ⟨_, _, _, _, hall⟩ := B.cm
  have hNE : Nice E := ((hall E hfE).2.2.1.mp hE).1
  have hNL : Nice (F ⊔ E) := by
    refine (hall _ hfL).1.mpr fun c c' hc hc' => ?_
    rw [hGL]
    exact Subgroup.mem_inf.mpr ⟨(hall F hfF).1.mp hF c c' hc hc', (hall E hfE).1.mp hNE c c' hc hc'⟩
  have hCL : IsCMNumberField₂ (F ⊔ E) := by
    refine (hall _ hfL).2.2.1.mpr ⟨hNL, fun c hc h => ?_⟩
    rw [hGL] at h
    exact ((hall E hfE).2.2.1.mp hE).2 c hc (Subgroup.mem_inf.mp h).2
  exact ⟨hCL, hfL, hNL⟩


theorem trace_twRep {p n : ℕ} [Fact p.Prime] (θ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (g : AbsGaloisRat) :
    trc (twRep θ ρ) g = (θ g : Ql p) * trc ρ g := by
  simp only [trc, CyclotomicIrreducibleReduction.tw_val, Matrix.trace_smul, smul_eq_mul]

theorem character_map_mul_of_isRep {p : ℕ} [Fact p.Prime] {K : Fld} {θ : AbsGaloisRat → (Ql p)ˣ} (h : IsRep K (chRep θ)) {a b : AbsGaloisRat}
    (ha : a ∈ Gal K) (hb : b ∈ Gal K) : θ (a * b) = θ a * θ b := by
  have e := congrArg (fun X : GL (Fin 1) (Ql p) => X.val 0 0) (h.1 a ha b hb)
  simp [chRep] at e
  exact Units.ext e

theorem character_map_inv_of_isRep {p : ℕ} [Fact p.Prime] {K : Fld} {θ : AbsGaloisRat → (Ql p)ˣ} (h : IsRep K (chRep θ)) {g : AbsGaloisRat}
    (hg : g ∈ Gal K) : θ g⁻¹ = (θ g)⁻¹ := by
  have h1 : θ 1 = 1 := by
    have := character_map_mul_of_isRep h (one_mem _) (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← character_map_mul_of_isRep h hg ((Gal K).inv_mem hg), mul_inv_cancel, h1]

theorem twist (B : Basic) (H : Hodge) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K E : Fld} (hK : IsCMNumberField₂ K)
    (hfK : IsFiniteOverRat K) (hE : ImSplit p E) (hEK : E ≤ K) {ρ : Rep p n} (w w₀ : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter K η)
    (hpt : PolTr K ι w η ρ) :
    ∃ (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ), Geo .pcr K (fun j => {a j}) (chRep θ) ∧
      PolTr K ι w₀ (fun _ => 1) (twRep θ ρ) := by
  have hne : ∀ g, eps p g ≠ 0 := fun g => ((B.ab.2 p).2.2.2.1 g g).2
  have hem : ∀ g h, eps p (g * h) = eps p g * eps p h := fun g h => ((B.ab.2 p).2.2.2.1 g h).1
  let e : AbsGaloisRat → (Ql p)ˣ := fun g => Units.mk0 (eps p g) (hne g)
  have hemu : ∀ g h, e (g * h) = e g * e h := fun g h => Units.ext (by simp [e, hem])
  let ηp : AbsGaloisRat → (Ql p)ˣ := fun g => Units.map ι.symm.toRingHom.toMonoidHom (η g)
  have hηv : ∀ g, (ηp g : Ql p) = ι.symm (η g) := fun g => rfl
  let χ : AbsGaloisRat → (Ql p)ˣ := fun g => e g ^ (w - w₀) * (ηp g)⁻¹
  obtain ⟨N, hfN, hKN, hN1⟩ := hη.2.1
  have hχpcr : Geo .pcr K (fun _ => {-(w - w₀)}) (chRep χ) := by
    refine (H.twist p).2 K N (w - w₀) χ hfN hKN (fun g hg h hh => ?_) (fun g hg => ?_)
    · have h1 := hη.1 g (le_sup_left (a := Gal K) hg) h (le_sup_left (a := Gal K) hh)
      have h2 : ηp (g * h) = ηp g * ηp h := by simp only [ηp, h1, map_mul]
      simp only [χ, hemu, h2, mul_zpow, mul_inv]
      ac_rfl
    · simp [χ, ηp, hN1 g hg, e]
  have hχdR : Geo .dR K (fun _ => {-(w - w₀)}) (chRep χ) := (H.kind p 1 .pcr K _ (chRep χ) hfK).2 hχpcr
  have hmul : ∀ a ∈ GalP K, ∀ b ∈ GalP K, χ (a * b) = χ a * χ b := fun a ha b hb => by
    have h2 : ηp (a * b) = ηp a * ηp b := by simp only [ηp, hη.1 a ha b hb, map_mul]
    simp only [χ, hemu, h2, mul_zpow, mul_inv]
    ac_rfl
  have hcc : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ c = χ c' := fun c c' hc hc' => by
    have h1 : e c = e c' := Units.ext (by simp [e, B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc'])
    simp only [χ, h1, ηp, hη.2.2 c c' hc hc']
  obtain ⟨θ, a, hθ, hθc⟩ := H.thP p K E _ χ hK hE hEK hmul hcc hχdR
  refine ⟨θ, a, hθ, fun c hc g hg => ?_⟩
  have hcg := hpt c hc g hg
  have ht := congrArg (fun u : (Ql p)ˣ => (u : Ql p)) (hθc c hc g hg)
  simp only [χ, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, e, hηv] at ht
  rw [trace_twRep, trace_twRep, hcg, character_map_inv_of_isRep hθ.rep hg]
  have hθ0 : (θ g : Ql p) ≠ 0 := Units.ne_zero _
  have hη0 : ι.symm (η g : ℂ) ≠ 0 := by simp
  have hy : (θ (c * g * c) : Ql p) = (θ g : Ql p)⁻¹ * (eps p g ^ (w - w₀) * (ι.symm (η g : ℂ))⁻¹) := by
    rw [← ht]; field_simp
  rw [hy, zpow_sub₀ (hne g), zpow_neg, zpow_neg]
  simp only [Units.val_one, map_one, Units.val_inv_eq_inv_val]
  field_simp
  exact mul_div_mul_left _ _ (zpow_ne_zero w (hne g))

end NonPolarizableAndCovers.CMCompositumTwist
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.TwistedCuspForm
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem sumM_singleton (s : Multiset ℂ) (c : ℂ) : pairwiseSums s {c} = s.map (· + c) := by
  simp [pairwiseSums]

theorem mulM_single (s : Multiset ℂ) (z : ℂ) : mulM s {z} = s.map (· * z) := by
  simp [mulM, mul_comm]

variable {W : World}

theorem infinitesimalCharacter_of_character {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} {χ : W.C K} {w' : ℤ} {a : (Qb →+* Ql p) → ℤ}
    (h : WtI ι {χ} w' (fun j => {a j})) (j : Qb →+* ℂ) :
    isobaricInfinityType ({χ} : W.I K) j = {(w' : ℂ) / 2 - a (ι.symm.toRingHom.comp j)} := by
  have e := h (ι.symm.toRingHom.comp j)
  rw [AbelianExtensionDescent.emb_eq] at e
  rw [e]
  simp


theorem sgn_one' {K : Fld} (hfK : IsFiniteOverRat K) : IsConstantSignCharacter K fun _ => 1 :=
  ⟨fun a _ b _ => (mul_one 1).symm, ⟨K, hfK, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem tw_form (B : Basic) (H : Hodge) (L : W.Laws) (C : W.Calc) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld}
    (hK : Nice K) (s : W.C K) (w w₀ : ℤ) (σ : Rep p n) (hA : Alg {s} w) (hR : Reg {s}) (hσ : IsRep K σ)
    (hu : IsUnramifiedAlmostEverywhere K σ) (hm : FrobeniusSatakeMatch ι {s} w σ) (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ)
    (hθ : Geo .pcr K (fun j => {a j}) (chRep θ)) (hpt : PolTr K ι w₀ (fun _ => 1) (twRep θ σ)) :
    ∃ (T : W.I K) (χ : W.C K) (w' : ℤ), w₀ = w + w' ∧ IsSatakeTensor₂ {s} {χ} T ∧ FrobeniusSatakeMatch ι {χ} w' (chRep θ) ∧
      WtI ι {χ} w' (fun j => {a j}) ∧ FrobeniusSatakeMatch ι T w₀ (twRep θ σ) ∧ Alg T w₀ ∧ Reg T ∧ IsConjugateSelfDualTwist T (fun _ => 1) ∧
      ∀ j : Qb →+* ℂ, isobaricInfinityType T j = (isobaricInfinityType ({s} : W.I K) j).map (· + ((w' : ℂ) / 2 - a (ι.symm.toRingHom.comp j))) := by
  have hfK := AbelianExtensionDescent.finD_of_nice hK
  have hθdR : Geo .dR K (fun j => {a j}) (chRep θ) := (H.kind p 1 .pcr K _ (chRep θ) hfK).2 hθ
  obtain ⟨χ, w', hmχ, hwχ⟩ := L.char K hK p ι _ (chRep θ) hθdR
  have hAχ : Alg ({χ} : W.I K) w' := ExtensionStableClasses.algWt hwχ
  have hTχ : IsTemperedAlmostEverywhere₂ ({χ} : W.I K) := ExtensionStableClasses.tempered_of_algebraic₂ C hK hAχ
  obtain ⟨T, hT0⟩ := L.ten K hK {χ} {s} hTχ
  have hT : IsSatakeTensor₂ ({s} : W.I K) {χ} T := ((C.a K hK).2.1 {χ} {s} T T hT0).2.1
  have hmT : FrobeniusSatakeMatch ι T (w + w') (twRep θ σ) :=
    (((C.m K hK p ι n {s} w σ hσ hu).2 hm).2.2.2.2.2.1 {χ} T w' θ hθ.rep hθ.unr hmχ).1 hT
  have hinf : ∀ j, isobaricInfinityType T j = (isobaricInfinityType ({s} : W.I K) j).map (· + ((w' : ℂ) / 2 - a (ι.symm.toRingHom.comp j))) :=
    fun j => by rw [L.tensorInfinityType₂ K hK {s} {χ} T hT j, infinitesimalCharacter_of_character hwχ j, sumM_singleton]
  have hAT : Alg T (w + w') := fun j z hz => by
    rw [hinf j] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨m, hm'⟩ := hA j x hx
    refine ⟨m + a (ι.symm.toRingHom.comp j), ?_⟩
    rw [hm']; push_cast; ring
  have hRT : Reg T := fun j => by
    rw [hinf j]; exact (hR j).map (add_left_injective _)
  have hσ' := (B.ops p n K σ hfK hσ).2.2.1 θ hθ.rep
  have hrk : rank ({s} : W.I K) = n := ((C.m K hK p ι n {s} w σ hσ hu).2 hm).1
  have hn : 0 < n := by
    rw [← hrk, QuadraticCuspidalBaseChange.rank_single]; exact (L.bas K hK s).1
  obtain ⟨e, polarization_condition⟩ := ((C.m K hK p ι n T (w + w') (twRep θ σ) hσ'.1 (hσ'.2.2.2.2.2.2 hu hθ.unr)).2 hmT).2.2.2.2.2.2.2.2.2
    w₀ (fun _ => 1) (sgn_one' hfK) hn (ExtensionStableClasses.tempered_of_algebraic₂ C hK hAT) hpt
  subst e
  exact ⟨T, χ, w', rfl, hT, hmχ, hwχ, hmT, hAT, hRT, polarization_condition, hinf⟩

theorem tw_cusp (L : W.Laws) (C : W.Calc) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld} (hK : Nice K)
    (s χ : W.C K) (T : W.I K) (w' : ℤ) (θ : AbsGaloisRat → (Ql p)ˣ) (a : (Qb →+* Ql p) → ℤ) (hT : IsSatakeTensor₂ {s} {χ} T)
    (hmχ : FrobeniusSatakeMatch ι {χ} w' (chRep θ)) (hθr : IsRep K (chRep θ)) (hθu : IsUnramifiedAlmostEverywhere K (chRep θ))
    (hwχ : WtI ι {χ} w' (fun j => {a j})) : ∃ t : W.C K, T = {t} ∧ W.rk t = W.rk s := by
  have r1 : rank ({χ} : W.I K) = 1 := ((C.m K hK p ι 1 {χ} w' (chRep θ) hθr hθu).2 hmχ).1
  have rT : rank T = rank ({s} : W.I K) * rank ({χ} : W.I K) := ((C.a K hK).2.1 {s} {χ} T T hT).1
  rw [r1, mul_one, QuadraticCuspidalBaseChange.rank_single] at rT
  obtain ⟨D, hD, hDi⟩ := ((C.a K hK).1 {χ}).2.2.2.2.1
  have hAD : Alg D (-w') := fun j z hz => by
    rw [hDi j, infinitesimalCharacter_of_character hwχ j] at hz
    simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
    subst hz
    exact ⟨-a (ι.symm.toRingHom.comp j), by push_cast; ring⟩
  obtain ⟨T', hT'0⟩ := L.ten K hK D T (ExtensionStableClasses.tempered_of_algebraic₂ C hK hAD)
  have hT' : IsSatakeTensor₂ T D T' := ((C.a K hK).2.1 D T T' T hT'0).2.1
  have hip : ip T T = ip ({s} : W.I K) T' := ((C.a K hK).2.1 {s} {χ} T T hT).2.2 D T' hD hT'
  have hT's : T' = {s} := by
    refine L.smo K hK T' {s} ?_
    have c1 := ((C.a K hK).1 {χ}).1
    refine AbelianExtensionDescent.aev_mono_of_isMaximal (AbelianExtensionDescent.aev_and_of_aev (AbelianExtensionDescent.aev_and_of_aev hT (AbelianExtensionDescent.aev_and_of_aev hT' hD)) c1) fun P hP h => ?_
    obtain ⟨⟨e1, e2, e3⟩, -, hc, h0⟩ := h
    rw [r1] at hc
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc
    have z0 : z ≠ 0 := fun h => h0 (by rw [hz, h]; exact Multiset.mem_singleton_self _)
    rw [e2, e3, e1, hz, Multiset.map_singleton, mulM_single, mulM_single, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (satI ({s} : W.I K) P)]
    exact Multiset.map_congr rfl fun x _ => by simp [mul_assoc, mul_inv_cancel₀ z0]
  have hip1 : ip T T = 1 := by rw [hip, hT's, QuadraticCuspidalBaseChange.ip_singleton_eq_count]; simp
  have hT0 : T ≠ 0 := by
    intro h
    have := (L.bas K hK s).1
    rw [h] at rT
    simp [rank] at rT
    omega
  obtain ⟨t, ht⟩ := ((C.a K hK).1 T).2.2.1 hT0 hip1
  refine ⟨t, ht, ?_⟩
  rw [ht, QuadraticCuspidalBaseChange.rank_single] at rT
  exact rT

end NonPolarizableAndCovers.TwistedCuspForm
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace TrivialPolarisation
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb Off AbsGaloisRat)

theorem one_loc {k : Fld} [NumberField k] (v : Pl k) (u : (Fv k v)ˣ) : (AutomorphicRepresentationsGL.Hecke.one k).loc v u = 1 := by
  unfold AutomorphicRepresentationsGL.Hecke.loc
  exact (@Classical.epsilon_spec _ (fun c : (Fv k v)ˣ →* ℂˣ => ∀ x, c x = (AutomorphicRepresentationsGL.Hecke.one k).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x))
    ⟨1, fun x => rfl⟩ u).trans rfl

theorem conj_eq_dual_of_trivial_polarisation (B : Basic) {k : Fld} [NumberField k] [IsCMField k] (π : W0.C k) (hp : IsConjugateSelfDualTwist (W := W0) {π} (fun _ => 1)) :
    (RegularAlgebraicWeight.cf π).cj (IsCMField.complexConj k).toRingEquiv = (RegularAlgebraicWeight.cf π).dual := by
  obtain ⟨c, hc⟩ := B.cm.1
  have hcc : c⁻¹ = c := inv_eq_of_mul_eq_one_right (B.cm.2.1 c hc).1
  obtain ⟨B2, h2⟩ := hp c hc
  set ψ := AutomorphicRepresentationsGL.Hecke.one k
  suffices H : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B2 P → (fun w => ψ.Unr w ∧
      AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc (UnitaryLift.cP w)) = (AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc w)).map fun z => ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹)
      (WeilDeligneTheory.ptP k inferInstance P hP).v by
    have s1 := RegularAlgebraicWeight.unitaryCuspSphericalAE_holds k _ (RegularAlgebraicWeight.cf π) (RegularAlgebraicWeight.cuspForm_rank_pos π) (RegularAlgebraicWeight.cf_unitary π)
    have s2 := RegularAlgebraicWeight.conjPlace_injective.tendsto_cofinite.eventually s1
    have e := RegularAlgebraicWeight.csdTw k _ (RegularAlgebraicWeight.cf π) ψ (RegularAlgebraicWeight.cuspForm_rank_pos π) (RegularAlgebraicWeight.cf_unitary π) (fun x => by simp [ψ, AutomorphicRepresentationsGL.Hecke.one]) ?_
    · rw [e, AutomorphicRepresentationsGL.Cusp.tw_triv _ (fun x => rfl)]
    filter_upwards [s1, s2, RegularAlgebraicWeight.cof_of B2 (fun w => ψ.Unr w ∧
      AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc (UnitaryLift.cP w)) = (AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc w)).map fun z => ((ψ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) * z⁻¹) H]
      with w a b d using ⟨_, _, a, rfl, b, d.2, d.1, rfl⟩
  intro P hP hO
  obtain ⟨f, hf⟩ := ((B.frob k inferInstance).1 P hP).2.2.2.1
  refine ⟨fun u _ => one_loc _ u, ?_⟩
  have e1 := h2 P hP hO f hf
  have hs : ∀ Q : Ideal Zb, ∀ hQ : Q.IsMaximal, satI (W := W0) {π} Q = AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc (RegularAlgebraicWeight.plW k Q hQ)) :=
    fun Q hQ => by
      simp only [satI, Multiset.singleton_bind]
      show (if hQ : Q.IsMaximal then _ else 0) = _
      rw [dif_pos hQ]
      rfl
  have hm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb c)
  have hv : RegularAlgebraicWeight.plW k (c • P) hm = UnitaryLift.cP (RegularAlgebraicWeight.plW k P hP) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    have := RegularAlgebraicWeight.underC k c hc P (WeilDeligneTheory.ptP k inferInstance P hP).v rfl
    rw [hcc] at this
    exact this
  show AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc (UnitaryLift.cP (RegularAlgebraicWeight.plW k P hP))) = (AutomorphicTensorProduct.sat ((RegularAlgebraicWeight.cf π).loc (RegularAlgebraicWeight.plW k P hP))).map
    fun z => ((ψ.loc (RegularAlgebraicWeight.plW k P hP) (SymplecticTransfer.unif _) : ℂˣ) : ℂ) * z⁻¹
  rw [← hv, ← hs _ hm, e1, hs P hP, one_loc]


theorem bridge0 {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}
    (Q : Cusp K (Fin n)) (hm0 : 0 < n) (uQ : Q.Unitary) (ρ : DworkFamily.St.Rep p n)
    (hA : Alg (W := W0) {ofUnitaryCuspForm Q hm0 uQ} ((n : ℤ) - 1)) (hRg : Reg (W := W0) {ofUnitaryCuspForm Q hm0 uQ})
    (hρ : DworkFamily.St.IsRep K ρ) (hss : RegularReciprocity.St.IsSemisimpleOver K ρ) (hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ρ) (hm : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} ((n : ℤ) - 1) ρ) :
    ∃ (wt : (K →+* ℂ) → Fin n → ℤ) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)), Q.Wt wt ∧ IsAttachedAlmostEverywhere ι Q r ∧ RegularReciprocity.St.Iso K (AutomorphyLiftingStatement.gen r) ρ := by
  have hN : 2 * (0 : ℝ) = ((0 : ℤ) : ℝ) := by simp
  have hmt : FrobeniusSatakeMatch ι {ofUnitaryCuspForm Q hm0 uQ} ((n : ℤ) - 1 - 0) ρ := by rw [sub_zero]; exact hm
  obtain ⟨X, R, hX⟩ := DworkFamily.T.lat p n K inferInstance ρ hρ
  have att := NormFunctor.GaM.attached_twistAbsDet_of_conj ι hm0 uQ hN hρ hu hmt hX
  rw [Complex.ofReal_zero, AutomorphicRepresentationsGL.twAbs_zero] at att
  have ra : (Q.twAbs (((0 : ℤ) : ℂ) / 2)).IsRegularAlgebraic := by
    refine BaseChangeRegularAlgebraicTwist.twAbs_regularAlgebraic_of_distinct_integral n Q 0 fun τ => ?_
    obtain ⟨j, hj⟩ := BaseChangeRegularAlgebraicTwist.ext_emb τ
    have e1 : Q.inf τ = isobaricInfinityType ({ofUnitaryCuspForm Q hm0 uQ} : W0.I K) j := by
      rw [← hj, QuadraticCuspidalBaseChange.infI_singleton]; rfl
    rw [e1]
    refine ⟨hRg j, fun z hz => ?_⟩
    obtain ⟨m', hm'⟩ := hA j z hz
    refine ⟨-m', ?_⟩
    rw [hm']
    push_cast
    ring
  rw [Int.cast_zero, zero_div, AutomorphicRepresentationsGL.twAbs_zero] at ra
  obtain ⟨wt, hwt⟩ := ra
  have fr : ∀ᶠ u in cofinite, ∀ v : UnitarySimilitudeShimura.Over K u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial n u (AutomorphicTensorProduct.sat (Q.loc u))) := by
    obtain ⟨Bb, hB⟩ := att.2
    refine Filter.eventually_cofinite.2 ((BaseChangeRegularAlgebraicTwist.fin_off Bb).subset fun u hu => ?_)
    by_contra hS
    apply hu
    intro v
    obtain ⟨-, fr⟩ := hB v.P v.max (BaseChangeRegularAlgebraicTwist.off_of hS v)
    convert fr using 1
    have hv : (PolarisedDeformation.pt K v.P v.max).v = u := IsDedekindDomain.HeightOneSpectrum.ext v.ov.symm
    have hq : (SymplecticTransfer.qv u : ℂ) = (GaloisComparison.qq K v.P : ℂ) := by
      have h1 := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := K) v.P v.max
      rw [show (WeilDeligneTheory.ptP K inferInstance v.P v.max).v = u from hv] at h1
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) h1
      refine h2.trans ?_
      push_cast
      rfl
    have he : ((n : ℂ) - 1) / 2 = (((AutomorphyLifting.E.hf n : ℤ) : ℂ)) / 2 := by
      have hm1 : 1 ≤ n := hm0
      rw [AutomorphyLifting.E.hf, Nat.cast_sub hm1]
      push_cast
      ring
    rw [AutomorphyLifting.E.hp, UnitaryTraceFormula.NormalizedHeckePolynomial, hv, hq, he]
    exact Iff.rfl
  exact ⟨wt, R, hwt, ⟨att.1, NormFunctor.SemisimpleLiftConjugate.semisimple_integral_conj hss hX, fr⟩, ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩⟩

end TrivialPolarisation
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.DeRhamWeightExistence
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

variable {p N : ℕ} [Fact p.Prime]

theorem geo_deRham_hodgeTateWeights (H : Hodge) (hG : Glue) {k : Fld} [NumberField k] {r : AutomorphyLiftingStatement.Rep N (Ol p)} {ρ : DworkFamily.St.Rep p N}
    (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r) (hi : Iso k (gen r) ρ) (hu : IsUnramifiedAlmostEverywhere k ρ)
    (hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.D.dR N p k P r M) :
    Geo .dR k (WeightsAtEmbedding.hodgeTateWeights r) ρ := by
  have hur : IsUnramifiedAlmostEverywhere k (gen r) := by
    obtain ⟨X, hX⟩ := hi
    obtain ⟨Bu, hBu⟩ := hu
    refine ⟨Bu, fun P hP o g hg => ?_⟩
    have h1 := hBu P hP o g hg
    rw [hX g (Subgroup.mem_inf.1 hg).2] at h1
    calc gen r g = X⁻¹ * (X * gen r g * X⁻¹) * X := by group
      _ = 1 := by rw [h1]; group
  have g0 : Geo .dR k (WeightsAtEmbedding.hodgeTateWeights r) (gen r) := by
    refine ⟨RegularReciprocity.RegularAlgebraicWeight.rep_gen hr, hur, fun P hP hp => ⟨trivial, fun j hj => ?_⟩, fun j => ?_⟩
    · obtain ⟨M, hM⟩ := hb P hP hp
      obtain ⟨w, hw, e⟩ := ((hG p N k P r hP hp hr).1 M).1 hM j hj
      refine ⟨(hM.2 j hj).1, ?_⟩
      rw [WeightsAtEmbedding.hodgeTateWeights_eq hG hP hp hr hj hw, ← e]
      exact (hM.2 j hj).2
    · obtain ⟨P, hP, hp, hj⟩ := WeightsAtEmbedding.ind_ex' j
      obtain ⟨M, hM⟩ := hb P hP hp
      obtain ⟨w, hw, -⟩ := ((hG p N k P r hP hp hr).1 M).1 hM j hj
      rw [WeightsAtEmbedding.hodgeTateWeights_eq hG hP hp hr hj hw]
      simp
  exact H.iso p N .dR k _ (gen r) ρ inferInstance hi g0

theorem at_max {k : Fld} [NumberField k] {Q : Ideal Zb → Prop}
    (h : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → Q v.P) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : Q P := by
  obtain ⟨w, v, hw, e⟩ := IrreducibilityUnderConjugation.over_of_max (K := k) P hP hp
  exact e ▸ h w v hw

theorem hodgeTateWeights_ex (hG : Glue) {k : Fld} [NumberField k] {n : ℕ} {r : AutomorphyLiftingStatement.Rep (n + 1) (Ol p)} (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal k) r)
    (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    (hex : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ExD ι a P r) (j : Qb →+* Ql p) :
    WeightsAtEmbedding.hodgeTateWeights r j = Finset.univ.val.map (exW (a (emb ι k j))) := by
  obtain ⟨P, hP, hp, hj⟩ := WeightsAtEmbedding.ind_ex' j
  obtain ⟨w, hw, e⟩ := ((hG p (n + 1) k P r hP hp hr).1 _).1 (hex P hP hp) j hj
  rw [WeightsAtEmbedding.hodgeTateWeights_eq hG hP hp hr hj hw]
  exact e.symm

theorem map_neg_add_rhoB_eq_map_sub_exW {n : ℕ} (a : Fin (n + 1) → ℤ) : Finset.univ.val.map (fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) i)) =
    Finset.univ.val.map fun x => (n : ℂ) / 2 - (exW a x : ℂ) := by
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [AutomorphicRepresentationsGL.rhoB, exW]
  push_cast [Nat.cast_sub (Nat.le_of_lt_succ i.2)]
  ring

theorem wtI_of_weight {k : Fld} [NumberField k] {n : ℕ} (Q : Cusp k (Fin (n + 1))) (hm0 : 0 < n + 1) (uQ : Q.Unitary)
    (wt : (k →+* ℂ) → Fin (n + 1) → ℤ) (hwt : Q.Wt wt) (ι : Ql p ≃+* ℂ) :
    WtI (W := W0) ι {ofUnitaryCuspForm Q hm0 uQ} ((((n + 1 : ℕ) : ℤ)) - 1) (fun j => Finset.univ.val.map (exW (wt (emb ι k j)))) := by
  intro j
  rw [AbelianExtensionDescent.infI_singleton_of_system]
  show Q.inf (emb ι k j) = _
  rw [(hwt _).2, map_neg_add_rhoB_eq_map_sub_exW, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

end NonPolarizableAndCovers.DeRhamWeightExistence
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.ConjSelfDualGeometric
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

def DeRhamInput (ex : Prop) (K : Fld) [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (P : Cusp K (Fin (m + 1))) (a : (K →+* ℂ) → Fin (m + 1) → ℤ) (r : AutomorphyLiftingStatement.Rep (m + 1) (Ol p)), m + 1 = n →
    P.IsRegularAlgebraicConjSelfDual → P.Wt a → P.Unitary → IsAttachedAlmostEverywhere ι P r → ∀ (w : Pl K) (v : UnitarySimilitudeShimura.Over K w), w ∈ ovP K p →
      (ex → ExD ι a v.P r) ∧ ∃ M, PadicHodge.D.dR (m + 1) p K v.P r M

theorem exists_geo_deRham_of_conjSelfDual (ex : Prop) (B : Basic) (H : Hodge) (hG : Glue) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld}
    [NumberField K] [IsCMField K] (n : ℕ) (hD : DeRhamInput ex K p ι n) (t : W0.C K) (σ : DworkFamily.St.Rep p n) (hrk : W0.rk t = n)
    (hA : Alg {t} ((n : ℤ) - 1)) (hR : Reg {t}) (polarization_condition : IsConjugateSelfDualTwist {t} (fun _ => 1)) (hσ : DworkFamily.St.IsRep K σ) (hss : IsSemisimpleOver K σ)
    (hu : IsUnramifiedAlmostEverywhere K σ) (hm : FrobeniusSatakeMatch ι {t} ((n : ℤ) - 1) σ) :
    ∃ μ, Geo .dR K μ σ ∧ (ex → WtI ι {t} ((n : ℤ) - 1) μ) := by
  obtain ⟨fd, ⟨⟨m0, Q⟩, hm0, uQ⟩⟩ := t
  have e : m0 = n := hrk
  subst e
  obtain _ | m := m0
  · exact absurd hm0 (lt_irrefl 0)
  obtain ⟨wt, r, hwt, hat, hiso⟩ := TrivialPolarisation.bridge0 ι Q hm0 uQ σ hA hR hσ hss hu hm
  have hrac : Q.IsRegularAlgebraicConjSelfDual := ⟨⟨wt, hwt⟩, TrivialPolarisation.conj_eq_dual_of_trivial_polarisation B (ofUnitaryCuspForm Q hm0 uQ) polarization_condition⟩
  have hDQ := hD m Q wt r rfl hrac hwt uQ hat
  have hg := DeRhamWeightExistence.geo_deRham_hodgeTateWeights H hG hat.1 hiso hu (DeRhamWeightExistence.at_max fun w v hw => (hDQ w v hw).2)
  refine ⟨_, hg, fun hx => ?_⟩
  have e2 : WeightsAtEmbedding.hodgeTateWeights r = fun j => Finset.univ.val.map (exW (wt (emb ι K j))) :=
    funext (DeRhamWeightExistence.hodgeTateWeights_ex hG hat.1 ι wt (DeRhamWeightExistence.at_max fun w v hw => (hDQ w v hw).1 hx))
  rw [e2]
  exact DeRhamWeightExistence.wtI_of_weight Q hm0 uQ wt hwt ι

end NonPolarizableAndCovers.ConjSelfDualGeometric
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.PolarisedGeometric
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

def ConjSelfDualCase (ex : Prop) (K : Fld) (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) : Prop :=
  ∀ (t : W0.C K) (σ : Rep p n), W0.rk t = n → Alg {t} ((n : ℤ) - 1) → Reg {t} → IsConjugateSelfDualTwist {t} (fun _ => 1) → IsRep K σ →
    IsSemisimpleOver K σ → IsUnramifiedAlmostEverywhere K σ → FrobeniusSatakeMatch ι {t} ((n : ℤ) - 1) σ → ∃ μ, Geo .dR K μ σ ∧ (ex → WtI ι {t} ((n : ℤ) - 1) μ)

theorem conjSelfDualCase_of (ex : Prop) (B : Basic) (H : Hodge) (hG : Glue) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld}
    [NumberField K] [IsCMField K] (n : ℕ) (hD : ConjSelfDualGeometric.DeRhamInput ex K p ι n) : ConjSelfDualCase ex K p ι n :=
  fun t σ hrk hA hR polarization_condition hσ hss hu hm => ConjSelfDualGeometric.exists_geo_deRham_of_conjSelfDual ex B H hG ι n hD t σ hrk hA hR polarization_condition hσ hss hu hm

theorem symm_comp {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (j : Qb →+* Ql p) :
    ι.symm.toRingHom.comp (ι.toRingHom.comp j) = j := by
  ext x; simp

theorem pol_geo (ex : Prop) (B : Basic) (H : Hodge) (L : W0.Laws) (C : W0.Calc) {p n : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {K E : Fld} (hK : IsCMNumberField₂ K) (hE : ImSplit p E) (hEK : E ≤ K) (hC : ConjSelfDualCase ex K p ι n)
    (s : W0.C K) (w : ℤ) (σ : Rep p n) (hrk : W0.rk s = n) (hA : Alg {s} w) (hR : Reg {s}) (hP : IsPolarisedIf True {s})
    (hσ : IsRep K σ) (hss : IsSemisimpleOver K σ) (hu : IsUnramifiedAlmostEverywhere K σ) (hm : FrobeniusSatakeMatch ι {s} w σ) :
    ∃ μ, Geo .dR K μ σ ∧ (ex → WtI ι {s} w μ) := by
  have hfK : IsFiniteOverRat K := CyclotomicIrreducibleReduction.finiteDimensional_of_niceC hK
  have hKn : Nice K := by obtain ⟨i, c⟩ := hK; exact ⟨i, Or.inr c⟩
  obtain ⟨η, hη, hpf⟩ := hP trivial
  have hpt : PolTr K ι w η σ := RegularReciprocity.AlmostEverywhereUntwisting.polTr_of B C hKn hσ hm hη hpf
  obtain ⟨θ, a, hθ, hpt'⟩ := CMCompositumTwist.twist B H ι hK hfK hE hEK w ((n : ℤ) - 1) hη hpt
  obtain ⟨T, χ, w', hw0, hT, hmχ, hwχ, hmT, hAT, hRT, hpolT, hinf⟩ :=
    TwistedCuspForm.tw_form B H L C ι hKn s w ((n : ℤ) - 1) σ hA hR hσ hu hm θ a hθ hpt'
  obtain ⟨t, rfl, hrkt⟩ := TwistedCuspForm.tw_cusp L C ι hKn s χ T w' θ a hT hmχ hθ.rep hθ.unr hwχ
  have hσ' := (B.ops p n K σ hfK hσ).2.2.1 θ hθ.rep
  obtain ⟨μ', hg', hw'⟩ := hC t (twRep θ σ) (hrkt.trans hrk) hAT hRT hpolT hσ'.1 (hσ'.2.2.2.2.2.1 hss)
    (hσ'.2.2.2.2.2.2 hu hθ.unr) hmT
  have hθi : Geo .pcr K (fun j => {-a j}) (chRep fun g => (θ g)⁻¹) := by
    have h := H.dual p 1 .pcr K (fun j => {a j}) (chRep θ) (chRep fun g => (θ g)⁻¹) hfK (CyclotomicIrreducibleReduction.isDual_chRep_pointwise_inv (Gal K) θ) hθ
    simpa only [Multiset.map_singleton] using h
  have hg := (H.twist p).1 n .dR K μ' (fun j => -a j) (fun g => (θ g)⁻¹) (twRep θ σ) hfK hθi hg'
  rw [CyclotomicIrreducibleReduction.tw_cancel] at hg
  refine ⟨_, hg, fun hx j => ?_⟩
  have h1 := hinf (ι.toRingHom.comp j)
  rw [symm_comp] at h1
  have h3 : isobaricInfinityType ({s} : W0.I K) (ι.toRingHom.comp j) =
      (isobaricInfinityType ({t} : W0.I K) (ι.toRingHom.comp j)).map (· - ((w' : ℂ) / 2 - a j)) := by
    rw [h1, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (isobaricInfinityType ({s} : W0.I K) (ι.toRingHom.comp j))]
    exact Multiset.map_congr rfl fun x _ => by simp
  rw [h3, hw' hx j, Multiset.map_map, Multiset.map_map, hw0]
  exact Multiset.map_congr rfl fun m _ => by simp only [Function.comp_apply]; push_cast; ring

end NonPolarizableAndCovers.PolarisedGeometric
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.PolarisedDeRhamReduction
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem rank_sum {K : Fld} {r : ℕ} (s : Fin r → W0.C K) : rank (∑ i, ({s i} : W0.I K)) = ∑ i, W0.rk (s i) := by
  let φ : W0.I K →+ ℕ := { toFun := fun m => (m.map W0.rk).sum, map_zero' := by simp, map_add' := by simp }
  have h := map_sum φ (fun i => ({s i} : W0.I K)) Finset.univ
  show φ _ = _
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (Multiset.map W0.rk {s i}).sum = _
  simp

theorem infI_sum_singleton {K : Fld} {r : ℕ} (s : Fin r → W0.C K) (j : Qb →+* ℂ) :
    isobaricInfinityType (∑ i, ({s i} : W0.I K)) j = ∑ i, W0.inf (s i) j := by
  let φ : W0.I K →+ Multiset ℂ :=
    { toFun := (fun m => m.bind (fun π => W0.inf π j)), map_zero' := (Multiset.zero_bind _),
      map_add' := (fun a b => Multiset.add_bind a b _) }
  have h := map_sum φ (fun i => ({s i} : W0.I K)) Finset.univ
  show φ _ = _
  rw [h]
  simp [φ]


theorem polarisedFormDeRham_of_conjSelfDual (ex : Prop) (hR : WorldLaws W0)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K E : Fld) (n : ℕ), IsCMNumberField₂ K → ImSplit p E → E ≤ K → 0 < n →
      PolarisedGeometric.ConjSelfDualCase ex K p ι n) : PolarisedFormDeRham ex := by
  intro p _ F ι π w n ρ hF hrk hA hRg hP hρ hss hu hm
  obtain ⟨B, H, hPc, L, C⟩ := hR
  have hfF : IsFiniteOverRat F := CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hF
  obtain ⟨E, hE, -⟩ := B.quad p F Fact.out hfF
  obtain ⟨hKc, hfK, hKn⟩ := CMCompositumTwist.cm_sup B hF hE.1
  have hle : F ≤ F ⊔ E := le_sup_left
  obtain ⟨A, hbc⟩ := L.bc F (F ⊔ E) hF hKn hle {π}
  have hmA : FrobeniusSatakeMatch ι A w ρ := (((C.m F hF p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 (F ⊔ E) A hKn hle).1 hbc
  have hinfA : ∀ j, isobaricInfinityType A j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F (F ⊔ E) hF hKn hle {π} A hbc
  have hAA : Alg A w := fun j z hz => hA j z (by rw [← hinfA j]; exact hz)
  have hRA : Reg A := fun j => by rw [hinfA j]; exact hRg j
  have hres := (B.ops p n F ρ hfF hρ).2.2.2.2.2 (F ⊔ E) hfK hle
  have hρK : IsRep (F ⊔ E) ρ := hres.1
  have huK : IsUnramifiedAlmostEverywhere (F ⊔ E) ρ := hres.2.2.2.1 hu
  have hssK : IsSemisimpleOver (F ⊔ E) ρ := (B.bn p n F ρ hfF hρ).2.2.1 (F ⊔ E) hfK hle hss
  have hn : 0 < n := hrk ▸ (L.bas F hF π).1
  obtain ⟨η, hη, hpf⟩ := hP trivial
  have hptK : PolTr (F ⊔ E) ι w η ρ := ExtensionStableClasses.polTrUp (RegularReciprocity.AlmostEverywhereUntwisting.polTr_of B C hF hρ hm hη hpf) hle
  have hηK : IsConstantSignCharacter (F ⊔ E) η := AbelianExtensionDescent.sgn_mono B hfK hle hη
  have hpA : IsConjugateSelfDualTwist A η := (((C.m (F ⊔ E) hKn p ι n A w ρ hρK huK).2 hmA).2.2.2.2.2.2.2.2.2 w η hηK hn
    (ExtensionStableClasses.tempered_of_algebraic₂ C hKn hAA) hptK).2
  obtain ⟨⟨r, s, σ, hAs, -, hmem⟩, -⟩ :=
    RegularReciprocity.World.cusp W0 B H L C p ι True L.gal (F ⊔ E) A w hKn hAA hRA fun _ => ⟨η, hηK, hpA⟩
  subst hAs
  have hmemG : ∀ i, ∃ ν, Geo .dR (F ⊔ E) ν (σ i) ∧ (ex → WtI ι {s i} w ν) := fun i => by
    have hsi : s i ∈ ∑ i, ({s i} : W0.I (F ⊔ E)) :=
      Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
    obtain ⟨hpi, hri, hssi, hui, hmi⟩ := hmem i
    exact PolarisedGeometric.pol_geo ex B H L C ι hKc hE le_sup_right
      (hC p ι (F ⊔ E) E (W0.rk (s i)) hKc hE le_sup_right (L.bas (F ⊔ E) hKn (s i)).1)
      (s i) w (σ i) rfl (AbelianExtensionDescent.alg_mem hAA hsi) (AbelianExtensionDescent.reg_mem hRA hsi) hpi hri hssi hui hmi
  choose ν hν using hmemG
  have hd : ∑ i, W0.rk (s i) = n := (rank_sum s).symm.trans ((C.m (F ⊔ E) hKn p ι n _ w ρ hρK huK).2 hmA).1
  have hR' := TraceCharpolyIso.isRep_bsum hd σ fun i => (hmem i).2.1
  have hS := TraceCharpolyIso.isSum_bsum hd σ (Gal (F ⊔ E))
  obtain ⟨-, -, htr, hssb, -⟩ := (B.bn p n (F ⊔ E) (TraceCharpolyIso.repDirectSum₂ hd σ) hfK hR').2.2.2.2 (Fin r) _ σ hS
  have htrρ := (C.s (F ⊔ E) hKn p ι n w ρ (Fin r) (fun i => W0.rk (s i)) σ (fun i => {s i}) hρK huK
    (fun i => ⟨(hmem i).2.1, (hmem i).2.2.2.1, (hmem i).2.2.2.2⟩)).1 hmA
  have hiso := (B.bn p n (F ⊔ E) ρ hfK hρK).1 (TraceCharpolyIso.repDirectSum₂ hd σ) hR' hssK (hssb fun i => (hmem i).2.2.1)
    fun g hg => by rw [(htr g hg).1]; exact htrρ g hg
  have hsum := TraceCharpolyIso.sum_of_iso hiso hS
  have hgK := H.sum p n .dR (F ⊔ E) (Fin r) (fun i => W0.rk (s i)) ν ρ σ hfK hsum fun i => (hν i).1
  refine ⟨_, H.desc p n .dR F (F ⊔ E) _ ρ hfK hle hρ hgK, fun hx j => ?_⟩
  have hs := map_sum (Multiset.mapAddMonoidHom fun m : ℤ => (w : ℂ) / 2 - m) (fun i => ν i j) Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at hs
  rw [← hinfA, infI_sum_singleton, hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hν i).2 hx j
  rw [QuadraticCuspidalBaseChange.infI_singleton] at h
  exact h

end NonPolarizableAndCovers.PolarisedDeRhamReduction
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.ConjSelfDualRankOne
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem conjSelfDualCase_one (hRS : WorldLaws W0) (hG : Glue) (hOne : One) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K : Fld}
    (hK : IsCMNumberField₂ K) : PolarisedGeometric.ConjSelfDualCase False K p ι 1 := by
  intro t σ hrk hA hR polarization_condition hσ hss hu hm
  obtain ⟨B, H, hPc, L, C⟩ := id hRS
  have hfK : IsFiniteOverRat K := CyclotomicIrreducibleReduction.finiteDimensional_of_niceC hK
  have hKn : Nice K := by obtain ⟨i, c⟩ := hK; exact ⟨i, Or.inr c⟩
  obtain ⟨K₁, i1, i2, π', P, wt, r, hKK₁, hbc, hgood, -⟩ :=
    NonPolarizableAndCovers.regularAlgebraicBaseChange_false_of_laws hRS p K ι t ((1 : ℕ) - 1 : ℤ) 1 σ hK hrk hA hR (fun h => h.elim) hσ hss hu hm
  have hK₁n : Nice K₁ := ⟨i1, Or.inr i2⟩
  have hfK₁ : IsFiniteOverRat K₁ := CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hK₁n
  have unr : UnitaryLift.Unr K₁ := ((hgood.2.2.2 id).1 1 (by omega)).bs.1.1
  have hmK : FrobeniusSatakeMatch ι {π'} ((1 : ℕ) - 1 : ℤ) σ := (((C.m K hKn p ι 1 {t} _ σ hσ hu).2 hm).2.2.2.1 K₁ {π'} hK₁n hKK₁).1 hbc
  have hinf : ∀ j, isobaricInfinityType ({π'} : W0.I K₁) j = isobaricInfinityType ({t} : W0.I K) j := L.baseChangeInput K K₁ hKn hK₁n hKK₁ {t} {π'} hbc
  have hres := (B.ops p 1 K σ hfK hσ).2.2.2.2.2 K₁ hfK₁ hKK₁
  have hσ₁ : IsRep K₁ σ := hres.1
  have hu₁ : IsUnramifiedAlmostEverywhere K₁ σ := hres.2.2.2.1 hu
  have hss₁ : IsSemisimpleOver K₁ σ := (B.bn p 1 K σ hfK hσ).2.2.1 K₁ hfK₁ hKK₁ hss
  have hA₁ : Alg ({π'} : W0.I K₁) ((1 : ℕ) - 1 : ℤ) := fun j z hz => hA j z (by rw [← hinf j]; exact hz)
  have hR₁ : Reg ({π'} : W0.I K₁) := fun j => by rw [hinf j]; exact hR j
  have hrk₁ : W0.rk π' = 1 := by
    have := ((C.m K₁ hK₁n p ι 1 {π'} _ σ hσ₁ hu₁).2 hmK).1
    rwa [QuadraticCuspidalBaseChange.rank_single] at this
  have hpt : PolTr K₁ ι ((1 : ℕ) - 1 : ℤ) (fun _ => 1) σ :=
    ExtensionStableClasses.polTrUp (RegularReciprocity.AlmostEverywhereUntwisting.polTr_of B C hKn hσ hm (TwistedCuspForm.sgn_one' hfK) polarization_condition) hKK₁
  have hpol₁ : IsConjugateSelfDualTwist ({π'} : W0.I K₁) (fun _ => 1) := (((C.m K₁ hK₁n p ι 1 {π'} _ σ hσ₁ hu₁).2 hmK).2.2.2.2.2.2.2.2.2
    _ (fun _ => 1) (TwistedCuspForm.sgn_one' hfK₁) one_pos (ExtensionStableClasses.tempered_of_algebraic₂ C hK₁n hA₁) hpt).2
  have hD : ConjSelfDualGeometric.DeRhamInput False K₁ p ι 1 := by
    intro m Q a r' hm1 hrac hwt huQ hat w v hw
    obtain rfl : m = 0 := by omega
    exact ⟨fun h => h.elim, ⟨_, hOne K₁ p ι Q a r' unr ⟨huQ, hrac.2, hwt⟩ hat w v hw⟩⟩
  obtain ⟨μ, hg, -⟩ := ConjSelfDualGeometric.exists_geo_deRham_of_conjSelfDual False B H hG ι 1 hD π' σ hrk₁ hA₁ hR₁ hpol₁ hσ₁ hss₁ hu₁ hmK
  exact ⟨μ, H.desc p 1 .dR K K₁ μ σ hfK₁ hKK₁ hσ hg, fun h => h.elim⟩

end NonPolarizableAndCovers.ConjSelfDualRankOne
end
end
section
open scoped NumberField Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem polarisedDeRhamOfBox_holds : NonPolarizableAndCovers.PolarisedDeRhamOfBox := by
  intro hRS hG hOne hBox
  refine PolarisedDeRhamReduction.polarisedFormDeRham_of_conjSelfDual False hRS fun p _ ι K E n hK hE hEK hn => ?_
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact ConjSelfDualRankOne.conjSelfDualCase_one hRS hG hOne ι hK
  · obtain ⟨i1, i2⟩ := hK
    refine PolarisedGeometric.conjSelfDualCase_of False hRS.1 hRS.2.1 hG ι n fun m P a r hm hrac hwt hu hat w v hw => ?_
    obtain ⟨M, hM, -⟩ := hBox K p ι m P a r (by omega) hrac hwt hat w v hw
    exact ⟨fun h => h.elim, M, hM⟩

theorem polarisedDeRhamExact_holds : NonPolarizableAndCovers.PolarisedDeRhamExact := by
  intro hRS hG hGP
  refine PolarisedDeRhamReduction.polarisedFormDeRham_of_conjSelfDual True hRS fun p _ ι K E n hK hE hEK hn => ?_
  obtain ⟨i1, i2⟩ := hK
  refine PolarisedGeometric.conjSelfDualCase_of True hRS.1 hRS.2.1 hG ι n fun m P a r hm hrac hwt hu hat w v hw => ?_
  have h := hGP K p ι m P a r hrac hwt hat w v hw
  exact ⟨fun _ => h, _, h⟩

end NonPolarizableAndCovers
end
end
section

namespace DeRhamReciprocity.Top
open RegularReciprocity (W0)
theorem fil : FIL := F.fil_of_pZero FramedDeformation.pZero
theorem potentialAutomorphy_zero_potCrystalline : W0.PotentialAutomorphyPolarised .pcr := pa0 fil FramedDeformation.pZero
theorem potentialAutomorphy_s_of_lift_potCrystalline (gal : W0.GaloisRepOfForms False) (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory False False) : W0.PAs := potentialAutomorphy_symmetricType fil gal lift
theorem potentialAutomorphy_e_potCrystalline (gal : W0.GaloisRepOfForms False) (lift : AutomorphyLiftingStatement₂ potCrystallineLocalTheory False False) : W0.PAe .pcr := potentialAutomorphy_extension fil gal lift
theorem reciprocity_first_level : RegularReciprocity.St.L1 := RegularReciprocity.ReciprocityAssembly₂.l1 potentialAutomorphy_zero_potCrystalline
end DeRhamReciprocity.Top
end
section
namespace NonPolarizableAndCovers.Top
open RegularReciprocity RegularReciprocity.St
theorem geoPol : GeoPol := NonPolarizableAndCovers.geoPol DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline
theorem geoPol2 : GeoPol2 := NonPolarizableAndCovers.geoPol2 DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline
theorem geoCr (d : J.DsB True) (n : ℕ) (f : FontaineMazurBelowRank .pcr n) : GeometricInRank .pcr True n := NonPolarizableAndCovers.geoCr DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline d n f
theorem geometric_cm_potCrystalline_of_polarisedTwist (d : J.DsB True) (l3 : GaloisRepExistsAlmostEverywhere) (p1 : W0.PotentialAutomorphyAll .pcr) : W0.GeoC .pcr True := NonPolarizableAndCovers.geometric_of_potentialAutomorphy DeRhamReciprocity.Top.potentialAutomorphy_zero_potCrystalline d l3 p1
end NonPolarizableAndCovers.Top
end
section
namespace NonPolarizableAndCovers.Top
theorem polarisedFormDeRham_holds : PolarisedFormDeRham True := polarisedDeRhamExact_holds worldLaws_holds glue geoPol
end NonPolarizableAndCovers.Top
end
