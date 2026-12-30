import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

set_option backward.isDefEq.respectTransparency false
open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory.Loc
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv parameterEpsilon)
open AutomorphicTensorProduct (CF Isob satI SphI)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

theorem one_isLoc (x : Pt) : (Hecke.one x.k).cusp.IsLoc x.v (LocalCoefficients.chr x 1) := by
  refine ⟨BaseChangeAndInduction.good_chr continuous_const, LinearMap.toSpanSingleton ℂ _ 1, fun e => ?_, fun y => ?_, fun g y => ?_⟩
  · have : (1 : ℂ) • (1 : ℂ) = 0 := congrFun (DFunLike.congr_fun e (1 : ℂ)) 1
    simp at this
  · exact Submodule.mem_span_singleton.2 ⟨y, rfl⟩
  · funext h
    have e : (LocalCoefficients.chr x 1).π g y = y := one_smul ℂ y
    rw [e]; rfl
theorem one_iso (x : Pt) : IsIsomorphicRep (LocalCoefficients.chr x 1) ((Hecke.one x.k).cusp.loc x.v) := (LocalCoefficients.locF_holds _ _ _ x.v).2.2.1 _ (one_isLoc x)
theorem one_cl (x : Pt) : cl ((Hecke.one x.k).cusp.loc x.v) = BaseChangeAndInduction.ch (x := x) 1 := (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (one_iso x)).symm
theorem one_par (x : Pt) (R : IsRec x (rec' x)) : rec' x _ ((Hecke.one x.k).cusp.loc x.v) = {((locOf x).one, 0)} := by
  rw [← R.iso _ _ (Equiv.refl _) _ _ (one_isLoc x).1 ((one_iso x).imp fun _ he g y => he g y), R.gl1 1 continuous_const]
  refine GaloisRepresentationBasics.Z_ext fun t g hg => ?_
  rw [Z_one x t hg, Z_parQ LocalCoefficients.wlf x continuous_const t ⟨g, hg⟩]; rfl
theorem tensorParameter_one₃ {x : Pt} (φ : WeilDeligneTheory.Par x) : tenP φ {((locOf x).one, 0)} = φ := by
  rw [(LocalCoefficients.wlf.laws x).tensorComm₂]
  simp only [tenP, (LocalCoefficients.wlf.laws x).oneTensor, Multiset.singleton_bind, Multiset.map_singleton, zero_add]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)

theorem differentiable_multiset_prod {I : Type} (t : Multiset I) (F : I → ℂ → ℂ) (h : ∀ i, Differentiable ℂ (F i)) :
    Differentiable ℂ fun s => (t.map fun i => F i s).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (h a).mul ih
variable {x : Pt}
theorem L_diff (φ : WeilDeligneTheory.Par x) : Differentiable ℂ (ParameterLFactorInv φ) :=
  differentiable_multiset_prod φ (fun a s => (locOf x).Linv a.1 (s + a.2)) fun a => ((LocalCoefficients.wlf.laws x).L_diff a.1).1.comp (differentiable_id.add_const _)
theorem eps_diff (φ : WeilDeligneTheory.Par x) : Differentiable ℂ (epsPsi x (psi x) φ) :=
  differentiable_multiset_prod φ (fun a s => (locOf x).eps a.1 (s + a.2)) fun a => ((LocalCoefficients.wlf.laws x).eps_diff a.1).1.comp (differentiable_id.add_const _)
theorem L_ne (φ : WeilDeligneTheory.Par x) : ParameterLFactorInv φ ≠ 0 := fun e => by
  have m : IsMeromorphicNowhereLocallyZero (ParameterLFactorInv φ) := IsMeromorphicNowhereLocallyZero.mprod φ (F := fun a s => (locOf x).Linv a.1 (s + a.2)) fun a _ =>
    let ⟨d, _, h⟩ := (LocalCoefficients.wlf.laws x).L_diff a.1; (isMeromorphicNowhereLocallyZero_of_entire d h).shift _
  obtain ⟨z, hz⟩ := (isMeromorphicNowhereLocallyZero_iff.1 m 0).2.exists
  exact hz (congrFun e z)

theorem q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by
  have := (LocalCoefficients.wlf.weil.phi x).2.2.1
  exact Nat.cast_ne_zero.2 (by omega)
theorem L_unr {φ : WeilDeligneTheory.Par x} (u : SymmetricPowerDeduction.Loc.Unr φ) (s : ℂ) :
    ParameterLFactorInv φ s = ((SymmetricPowerDeduction.Loc.sat φ).map fun z => 1 - z * (x.q : ℂ) ^ (-s)).prod := by
  rw [ParameterLFactorInv, SymmetricPowerDeduction.Loc.sat, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  obtain ⟨h0, h1⟩ := u a m
  show (if IsUnramifiedIrreducible a.1.1 then 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + a.2 + (a.1.2 : ℂ) / 2)) else 1) =
    1 - a.1.1.1 (Phi x.k x.P) * ((x.q : ℝ) : ℂ) ^ (-(a.2 : ℂ)) * (x.q : ℂ) ^ (-s)
  rw [if_pos h1, h0, ofReal_natCast, mul_assoc, ← cpow_add _ _ (q_ne x)]
  congr 3; simp
theorem unr_dual {φ : WeilDeligneTheory.Par x} (u : SymmetricPowerDeduction.Loc.Unr φ) :
    SymmetricPowerDeduction.Loc.Unr (dualP φ) ∧ SymmetricPowerDeduction.Loc.sat (dualP φ) = (SymmetricPowerDeduction.Loc.sat φ).map (·⁻¹) := by
  refine ⟨fun b m => ?_, ?_⟩
  · obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
    exact ((LocalCoefficients.wlf.laws x).unr_dual _ (u a ma)).1
  · rw [SymmetricPowerDeduction.Loc.sat, SymmetricPowerDeduction.Loc.sat, dualP, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun a m => ?_
    simp only [Function.comp, ((LocalCoefficients.wlf.laws x).unr_dual _ (u a m)).2, mul_inv, ofReal_neg, cpow_neg]

theorem nu_val (z : ℂ) (a : x.Kˣ) : (nu x z a : ℂ) = ((x.q : ℂ) ^ z) ^ (-E.F.od a) := by
  rw [← cpow_int_mul, E.coe_normQuasicharacter]; simp
theorem nu_iff {z w : ℂ} : nu x z = nu x w ↔ (x.q : ℂ) ^ z = (x.q : ℂ) ^ w := by
  refine ⟨fun h => ?_, fun h => MonoidHom.ext fun a => Units.ext (by rw [nu_val, nu_val, h])⟩
  have e : (nu x z (SymplecticTransfer.unif x.v) : ℂ) = nu x w (SymplecticTransfer.unif x.v) := by rw [h]
  rw [nu_val, nu_val, show E.F.od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x] at e
  simpa using e
theorem per (S : Multiset (Cl x)) {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (e : x.q = p ^ f) : Per p fun s => FF S {BaseChangeAndInduction.ch 1} s := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have qp : ∀ s : ℂ, (x.q : ℂ) ^ s = ((p : ℂ) ^ s) ^ f := fun s => by
    rw [e, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  have l0 : (Real.log p : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have one : (p : ℂ) ^ (2 * Real.pi * I / Real.log p : ℂ) = 1 := by
    rw [cpow_def_of_ne_zero p0, ← natCast_log, mul_div_cancel₀ _ l0, exp_two_pi_mul_I]
  refine ⟨fun s => ?_, ?_⟩
  · have : nu x (s + 2 * Real.pi * I / Real.log p) = nu x s := nu_iff.2 (by rw [qp, qp, cpow_add _ _ p0, one, mul_one])
    simp only [FF, this]
  · have fin : ∀ a : Cl x, ∃ X : Finset ℂ, ∀ s, BaseChangeAndInduction.tw (nu x s) a = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (BaseChangeAndInduction.ch 1) → (p : ℂ) ^ s ∈ X := fun a => by
      by_cases h : ∃ s, BaseChangeAndInduction.tw (nu x s) a = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (BaseChangeAndInduction.ch 1)
      · obtain ⟨t, ht⟩ := h
        refine ⟨(Polynomial.nthRoots f ((x.q : ℂ) ^ t)).toFinset, fun s hs => ?_⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hf, ← qp]
        have c := BaseChangeAndInduction.tw_comm (nu x s) (nu x t) a
        rw [hs, ht, BaseChangeAndInduction.classDual_character, BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.twist_charClass] at c
        exact nu_iff.1 (mul_right_cancel (BaseChangeAndInduction.charClass_injective c))
      · exact ⟨∅, fun s hs => (h ⟨s, hs⟩).elim⟩
    choose X hX using fin
    refine ⟨S.toFinset.biUnion X, fun s hs => ?_⟩
    by_contra c
    refine hs (Nat.cast_eq_zero.2 (twistDualCount_eq_zero_iff.2 fun a m b m' h => c ?_))
    rw [Multiset.mem_singleton.1 m'] at h
    exact Finset.mem_biUnion.2 ⟨a, Multiset.mem_toFinset.2 m, hX a s h⟩

variable {k : Fld} [NumberField k]

theorem recF_one (π : CF k) (v : AutomorphicTensorProduct.Pl k) : finiteParameter (ptV k v) ({π} : Isob k) = rec' (ptV k v) _ (π.f.loc v) := Multiset.singleton_bind _ _
theorem one_place (K : CompatibilityPrerequisites) (π : CF k) (v : AutomorphicTensorProduct.Pl k) : ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) ((Hecke.one k).cusp.loc v) (psi (ptV k v)) P Pd ε ∧
    (∀ s, evq v P s = localLFactorInv {π} v s ∧ evq v Pd s = dualLFactorInv {π} v s ∧ ε s = localEpsilonFactor {π} v s) ∧
    MeromorphicEq (fun s => localEpsilonFactor {π} v s * (localLFactorInv {π} v s / dualLFactorInv {π} v (1 - s))) (multisetGammaFactor (supp (AutomorphicTensorProduct.localComponentClass π.f v)) {BaseChangeAndInduction.ch 1} (psi (ptV k v))) := by
  obtain ⟨g, e, G, -⟩ := K.inn.glob k _ π.f v π.2
  obtain ⟨g', e', -⟩ := K.inn.glob k _ (Hecke.one k).cusp v one_pos
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) _ _ (π.f.loc v) ((Hecke.one k).cusp.loc v) _ π.2 one_pos g g' G e e'
  have R := (LocalCoefficients.recs K.supercuspidalCorrespondence₅).1 (ptV k v)
  have h : ∀ s, evq v P s = localLFactorInv {π} v s ∧ evq v Pd s = dualLFactorInv {π} v s ∧ ε s = localEpsilonFactor {π} v s := fun s => by
    have h := R.pair _ _ _ _ _ P Pd ε π.2 one_pos g g' G e e' L s
    have o : rec' (ptV k v) _ ((Hecke.one k).cusp.loc v) = _ := one_par (ptV k v) R
    rw [o, tensorParameter_one₃] at h
    rw [localLFactorInv, dualLFactorInv, localEpsilonFactor, recF_one]
    exact h
  obtain ⟨a, -, c⟩ := BaseChangeAndInduction.gamLE (ptV k v) _ _ (π.f.loc v) ((Hecke.one k).cusp.loc v) _ π.2 one_pos G g g' e e'
  have o : cl (x := ptV k v) ((Hecke.one k).cusp.loc v) = BaseChangeAndInduction.ch 1 := one_cl (ptV k v)
  rw [o, (BaseChangeAndInduction.cuspidal_charClass continuous_const).supp] at c
  refine ⟨P, Pd, ε, L, h, (MeromorphicEq.of_eq fun s => ?_).trans c⟩
  rw [a P Pd ε L s, ← (h s).1, ← (h s).2.2, ← (h (1 - s)).2.1, mul_div_assoc]
  rfl
theorem prods (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : localLFactorInv A v s = (A.map fun π => localLFactorInv {π} v s).prod ∧
    dualLFactorInv A v s = (A.map fun π => dualLFactorInv {π} v s).prod ∧ localEpsilonFactor A v s = (A.map fun π => localEpsilonFactor {π} v s).prod := by
  simp only [localLFactorInv, dualLFactorInv, localEpsilonFactor, finiteParameter, ParameterLFactorInv, dualP, epsPsi, Multiset.singleton_bind, Multiset.map_bind, Multiset.prod_bind]
  exact ⟨rfl, rfl, rfl⟩
theorem gam_eq (K : CompatibilityPrerequisites) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) :
    MeromorphicEq (fun s => localEpsilonFactor A v s * (localLFactorInv A v s / dualLFactorInv A v (1 - s))) (multisetGammaFactor (AutomorphicTensorProduct.isobaricSupport A v) {BaseChangeAndInduction.ch 1} (psi (ptV k v))) := by
  have e : multisetGammaFactor (AutomorphicTensorProduct.isobaricSupport A v) {BaseChangeAndInduction.ch 1} (psi (ptV k v)) = _ := multisetGamma_sum_left A fun π => supp (AutomorphicTensorProduct.localComponentClass π.f v)
  rw [e]
  refine (MeromorphicEq.of_eq fun s => ?_).trans (MeromorphicEq.mprod A fun π _ => let ⟨_, _, _, _, _, h⟩ := one_place K π v; h)
  rw [(prods A v s).1, (prods A v s).2.2, (prods A v (1 - s)).2.1, Multiset.prod_map_mul, Multiset.prod_map_div]
theorem unr (K : CompatibilityPrerequisites) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl k} (h : SphI A v) :
    SymmetricPowerDeduction.Loc.Unr (finiteParameter (ptV k v) A) ∧ SymmetricPowerDeduction.Loc.sat (finiteParameter (ptV k v) A) = satI A v := by
  refine ⟨fun a m => ?_, ?_⟩
  · obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
    exact (K.parU k ⟨π.1, π.2, u π mπ⟩ v).1.1 (h π mπ) a m
  · rw [SymmetricPowerDeduction.Loc.sat, finiteParameter, Multiset.map_bind]
    exact Multiset.bind_congr fun π mπ => (K.parU k ⟨π.1, π.2, u π mπ⟩ v).2 (h π mπ)
theorem sph_ae (K : CompatibilityPrerequisites) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  rcases isEmpty_or_nonempty (AutomorphicTensorProduct.Pl k) with _ | ⟨⟨w⟩⟩
  · exact .of_forall fun v => isEmptyElim v
  · exact ((eventually_all_finset A.toFinset).2 fun π _ => (K.inn.glob k _ π.f w π.2).2.2.2.2.2.2.2.2.2.2.2.2).mono
      fun v h π m => h π (Multiset.mem_toFinset.2 m)
theorem sph (K : CompatibilityPrerequisites) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl k} (hq : RamanujanSelberg.q v = (ptV k v).q) (h : SphI A v) : 0 ∉ satI A v ∧
    ∀ s, localLFactorInv A v s = euler (RamanujanSelberg.q v) ((satI A v).map fun z => (z, 0)) s ∧ dualLFactorInv A v s = conj (localLFactorInv A v (conj s)) := by
  obtain ⟨U, S⟩ := unr K u h
  refine ⟨fun m => ?_, fun s => ⟨?_, ?_⟩⟩
  · obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨-, Z, e, -⟩ := (K.inn.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (h π mπ)
    rw [e] at m
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 m
    exact (SymplecticTransfer.residueCard_pos₃ v).ne' (ofReal_eq_zero.1 ((cpow_eq_zero_iff _ _).1 hz).1)
  · rw [localLFactorInv, L_unr U, S, euler, hq, Multiset.map_map]
    simp
  · have c : (satI A v).map (·⁻¹) = (satI A v).map (starRingEnd ℂ) := by
      rw [satI, Multiset.map_bind, Multiset.map_bind]
      exact Multiset.bind_congr fun π mπ => ((K.inn.exp k _ π.f v π.2 (u π mπ)).1 (h π mπ)).2.symm
    rw [dualLFactorInv, localLFactorInv, L_unr (unr_dual U).1, (unr_dual U).2, L_unr U, S, c, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    have a : ((ptV k v).q : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
    simp only [Function.comp, map_sub, map_one, map_mul]
    rw [← map_neg, cpow_conj _ _ a, conj_conj, conj_natCast]

end LocalLanglandsTheory.Loc

open LocalLanglandsTheory.Loc WeilDeligneTheory BaseChangeAndInduction in
theorem LocalLanglandsTheory.s_local : LocalLanglandsTheory.St_local := fun C B K k _ => by
  refine ⟨fun π => ?_, fun A u => ⟨?_, fun v => ?_⟩⟩
  · choose P Pd ε L h _ using one_place K π
    exact ⟨P, Pd, ε, L, h⟩
  · filter_upwards [sph_ae K A, LocalCoefficients.wlf.psi.ae k] with v h n
    exact ⟨funext fun s => LocalCoefficients.wlf.eps.unr _ _ _ s (LocalCoefficients.wlf.psi.std _).2 n (unr K u h).1, h⟩
  have hq : RamanujanSelberg.q v = (ptV k v).q := AutomorphicRepresentationsGL.Lc.q_eq (ptV k v)
  have cu : AllCuspidal (AutomorphicTensorProduct.isobaricSupport A v) := fun a m => by
    obtain ⟨π, -, m⟩ := Multiset.mem_bind.1 m
    exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [(K.inn.glob k _ π.f v π.2).2.2.2.1]; exact π.2) a m
  have c1 : AllCuspidal ({BaseChangeAndInduction.ch 1} : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl (ptV k v))) := fun a m => Multiset.mem_singleton.1 m ▸ BaseChangeAndInduction.cuspidal_charClass continuous_const
  obtain ⟨d, b, -⟩ := BaseChangeAndInduction.divLoc (ptV k v) _ _ _ (LocalCoefficients.wlf.psi.std _).2 cu c1
  have e := gam_eq K A v
  refine ⟨⟨L_diff _, L_diff _, eps_diff _, L_ne _, L_ne _⟩, ⟨((meromorphic_gamM_of_cuspidal (LocalCoefficients.wlf.psi.std _).2 cu c1).congr e.symm).1, fun s => (e.order s).trans (d s)⟩, b,
    fun p f hp hf h => per _ hp hf ?_, sph K u hq⟩
  rw [hq] at h
  exact_mod_cast h
