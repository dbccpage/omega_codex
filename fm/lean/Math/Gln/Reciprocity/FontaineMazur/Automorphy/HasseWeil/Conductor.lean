import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.CuspForm
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.DualFunctionSupport
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape

open Complex Filter Topology
open scoped Classical ComplexConjugate

namespace FontaineMazurTheory.Automorphy.HasseWeil

open Completion Completion.Equations
open BaseChangeAndInduction (multisetGammaFactor ch nu)
open CyclicBaseChange.L (HasGammaExponent ordB gamF)
open AutomorphicTensorProduct (localComponentClass ψv)
open LocalHarmonicAnalysis.LinkedSegments (supp)

private theorem exists_order {x : WeilDeligneTheory.Pt} {ψ} (good : WeilDeligneTheory.GoodPsi x ψ) (zero : WeilDeligneTheory.nPsi x ψ = 0) {S} (h : BaseChangeAndInduction.AllCuspidal S) :
    ∃ f : ℤ, S.countP (fun a => ∃ z, ch (nu x z) = a) ≤ f ∧ HasGammaExponent x (multisetGammaFactor S {ch 1} ψ) f := by
  induction S using Multiset.induction with
  | empty => exact ⟨0, le_rfl, (ordB x 1 1 0 0).2.2.2.2.2.2⟩
  | cons a S ih =>
    obtain ⟨cusp, rest⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨f, le, order⟩ := ih rest
    obtain ⟨f', le', order'⟩ : ∃ f : ℤ, (if ∃ z, ch (nu x z) = a then 1 else 0 : ℕ) ≤ f ∧ HasGammaExponent x (multisetGammaFactor {a} {ch 1} ψ) f := by
      split_ifs with k
      · obtain ⟨z, rfl⟩ := k
        exact ⟨_, by simp [zero], CyclicBaseChange.L.CongruenceSubgroupTwists.gammaExponent_unramified BaseChangeAndInduction.g_all.1 ordB good z⟩
      obtain ⟨f, A, shape, -⟩ := gamF x ψ {a} {ch 1} good (BaseChangeAndInduction.GammaStabilityLargeConductor.allCuspidal_singleton cusp) (BaseChangeAndInduction.GammaStabilityLargeConductor.allCuspidal_singleton BaseChangeAndInduction.GammaStabilityLargeConductor.cu1)
      have := ((CyclicBaseChange.L.locC gamF ordB CyclicBaseChange.L.lvlN x ψ good).1 a 1 f cusp continuous_const ⟨A, by rwa [BaseChangeAndInduction.tw_one]⟩).1
      exact ⟨f, by simpa [CyclicBaseChange.L.cψ, zero] using this, A, shape⟩
    refine ⟨f' + f, by rw [Multiset.countP_cons]; omega, ?_⟩
    convert (ordB x _ _ _ _).2.1 order' order using 1
    funext s; simp [multisetGammaFactor]

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {v : Place E}

private theorem order_le {Y : Multiset ℂ} {c : ℂ} {k f : ℤ} (c0 : c ≠ 0) (ne : ∀ y ∈ Y, y ≠ 0) {g : ℂ → ℂ} (order : HasGammaExponent (WeilDeligneTheory.ptV E v) g f)
    (eq : ∀ s, g s = c * (SymplecticTransfer.qv v : ℂ) ^ (-(k * s)) * (Y.map (1 - · * (SymplecticTransfer.qv v : ℂ) ^ (-s))).prod /
      (Y.map (1 - conj · * (SymplecticTransfer.qv v : ℂ) ^ (-(1 - s)))).prod) : f ≤ k + Y.card := by
  by_contra! lt
  obtain ⟨d, rfl⟩ := Int.lt.dest lt
  obtain ⟨A, C, -, same⟩ := order
  have q0 := ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'
  have lim : Tendsto (fun s => (SymplecticTransfer.qv v : ℂ) ^ (-s)) (comap re atTop) (𝓝 0) := by
    simpa [residueCard_cpow, tendsto_exp_nhds_zero_iff] using (tendsto_comap (f := re)).const_mul_atTop (log_residueCard_pos v)
  have left : Tendsto (fun x => c * (Y.map fun y => (1 - y * x) / (x - conj y * (SymplecticTransfer.qv v : ℂ)⁻¹)).prod) (𝓝 0) _ :=
    (tendsto_multiset_prod Y fun y hy => ((tendsto_id.const_mul y).const_sub 1).div (tendsto_id.sub_const _) (by simp [ne y hy, q0])).const_mul c
  have right : Tendsto (fun x => C * x ^ d.succ * (A.map fun z => (1 - (SymplecticTransfer.qv v : ℂ) ^ z * x) / (1 - (SymplecticTransfer.qv v : ℂ) ^ (z + 1) * x)).prod) (𝓝 0) _ :=
    ((tendsto_id.pow _).const_mul C).mul (tendsto_multiset_prod A fun z _ =>
      ((tendsto_id.const_mul _).const_sub 1).div ((tendsto_id.const_mul _).const_sub 1) (by simp))
  refine absurd (tendsto_nhds_unique_of_frequently_eq (left.comp lim) (right.comp lim) ((atTop_basis.comap re).frequently_iff.2 fun R _ => ?_)) ?_
  · obtain ⟨s, e, far⟩ := (Eventually.and (p := fun s => g s = C * (SymplecticTransfer.qv v : ℂ) ^ (-((k + Y.card + d.succ : ℤ) * s)) * CyclicBaseChange.L.rat (WeilDeligneTheory.ptV E v) A s)
      (mem_of_superset (disjoint_principal_right.1 (mem_codiscrete.1 same (R + 1 : ℝ))) fun _ => not_not.1)
      (eventually_nhdsWithin_of_eventually_nhds ((continuous_re.tendsto (R + 1 : ℝ)).eventually_const_le (lt_add_one R)))).exists
    refine ⟨s, far, ?_⟩
    have x0 : (SymplecticTransfer.qv v : ℂ) ^ (-s) ≠ 0 := by simp [q0]
    have rat : CyclicBaseChange.L.rat (WeilDeligneTheory.ptV E v) A s = (A.map fun z =>
        (1 - (SymplecticTransfer.qv v : ℂ) ^ z * (SymplecticTransfer.qv v : ℂ) ^ (-s)) / (1 - (SymplecticTransfer.qv v : ℂ) ^ (z + 1) * (SymplecticTransfer.qv v : ℂ) ^ (-s))).prod := by
      simp only [← cpow_add _ _ q0, add_right_comm _ 1 (-s)]; rfl
    have dual (y : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ (-s) - y * (SymplecticTransfer.qv v : ℂ)⁻¹ = (SymplecticTransfer.qv v : ℂ) ^ (-s) * (1 - y * (SymplecticTransfer.qv v : ℂ) ^ (-(1 - s))) := by
      rw [mul_sub, mul_one, mul_left_comm, ← cpow_add _ _ q0, ← cpow_neg_one]; congr 3; ring
    rw [eq, ← mul_neg, ← mul_neg, cpow_int_mul, cpow_int_mul, zpow_add₀ x0, zpow_add₀ x0, zpow_natCast, zpow_natCast] at e
    simp only [Function.comp_apply, ← rat]
    simp only [dual, Multiset.prod_map_div, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rw [← mul_div_assoc, div_mul_eq_div_div_swap, div_eq_iff (pow_ne_zero _ x0)]
    exact mul_left_cancel₀ (zpow_ne_zero k x0) (by linear_combination e)
  · simp only [zero_pow d.succ_ne_zero, mul_zero, zero_mul]
    exact mul_ne_zero c0 (Multiset.prod_ne_zero fun mem => let ⟨y, hy, e⟩ := Multiset.mem_map.1 mem; by simp [ne y hy, q0] at e)

theorem exponent_nonneg (hn : 0 < n) (u : π.Unitary) (unramified : SymplecticTransfer.Unram v (ψv v)) (small : ∀ z ∈ inverseRoots π v, ‖z‖ ≤ 1) :
    0 ≤ exponent π v := by
  have roots := hasRoots_inverseRoots (π := π) hn v
  have ne : ∀ y ∈ inverseRoots π v, y ≠ 0 := Multiset.filter_eq_self.1 roots.map_roots.symm
  generalize inverseRoots π v = Y at *
  obtain ⟨Pd, c, c0, data⟩ := exists_factor v π (trivialForm E) hn one_pos
  obtain rfl := dual_eq_conj hn one_pos u BaseChangeAndInduction.Ar.one_unitary data
  obtain ⟨good, generic, psi, rank, -⟩ := BaseChangeAndInduction.Main.glob E n π v hn
  obtain ⟨good', generic', -⟩ := BaseChangeAndInduction.Main.glob E 1 (trivialForm E) v one_pos
  obtain ⟨formula, -, same⟩ := BaseChangeAndInduction.g_all.1 (WeilDeligneTheory.ptV E v) n 1 _ _ _ hn one_pos psi good good' generic generic'
  obtain ⟨f, le, order⟩ := exists_order (S := supp (localComponentClass π v)) psi (AutomorphicRepresentationsGL.Gl.addChar_conductor_eq_zero_of_unramified WeilDeligneTheory.psi' (WeilDeligneTheory.ptV E v) unramified) (BaseChangeAndInduction.allCuspidal_support (hn.trans_eq rank.symm))
  have trivial : supp (localComponentClass (trivialForm E) v) = {ch 1} := by
    rw [BaseChangeAndInduction.Ar.localClass_one₂, BaseChangeAndInduction.GammaStabilityLargeConductor.cu1.supp]
  have upper := order_le (k := exponent π v) c0 ne ((ordB _ _ _ _ 0).2.2.1 (EventuallyEq.symm same) (trivial ▸ order)) fun s => by
    have dual := (conj_eval_residueCard_cpow v (factor v π (trivialForm E)).1 (conj (1 - s))).symm.trans (congrArg conj (roots _))
    rw [conj_conj] at dual
    refine (formula _ _ _ data s).trans (congrArg₂ (c * _ * · / ·) (roots _) (dual.trans ?_))
    simp [map_multiset_prod, conj_cpow_ofReal (SymplecticTransfer.residueCard_pos₃ v)]
  choose! z hz using fun y hy => BaseChangeAndInduction.SupportCharacterSeparation.ex_s v (ne y hy)
  have lower : Y.map (fun y => ch (nu _ (z y))) ≤ (supp (localComponentClass π v)).filter fun a => ∃ z, ch (nu _ z) = a := by
    refine Multiset.le_filter.2 ⟨Multiset.le_iff_count.2 fun χ => ?_, Multiset.forall_mem_map_iff.2 fun _ _ => ⟨_, rfl⟩⟩
    by_cases! mem : χ ∉ Y.map fun y => ch (nu _ (z y))
    · simp only [Multiset.count_eq_zero_of_notMem mem, zero_le]
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 mem
    have re := (congrArg norm (hz y hy)).trans_le (small y hy)
    rw [residueCard_cpow, norm_exp, Real.exp_le_one_iff, re_ofReal_mul] at re
    rw [Multiset.count_map_eq_count (fun y => ch (nu (WeilDeligneTheory.ptV E v) (z y))) Y
      (fun a ha b hb e => (hz a ha).symm.trans ((BaseChangeAndInduction.CuspFormLocalComponents₂.qPow_eq_of_charClass_eq e).trans (hz b hb))) y hy]
    simpa only [hz y hy] using count_le_count_supp (z := z y) hn u roots (neg_nonpos.1 (nonpos_of_mul_nonpos_right re (log_residueCard_pos v)))
  have := Multiset.card_le_card lower
  rw [Multiset.card_map, ← Multiset.countP_eq_card_filter] at this
  omega

end FontaineMazurTheory.Automorphy.HasseWeil
