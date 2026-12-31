import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.BoundedOscillation
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Local

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy

open Bridges

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {β : Place K → Fin n → ℂ}

theorem Bridges.log_norm_eul {α γ b : Fin n → ℂ} (hα : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms b) (hγ : AutomorphicRepresentationsGL.ms γ = AutomorphicRepresentationsGL.ms α⁻¹) (unit : ∀ i, ‖b i‖ = 1)
    {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    RankinSelbergTheory.eul α γ x ≠ 0 ∧ |Real.log ‖(RankinSelbergTheory.eul α γ x)⁻¹‖ - ‖∑ i, b i‖ ^ 2 * x| ≤ n * n * x ^ 2 := by
  have uα (i) : ‖α i‖ = 1 := let ⟨j, h⟩ := exists_eq_of_multiset_eq hα.symm i; h ▸ unit j
  have uγ (i) : ‖γ i‖ = 1 := by obtain ⟨j, h⟩ := exists_eq_of_multiset_eq hγ.symm i; simp [← h, uα]
  have sα : ∑ i, α i = ∑ i, b i := congrArg Multiset.sum hα
  have sγ : ∑ i, γ i = starRingEnd ℂ (∑ i, b i) := by
    rw [← sα, map_sum]
    exact (congrArg Multiset.sum hγ).trans (Finset.sum_congr rfl fun i _ => Complex.inv_eq_conj (uα i))
  let z (p : Fin n × Fin n) := α p.1 * γ p.2 * x
  have norm (p) : ‖z p‖ = x := by simp [z, uα, uγ, x0]
  have ne (p) : 1 - z p ≠ 0 := fun h => by have := norm p; rw [← sub_eq_zero.1 h, norm_one] at this; linarith
  have sum : ‖∑ i, b i‖ ^ 2 * x = ∑ p, (z p).re := by
    rw [← Complex.re_sum, ← Finset.sum_mul, Fintype.sum_prod_type, ← Finset.sum_mul_sum, sα, sγ, Complex.mul_conj']
    norm_cast
  rw [show RankinSelbergTheory.eul α γ x = ∏ p, (1 - z p) from (Fintype.prod_prod_type fun p => 1 - z p).symm]
  refine ⟨Finset.prod_ne_zero_iff.2 fun p _ => ne p, ?_⟩
  rw [← Finset.prod_inv_distrib, norm_prod, Real.log_prod fun p _ => by simpa using ne p, sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x ^ 2) fun p _ => ?_).trans (by simp))
  have : (1 - x)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  grw [← Complex.log_re, ← Complex.sub_re, Complex.abs_re_le_norm,
    Complex.norm_log_one_sub_inv_sub_self_le (by linarith [norm p]), norm, this]
  linarith

theorem IsCuspidal.hasDirichletMean (h : IsCuspidal β) (hn : 0 < n) (unit : ∀ᶠ v in cofinite, ∀ i, ‖β v i‖ = 1) :
    HasDirichletMean (fun v => ‖∑ i, β v i‖ ^ 2) 1 := by
  obtain ⟨π, α, hπ, sat⟩ := h.exists_cusp hn
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 (sat.and unit)).exists_finset
  have good (v) (hv : v ∉ S) := not_not.1 (mt (hS v).2 hv)
  have sat : RankinSelbergTheory.Sat π S α := fun v hv => (good v hv).1.1
  obtain ⟨γ, dual, hγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual sat
  obtain ⟨f, L, hf, -, euler, ne, eq⟩ := (RankinSelbergTheory.Main.part K n n π π.dual S α γ hn hn hπ (RankinSelbergTheory.EqualRankIntegral.dual_unit hπ) sat dual).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  let g (s : ℝ) := ∑ v ∈ S, ‖∑ i, β v i‖ ^ 2 * RamanujanSelberg.q v ^ (-s) + Real.log ‖f s‖
  have cont : ContinuousAt g 1 := (continuous_finsetSum _ fun v _ => continuous_const.mul
    (continuous_const.rpow continuous_neg fun _ => .inl (Hecke.q_pos v).ne')).continuousAt.add
      ((hf.continuous.comp Complex.continuous_ofReal).norm.continuousAt.log (norm_ne_zero_iff.2 (ne _ (by simp))))
  obtain ⟨C, hC⟩ : Summable fun v : {v // v ∉ S} => n * n * RamanujanSelberg.q v.1 ^ (-2 : ℝ) :=
    ((SymplecticTransfer.summable_residueCard_rpow_neg₂ one_lt_two).comp_injective Subtype.val_injective).mul_left _
  have key (s : ℝ) (hs : 1 < s) : |∑' v, ‖∑ i, β v i‖ ^ 2 * RamanujanSelberg.q v ^ (-s) - Real.log (s - 1)⁻¹ - g s| ≤ C := by
    have loc (v : {v // v ∉ S}) := log_norm_eul (good v v.2).1.2 (hγ v v.2) (good v v.2).2
      (Real.rpow_nonneg (Hecke.q_pos v.1).le (-s)) <| by
        refine (Real.rpow_le_rpow_of_exponent_le (Hecke.one_lt_q v.1).le (neg_le_neg hs.le)).trans ?_
        grw [Real.rpow_neg_one, ← Hecke.two_le_q, one_div]
    have e : f s = (s - 1 : ℝ) * L s := by simpa using eq s hs
    have L0 : ‖L s‖ ≠ 0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul (e ▸ ne s hs.le))
    have logs : HasSum (fun v : {v // v ∉ S} => Real.log ‖(RankinSelbergTheory.eul (α v) (γ v) (RamanujanSelberg.q v.1 ^ (-s) : ℝ))⁻¹‖) (Real.log ‖L s‖) := by
      refine ((Tendsto.norm (euler s hs)).log L0).congr fun t => ?_
      rw [← Real.log_prod fun v _ => by simpa using (loc v).1, ← norm_prod]
      simp only [Complex.ofReal_cpow (Hecke.q_pos _).le, Complex.ofReal_neg]
      rfl
    have small (v : {v // v ∉ S}) := (loc v).2.trans (mul_le_mul_of_nonneg_left (c := RamanujanSelberg.q v.1 ^ (-2 : ℝ)) (by
      rw [← Real.rpow_mul_natCast (Hecke.q_pos _).le]
      exact Real.rpow_le_rpow_of_exponent_le (Hecke.one_lt_q v.1).le (by push_cast; linarith)) (by positivity))
    obtain ⟨r, hr⟩ := hC.summable.of_norm_bounded (E := ℝ) small
    have main := logs.sub hr
    simp only [sub_sub_cancel] at main
    refine le_of_eq_of_le ?_ (hr.norm_le_of_bounded hC small)
    rw [((S.hasSum_compl_iff (f := fun v => ‖∑ i, β v i‖ ^ 2 * RamanujanSelberg.q v ^ (-s))).1 main).tsum_eq, Real.norm_eq_abs, ← abs_neg r]
    simp only [g, e, norm_mul, Complex.norm_of_nonneg (sub_pos.2 hs).le, Real.log_mul (sub_pos.2 hs).ne' L0, Real.log_inv]
    congr 1; ring
  have top : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp <| Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2
      ⟨tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ h => sub_pos.2 (Set.mem_Ioi.1 h)⟩
  have lim := ((tendsto_bdd_div_atTop_nhds_zero (eventually_mem_nhdsWithin.mono fun s hs => (abs_le.1 (key s hs)).1)
    (eventually_mem_nhdsWithin.mono fun s hs => (abs_le.1 (key s hs)).2) top).add
      ((cont.tendsto.mono_left nhdsWithin_le_nhds).div_atTop top)).add_const 1
  simp only [zero_add] at lim
  refine lim.congr' ((top.eventually_ne_atTop 0).mono fun s hs => ?_)
  simp only [← add_div, sub_add_cancel, div_add_one hs]

end FontaineMazurTheory.Automorphy
