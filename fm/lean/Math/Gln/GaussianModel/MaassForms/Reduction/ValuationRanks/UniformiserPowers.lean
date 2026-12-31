import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.ElementaryDivisors
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.GeneralPlace
import Gln.GaussianModel.MaassForms.AdicConstants.Chart
import Gln.GaussianModel.Foundations.Theta.Rational

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Remote NumberField IsDedekindDomain
open Adic (Scalars Admissible SizeLe HasSize)
noncomputable section

variable (p : Nat.Primes) {τ : Scale}

def spot : Spot ℚ := some (GaussianFoundations.Theta.ratPrimes p).1

def sizes : Spot ℚ →₀ ℝ := .single none 1 - .single (spot p) 1

theorem abs_zpow (w : Spot ℚ) (k : ℤ) : w.abs ((p : ℚ) ^ k) = Real.exp (sizes p w * (k * Real.log p)) := by
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have exp : Real.exp (k * Real.log p) = (p : ℝ) ^ k := by rw [← Real.log_zpow, Real.exp_log (by positivity)]
  have mem : (p.1 : 𝓞 ℚ) ∈ (GaussianFoundations.Theta.ratPrimes p).1.asIdeal := GaussianFoundations.Theta.pnorm_ratPrimes p ▸ Ideal.absNorm_mem _
  have span {q : HeightOneSpectrum (𝓞 ℚ)} (m : (p.1 : 𝓞 ℚ) ∈ q.asIdeal) : q.asIdeal = .span {(p.1 : 𝓞 ℚ)} :=
    (((Ideal.isPrime_of_irreducible_absNorm (by rw [Ideal.absNorm_span_natCast]; simpa [RingOfIntegers.rank] using p.2.prime.irreducible)).isMaximal
      (by simp [p.2.ne_zero])).eq_of_le q.isPrime.ne_top (by simpa)).symm
  obtain _ | q := w
  · rw [Spot.abs, house_eq_sup']; simp [sizes, spot, exp]
  rw [Spot.abs, map_zpow₀]
  obtain rfl | n := eq_or_ne q (GaussianFoundations.Theta.ratPrimes p).1
  · rw [NumberField.HeightOneSpectrum.adicAbv_def, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton _ (by simp [p.2.ne_zero]) (span mem), WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [sizes, spot, Real.exp_neg, exp, show Ideal.absNorm _ = _ from GaussianFoundations.Theta.pnorm_ratPrimes p, WithZero.toAdd_unzero_eq_log]
  · rw [show NumberField.HeightOneSpectrum.adicAbv ℚ q p = 1 from
      (q.adicAbv_coe_eq_one_iff _ (p.1 : 𝓞 ℚ)).2 fun m => n (HeightOneSpectrum.ext ((span m).trans (span mem).symm))]
    simp [sizes, spot, n]

variable (τ) in
def Exponent (k : τ → ℤ) (s : ℝ) : Prop := Tendsto (fun i => k i * Real.log p / τ.N i) τ.𝒰 (𝓝 s)

def power (k : τ → ℤ) (i : τ) : Matrix Unit Unit ℚ := .of fun _ _ => (p : ℚ) ^ k i

theorem exponent_floor (s) : Exponent p τ (fun i => ⌊s * τ.N i / Real.log p⌋) s := by
  have l : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
  refine tendsto_const_nhds.congr_dist (squeeze_zero' (by simp) ((τ.tendsto_N.eventually_gt_atTop 0).mono fun i n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log p)).comp τ.tendsto_N))
  replace n : (0 : ℝ) < τ.N i := mod_cast n
  rw [Real.dist_eq, sub_div' n.ne', abs_of_nonneg (div_nonneg (Int.sub_floor_div_mul_nonneg _ l) n.le)]
  exact div_le_div_of_nonneg_right (Int.sub_floor_div_mul_lt _ l).le n.le

namespace Exponent
variable {p} {k j : τ → ℤ} {s t : ℝ} (h : Exponent p τ k s) (h' : Exponent p τ j t) {L : Lin} [World L] (𝓦 : Wide τ ℚ L)
include h

include h' in
theorem add : Exponent p τ (k + j) (s + t) := by simpa [Exponent, add_mul, add_div] using Tendsto.add h h'
theorem neg : Exponent p τ (-k) (-s) := by simpa [Exponent, neg_div] using Tendsto.neg h

theorem sizeLe : SizeLe (power p k) (s • sizes p) := fun w c l => by
  filter_upwards [(h.mul_const (sizes p w)).eventually_lt_const l, τ.tendsto_N.eventually_gt_atTop 0] with i a n _ _
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mod_cast n)] at a
  exact (abs_zpow ..).trans_le (Real.exp_le_exp.2 (by linarith))

theorem admissible : Admissible (power p k) := ⟨(|s| + 1) • |sizes p|, by
  filter_upwards [h.abs.eventually_lt_const (lt_add_one _), τ.tendsto_N.eventually_gt_atTop 0] with i a n w _ _
  rw [abs_div, Nat.abs_cast, div_lt_iff₀ (mod_cast n)] at a
  refine (abs_zpow ..).trans_le (Real.exp_le_exp.2 ((le_abs_self _).trans (show _ ≤ (|s| + 1) * |sizes p w| * _ from ?_)))
  rw [abs_mul]; nlinarith [abs_nonneg (sizes p w)]⟩

def act : Scalars L := ⟨𝓦.act ((Chart.unit τ).kernel (power p k)), by simpa using 𝓦.on_act (.unit τ) h.admissible⟩

theorem act_add : (h.add h').act 𝓦 = h.act 𝓦 * h'.act 𝓦 := Subtype.ext <| .trans
  (congrArg (fun a => 𝓦.act ((Chart.unit τ).kernel a)) (by ext; simp [power, Matrix.mul_apply, zpow_add₀, p.2.ne_zero])) (𝓦.act_mul _ h.admissible h'.admissible)

theorem act_mul_neg : h.act 𝓦 * h.neg.act 𝓦 = 1 := (act_add ..).symm.trans <| Subtype.ext <| .trans
  (congrArg (fun a => 𝓦.act ((Chart.unit τ).kernel a)) (by ext; simp [power])) 𝓦.act_unit

theorem act_neg : h.neg.act 𝓦 = (h.act 𝓦)⁻¹ := eq_inv_of_mul_eq_one_right (h.act_mul_neg 𝓦)

theorem hasSize : HasSize 𝓦 (spot p) (Scalars.val (h.act 𝓦)) (-s) :=
  ⟨𝓦.bdl_graph _ h.admissible, _, by simp [sizes, spot], 𝓦.deg_graph _ h.admissible h.sizeLe⟩

theorem pol_le [Sheaves L] [Places L] {v : L.Place} (o : 0 < ord (𝓦.div (spot p)) v) (l : 0 ≤ s) : pol (val v) (Scalars.val (h.act 𝓦)) ≤ 0 := by
  have k {v} (o : 0 < ord (𝓦.div (spot p)) v) := hasOrder_toReal (𝓦.div_nonneg _) (ENNReal.toReal_pos_iff.1 o).2.ne
  rw [pol_eq, sub_nonpos]
  exact le_of_ae_near (g := fun v => rk ((val v (Scalars.val (h.act 𝓦)).graph).map .fst)) ((k o).tendsto.eventually_const_lt o)
    ((ae_rkAt_zero .fst (Scalars.val (h.act 𝓦)).graph).mono fun w e o => by simpa [e] using ((h.hasSize 𝓦).rkAt (k o) o le_rfl).1 (by simpa))
    continuous_const (by fun_prop)

end Exponent

variable {L : Lin} [World L] [Sheaves L] [Places L] (𝓦 : Wide τ ℚ L)

def numbers : Numbers (𝓦.div (spot p)) := have e := exponent_floor (τ := τ) p
  { toFun s := (e s).act 𝓦
    nonneg := 𝓦.div_nonneg _
    ne_zero s := left_ne_zero_of_mul_eq_one ((e s).act_mul_neg 𝓦)
    bdl s := ((e s).hasSize 𝓦).1
    mul_le o s t := by rw [div_eq_mul_inv, ← Exponent.act_neg, ← Exponent.act_add, ← Exponent.act_add]; exact Exponent.pol_le _ _ o (by linarith)
    le_mul o s t := by rw [div_eq_mul_inv, ← Exponent.act_add, ← Exponent.act_neg, ← Exponent.act_add]; exact Exponent.pol_le _ _ o (by linarith)
    order {v s a} o z := by
      have k := hasOrder_toReal (𝓦.div_nonneg _) (ENNReal.toReal_pos_iff.1 o).2.ne
      rw [mul_comm]; split_ifs with l
      · exact ((((e s).hasSize 𝓦).rkAt k o z).2 (by simpa)).antisymm (by simp)
      refine ((rkAt_le_card ..).trans (by simp)).antisymm (((((e s).neg.hasSize 𝓦).rkAt k o z).1 (by simpa using l)).trans_eq ?_)
      rw [rkAt_eq _ _ _ ((e s).neg.hasSize 𝓦).1, rkAt_eq _ _ _ ((e s).hasSize 𝓦).1,
        show (Scalars.val ((e s).neg.act 𝓦)).graph = (Scalars.val ((e s).act 𝓦)).graph.relSymm from
          graph_inv (Units.map Scalars.val.toMonoidHom (.mkOfMulEqOne _ _ ((e s).act_mul_neg 𝓦))), relSymm, sheaf_comap _ ((e s).hasSize 𝓦).1]
      congr 2; ext; rw [mem_map_fst, mem_map_snd]; simp [Lin.Sub.Rel] }

end
end Maass.Reduction.ValuationRanks.Valuations
