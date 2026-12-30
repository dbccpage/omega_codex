import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv Real

variable {K L : Lin} [Tensor K] [Tensor L] {m n d : ℕ} {S : Set Site} {s t δ ε : ℝ}

namespace Mean
variable {X Z : L.Sub Unit} {ρ : RankOneConstantFlag L}

theorem mul_exc_le_mean_sub_meanOn (h : X ≤ ρ s) (w : IsWeight ρ) (Z) : s * exc X Z ≤ ρ.mean - ρ.meanOn Z := by
  have := (supermodular_meanOn w.choose_spec).ge (le_top (a := X ⊔ Z))
  rw [meanOn_top] at this; rw [excess_eq_rank_sub_rank_inf₂]
  linarith [Shadow.le_meanOn_sub (inf_le_left (b := Z)) h, Shadow.meanOn_add_le ρ X Z]

def uniform (X : L.Sub Unit) : RankOneConstantFlag L := (rk X)⁻¹ • ind X

theorem isState_uniform (o : On S X) (n : rk X ≠ 0) : IsState S (uniform X) :=
  ⟨((isLat_class (On S)).ind o).smul (isLat_class _) _, (IsWeight.ind X).smul _, by rw [uniform, mean_smul _ (by simp), mean_ind, inv_mul_cancel₀ n]⟩

theorem meanOn_uniform (X Z : L.Sub Unit) : (uniform X).meanOn Z = (rk X)⁻¹ * rk (X ⊓ Z) := by
  rw [← pair_ind, uniform, pair_smul_left _ _ (by simp)]; simp

theorem lawSupportedIn_uniform (X : L.Sub Unit) : (uniform X).LawSupportedIn (Icc 0 (rk X)⁻¹) := by
  rw [uniform, smul_eq _ (by simp)]
  exact (Shadow.lawSupportedIn_ind X).comp _ measurableSet_Icc fun x m => ⟨mul_nonneg (by simp) m.1, mul_le_of_le_one_right (by simp) m.2⟩

theorem le_entropy (h : ρ.LawSupportedIn (Icc 0 s)) (m : ρ.mean = 1) : -log s ≤ entropy ρ := by
  refine le_trans (by rw [integral_mul_const]; exact (m ▸ one_mul _).ge) (integral_mono_ae (ρ.integrable.mul_const (-log s))
    (h.integrable continuous_negMulLog) (Eventually.mono h fun x m => ?_))
  obtain rfl | p := m.1.eq_or_lt; · simp
  simp only [negMulLog]; nlinarith [log_le_log p m.2]

theorem entropy_le (h : IsState S ρ) (δ0 : 0 < δ) (e0 : 0 ≤ ε) (k : ∀ x ∈ Ico 0 t, negMulLog x - x * (log δ - 1) ≤ ε) :
    entropy ρ ≤ log δ - 1 + rk (ρ t) * δ⁻¹ + ε := by
  obtain ⟨b, s⟩ := h.bounded
  have i := (integrable_const δ⁻¹ (μ := ρ.law)).indicator (measurableSet_Ici (a := t))
  have i' := ρ.integrable.mul_const (log δ - 1)
  refine (integral_mono_ae (s.integrable continuous_negMulLog) ((i'.add i).add (integrable_const ε)) (Eventually.mono s fun x m => ?_)).trans_eq ?_
  · obtain l | l := lt_or_ge x t
    · simpa [l.not_ge, add_comm] using k x ⟨m.1, l⟩
    have := negMulLog_le_one_sub_self (mul_nonneg m.1 δ0.le)
    rw [negMulLog_mul, negMulLog.eq_1 δ] at this
    simp only [Pi.add_apply, indicator_of_mem (mem_Ici.2 l)]; field_simp; nlinarith
  · rw [integral_add' (i'.add i) (integrable_const ε), integral_add' i' i, integral_mul_const, ← mean, h.mean]; simp

end Mean

namespace Spins
open Mean
variable (P : Spins) {Z : ℕ → K.Sub Unit}

theorem hilbert_le (Z : ℕ → K.Sub Unit) (h : d ∈ Finset.Icc 1 m) (τ : Perm (Fin m)) : P.hilbert Z m ≤ P.shuffle τ (Z d) :=
  Finset.inf_le_of_le h (Finset.inf_le_of_le (Finset.mem_univ τ) le_rfl)

theorem hilbert_le_shuffle (Z : ℕ → K.Sub Unit) (l : n ≤ m) (τ : Perm (Fin m)) : P.hilbert Z m ≤ P.shuffle τ (P.hilbert Z n) := by
  rw [hilbert.eq_1 P Z n]; simp only [Hom.map_finsetInf, Finset.le_inf_iff]
  intro d h τ' _
  obtain ⟨k, e⟩ := exists_ofFin (m := m) fun _ h => ofFin_of_le τ' (l.trans h)
  refine (P.hilbert_le Z (d := d) (by grind) (τ * k)).trans_eq ?_
  rw [← shuffle_shuffle]; exact congrArg (fun k => P.shuffle τ (perm (P.move k) (Z d))) e

theorem Solves.rk_le {P : Spins} {j : SitedFieldEmbedding K L} {X} (h : P.Solves Z j X) (m0 : m ≠ 0) : rk X ≤ rk (P.hilbert Z m) ^ (m : ℝ)⁻¹ := by
  rw [← pow_rpow_inv_natCast (rk_nonneg X) m0, ← P.rk_power h.1, ← j.rk_eq (P.hilbert Z m)]
  refine rpow_le_rpow (by simp) (rk_mono ?_) (by simp)
  simp only [hilbert, Hom.map_finsetInf, Finset.le_inf_iff, SitedFieldEmbedding.map_perm]
  intro d l τ _
  refine le_trans ?_ ((P.shuffle τ).mono (h.2 d (by grind)))
  rw [power.eq_1 P X d]; simp only [Hom.map_finsetInf, Finset.le_inf_iff]
  exact fun n _ => (P.power_le X ((ofFin_lt τ).2 (by grind))).trans (P.move_copy h.1 _ n).ge

variable (o : ∀ d ≥ 1, On (P.sites (Iio d)) (Z d))
include o

theorem on_hilbert (m) : On (P.sites (Iio m)) (P.hilbert Z m) :=
  Class.finsetInf _ fun d _ => Class.finsetInf _ fun τ _ => P.on_shuffle (P.on_mono (o d (by grind))) τ

variable [Complete K]

theorem root_le_exp {β : ℝ} (β0 : 0 ≤ β) (l : n < m) : rk (P.hilbert Z m) ^ (m : ℝ)⁻¹ ≤ exp (P.freeEnergy (β • ind (P.hilbert Z n)) m - β) := by
  have m0 : (0 : ℝ) < m := by norm_cast; omega
  obtain e | p := (rk_nonneg (P.hilbert Z m)).eq_or_lt
  · rw [← e, zero_rpow (by positivity)]; positivity
  have := P.Φs_le_freeEnergy ((IsWeight.ind (P.hilbert Z n)).smul β).choose_spec (.id K) (isState_uniform (P.on_hilbert o m) p.ne')
  simp only [Φs, Flag.map_smul, map_ind, pair_smul_right _ _ β0, pair_ind, meanOn_uniform, Map.ofEmb_apply, SitedFieldEmbedding.id_apply,
    inf_eq_left.2 (P.hilbert_le_shuffle Z l.le _), inv_mul_cancel₀ p.ne', Fintype.expect_const] at this
  have e := le_entropy (lawSupportedIn_uniform _) (isState_uniform (P.on_hilbert o m) p.ne').mean
  rw [log_inv] at e; rw [div_le_iff₀ m0] at this
  rw [rpow_def_of_pos p, exp_le_exp, mul_inv_le_iff₀ m0]; linarith

theorem exists_nearly (H : FlatVariationalPrinciple) (rich : Rich K) (δ0 : 0 < δ) (h : ∀ c, (∀ᶠ m : ℕ in atTop, rk (P.hilbert Z m) ^ (m : ℝ)⁻¹ ≤ c) → δ ≤ c)
    (n : ℕ) (e0 : 0 < ε) : ∃ (E : Extension K) (X : E.Ω.Sub Unit), FlatExt E.j ∧ On (P.sites {0}) X ∧ δ * (1 - ε) ≤ rk X ∧
      ∀ d ∈ Finset.Icc 1 n, exc (P.power X d) (E.j (Z d)) ≤ ε := by
  obtain ⟨t, ⟨t0, t1⟩, small⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset one_pos).1 (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun x => negMulLog x - x * (log δ - 1)) (by fun_prop) 0 0 (by simp)).eventually_le_const e0))
  obtain ⟨β, β0, large⟩ := exists_pos_lt_mul (mul_pos (pow_pos t0 n) e0) (-log δ)
  obtain ⟨b, k⟩ := (IsWeight.ind (P.hilbert Z n)).smul β
  obtain ⟨E, ρ, f, ⟨s, -⟩, -, lim⟩ := H K rich P n _ 0 b
    ⟨((isLat_class (On _)).ind (P.on_compl (P.on_hilbert o n))).smul (isLat_class _) β, _, _, k⟩ (by simpa using k)
  have l := (log_le_iff_le_exp δ0).2 <| le_of_forall_gt_imp_ge_of_dense fun c l => h c <|
    (((lim.sub_const β).rexp.eventually_le_const l).and (eventually_gt_atTop n)).mono fun m l => (P.root_le_exp o β0.le l.2).trans l.1
  simp only [Φ, Flag.map_smul, map_ind, pair_smul_right _ _ β0.le, pair_ind, Map.ofEmb_apply] at l
  have x := P.isState_statePower s
  have mono {X Y} (l : X ≤ Y) : (P.statePower ρ n).meanOn X ≤ (P.statePower ρ n).meanOn Y := by simpa using (supermodular_meanOn (x n).bounded.choose_spec).ge l
  refine ⟨E, ρ t, f.1, s.on t, ?_, fun d m => ?_⟩
  · have := mono (le_top (a := E.j (P.hilbert Z n)))
    rw [meanOn_top, (x n).mean] at this
    rw [mul_comm, ← le_mul_inv_iff₀ δ0]; nlinarith [entropy_le s δ0 e0.le fun _ m => small m]
  have neg := entropy_le (t := 0) s one_pos le_rfl (by simp)
  have e := mul_exc_le_mean_sub_meanOn (P.power_le_statePower s.bounded t0.le d) (x d).bounded (E.j (Z d))
  have q := P.pair_statePower s (P.isTest_ind (d := d) (E.j.on (P.on_compl (o d (by grind))))) (Finset.mem_Icc.1 m).2
  have := mono (E.j.mono ((P.hilbert_le Z m 1).trans_eq (show perm (P.move (ofFin 1)) (Z d) = Z d by simp)))
  simp only [pair_ind, (x d).mean, log_one] at q e neg
  refine le_of_mul_le_mul_left (a := β * t ^ n) ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (Finset.mem_Icc.1 m).2) (exc_nonneg (P.power (ρ t) d) (E.j (Z d)))
  nlinarith [rk_le_one (ρ 0)]

end Spins

theorem Mean.exists_largest (H : FlatVariationalPrinciple) {K : Lin} [Tensor K] [Complete K] (rich : Rich K) (P : Spins) {Z : ℕ → K.Sub Unit}
    (o : ∀ d ≥ 1, On (P.sites (Iio d)) (Z d)) : ∃ (E : Extension K) (X : E.Ω.Sub Unit), FlatExt E.j ∧ P.Solves Z E.j X ∧
      Tendsto (fun m : ℕ => rk (P.hilbert Z m) ^ (m : ℝ)⁻¹) atTop (𝓝 (rk X)) ∧ ∀ (E' : Extension K) (X' : E'.Ω.Sub Unit), P.Solves Z E'.j X' → rk X' ≤ rk X := by
  let u (m : ℕ) := rk (P.hilbert Z m) ^ (m : ℝ)⁻¹
  have u0 m : 0 ≤ u m := rpow_nonneg (by simp) _
  suffices ∃ (E : Extension K) (X : E.Ω.Sub Unit), FlatExt E.j ∧ P.Solves Z E.j X ∧ limsup u atTop ≤ rk X by
    obtain ⟨E, X, f, s, l⟩ := this
    have t : Tendsto u atTop (𝓝 (rk X)) := tendsto_order.2 ⟨fun c h => (eventually_ne_atTop 0).mono fun m n => h.trans_le (s.rk_le n),
      fun c h => eventually_lt_of_limsup_lt (l.trans_lt h) (isBoundedUnder_of ⟨1, fun m => rpow_le_one (by simp) (rk_le_one _) (by simp)⟩)⟩
    exact ⟨E, X, f, s, t, fun _ _ s => ge_of_tendsto t ((eventually_ne_atTop 0).mono fun m => s.rk_le)⟩
  obtain l | p := le_or_gt (limsup u atTop) 0
  · exact ⟨⟨K, .id K⟩, ⊥, FlatTheory.refl K, ⟨Class.bot _, fun d l => (P.power_le _ l).trans (by simp)⟩, l.trans (rk_nonneg _)⟩
  choose E X f x r e using fun n => P.exists_nearly o H rich p (fun _ => limsup_le_of_le (isCoboundedUnder_le_of_le _ u0)) n (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (.of atTop) fun n => (E n).Ω
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left (Ultrafilter.of_le _)
  have s := supported_of_on (P.countable_sites _) x
  refine ⟨⟨Ω, Λ.into fun n => (E n).j⟩, Λ.lim X, FlatTheory.ultra Λ f, ⟨Λ.on_lim s (.of_forall x), fun d l => ?_⟩,
    le_of_tendsto_of_tendsto' (by simpa using (z.const_sub 1).const_mul _) (Λ.tendsto_rk s) r⟩
  refine le_trans ?_ ((Λ.lim_le_iff (supported_of_on (P.countable_sites _) fun n => P.on_power (x n) d)
    (supported_fEmb (fun n => (E n).j) (Families.supported_const (Z d)))).2
      (squeeze_zero' (by simp) (Ultrafilter.of_le _ ((eventually_ge_atTop d).mono fun n _ => e n d (by grind))) z))
  exact ((Λ.lim_finsetInf fun n _ => Families.perm_mem _ _ s).trans (Finset.inf_congr rfl fun n _ => Λ.lim_perm _ s)).ge

end GaussianFoundations.Nullstellensatz
