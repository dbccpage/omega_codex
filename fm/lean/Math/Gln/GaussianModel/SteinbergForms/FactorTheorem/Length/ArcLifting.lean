import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.StarInequality
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TateSeries

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Finset
open scoped PowerSeries

variable [SteinbergRankThree.Datum] {P ι d : Type} [Leaf P] [Fintype ι] [Fintype d] [DecidableEq d] {𝕜 : Coef} {r δ : ℝ} {F : MvPowerSeries ι Cl} {Y Z : Set P}

namespace Arc

theorem coeff_eq (s : Arc ι) (F : MvPowerSeries ι Cl) (n) :
    (s.hom F).coeff n = ∑ e ∈ (Finsupp.finite_of_degree_le n).toFinset, F.coeff e * (e.prod (s.toFun · ^ ·)).coeff n := by
  rw [coeff_hom]; refine finsum_eq_sum_of_support_subset _ fun e m => (Set.Finite.mem_toFinset _).2 (Nat.le_of_not_lt fun l : n < e.degree => right_ne_zero_of_mul m ?_)
  refine PowerSeries.X_pow_dvd_iff.1 ?_ n l
  rw [Finsupp.degree_apply, ← prod_pow_eq_pow_sum]; exact prod_dvd_prod_of_dvd _ _ fun v _ => pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (s.zero v)) _

@[simp] theorem constantCoeff_hom (s : Arc ι) : (s.hom F).constantCoeff = F.constantCoeff := by
  have := s.dvd (n := 1) (F := F - algebraMap Cl _ F.constantCoeff) (by simp [Finsupp.degree_eq_zero_iff, ← MvPowerSeries.c_eq_algebraMap])
  rw [pow_one, map_sub, AlgHom.commutes, PowerSeries.X_dvd_iff] at this; simpa [sub_eq_zero] using this

theorem close {s s' : Arc ι} (h : ∀ v, SeriesBound₂ 𝕜 1 (s.toFun v) ∧ SeriesBound₂ 𝕜 1 (s'.toFun v) ∧ SeriesBound₂ 𝕜 δ (s.toFun v - s'.toFun v)) (p : 0 ≤ δ) (b : SeriesBound₂ 𝕜 r F) :
    SeriesBound₂ 𝕜 (r * δ) (s.hom F - s'.hom F) := fun n => by
  let M : Submonoid (Cl⟦X⟧ × Cl⟦X⟧) := ⟨⟨{x | SeriesBound₂ 𝕜 1 x.1 ∧ SeriesBound₂ 𝕜 1 x.2 ∧ SeriesBound₂ 𝕜 δ (x.1 - x.2)}, fun {x y} a b => ⟨(a.1.mul b.1).mono (by simp), (a.2.1.mul b.2.1).mono (by simp), by
    convert ((a.1.mul b.2.2).mono (one_mul δ).le).add ((a.2.2.mul b.2.1).mono (mul_one δ).le) using 1; simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩⟩,
    .monomial .one 0, .monomial .one 0, fun _ => by simpa using .zero p⟩
  rw [← PowerSeries.coeff_def rfl, map_sub, coeff_eq, coeff_eq, ← sum_sub_distrib]
  refine .sum (mul_nonneg (b 0).nonneg p) fun e => ?_
  have := (M.prod_mem (t := e.support) fun v _ => M.pow_mem (x := (_, _)) (h v) (e v)).2.2
  rw [Prod.fst_prod, Prod.snd_prod] at this
  rw [← mul_sub]; exact (b e).mul (this _)

def rest : Arc ι := ⟨0, by simp, ⊥, fun _ _ => .zero zero_le_one⟩

theorem small {s : Arc ι} (h : ∀ v, SeriesBound₂ 𝕜 δ (s.toFun v)) (p : δ ∈ Set.Icc 0 1) (b : SeriesBound₂ 𝕜 r F) : SeriesBound₂ 𝕜 (r * δ) (s.hom F - .C F.constantCoeff) := by
  convert close (s' := rest) (fun v => ⟨(h v).mono p.2, fun _ => .zero zero_le_one, by simpa [rest] using h v⟩) p.1 b
  ext n; rw [coeff_hom, finsum_eq_single _ 0 fun e n => by
    simp only [rest, Finsupp.prod, Pi.zero_apply, prod_pow_eq_pow_sum]; rw [← Finsupp.degree_apply, zero_pow (mt e.degree_eq_zero_iff.1 n)]; simp]
  simp [PowerSeries.coeff_C]

theorem exists_fixed {H : ι → MvPowerSeries ι Cl} {w : ι → Cl⟦X⟧} (p : δ ∈ Set.Icc 0 1) (q : r ∈ Set.Ico 0 1) (h : ∀ v, (H v).constantCoeff = 0 ∧ SeriesBound₂ 𝕜 r (H v))
    (k : ∀ v, (w v).constantCoeff = 0 ∧ SeriesBound₂ 𝕜 δ (w v)) : ∃ s : Arc ι, ∀ v, SeriesBound₂ 𝕜 δ (s.toFun v) ∧ s.toFun v = w v - s.hom (H v) := by
  have r₀ := q.1
  have pw (n : ℕ) : r ^ n * δ ≤ δ := mul_le_of_le_one_left p.1 (pow_le_one₀ r₀ q.2.le)
  let A := {s : Arc ι // ∀ v, SeriesBound₂ 𝕜 δ (s.toFun v)}
  have b (s : A) (v) : SeriesBound₂ 𝕜 δ (w v - s.1.hom (H v)) := (k v).2.sub (by simpa [(h v).1] using (small s.2 p (h v).2).mono (pow_one r ▸ pw 1))
  let next (s : A) : A := ⟨⟨fun v => w v - s.1.hom (H v), fun v => by simp [h v, k v], 𝕜, fun v => (b s v).mono p.2⟩, b s⟩
  have lip {s s' : A} {n : ℕ} (c : ∀ v, SeriesBound₂ 𝕜 (r ^ n * δ) (s.1.toFun v - s'.1.toFun v)) (v) : SeriesBound₂ 𝕜 (r ^ (n + 1) * δ) ((next s).1.toFun v - (next s').1.toFun v) := by
    rw [pow_succ', mul_assoc, sub_sub_sub_cancel_left, ← neg_sub]
    exact fun e => (close (fun v => ⟨(s.2 v).mono p.2, (s'.2 v).mono p.2, c v⟩) (mul_nonneg (by positivity) p.1) (h v).2 e).neg
  let s (n : ℕ) : A := n.rec ⟨rest, fun _ _ => .zero p.1⟩ fun _ => next
  have step (n : ℕ) : ∀ v, SeriesBound₂ 𝕜 (r ^ n * δ) ((s (n + 1)).1.toFun v - (s n).1.toFun v) :=
    n.rec (fun v => (((s 1).2 v).sub ((s 0).2 v)).mono (by simp)) fun _ => lip
  have lim : Tendsto (fun n : ℕ => r ^ n * δ) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r₀ q.2).mul_const δ
  choose x m sum using fun v e => summable_of_mem (fun n => (step n v e).1) (Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (fun n => (step n v e).2) lim)
  let y (v) : Cl⟦X⟧ := x v
  have near (n v) : SeriesBound₂ 𝕜 (r ^ n * δ) (y v - (s n).1.toFun v) := fun e => by
    refine ⟨sub_mem (m v e) ((s n).2 v e).1, ?_⟩
    have := ((hasSum_nat_add_iff' n).2 (sum v e)).tsum_eq
    simp only [map_sub, sum_range_sub fun n => MvPowerSeries.coeff e ((s n).1.toFun v)] at this
    refine le_of_eq_of_le (congrArg _ (this.trans (congrArg _ (sub_zero _))).symm) (IsUltrametricDist.norm_tsum_le_of_forall_le fun j => (step _ v e).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r₀ q.2.le (by omega)) p.1
  have b (v) : SeriesBound₂ 𝕜 δ (y v) := by simpa [s, rest] using near 0 v
  let t : A := ⟨⟨y, fun v => (sum v 0).unique (hasSum_zero.congr_fun fun n => sub_eq_zero.2 (((s (n + 1)).1.zero v).trans ((s n).1.zero v).symm)), 𝕜, fun v => (b v).mono p.2⟩, b⟩
  refine ⟨t, fun v => ⟨b v, MvPowerSeries.ext fun e => eq_of_norm_sub_le_zero (ge_of_tendsto' (lim.comp (tendsto_add_atTop_nat 1)) fun n => ?_)⟩⟩
  have := (near (n + 1) v).sub (lip (s := t) (near n) v)
  rw [show s (n + 1) = next (s n) from rfl, sub_sub_sub_cancel_right] at this; exact (this e).2

end Arc

theorem coeff_seriesAt (C) (z : P) (f e) : (seriesAt C z f).coeff e = ((ℓ : Cl) ^ C) ^ e.degree * (taylor z f).coeff e := by
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum]; rfl

theorem bound_increment {C k : ℕ} {z : P} {f} {B : ℝ} (fn : IsFn 𝕜 f) (hz : 𝕜.Has z) (b : SeriesBound₂ 𝕜 B (seriesAt C z f)) (lr : ‖(ℓ : Cl)‖ ^ k * B ≤ r)
    (jac : ∀ j, ‖(taylor z f).coeff (.single j 1)‖ ≤ r) : SeriesBound₂ 𝕜 r (((ℓ : Cl) ^ (k + (C + C)))⁻¹ • (seriesAt (k + (C + C)) z f - .C (f z))) := fun e => by
  classical
  rw [map_smul, map_sub, MvPowerSeries.coeff_C, coeff_seriesAt, smul_eq_mul]
  split_ifs with n
  · simpa [n, fn.constantCoeff_taylor] using Below.zero ((mul_nonneg (by positivity) (b 0).nonneg).trans lr)
  rw [sub_zero]
  refine ⟨mul_mem (inv_mem (pow_mem (natCast_mem ..) _)) (mul_mem (pow_mem (pow_mem (natCast_mem ..) _) _) (fn.coeff_mem hz e)), ?_⟩
  have b := (b e).2
  rw [coeff_seriesAt] at b
  rcases h : e.degree with _ | _ | j
  · exact (n (e.degree_eq_zero_iff.1 h)).elim
  · obtain ⟨j, rfl⟩ := Finsupp.range_single_one.ge h
    rw [pow_one, inv_mul_cancel_left₀ (pow_ne_zero _ l_ne)]; exact jac j
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one Cl (ℓ ^ ((k + C) * j))) (norm_mul_le_of_le (norm_pow (ℓ : Cl) k).le b)).trans (by rwa [one_mul]))
    rw [h, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ l_ne)]; push_cast; ring

def Lifts (Y : Set P) (t : P → Var P → Cl) : Prop := ∀ᶠ C in atTop, ∀ δ ∈ Set.Ioc 0 1, ∃ ε > 0, ∀ z ∈ Y, ∀ w : Var P → Cl, ‖w‖ ≤ ε → ∃ s : Arc (Var P),
  (∀ᶠ 𝕜 in atTop, ∀ v, SeriesBound₂ 𝕜 δ (s.toFun v)) ∧ ∀ v, s.hom (seriesAt C z (t · v)) = .C (t z v) + .C (w v) * .X

theorem seriesAt_coord (C) (z : P) (v) : seriesAt C z (coord · v) = .C (coord z v) + (ℓ : Cl) ^ C • .X v := by
  rw [seriesAt, taylor_coord, ← MvPowerSeries.rescaleAlgHom_apply, map_add, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.rescaleAlgHom,
    MvPowerSeries.substAlgHom_X]; rfl

@[simp] theorem Arc.hom_C (s : Arc ι) (c) : s.hom (.C c) = .C c := s.hom.commutes c

theorem Inner.lifts (inn : Inner Y Z) {t : P → Var P → Cl} (fn : ∀ v, IsFn 𝕜 (t · v)) {B : ℝ} (bd : ∀ z ∈ Z, ∀ v, ‖t z v - coord z v‖ ≤ B)
    (jac : ∀ z ∈ Y, ∀ i j, ‖(taylor z fun y => t y i - coord y i).coeff (.single j 1)‖ < 1) : Lifts Y t := by
  classical
  obtain ⟨C₀, deep⟩ := inn.deep.exists
  rw [Lifts, ← map_add_atTop_eq_nat (C₀ + C₀), eventually_map]
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt).mul_const B).eventually_lt_const (u := 1) (by simp)] with k lk δ p
  have nC := pow_ne_zero (k + (C₀ + C₀)) l_ne
  refine ⟨_, mul_pos (norm_pos_iff.2 nC) p.1, fun z m w lw => ?_⟩
  obtain ⟨𝕜', le, hz, hw⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_has z).and (eventually_all.2 fun v => Coef.eventually_mem (w v)))).exists
  obtain ⟨r, r₁, r₀, lr, jr⟩ := ((eventually_ge_nhds (one_pos (α := ℝ))).and ((eventually_ge_nhds lk).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_nhds (jac z m i j)))).exists_lt
  have fg (v) := ((fn v).mono le).sub (isFn_coord v)
  have mC : ((ℓ : Cl) ^ (k + (C₀ + C₀)))⁻¹ ∈ 𝕜' := inv_mem (pow_mem (natCast_mem ..) _)
  obtain ⟨s, h⟩ := Arc.exists_fixed (𝕜 := 𝕜') (w := fun v => ((ℓ : Cl) ^ (k + (C₀ + C₀)))⁻¹ • (.C (w v) * .X))
    (H := fun v => ((ℓ : Cl) ^ (k + (C₀ + C₀)))⁻¹ • (seriesAt (k + (C₀ + C₀)) z (fun y => t y v - coord y v) - .C (t z v - coord z v))) ⟨p.1.le, p.2⟩ ⟨r₀, r₁⟩
    (fun v => ⟨by rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_smul, map_sub, coeff_seriesAt]; simp [(fg v).constantCoeff_taylor],
      bound_increment (fg v) hz ((deep z m).bound (fg v) hz (bd · · v)) lr (jr v)⟩)
    fun v => ⟨by simp, by
      rw [← pow_one PowerSeries.X, ← PowerSeries.monomial_eq_C_mul_X_pow, ← map_smul]
      exact .monomial ⟨mul_mem mC (hw v), by grw [norm_mul, norm_le_pi_norm w, lw]; simp [l_pos.ne']⟩ _⟩
  · refine ⟨s, (eventually_ge_atTop 𝕜').mono fun _ l v e => ((h v).1 e).field l, fun v => ?_⟩
    have e := (h v).2
    rw [map_smul, ← smul_sub, eq_inv_smul_iff₀ nC, seriesAt, (fn v).taylor_fun_sub (isFn_coord v)] at e
    simp only [map_sub, seriesAt_coord, map_add, map_smul, Arc.hom_X, Arc.hom_C] at e
    linear_combination e

theorem Lifts.affine {t : P → Var P → Cl} (h : Lifts Y t) (fn : ∀ v, IsFn 𝕜 (t · v)) {c : Cl} (n : c ≠ 0) (τ) : Lifts Y fun z => c⁻¹ • (t z - τ) := h.mono fun C h δ p => by
  obtain ⟨ε, p, h⟩ := h δ p
  have q := norm_pos_iff.2 n
  refine ⟨_, div_pos p q, fun z m w l => (h z m (c • w) (by rwa [norm_smul, ← le_div_iff₀' q])).imp fun s => .imp_right fun e v => ?_⟩
  have := ((((fn v).hasTaylor z).sub (hasTaylor_const z (τ v))).smul c⁻¹).eq
  simp only [seriesAt, ← MvPowerSeries.rescaleAlgHom_apply] at e ⊢
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, this, map_smul, map_sub, e, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  simp only [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap, map_mul, map_sub]
  have k : PowerSeries.C c⁻¹ * .C c = 1 := by rw [← map_mul]; simp [n]
  linear_combination .C (w v) * .X * k

theorem exists_unit_matrix {M : Matrix d d Cl⟦X⟧} (p : 0 < δ) (h : ∀ a b, SeriesBound₂ 𝕜 1 (M a b) ∧ SeriesBound₂ 𝕜 δ (M a b - .C (M a b).constantCoeff))
    (l : δ ≤ ‖(M.map PowerSeries.constantCoeff).det‖) : ∃ E : (Matrix d d Cl⟦X⟧)ˣ, E.1 = M ∧ Bd 𝕜 1 E.1 ∧ Bd 𝕜 δ⁻¹ E⁻¹.1 := by
  let A : Subring Cl⟦X⟧ :=
    { carrier := {F | SeriesBound₂ 𝕜 1 F ∧ SeriesBound₂ 𝕜 δ (F - .C F.constantCoeff)}
      zero_mem' := ⟨fun _ => .zero zero_le_one, fun _ => by simpa using .zero p.le⟩
      one_mem' := ⟨.monomial .one 0, fun _ => by simpa using .zero p.le⟩
      neg_mem' a := ⟨fun e => (a.1 e).neg, by rw [map_neg, map_neg, ← neg_sub']; exact fun e => (a.2 e).neg⟩
      add_mem' a b := ⟨a.1.add b.1, by rw [map_add, map_add, add_sub_add_comm]; exact a.2.add b.2⟩
      mul_mem' {F G} a b := ⟨(a.1.mul b.1).mono (by simp), by
        convert ((a.1.mul b.2).mono (one_mul δ).le).add ((a.2.mul (G := PowerSeries.C G.constantCoeff) (.monomial (b.1 0) 0)).mono (mul_one δ).le) using 1
        simp only [map_mul]; ring⟩ }
  obtain ⟨N, e⟩ : ∃ N, A.subtype.mapMatrix N = M := ⟨fun a b => ⟨_, h a b⟩, rfl⟩
  have m : M.det ∈ A := by rw [← e, ← RingHom.map_det]; exact N.det.2
  replace l : δ ≤ ‖M.det.constantCoeff‖ := by rwa [RingHom.map_det]
  have b : SeriesBound₂ 𝕜 ‖M.det.constantCoeff‖ M.det := by
    simpa using (m.2.mono l).add (G := PowerSeries.C M.det.constantCoeff) (.monomial (.self (m.1 0).1) 0)
  refine ⟨.mkOfMulEqOne M (M.det⁻¹ • M.adjugate) ?_, rfl, fun a b => (h a b).1, fun u v => (b.inv.mul (s := 1) ?_).mono ((mul_one _).trans_le (inv_anti₀ p l))⟩
  · rw [Matrix.mul_smul, M.mul_adjugate, smul_smul, PowerSeries.inv_mul_cancel _ (norm_pos_iff.1 (p.trans_le l)), one_smul]
  · rw [← e, ← RingHom.map_adjugate]; exact (N.adjugate u v).2.1

end SteinbergForms.Length
