import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Moduli.Tripod.Basic

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Maass Planes Lin.Sub Filter Topology MeasureTheory Set
open GaussianFoundations.Moduli (Rough)
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord le_of_ae_near)
variable {τ : Scale} {L : Lin} {κ : Type} [Finite κ] {M : Width τ} [M.Linear] {t t' a e c ε : ℝ}

section
omit [Finite κ]

@[simp] theorem clamp_nonneg : 0 ≤ clamp κ t := le_max_left ..
@[simp] theorem clamp_le : clamp κ t ≤ Nat.card κ := by simp [clamp]
@[gcongr] theorem clamp_mono (l : t ≤ t') : clamp κ t ≤ clamp κ t' := by unfold clamp; gcongr
theorem clamp_eq (n : 0 ≤ t) (l : t ≤ Nat.card κ) : clamp κ t = t := by simp [clamp, *]

end

section
variable {R : (τ → Qbar) → Prop} [PolyClosed R] [Ranked L] (𝒜 : Acts M R L) {b : Qbar}

theorem kernel_mono (p : Powers R b) (l : t ≤ t') (k : e ≤ a) : 𝒜.kernel κ t b a ≤ 𝒜.kernel κ t' b e := inf_le_inf (𝒜.polys_mono l) fun x m => by
  simp_all [← 𝒜.cut_jet p k]

theorem kernel_zero (p : Powers R b) : 𝒜.kernel κ t b 0 = 𝒜.polys κ t := inf_eq_left.2 fun x _ => by simpa using 𝒜.jet_mem_polys p 0 x

theorem rk_steps (m : t ∈ Icc (0 : ℝ) (Nat.card κ)) (p : 0 ≤ a) (q : 0 ≤ e) :
    rk (𝒜.kernel κ t 0 0 ⊓ 𝒜.kernel κ (Nat.card κ) 0 a ⊓ 𝒜.kernel κ (Nat.card κ) 1 e) = max (t - a - e) 0 := by
  have h (x : κ → L.M) := 𝒜.rem_equation_eq_zero_iff (x := x) (s := .univ) (c := ![0, 1]) (ε := ![a, e]) (by simp) (by simp [*])
    (by simp [Set.Pairwise, Distinct, Powers.neg])
  have o := IsMonic.equation (R := R) (Q := M) (s := .univ) (c := ![0, 1]) (ε := ![a, e]) (by simp) (by simp [*])
  simp only [Fin.sum_univ_two, Matrix.cons_val] at o
  rw [show _ ⊓ _ ⊓ _ = 𝒜.multiples κ t (M.equation .univ ![0, 1] ![a, e]) by
    ext x; rw [kernel_zero 𝒜 .zero]; simp [Acts.kernel, Acts.multiples, 𝒜.polys_eq_top le_rfl, h, and_assoc]]
  rcases le_total (a + e) t with l | l
  · rw [𝒜.rk_multiples o l m.2]; grind
  · rw [max_eq_right (by linarith), rk_eq_zero, eq_bot_iff]
    exact fun x m => by simpa [𝒜.rem_of_mem o (𝒜.polys_mono l (mem_inf.1 m).1)] using (mem_inf.1 m).2

omit [M.Linear] [Ranked L] in
theorem exists_first [Nonempty κ] : ∃ k, ∀ x, (coord k).app x = 𝒜.oper Unit κ (fun _ p => p) x := by
  classical
  obtain ⟨k, z⟩ := (Finite.equivFin κ).surjective ⟨0, Nat.card_pos⟩
  refine ⟨k, fun x => funext fun j => ?_⟩
  suffices 𝒜.oper Unit κ (fun _ p => p) x j = 𝒜.act (fun _ => if k = j then 1 else 0) x () by
    rw [this]; split_ifs <;> simp [coord, Function.extend_def, 𝒜.act_one, *]
  simp [𝒜.oper_eq_blocks, Acts.blocks, show (Finite.equivFin Unit () : ℕ) = 0 by simpa using (Finite.equivFin Unit ()).2]
  refine congrArg (𝒜.act · x ()) ?_; ext i u v : 2
  have : k = j ↔ (Finite.equivFin κ j : ℕ) = 0 := by rw [← (Finite.equivFin κ).apply_eq_iff_eq, z]; grind
  split_ifs with h
  · simp [this.1 h, Matrix.one_apply, Fin.ext_iff]
  · have := Nat.le_mul_of_pos_right (M i) (Nat.pos_of_ne_zero (this.not.1 h))
    simp; omega

end

variable [World L] {W : AllFields τ L} (F : Frame W M)

theorem valid_line (p : 0 < c) : (line κ F c).Valid where
  unit_pos := p
  mono _ _ _ := kernel_mono _ .zero (by gcongr) le_rfl
  anti_x _ _ _ := kernel_mono _ .zero le_rfl (by gcongr)
  anti_m _ _ _ := kernel_mono _ .one le_rfl (by gcongr)
  zero_le _ := bot_le
  le _ := by simp [line, clamp_eq, kernel_zero, F.polys_eq_top le_rfl]

theorem near_of_rk {Ω : Lin} [Tensor Ω] (φ : Spec L Ω) (p : 0 < ε) (m : c ∈ Ioc 0 (ε * Nat.card κ))
    (h : let V := line κ F c; ∀ t a e, φ (V.A t ⊓ V.x a ⊓ V.m e) = φ (V.A t) ⊓ φ (V.x a) ⊓ φ (V.m e)) : ((line κ F c).map (φ ·)).Near ε := by
  refine ⟨(valid_line F m.1).map fun _ _ => φ.mono, fun t x a y e z => ?_⟩
  have k {t} (x : t ∈ Icc 0 ε⁻¹) : clamp κ (c * t) = c * t := clamp_eq (mul_nonneg m.1.le x.1) <|
    (mul_le_mul m.2 x.2 x.1 (by positivity)).trans_eq (by field_simp)
  simp only [Rough.map, ← h]
  simp only [line, show φ (⊥ : L.Sub κ) = ⊥ by simp, excess_bot₂, Spec.rk_eq]
  rw [rk_steps _ (by simp) (by simp) (by simp), k x, k y, k z, ← max_div_div_right m.1.le]
  simp [← mul_sub, m.1.ne', p.le]

theorem starts_line [Nonempty κ] : ∃ i, Starts (line κ F 1) i ∧ ∀ t ∈ Icc (0 : ℝ) 1, ((line κ F 1).A t).comap (coord i) = step F none t ∧
    ((line κ F 1).x t).comap (coord i) = step F (some 0) t ∧ ((line κ F 1).m t).comap (coord i) = step F (some 1) t := by
  obtain ⟨k, e⟩ := exists_first (κ := κ) F.toActs
  have one : (1 : ℝ) ≤ Nat.card κ := Nat.one_le_cast.2 Nat.card_pos
  have inj {x y : Unit → L.M} : (coord k).app x = (coord k).app y ↔ x = y :=
    ⟨fun h => funext fun _ => by classical simpa [coord, Function.extend_def] using congrFun h k, congrArg _⟩
  have jet (b a x) : F.jet κ b a ((coord k).app x) = (coord k).app (F.jet Unit b a x) := by
    rw [e, e, F.oper_jet .id (.adm b)]
    exact F.oper_oper_on (.jet (.adm b) _) .id (by simp [F.polys_eq_top]) M.ratio_self M.ratio_self (by simp) one
  have polys (t) : (F.polys κ t).comap (coord k) = F.polys Unit t := by ext; simp only [Lin.Sub.mem_comap, F.mem_polys, jet, inj]
  have ker (b a) : (F.jet κ b a).ker.comap (coord k) = (F.jet Unit b a).ker := by ext; simpa [jet] using inj (y := 0)
  refine ⟨k, ⟨rfl, rfl, ?_⟩, fun t m => ?_⟩
  · simp only [line, one_mul, clamp_eq zero_le_one one, kernel_zero _ (.adm _)]
    refine (eq_of_le_of_rk_le (Lin.Sub.map_le_iff.2 (by rw [polys, F.polys_eq_top (by simp)])) ?_).symm
    have := rk_exact (coord k) (⊤ : L.Sub Unit)
    rw [show ⊤ ⊓ Lin.Sub.ker (coord k) = (⊥ : L.Sub Unit) by ext; simpa using inj (y := 0)] at this
    simpa [F.rk_polys zero_le_one one] using this.ge
  · simp only [line, one_mul, clamp_eq m.1 (m.2.trans one), kernel_zero _ (.adm _)]
    simp [Acts.kernel, polys, ker, F.polys_eq_top]

variable [Sheaves L] [Places L] {D : PrimeDivisors L RayPrime} {p : RayPrime} {v : L.Place} (o : 0 < ord (D.div p) v) {X Y : L.Sub κ}
include o

theorem nonpos_of_mean {u : L.Place → ℝ} {C} (c : Continuous u) (m : ∀ v, u v ∈ Icc 0 C) (h : ∫ v, u v ∂placesOver D p ≤ 0) : u v ≤ 0 := by
  have := (placeLaw D p).isProbability
  have z := (integral_eq_zero_iff_of_nonneg (fun v => (m v).1) (.of_mem_Icc _ _ c.aemeasurable (.of_forall m))).1 (h.antisymm (integral_nonneg fun v => (m v).1))
  have k : ContinuousAt (ord (D.div p)) v := (ENNReal.continuousAt_toReal (ENNReal.toReal_pos_iff.1 o).2.ne).comp (by fun_prop)
  exact le_of_ae_near (k.eventually_const_lt o) ((placeLaw D p).ae_iff.1 z.le) c continuous_const

theorem val_inf_of_red (h : ∀ θ > (0 : ℝ), rk (red (θ • D.div p) X ⊓ red (θ • D.div p) Y) ≤ rk (X ⊓ Y)) : val v (X ⊓ Y) = val v X ⊓ val v Y := by
  have law := placeLaw D p; have := law.isProbability
  have := nonpos_of_mean o (u := fun v => dist X Y - dist (val v X) (val v Y)) (C := dist X Y) (by fun_prop) (by simp [Spec.dist_le]) <| by
    rw [integral_sub (by simp) (.of_mem_Icc 0 (dist X Y) (continuous_dist_val X Y).aemeasurable (by simp [Spec.dist_le])), integral_const, law.integral_eq]
    simpa [D.divisorDegree_div] using ge_of_tendsto (b := dist X Y) (tendsto_distAt (D.div_nonneg p) X Y) <| eventually_mem_nhdsWithin.mono fun θ q => by
      simp only [D.divisorDegree_div, distAt_eq (law.smul q).1, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]; linarith [h θ q]
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
  exact eq_of_le_of_rk_le ((val v).inf_le ..) (by rw [Spec.rk_eq]; linarith)

variable (same : ∀ p, D.div p = W.primes.div p)
include same

omit o in
theorem smul_div_le {θ : ℝ} (z : 0 ≤ θ) : θ • D.div p ≤ (θ * classDeg) • W.splitting.div p.rat := by
  have := log_prime_pos p; have := classDeg_pos
  have h := power_le (W := W) (p := p) (θ := θ * classDeg / Real.log p) (by positivity)
  rw [power_eq, ← same] at h
  convert h using 2 <;> field_simp

theorem near_val (q : 0 < ε) (m : c ∈ Ioc 0 (ε * Nat.card κ)) : ((line κ F c).map (val v ·)).Near ε := by
  have key (t a e) {θ : ℝ} (q : 0 < θ) : let V := line κ F c; let φ := red (θ • D.div p)
      rk (φ (V.A t) ⊓ φ (V.x a) ⊓ φ (V.m e)) = rk (V.A t ⊓ V.x a ⊓ V.m e) := by
    have := fact_infty (W := W) ((placeLaw D p).smul q).1.1 (smul_div_le (p := p) same q.le)
    simp [line, F.red_kernel, rk_steps]
  refine near_of_rk F _ q m fun t a e => ?_
  rw [val_inf_of_red o fun θ q => (key t a e q).le.trans' (rk_mono (inf_le_inf_right _ ((red _).inf_le ..))), val_inf_of_red o fun θ q => ?_]
  have : (line κ F c).m 0 = ⊤ := by simp [line, clamp_eq, kernel_zero, F.polys_eq_top le_rfl]
  simpa [this] using (key t a 0 q).le

theorem val_kernel (Λ : Levels W) {l} (q : 0 < l) (y : ℤ) (n : 0 ≤ a) (k : a ≤ t) (c : t ≤ Nat.card κ) :
    val v ((Λ.frame ((p : ℕ) * l)).kernel κ t y a) = val v ((Λ.frame l).kernel κ t y a) := by
  rw [eq_comm, ← dist_le_zero]
  refine nonpos_of_mean o (u := fun v => dist (val v _) (val v _)) (by fun_prop) (fun v => ⟨dist_nonneg, (val v).dist_le ..⟩) (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_)
  have := log_prime_pos p; have := classDeg_pos
  have law := (placeLaw D p).smul (c := ε * l / 2 * Real.log p / classDeg) (by positivity)
  rw [law.integral_eq]
  refine ((div_le_iff₀' law.1.2).2 (integral_dist_le law.1.1 ..)).trans ?_
  exact (Λ.distAt_kernel_le p.rat y q law.1 n (θ := ε * l / 2) (by positivity) k c
    ((smul_div_le same (by positivity)).trans_eq (by rw [div_mul_cancel₀ _ (by positivity)]; rfl))).trans_eq (by field_simp)

theorem val_line (Λ : Levels W) {l} (q : 0 < l) (c) : (line κ (Λ.frame ((p : ℕ) * l)) c).map (val v ·) = (line κ (Λ.frame l) c).map (val v ·) := by
  have a {t a} := val_kernel (κ := κ) (t := t) (a := a) o same Λ q 0
  have b {t a} := val_kernel (κ := κ) (t := t) (a := a) o same Λ q 1
  push_cast at a b
  simp [line, Rough.map, a, b]

end RankTwoForms.Integers.Pascal.Matching
