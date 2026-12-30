import Gln.Motives.AbelianVarieties.Shtukas.Scaling.HorizontalMarks
import Gln.Motives.AbelianVarieties.Covers.Flags.Steps
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

section Pairing
variable {R : Type} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] {V V' M M' : ℝ → R} {x x' : ℝ}

def flagStepPairing (V V' : ℝ → R) : ℝ := ∫ u in 0..1, ∫ u' in 0..1, (1 - GaussianFoundations.rk (V u ⊔ V' u'))

theorem int_colen (h : Monotone V) : IntervalIntegrable (fun u => 1 - GaussianFoundations.rk (V u)) volume 0 1 :=
  Antitone.intervalIntegrable fun _ _ l => sub_le_sub_left (FiniteCoverTheory.Flags.rk_monotone (h l)) _

theorem int_inner (h : Monotone V') (X : R) : IntervalIntegrable (fun u => 1 - GaussianFoundations.rk (X ⊔ V' u)) volume 0 1 :=
  int_colen (monotone_const.sup h)

theorem int_outer (h : Monotone V) (h' : Monotone V') :
    IntervalIntegrable (fun u => ∫ u' in 0..1, (1 - GaussianFoundations.rk (V u ⊔ V' u'))) volume 0 1 :=
  Antitone.intervalIntegrable fun _ _ l => intervalIntegral.integral_mono zero_le_one (int_inner h' _) (int_inner h' _)
    fun _ => sub_le_sub_left (FiniteCoverTheory.Flags.rk_monotone (sup_le_sup_right (h l) _)) _

structure Near (V M : ℝ → R) (x : ℝ) : Prop where
  left : Monotone V
  right : Monotone M
  le : ∃ D : ℝ → ℝ, IntervalIntegrable D volume 0 1 ∧ (∀ u ∈ Set.Icc 0 1, dist (V u) (M u) ≤ D u) ∧ ∫ u in 0..1, D u ≤ x

theorem Near.symm (h : Near V M x) : Near M V x := ⟨h.right, h.left, by simpa only [_root_.dist_comm] using h.le⟩

theorem Near.flagStepPairing_le (h : Near V M x) (h' : Near V' M' x') : flagStepPairing V V' ≤ flagStepPairing M M' + (x + x') := by
  obtain ⟨D, i, l, b⟩ := h.le
  obtain ⟨D', i', l', b'⟩ := h'.le
  have o := int_outer h.right h'.right
  refine (intervalIntegral.integral_mono_on zero_le_one (int_outer h.left h'.left)
    ((o.add i).add (intervalIntegrable_const (c := x'))) fun u hu => ?_).trans ?_
  · have o := int_inner h'.right (M u)
    refine (intervalIntegral.integral_mono_on zero_le_one (int_inner h'.left _)
      ((o.add i').add (intervalIntegrable_const (c := D u))) fun v hv => ?_).trans ?_
    · linarith [(abs_le.1 (GaussianFoundations.abs_rk_sub_le (V u ⊔ V' v) (M u ⊔ M' v))).1, GaussianFoundations.dist_sup_sup (V u) (V' v) (M u) (M' v), l u hu, l' v hv]
    · rw [intervalIntegral.integral_add (o.add i') (by simp), intervalIntegral.integral_add o i', intervalIntegral.integral_const,
        smul_eq_mul]
      linarith
  · rw [intervalIntegral.integral_add (o.add i) (by simp), intervalIntegral.integral_add o i, intervalIntegral.integral_const,
      smul_eq_mul, flagStepPairing]
    linarith

theorem near_step (Y Z : GaussianFoundations.Flag R) : Near (step Y) (step Z) (dist₁ Y Z) := by
  have i : Integrable fun u => dist (Y (-u)) (Z (-u)) := (integrable_dist_cut Y Z).comp_neg
  refine ⟨step_mono Y, step_mono Z, _, i.intervalIntegrable, fun u _ => le_rfl, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_dist_cut]
  exact (setIntegral_le_integral i (.of_forall fun _ => dist_nonneg)).trans_eq
    (integral_neg_eq_self (fun t => dist (Y t) (Z t)) _)

theorem flagStepPairing_step (one : GaussianFoundations.rk (⊤ : R) = 1) {Y Z : GaussianFoundations.Flag R} (hY : Y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (hZ : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) :
    flagStepPairing (step Y) (step Z) = GaussianFoundations.Flag.pair Y Z := by
  have flip (g : ℝ → ℝ) : ∫ t in -1..0, g t = ∫ u in 0..1, g (-u) := by simp
  have e (X : R) : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) Z = (∫ u in 0..1, (1 - GaussianFoundations.rk (X ⊔ step Z u))) + GaussianFoundations.Flag.mean Z := by
    have this (u) : GaussianFoundations.rk (X ⊓ Cover.step Z (-u)) = 1 - GaussianFoundations.rk (X ⊔ step Z u) - tail Z u + GaussianFoundations.rk X := by
      change GaussianFoundations.rk (X ⊓ step Z u) = _
      linarith [GaussianFoundations.rk_sup_add_inf X (step Z u), tail_eq Z u]
    have i := int_inner (step_mono Z) X
    have j := (tail_anti Z).intervalIntegrable (μ := volume) (a := 0) (b := 1)
    simp only [Cover.pair_indic hZ (by simp), flip, this]
    rw [intervalIntegral.integral_add (i.sub j) (by simp), intervalIntegral.integral_sub i j, ← prim, prim_of_one_le one hZ le_rfl,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [Cover.pair_eq_integral hY (by simp), flip, e]
  change _ = _ + ∫ u in 0..1, (∫ u' in 0..1, (1 - GaussianFoundations.rk (step Y u ⊔ step Z u'))) + GaussianFoundations.Flag.mean Z
  rw [intervalIntegral.integral_add (int_outer (step_mono Y) (step_mono Z)) (by simp), intervalIntegral.integral_const, smul_eq_mul, flagStepPairing]
  ring

theorem integral_expect {ι : Type} (s : Finset ι) {g : ι → ℝ → ℝ} (h : ∀ i, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun u => 𝔼 i ∈ s, g i u) volume 0 1 ∧ ∫ u in 0..1, 𝔼 i ∈ s, g i u = 𝔼 i ∈ s, ∫ u in 0..1, g i u := by
  simp only [expect_eq_sum_div_card, intervalIntegral.integral_div]
  exact ⟨by simpa using (IntervalIntegrable.sum s fun i _ => h i).div_const (#s : ℝ), by rw [intervalIntegral.integral_finsetSum fun i _ => h i]⟩

end Pairing

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A A₀ : Finset ℕ}
  {cost ε : ℝ} {p q : Nat.Primes} {w : Weight} {C : AlgebraicPrime → W.Flag Ω}

theorem exists_place (W : HeightedPlaceSystem) (p : Nat.Primes) : ∃ ω, W.char ω = p := by
  have := W.law.measure_preimage ((measurableSet_singleton p.val).prod .univ).nullMeasurableSet
  obtain ⟨ω, h⟩ := nonempty_of_measure_ne_zero (this.trans_ne (by simp [countPrimes, p.2]))
  exact ⟨ω, h.1⟩

theorem Fine.mono (f : Fine A cost p ε) {δ : ℝ} (pos : 0 < δ) (le : δ ≤ ε) : Fine A cost p δ :=
  ⟨f.mem, pos, le.trans f.small, (mul_le_mul_of_nonneg_right le (logPrime_pos p).le).trans f.log, f.bound_nonneg₂_cost,
    (mul_le_mul_of_nonneg_right le f.bound_nonneg₂_cost).trans f.cost⟩

namespace IsHorizontalMarking
variable (k : IsHorizontalMarking W r A₀ 0 w C) (S : Stage W Ω r A cost) (sub : A₀ ⊆ A) (f : Fine A cost q ε) (logs : ε * ∑ q ∈ A₀, log q ≤ 1)
  (out : q.val ∉ A₀) {v₀ : AlgebraicPrime} (mem : v₀.p ∈ A₀) (zero : w.d v₀ = 0)
include k sub f logs out mem zero

theorem colen_le {N : S.V} (hN : S.HorizontalSections 0 ε w C N) {a x : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    1 - GaussianFoundations.rk (N ⊓ S.fil q x ⊔ S.curve v₀ a) ≤ localDegree r v₀ * a * 𝔼 e ∈ bandGroupPairs G q ε,
      tail (horizontal W w C (exp (0 + e.1 * mesh q ε)) (k.col.lift e.2)) (x - localDegree r v₀ * a) + 61 * ε := by
  obtain ⟨ω, hω⟩ := exists_place W q
  have ε0 := f.pos
  have hΔ : 0 < ε ^ 7 * exp 0 := by positivity
  have na : 0 ≤ localDegree r v₀ * a := mul_nonneg measureReal_nonneg a0
  have hN0 : S.ht N = 0 := by simpa using hN.ht
  let Z (e : ℕ × G) := horizontal W w C (exp (0 + e.1 * mesh q ε)) (k.col.lift e.2)
  have count {N' : S.V} {b x y : ℝ} (le : N' ≤ N) (h0 : S.ht N' = 0) (cu : b ≠ 0 → N' ≤ S.curve v₀ b) (x0 : 0 ≤ x) (xy : x ≤ y)
      (y1 : y ≤ 1) : 𝔼 e ∈ bandGroupPairs G q ε, prim (Z e) (y + (3 * ε + 4 * ε - localDegree r v₀ * b)) -
        𝔼 e ∈ bandGroupPairs G q ε, prim (Z e) (x + (3 * ε + 4 * ε - localDegree r v₀ * b)) ≤
        GaussianFoundations.exc (S.fil q y) N' - GaussianFoundations.exc (S.fil q x) N' + 22 * ε + 5 * ε := by
    have := ((Stage.tight_of_neutral (ω := ω) (y := y) f hΔ h0).under (t := 0) (Z := Z) f f.thin hΔ (by simp [h0]) fun e _ => by
      have := k.obeys (t := 0) sub hN f logs (fun v e => k.supp v (e ▸ out)) f f.thin le
        (fun n => ⟨mem, fun e => out (e ▸ mem), zero, cu n⟩) e.1 (k.col.lift e.2)
      rw [k.col.r_lift] at this
      exact this).count f f.thin hω hΔ le_rfl (by positivity) x0 xy y1
    have g := (W.red ω (ε ^ 7 * exp 0)).grade Ω
    simpa only [prim, tail_eq, System.Hom.flag_eq_map, step_push g, g.rk_eq, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, S.rk_sp_of_pos hΔ,
      S.neutral ω hΔ (S.ht_fil f.mem x0 (xy.trans y1)) h0, S.neutral ω hΔ (S.ht_fil f.mem (x0.trans xy) y1) h0] using this
  have h1 := count (b := 0) le_rfl hN0 (by simp) x0 x1 le_rfl
  have h2 := count (b := a) (N' := N ⊓ S.curve v₀ a) inf_le_left
    (by simpa [hN0, S.ht_curve a (sub mem)] using S.ht_inf_le N (S.curve v₀ a)) (fun _ => inf_le_right) le_rfl x0 x1
  simp only [mul_zero, sub_zero] at h1
  have h3 : 1 - GaussianFoundations.rk N ≤ 𝔼 e ∈ bandGroupPairs G q ε, prim (Z e) (1 + (3 * ε + 4 * ε)) := le_expect f.nonempty fun e _ => by
    rw [prim_of_one_le (W.total_eq Ω) (k.cap' ..) (by linarith), k.len_eq]; linarith [hN.mean]
  have h4 := expect_le (f.nonempty (G := G)) fun e _ =>
    prim_le_self (Z := Z e) (k.cap' ..) (0 + (3 * ε + 4 * ε - localDegree r v₀ * a))
  have h5 : 𝔼 e ∈ bandGroupPairs G q ε, prim (Z e) (x + (3 * ε + 4 * ε)) -
      𝔼 e ∈ bandGroupPairs G q ε, prim (Z e) (x + (3 * ε + 4 * ε - localDegree r v₀ * a)) ≤
      localDegree r v₀ * a * 𝔼 e ∈ bandGroupPairs G q ε, tail (Z e) (x - localDegree r v₀ * a) := by
    rw [← expect_sub_distrib, mul_expect]
    exact expect_le_expect fun e _ => (prim_sub_le _ (by linarith)).trans
      (mul_le_mul (by linarith) (tail_anti _ (by linarith)) (tail_nonneg (W.total_eq Ω) ..) na)
  rw [S.fil_one f.mem, GaussianFoundations.excess_of_ge₂ le_top, len_top, S.total_eq, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm] at h1
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (S.fil q x), ← inf_assoc, inf_comm _ N] at h2
  linarith [GaussianFoundations.rk_sup_add_inf (N ⊓ S.fil q x) (S.curve v₀ a), S.len_curve (sub mem) a0, GaussianFoundations.exc_nonneg (S.fil q 0) (N ⊓ S.curve v₀ a)]

theorem exists_chain (f' : Fine A cost p ε) (hp : v₀.p = p) (n0 : 0 < localDegree r v₀) (n1 : localDegree r v₀ ≤ 1) :
    ∃ V : ℝ → S.V, (∀ u, S.ht (V u) = 0) ∧ ∀ (ω : W.Place) (c : Finset G) (t Δ : ℝ), W.char ω = p → 0 < Δ → Δ ≤ ε ^ 7 * exp t →
      (∀ x ∈ c, ∃ g, r g = x ∧ g • v₀ = W.pri ω) → #c / Fintype.card G = localDegree r v₀ →
      Near (fun u => S.sp ω Δ (V u)) (fun u => (range (bands p ε) ×ˢ c).inf fun e => S.valAt ω Δ p 1 (probe p ε t (ε ^ 5) e)
        (step ((W.red ω Δ).flag (horizontal W w C (exp (t + e.1 * mesh p ε)) (k.col.lift e.2))) u))
        (60 * ε * (ε ^ 5 * logPrime p * localDegree r v₀)) := by
  have ε0 := f.pos; have P0 := logPrime_pos p; have ε1 : ε ≤ 1 := by linarith [f.small]
  have m0 : 0 < ε ^ 5 * logPrime p * localDegree r v₀ := by positivity
  have na : localDegree r v₀ * pitch p ε = (1 + 2 * ε) * (ε ^ 5 * logPrime p * localDegree r v₀) := by rw [pitch]; ring
  have na1 : localDegree r v₀ * pitch p ε ≤ ε := (mul_le_of_le_one_left f'.pitch_pos.le n1).trans f'.pitch_le
  generalize hm : ε ^ 5 * logPrime p * localDegree r v₀ = m at *
  obtain ⟨δ, n, δ0, hn, l⟩ : ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ n * δ = 1 ∧ δ ≤ min ε (ε * m / 61) :=
    let ⟨n, h⟩ := exists_nat_one_div_lt (show 0 < min ε (ε * m / 61) by positivity)
    ⟨_, n + 1, by positivity, by push_cast; field_simp, h.le⟩
  obtain ⟨δε, δm⟩ := le_min_iff.1 l
  obtain ⟨N, -, hN, -⟩ := k.exists_sections S sub δ0 hn 1
  have hN0 : S.ht N = 0 := by simpa using hN.ht
  let x (u : ℝ) := max 0 (min (u - 8 * ε) 1)
  have x0 (u) : 0 ≤ x u := le_max_left _ _
  have x1 (u) : x u ≤ 1 := by simp [x]
  let V (u : ℝ) := N ⊓ S.fil q (x u) ⊔ S.curve v₀ (pitch p ε)
  have h0 (u) : S.ht (N ⊓ S.fil q (x u)) = 0 := by simpa [hN0, S.ht_fil f.mem (x0 u) (x1 u)] using S.ht_inf_le N (S.fil q (x u))
  have mono : Monotone V := fun a b l => sup_le_sup_right (inf_le_inf_left _ (S.fil_mono f.mem (x0 a) (by unfold x; gcongr) (x1 b))) _
  refine ⟨V, fun u => S.ht_sup (h0 u) (S.ht_curve _ (sub mem)), fun ω c t Δ hω hΔ le matched card => ?_⟩
  have c1 := neg_one_le_len (W.total_eq Ω) (k.cap' 0 1)
  have len_eq := k.len_eq
  rw [len_eq] at c1
  generalize ∫ v, w.d v * GaussianFoundations.Flag.mean (C v) = μ at c1 len_eq
  have hV : ∫ u in 0..1, (1 - GaussianFoundations.rk (V u)) ≤ (1 + 2 * ε) * m * (-μ + 9 * ε) + ε * m := by
    obtain ⟨i, e⟩ := integral_expect (bandGroupPairs G q δ)
      (g := fun e u => tail (horizontal W w C (exp (0 + e.1 * mesh q δ)) (k.col.lift e.2)) (u - 9 * ε))
      fun e => Antitone.intervalIntegrable fun a b l => tail_anti _ (by linarith)
    have i := i.const_mul ((1 + 2 * ε) * m)
    refine (intervalIntegral.integral_mono_on zero_le_one (int_colen mono) (i.add (intervalIntegrable_const (c := ε * m)))
      fun u hu => ?_).trans ?_
    · refine (k.colen_le S sub (f.mono δ0 δε) (le_trans (by gcongr) logs) out mem zero hN f'.pitch_pos.le (x0 u) (x1 u)).trans
        (add_le_add (na ▸ mul_le_mul_of_nonneg_left (expect_le_expect fun e _ => tail_anti _ ?_) (mul_pos n0 f'.pitch_pos).le) (by linarith))
      have : u - 8 * ε ≤ x u := le_max_of_le_right (le_min le_rfl (by linarith [hu.2]))
      linarith
    rw [intervalIntegral.integral_add i (by simp), intervalIntegral.integral_const_mul, e]
    refine add_le_add (mul_le_mul_of_nonneg_left (expect_le (f.mono δ0 δε).nonempty fun e _ => ?_) (by positivity)) (by simp)
    rw [intervalIntegral.integral_comp_sub_right, ← prim_sub, prim_of_nonpos (x := 0 - 9 * ε) (k.cap' ..) (by linarith)]
    grw [prim_le (W.total_eq Ω) (k.cap' ..), len_eq]
    linarith
  have g := (W.red ω Δ).grade Ω
  let Z (e : ℕ × G) := horizontal W w C (exp (t + e.1 * mesh p ε)) (k.col.lift e.2)
  let M (u) := (range (bands p ε) ×ˢ c).inf fun e => S.valAt ω Δ p 1 (probe p ε t (ε ^ 5) e) (step ((W.red ω Δ).flag (Z e)) u)
  change Near _ M _
  have mono' : Monotone M := fun a b l => Finset.inf_mono_fun fun e _ => cond_mono le_rfl (step_mono _ l)
  have hM : ∫ u in 0..1, (1 - GaussianFoundations.rk (M u)) = m * -μ := by
    have e (u) : 1 - GaussianFoundations.rk (M u) = m * 𝔼 e ∈ range (bands p ε) ×ˢ c, tail (Z e) u := by
      have := S.gap_valAt (t := t) f' f.thin hω hΔ ε1 le_rfl c fun e => step ((W.red ω Δ).flag (Z e)) u
      rw [S.fil_one f'.mem, GaussianFoundations.excess_of_ge₂ (le_top.trans (S.sp ω Δ).top.ge), S.rk_sp_of_pos hΔ, len_top, S.total_eq, card, hm] at this
      exact this.trans (by simp only [tail_eq, System.Hom.flag_eq_map, step_push g, g.rk_eq])
    have ne : c.Nonempty := nonempty_iff_ne_empty.2 fun h => n0.ne (by simpa [h] using card)
    have this (e) : ∫ u in 0..1, tail (Z e) u = -μ := (prim_of_one_le (W.total_eq Ω) (k.cap' ..) le_rfl).trans (by rw [len_eq])
    simp only [e, intervalIntegral.integral_const_mul, (integral_expect _ fun e => (tail_anti (Z e)).intervalIntegrable).2, this]
    rw [expect_const (Nonempty.product ⟨0, mem_range.2 f'.bands_pos⟩ ne)]
  have i := (int_colen mono).sub (int_colen mono')
  refine ⟨(S.sp ω Δ).monotone.comp mono, mono', _, i.add (intervalIntegrable_const (c := 40 * ε * m)), fun u hu => ?_, ?_⟩
  swap
  · rw [intervalIntegral.integral_add i (by simp), intervalIntegral.integral_sub (int_colen mono) (int_colen mono'), hM,
      intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [mul_pos ε0 m0, f.small]
  suffices GaussianFoundations.exc (S.sp ω Δ (V u)) (M u) ≤ 20 * ε * m by
    linarith [GaussianFoundations.dist_eq_excess_add_excess (S.sp ω Δ (V u)) (M u), FiniteCoverTheory.Flags.excess_sub_excess_swap (S.sp ω Δ (V u)) (M u), S.rk_sp_of_pos (ω := ω) hΔ (V u)]
  have e : S.sp ω Δ (N ⊓ S.fil q (x u)) ⊔ S.sp ω Δ (S.curve v₀ (pitch p ε)) = S.sp ω Δ (V u) := by
    refine GaussianFoundations.eq_of_le_of_rk_le ((S.sp ω Δ).monotone.le_map_sup _ _) ?_
    have := GaussianFoundations.rk_sup_add_inf (S.sp ω Δ (N ⊓ S.fil q (x u))) (S.sp ω Δ (S.curve v₀ (pitch p ε)))
    simp only [S.neutral ω hΔ (h0 u) (S.ht_curve _ (sub mem)), S.rk_sp_of_pos hΔ] at this ⊢
    linarith [GaussianFoundations.rk_sup_add_inf (N ⊓ S.fil q (x u)) (S.curve v₀ (pitch p ε))]
  have cu : S.sp ω Δ (S.curve v₀ (pitch p ε)) ≤ M u := Finset.le_inf fun e he => by
    obtain ⟨g, a, b⟩ := matched _ (mem_product.1 he).2
    refine le_trans ?_ le_cond
    rw [S.fil_one f'.mem, inf_top_eq]
    exact S.curve_vanish (sub mem) (f'.ok f.thin e) a b (hp ▸ (f.h_mul' f.thin f'.log).trans ε1) hΔ (hp ▸ (f'.depth f.thin le e.1).2)
  rw [← e]
  refine (GaussianFoundations.excess_sup_le₂ ..).trans ?_
  rw [FiniteCoverTheory.Flags.exc_eq_zero_of_le cu, add_zero]
  rcases le_total (u - 8 * ε) 0 with l | l
  · refine (gap_le_len ..).trans ((S.rk_sp_of_pos hΔ _).trans_le ((FiniteCoverTheory.Flags.rk_monotone inf_le_right).trans ?_))
    rw [S.len_fil f.mem (x0 u) (x1 u)]
    exact (max_le le_rfl ((min_le_left _ _).trans l)).trans (by positivity)
  have w1 : u - 7 * ε ≤ 1 := by linarith [hu.2]
  have b := S.gap_val (t := t) (Z := Z) (β := 3 * ε + 4 * δ) f f.thin f' c le_rfl (hN0.trans_le zero_le) (fun e _ => by
    simpa using k.obeys (t := t) sub hN f logs (fun v e => k.supp v (e ▸ out)) f' f.thin le_rfl (v₀ := v₀) (a := 0) (by simp) e.1
      (k.col.lift e.2)) (by linarith) w1
  rw [card, hm, zero_div, mul_zero, zero_add] at b
  refine (S.exc_sp_val_le f' f.thin hΔ ε1 le_rfl ..).trans (le_trans (GaussianFoundations.excess_mono₃ (inf_le_inf_left _ (S.fil_mono f.mem (x0 u)
    (max_le (by linarith) ((min_le_left _ _).trans (by linarith))) w1)) (Finset.inf_mono_fun fun e _ => ?_)) b)
  simp only [Stage.val, S.fil_one f'.mem]
  exact sup_le_sup (inf_le_inf_left _ le_top) (inf_le_inf le_top (OrderHomClass.mono S.right (step_mono _ (by linarith))))

end IsHorizontalMarking
end ShtukaTheory.Scaling
