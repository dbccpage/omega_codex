import Gln.GaussianModel.Foundations.Motives.Recurrence.Translation

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Filter Topology MeasureTheory Places Sheaf Galois Integers Integers.Symmetry Integers.Interpolation Probe Metric
open _root_.GaussianFoundations.Flow (line)
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] [Sheaves L] [Places L] [Sheaves L'] [Places L'] {𝒰 : Ultrafilter ℕ}
  (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (φ : Ext L₁ L') {P : ℕ → ℝ} {ℓ h : ℝ} {V : L₁.Div} {D : PrimeDivisors L Nat.Primes}

theorem sumRk_sup {X Y X' Y' : L.Sub Unit} {S : Set Site} (x : Bdl X ∧ On S X) (y : Bdl Y ∧ On S Y) (x' : Bdl X' ∧ On Sᶜ X') (y' : Bdl Y' ∧ On Sᶜ Y')
    (v a) : 1 - sumRk v a (X ⊔ X') (Y ⊔ Y') = (1 - sumRk v a X Y) * (1 - sumRk v a X' Y') := by
  have i {X Y : L.Sub Unit} (x : Bdl X ∧ On S X) (y : Bdl Y ∧ On Sᶜ Y) := apart_sheaf (On.indep_compl x.2 y.2)
  rw [sumRk_eq v a x.1 y.1, sumRk_eq v a x'.1 y'.1, sumRk_eq v a (Bdl.sup x.1 x'.1) (Bdl.sup y.1 y'.1), Cross.sheaf_sup_indep (On.indep_compl x.2 x'.2) x.1 x'.1,
    Cross.sheaf_sup_indep (On.indep_compl y.2 y'.2) y.1 y'.1, sup_sup_sup_comm, tail_sup (((i x x').sup_right (i x y')).sup_left ((i y x').sup_right (i y y')))]
  simp

theorem integral_thickDist (p : 0 < h) (X Y : L.Sub Unit) (P) : Integrable (thickDist D · h X Y) (window D ℓ P) ∧
    ∫ x, thickDist D x h X Y ∂window D ℓ P = lenDist (h • windowDiv D ℓ P) X Y / h := by
  have i : Integrable (thickDist D · h X Y) (window D ℓ P) := .of_mem_Icc 0 (dist X Y)
    (measurable_locDist X Y measurable_snd (measurable_depth.const_mul h)).aemeasurable (.of_forall fun _ => ⟨locDist_nonneg .., locDist_le ..⟩)
  rw [← setIntegral_univ, integral_window .univ i]
  simp only [windowDiv, lenDist, Finset.smul_sum, smul_smul, map_sum, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one]
  rw [Reduction.mul_distAt_primes D fun q _ => (mul_pos p (weight_pos q)).le, Finset.sum_div]
  refine ⟨i, Finset.sum_congr rfl fun q _ => ?_⟩
  simp only [Set.preimage_univ, setIntegral_univ, thickDist, ← mul_assoc h, integral_locDist_mul X Y (D.div_nonneg q) (mul_pos p (weight_pos q)), D.divisorDegree_div]
  field_simp

theorem frequently_near (p : 0 < h) (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv D ℓ (P n)) {X Y : ℕ → L.Sub Unit} {X' Y'} (x : Λ.To X X')
    (y : Λ.To Y Y') (b : ∀ n, Bdl (X n) ∧ Bdl (Y n)) {c s t : ℝ} (pos : 0 < c) (l : s < t) (l' : t ≤ 1)
    (heavy : ∀ᶠ n in 𝒰, c ≤ (window D ℓ (P n)).real {x | sumRk x.2 (h * depth D x) (X n) (Y n) ≤ s}) :
    ∃ᵐ v : L'.Place, order (φ.div V) v ≠ 0 ∧ rk (val v (φ X') ⊔ val v (φ Y')) < t := fun no => by
  simp only [not_and, not_lt] at no
  obtain ⟨S, cS, o, o'⟩ := Site.exists_large ((eventually_countable_forall.2 fun n => (eventually_on (X n)).and (eventually_on (Y n))).and
    ((eventually_on (φ X')).and (eventually_on (φ Y'))))
  have power (j : ℕ) : ∃ (A B : ℕ → L.Sub Unit) (A' B' : _), Λ.To A A' ∧ Λ.To B B' ∧ (∀ n, Bdl (A n) ∧ Bdl (B n)) ∧
      (∀ n v a, 1 - sumRk v a (A n) (B n) = (1 - sumRk v a (X n) (Y n)) ^ j) ∧
      ∀ v, 1 - rk (val v (φ A') ⊔ val v (φ B')) ≤ (1 - rk (val v (φ X') ⊔ val v (φ Y'))) ^ j := by
    induction j with
    | zero =>
      have t : Λ.To (fun _ => ⊥) (⊥ : L₁.Sub Unit) := by simpa using x.map (0 : Mat Unit Unit)
      exact ⟨_, _, _, _, t, t, by simp [sumRk_eq]⟩
    | succ j ih =>
      obtain ⟨A, B, A', B', a, a', k, e, le⟩ := ih
      obtain ⟨T, cT, u, u'⟩ := Site.exists_large ((eventually_countable_forall.2 fun n => (eventually_on (A n)).and (eventually_on (B n))).and
        ((eventually_on (φ A')).and (eventually_on (φ B'))))
      obtain ⟨g, d⟩ := Site.exists_disjoint cT cS
      replace k n := (k n).imp (Invariant.bdl_perm g) (Invariant.bdl_perm g)
      refine ⟨_, _, _, _, x.sup (Λ.to_perm g a), y.sup (Λ.to_perm g a'), fun n => ⟨Bdl.sup (b n).1 (k n).1, Bdl.sup (b n).2 (k n).2⟩, fun n v a => ?_, fun v => ?_⟩
      · rw [sumRk_sup ⟨(b n).1, (o n).1⟩ ⟨(b n).2, (o n).2⟩ ⟨(k n).1, On.compl (On.image (u n).1 g) d⟩ ⟨(k n).2, On.compl (On.image (u n).2 g) d⟩,
          sumRk_perm, e, pow_succ']
      have i := (On.indep ((On _).sup (on_val v o'.1) (on_val v o'.2)) (On.image ((On _).sup (on_val v u'.1) (on_val v u'.2)) g) d).rk_sup
      have := rk_mono (sup_le_sup ((val v).sup_le (φ X') (perm g (φ A'))) ((val v).sup_le (φ Y') (perm g (φ B'))))
      rw [val_perm, val_perm, sup_sup_sup_comm, ← (perm g).map_sup, i, Emb.rk_eq] at this
      simp only [Hom.map_sup, φ.map_perm, pow_succ']
      linarith [mul_le_mul_of_nonneg_left (le v) (sub_nonneg.2 (rk_le_one (val v (φ X') ⊔ val v (φ Y'))))]
  have s0 : 0 < 1 - s := by linarith
  obtain ⟨j, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.2 l') s0.le) ((div_lt_one s0).2 (by linarith))).const_mul
    (ddeg V)).eventually_lt_const (by simpa : ddeg V * 0 < c)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos s0 j)] at small
  obtain ⟨A, B, A', B', a, a', -, e, le⟩ := power j
  have lower : 2 * (1 - s) ^ j * c ≤ ddeg V * (2 - (rk A' + rk B')) - lenDist (h • V) A' B' / h := by
    refine ge_of_tendsto (((Λ.tendsto_divisorDegree V).mul ((a.tendsto_rk.add a'.tendsto_rk).const_sub 2)).sub
      ((tendsto_lenDist Λ a a' (smul_nonneg p.le v0)).div_const h)) (heavy.mono fun n k => ?_)
    obtain ⟨i, eq⟩ := integral_thickDist (D := D) (ℓ := ℓ) p (A n) (B n) (P n)
    have total : (window D ℓ (P n)).real .univ = ddeg (windowDiv D ℓ (P n)) := by
      simp [Measure.real, window_apply, windowDiv, D.divisorDegree_div, ENNReal.toReal_sum, (weight_pos _).le]
    refine ((mul_le_mul_of_nonneg_left (k.trans (measureReal_mono fun x m => ?_)) (by positivity)).trans (mul_meas_ge_le_integral_of_nonneg
      (f := fun x => 2 - (rk (A n) + rk (B n)) - thickDist D x h (A n) (B n)) (.of_forall fun x => ?_) ((integrable_const _).sub i) _)).trans_eq ?_
    · have d : 0 ≤ h * depth D x := mul_nonneg p.le (mul_nonneg (weight_pos _).le (order_nonneg ..))
      have : locRk x.2 (h * depth D x) (A n) (B n) ≤ sumRk x.2 (h * depth D x) (A n) (B n) :=
        (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const fun t m =>
          monotone_sumRk _ _ _ (mul_le_of_le_one_left d m.2)).trans (by simp)
      simp only [Set.mem_ofPred_eq, thickDist, locDist_eq] at m ⊢
      linarith [e n x.2 (h * depth D x), pow_le_pow_left₀ s0.le (sub_le_sub_left m 1) j]
    · simp only [Pi.zero_apply, thickDist, locDist_eq]; linarith [(locRk_le x.2 (h * depth D x) (A n) (B n)).trans (rk_le_one _)]
    · rw [integral_sub (integrable_const _) i]; simp [eq, total, hV]
  have w := φ.div_nonneg v0
  have upper : ddeg V * (2 - (rk A' + rk B') - 2 * (1 - t) ^ j) ≤ lenDist (h • V) A' B' / h := by
    convert integral_mono_ae ((integrable_order (φ.div V)).mul_const (2 - (rk A' + rk B') - 2 * (1 - t) ^ j))
      (integrable_locDist (φ A') (φ B') (integrable_order (φ.div V)) ((measurable_order (φ.div V)).const_mul h)) (no.mono fun v k => ?_) using 1
    · rw [integral_mul_const, integral_order w, φ.divisorDegree_div]
    · rw [integral_locDist_mul _ _ w p, ← map_smul, φ.distAt_eq, φ.divisorDegree_div]; simp [lenDist, mul_assoc, p.ne']
    by_cases z : order (φ.div V) v = 0
    · simp [z]
    refine mul_le_mul_of_nonneg_left ((le_locDist ..).trans' ?_) (order_nonneg ..)
    have := (le v).trans (pow_le_pow_left₀ (sub_nonneg.2 (rk_le_one _)) (sub_le_sub_left (k z) 1) j)
    simp only [rk_sup_eq_dist, Spec.rk_eq, φ.rk_eq] at this; linarith
  linarith

theorem _root_.GaussianFoundations.Motives.Recurrent.frequently_near {A : ℝ → L.Sub Unit} (r : Recurrent D A) {ξ ε : ℝ} (e : 0 < ε) (p : 0 < ℓ)
    (rank : ∀ t, rk (A t) = rk (A ξ)) (room : rk (A ξ) + 9 * ε ≤ 1) (cont : ∀ ⦃s t⦄, dist s t ≤ ℓ → dist (A s) (A t) ≤ ε) (far : Tendsto P 𝒰 atTop)
    (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv D ℓ (P n)) {X Y} (x : Λ.To (fun _ => A ξ) X) (y : Λ.To (fun n => A (ξ + -P n)) Y) :
    ∃ᵐ v : L'.Place, order (φ.div V) v ≠ 0 ∧ dist (val v (φ X)) (val v (φ Y)) ≤ 22 * ε := by
  obtain ⟨C, k⟩ := r.cheap ε e
  choose B b d l using k
  have lim {u : ℕ → ℝ} (h : ∀ᶠ n in 𝒰, u n ≤ ξ) := Λ.exists_lim (X := fun n => B (u n)) (.of_ht_le (C := |C| * Real.exp ξ) (h.mono fun n h =>
    ⟨b _, (div_one _).trans_le ((l _).trans (by gcongr; exact le_abs_self C))⟩))
  obtain ⟨X', x'⟩ := lim (.of_forall fun _ => le_rfl)
  obtain ⟨Y', y'⟩ := lim (u := fun n => ξ + -P n) (by simpa using far.eventually_ge_atTop 0)
  obtain ⟨h, o, c, pos, heavy⟩ := r.recurs {ξ} ε e ℓ p
  refine (Recurrence.frequently_near Λ φ (half_pos o) v0 hV x' y' (fun _ => ⟨b _, b _⟩) (s := rk (A ξ) + 8 * ε)
    (ENNReal.toReal_pos pos.ne' (ne_top_of_le_ne_top (measure_ne_top _ _) heavy.exists.choose_spec)) (by linarith) room
    ((far.eventually heavy).mono fun n k => ENNReal.toReal_mono (measure_ne_top _ _) (k.trans (measure_mono_ae ?_)))).mono fun v => .imp_right fun k => ?_
  · filter_upwards [ae_window D ℓ (P n)] with ω w g
    have h₁ : locDist ω.2 (h * depth D ω) _ _ ≤ ε := g ξ (by simp)
    have h₂ := locDist_le_add ω.2 (h * depth D ω) (A ξ) (A (ξ + -P n)) (A ξ) (A (ξ - Real.log ω.1))
    have h₃ := @cont (ξ + -P n) (ξ - Real.log ω.1) (by have := w.1; rw [Real.dist_eq]; clear * - this; grind)
    have part {s t : ℝ} (l : s ≤ t) := intervalIntegral.integral_mono_on l intervalIntegrable_const (integrable_sumRk ω.2 (h * depth D ω) (A ξ) (A (ξ + -P n)) s t)
      fun u m => monotone_sumRk ω.2 (A ξ) (A (ξ + -P n)) (mul_le_mul_of_nonneg_right m.1 (mul_pos o w.2).le)
    have h₄ := add_le_add (@part 0 2⁻¹ (by norm_num)) (@part 2⁻¹ 1 (by norm_num))
    rw [intervalIntegral.integral_add_adjacent_intervals (integrable_sumRk ..) (integrable_sumRk ..), ← locRk, ← mul_assoc 2⁻¹, inv_mul_eq_div] at h₄
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₄
    rw [dist_self, locDist_eq] at h₂
    show sumRk _ _ _ _ ≤ _
    linarith [sumRk_le_add ω.2 (h / 2 * depth D ω) (B ξ) (B (ξ + -P n)) (A ξ) (A (ξ + -P n)), (excess_le_dist₂ ..).trans (d ξ), (excess_le_dist₂ ..).trans (d (ξ + -P n)),
      rank (ξ + -P n), (rk_mono le_sup_left).trans (le_sumRk ω.2 (0 * (h * depth D ω)) (A ξ) (A (ξ + -P n))), (val ω.2).rk_eq (A ξ)]
  have near {u : ℕ → ℝ} {X X'} (x : Λ.To (fun n => A (u n)) X) (x' : Λ.To (fun n => B (u n)) X') :
      rk (val v (φ X)) = rk (A ξ) ∧ exc (val v (φ X)) (val v (φ X')) ≤ ε :=
    ⟨by simpa [rank, eq_comm] using x.tendsto_rk, ((val v).excess_spec_le ..).trans ((excess_le_dist₂ ..).trans
      (by simpa [dist_comm] using le_of_tendsto' (x'.tendsto_dist x) fun _ => d _))⟩
  obtain ⟨_, _⟩ := near x x'; obtain ⟨_, _⟩ := near y y'
  linarith [rk_sup_eq_dist (val v (φ X)) (val v (φ Y)), rk_le_rk_add_excess (val v (φ X) ⊔ val v (φ Y)) (val v (φ X') ⊔ val v (φ Y')),
    excess_sup_sup (val v (φ X)) (val v (φ Y)) (val v (φ X')) (val v (φ Y'))]

variable {Θ : Theta L} (j : Ext L L₁) (diag : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (j X))
include diag

theorem ae_pure_limit (F : Above Θ line) (p : 0 < ℓ) (far : Tendsto P 𝒰 atTop) (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv Θ.primes ℓ (P n))
    {ψ : PartialFieldEmb F.field L₁} (k : ∀ {B : L.Sub Unit}, F.field B → Λ.To (fun n => F.act (line.real (-P n)) B) (ψ B)) :
    ∀ᵐ v : L'.Place, order (φ.div V) v ≠ 0 → ∃ σ ∈ closedBall 1 ℓ, ∀ t, val v (φ (j (Θ.A t))) = val v (φ (ψ (F.act σ (Θ.A t)))) := by
  let q (B : L.Sub Unit) (v : L'.Place) (σ : line) := rk (val v (φ (j B)) ⊓ val v (φ (ψ (F.act σ B))))
  have eq {B} (m : F.field B) v σ : q B v σ = rk B - dist (val v (φ (j B))) (val v (φ (ψ (F.act σ B)))) / 2 := by simp [q, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, m]
  have le B v σ : q B v σ ≤ rk B := (rk_mono inf_le_left).trans (by simp)
  have cont {B} (m : F.field B) : Continuous ↿(q B) := ((continuous_const (y := rk B)).sub ((continuous_dist_val₂ (X := fun _ => φ (j B)) continuous_fst
    continuous_const ((φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ m) (F.act.continuous m))).comp continuous_snd)).div_const 2)).congr
      fun x => (eq m ..).symm
  have I := isCompact_closedBall (1 : line) ℓ
  have one {B} (b : Θ.field B) (pos : 0 < rk B) : ∀ᵐ v : L'.Place, order (φ.div V) v ≠ 0 → ∃ σ ∈ closedBall 1 ℓ, rk B ≤ q B v σ := by
    have m := F.le b
    have c := I.continuous_sSup (cont m)
    choose σ mem e max using fun v => I.exists_sSup_image_eq_and_ge ⟨1, by simp [p.le]⟩ ((cont m).uncurry_left (f := q B) v).continuousOn
    simp only [e] at c
    have abs v : |q B v (σ v)| ≤ 1 := (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _)
    have i := (integrable_order (φ.div V)).mul_bdd c.aestronglyMeasurable (.of_forall abs)
    have deg : ddeg V = ℓ := tendsto_nhds_unique (Λ.tendsto_divisorDegree V) (((PrimeWeights.tendsto_sum p.le).comp far).congr (by simp [hV, windowDiv, Θ.primes.divisorDegree_div]))
    have mean : ℓ ≤ (∫ v, order (φ.div V) v * q B v (σ v)) / rk B := le_of_forall_lt_imp_le_of_dense fun a l => (le_div_iff₀' pos).2 <|
      mean_le ((global Θ.primes p).isCode_of_theta F b) (fun z => (F.act z).rk_eq m) pos
        (((ENNReal.tendsto_toReal (by simp)).comp (PrimeWeights.tendsto_window Θ.primes p.le)).eventually_const_le (by simpa [p.le])) Λ φ far
        (Y := fun σ => ψ (F.act σ B)) (X := j B) hV (by simpa [m] using diag B) (fun σ => by simpa [m] using k (F.act.mem σ m)) c.measurable abs
        fun v σ i => max v σ (by simpa [abs_of_pos p] using i)
    have up := Eventually.of_forall (f := ae volume) fun v => mul_le_mul_of_nonneg_left (le B v (σ v)) (order_nonneg (φ.div V) v)
    have i' := (integrable_order (φ.div V)).mul_const (rk B)
    filter_upwards [(integral_eq_iff_of_ae_le i i' up).1 ((integral_mono_ae i i' up).antisymm (by
      rwa [integral_mul_const, integral_order (φ.div_nonneg v0), φ.divisorDegree_div, deg, ← le_div_iff₀ pos]))] with v e n
    exact ⟨_, mem v, (mul_left_cancel₀ n e).ge⟩
  have prod (s : Finset ℚ) : ∃ B, Θ.field B ∧ 0 < rk B ∧ ∀ v σ, rk B ≤ q B v σ → ∀ t ∈ s, rk (Θ.A t) ≤ q (Θ.A t) v σ := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊤, by simp⟩
    | cons t s _ ih =>
      obtain ⟨B, b, pos, h⟩ := ih
      simp only [Finset.forall_mem_cons]
      obtain z | z := le_or_gt (rk (Θ.A t)) 0
      · exact ⟨B, b, pos, fun v σ l => ⟨z.trans (rk_nonneg _), h v σ l⟩⟩
      obtain ⟨g, i⟩ := exists_indep (Θ.A t) B
      refine ⟨_, Θ.field.inf (Θ.mem t) (Θ.field.perm_mem g b), by simpa [i.rk_inf] using mul_pos z pos, fun v σ l => ?_⟩
      have e : q (Θ.A t ⊓ perm g B) v σ = q (Θ.A t) v σ * q B v σ :=
        rk_val_inf ((φ.comp j).toFieldEmbedding.toPartialFieldEmb _) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ) v (F.le (Θ.mem t)) (F.le b) i
      rw [e, i.rk_inf, Emb.rk_eq] at l
      have n B : 0 ≤ q B v σ := rk_nonneg _
      exact ⟨by nlinarith [le B v σ, n (Θ.A t)], h v σ (by nlinarith [le (Θ.A t) v σ, n B])⟩
  choose B b pos prod using prod
  filter_upwards [ae_all_iff.2 fun s => one (b s) (pos s)] with v h n
  have m t := F.le (Θ.mem t)
  obtain ⟨σ, i, all⟩ := I.inter_iInter_nonempty (fun t : ℚ => {σ | rk (Θ.A t) ≤ q (Θ.A t) v σ})
    (fun t => isClosed_le continuous_const ((cont (m t)).uncurry_left v)) fun s => (h s n).imp fun σ e => ⟨e.1, Set.mem_iInter₂.2 (prod s v σ e.2)⟩
  have c := Θ.uniformContinuous.continuous
  have c' := ψ.continuous (fun t => F.act.mem σ (m t)) ((F.act σ).continuous m c)
  exact ⟨σ, i, fun t => Rat.denseRange_cast.induction_on t (isClosed_eq (by fun_prop) ((val v).continuous.comp (φ.continuous.comp c'))) fun t =>
    dist_le_zero.1 (by linarith [eq (m t) v σ, (Set.mem_iInter.1 all t).out])⟩

theorem frequently_limit (c : GaussianFoundations.Curve L' line) (theta : ∀ z, c.A z = φ (j (Θ.A (line.pos z))))
    (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → c.C (φ X)) :
    ∃ᶠ y : c.Point in c.generic, ∃ P : ℕ → ℝ, Tendsto P 𝒰 atTop ∧ ∀ z, y (c.A z) = φ (Λ.lim fun n => Θ.A (line.pos z + -P n)) := by
  let F := Θ.cover.toAbove
  have code (ι : Type) [Finite ι] (B : L.Sub ι) (b : F.field B) := (global Θ.primes one_pos).isCode_of_theta F b
  have far {t : ℝ} (p : 0 < t) : Tendsto (fun n : ℕ => n * t) 𝒰 atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const p).mono_left Λ.le_atTop
  choose ψ low lim using fun i : ℝ => exists_low Λ F code j φ @diag const (far i.exp_pos)
  let O i := given F (φ.comp j) (φ.toFieldEmbedding.compPartialFieldEmb (ψ i))
  have disjoint : Pairwise (Function.onFun Disjoint O) := (pairwise_disjoint_on O).2 fun i k l => Set.disjoint_left.2 fun v h h' => by
    obtain ⟨σ, e, -⟩ := pure_of_given h
    obtain ⟨τ, e', -⟩ := pure_of_given h'
    obtain ⟨Y, n, y⟩ := Interpolation.exists_neutral Λ (code _ _ (F.le (Θ.mem (line.pos τ - line.pos σ)))).cheap (far (sub_pos.2 (Real.exp_lt_exp.2 l)))
    refine (c.gap_pos.trans_le (c.gap_le 1 (const _ _ n))).ne' ?_
    rw [theta, φ.dist_eq, ← dist_eq_zero.2 ((e 0).symm.trans (e' 0)),
      c.dist_val_const v ((low i).const (F.le (Θ.mem _))) ((low k).const (F.le (Θ.mem _)))]
    refine (tendsto_nhds_unique ((diag _).tendsto_dist y) (((lim i _).tendsto_dist (lim k _)).congr fun n => ?_)).trans (φ.dist_eq ..).symm
    rw [← (F.act (line.real (n * i.exp - line.pos σ))).dist_eq (F.le (Θ.mem _)) (F.le (Θ.mem _))]
    simp only [F.act_theta, line.pos_real, line.pos_one]; ring_nf
  refine c.frequently (p := fun Y => ∃ P : ℕ → ℝ, Tendsto P 𝒰 atTop ∧ ∀ z, Y z = φ (Λ.lim fun n => Θ.A (line.pos z + -P n))) fun D G hD cD cG => ?_
  have := cG.to_subtype
  have keeps n (g : Fin n → G) K (m : D K) : ∀ᶠ i in cocountable, ∀ z : Fin n → line, ∀ v ∈ O i,
      rk (val v (.pi fun k => perm (g k) (c.A (z k))) ⊓ val v K) = rk ((Lin.Sub.pi fun k => perm (g k) (c.A (z k))) ⊓ K) := by
    refine eventually_closed (.of_forall fun i => ?_) fun z =>
      eventually_rk_val (fun _ => isOpen_interior) disjoint (Bdl.pi fun k => Invariant.bdl_perm _ (c.bdl _)) (c.finiteHeight_of_const (hD m))
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun v _ => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨i, generic⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 (keeps n g)).exists
  obtain ⟨v, m⟩ := (low i).nonempty
  obtain ⟨s, e, -⟩ := pure_of_given m
  have k t := (low i).const (F.le (Θ.mem t))
  refine ⟨fun z => φ.toFieldEmbedding.compPartialFieldEmb (ψ i) (Θ.A (line.pos (z * s))), ⟨fun z => k _, fun n g z K hg hK => ?_⟩, ⟨v, 1, fun z => by simpa [theta] using e _⟩,
    _, tendsto_atTop_add_const_right _ (-line.pos s) (far i.exp_pos), fun z => by simp [← (lim i _).lim_eq, add_assoc]⟩
  rw [← generic n (fun k => ⟨g k, hg k⟩) K hK z v m, ← (val v).rk_eq,
    val_inf v (c.C.neutral (c.C.pi fun _ => c.C.perm _ (k _))) (c.C.neutral (hD hK))]
  simp only [Lax.map_pi, val_perm, line.pos_mul, ← e, theta, Ext.comp_apply]

end GaussianFoundations.Motives.Recurrence
