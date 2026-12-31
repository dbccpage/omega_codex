import Gln.GaussianModel.TensorProducts.Volume.Positive
import Gln.GaussianModel.TensorProducts.Base.GoodBands

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Real Filter Topology Theory Finset
open Hodge (scale)
open FormsAsCovers.Graph (spanOf)
open scoped Matrix

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R N : ι → ℝ} {G G' S : ι → Set P} {F X Y : ι → P → ℝ} {B ε : ℝ} {d : ℕ} {j : I}

theorem eventually_slope {a : Fin d} {φ} (h : IsLevelOneBump (FormsAsCovers.Tube.ι (Pi.single a 1)) ε φ) : ∀ᶠ g : Matrix (Fin d) (Fin d) ℝ in 𝓝 1, ∀ {c : Chain d} {t},
    t ∈ timesAt c (-log |g.det|) → (points c t : Set (Euc (Fin d))) = spanOf g →
      Reaches 2 c (-log |g.det|) ∧ 16⁻¹ ≤ slope c (-log |g.det|) φ * slope c (-log |g.det|) (Test.mirror φ) := by
  have small : ∀ᶠ g : Matrix (Fin d) (Fin d) ℝ in 𝓝 1, ∀ i j, |g i j| ≤ 2 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (continuous_id.matrix_elem i j).abs.continuousAt.eventually_le_const (by by_cases h : i = j <;> simp [h])
  have inv : Tendsto Inv.inv (𝓝 (1 : Matrix (Fin d) (Fin d) ℝ)) (𝓝 1) := by
    simpa using (continuousAt_matrix_inv (1 : Matrix (Fin d) (Fin d) ℝ) (by simpa using continuousAt_inv₀ (one_ne_zero (α := ℝ)))).tendsto
  have big : ∀ᶠ g : Matrix (Fin d) (Fin d) ℝ in 𝓝 1, 2⁻¹ ≤ φ (vec (WithLp.toLp 2 (g *ᵥ FormsAsCovers.Tube.ι (Pi.single a 1))) 0) :=
    (φ.continuous.comp (by fun_prop)).continuousAt.eventually_const_le (by simp only [Function.comp_apply, Matrix.one_mulVec, WithLp.toLp_ofLp, h.one]; norm_num)
  have det := (continuous_id (X := Matrix (Fin d) (Fin d) ℝ)).matrix_det.tendsto' 1 1 Matrix.det_one
  filter_upwards [small, inv.eventually small, big, inv.eventually ((continuous_id.matrix_transpose.tendsto' 1 1 Matrix.transpose_one).eventually big),
    det.eventually_ne one_ne_zero, det.abs.eventually_le_const (u := 2) (by simp)] with g s₁ s₂ b₁ b₂ ne le c t m e
  have r : Reaches 2 c (-log |g.det|) := ⟨.mkOfDetNeZero g ne, fun i j => ⟨s₁ i j, by simpa using s₂ i j⟩, FormsAsCovers.Graph.GraphBandOrders.stays_join m.1 m.2.1 e, position_join _⟩
  have one := b₁.trans (le_hasSum (hasSum_points m.1 m.2.1 h.level) ⟨_, e.ge ⟨Pi.single a 1, rfl⟩⟩ fun _ _ => h.nonneg _)
  have two := (le_hasSum (hasSum_dual (g := .mkOfDetNeZero g ne) m.1 m.2.1 e h.level_mirror) (Pi.single a 1) fun _ _ => h.mirror_nonneg _).trans
    (mul_le_mul_of_nonneg_right le (h.mass_nonneg m).2)
  rw [Test.mirror_mirror] at two
  have : 8⁻¹ ≤ c.mass 1 t (Test.mirror φ) := by linarith [(div_le_div_of_nonneg_right (add_le_add b₂ (h.nonneg _)) zero_le_two).trans two]
  exact ⟨r, by rw [slope, slope, mass_eq r.start_mem m h.level, mass_eq r.start_mem m h.level_mirror]; nlinarith⟩

variable (R G S F X Y B j) in
structure Cutoff : Prop where
  times : Times R (fun _ => B) G S X Y j
  good : (whole R G).Good F
  mem (i) : ∀ p ∈ G i, 0 < F i p → p ∈ S i
  big (i) : ∀ p ∈ G i, |spot 0 p| < 8⁻¹ → Reaches 2 (chain j p) (spot 0 p) → 2 * lasts j p ≤ F i p

theorem Cutoff.mono (h : Cutoff R G S F X Y B j) (l : ∀ i, G' i ⊆ G i) : Cutoff R G' S F X Y B j :=
  ⟨h.times.mono fun i => Set.inter_subset_inter_left _ (l i), h.good.le ⟨l, .refl, .zero⟩, fun i p m => h.mem i p (l i m), fun i p m => h.big i p (l i m)⟩

def part (j : I) (F : P → ℝ) (p : P) : ℝ := max (min (lasts j p) (F p)) 0

theorem part_le (F : P → ℝ) (p) : |part j F p| ≤ lasts j p := (abs_of_nonneg (le_max_right ..)).trans_le (max_le (min_le_left ..) (FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..))

theorem pos_of_part {F : P → ℝ} {p} (h : part j F p ≠ 0) : 0 < lasts j p ∧ 0 < F p := lt_min_iff.1 (not_le.1 (mt max_eq_right h))

theorem carried_part {V} (e : (whole R G).Near (fun i => part j (F i)) V) (h : ∀ i, ∀ p ∈ G i, 0 < F i p → p ∈ S i) : Carried R G S V j :=
  .near (.of_le .refl fun i p m => by
    by_cases k : p ∈ S i; · simpa [k] using part_le ..
    simpa [k] using not_not.1 fun ne => k (h i p m (pos_of_part (j := j) ne).2)) e.symm

theorem Cutoff.good_part (h : Cutoff R G S F X Y B j) {c : ℝ} (z : 0 ≤ c) : (whole R G).Good fun i => part j fun p => F i p - c * lasts j p := by
  classical
  have g : (whole R G).Good fun i p => if p ∈ S i then lasts j p else X i p - Y i p := good_of_near (h.times.1.sub h.times.2) <|
    negligibleOn_of_inter_of_diff S (NegligibleOn.congr h.times.near fun i p m => by simp [m.2]) (.of_eq_zero fun i p m => by simp [m.2])
  have g' := h.good.sub (g.const_mul (.const c))
  have v := g.size.min g'.size
  refine ((g.min g' v).max .zero (v.max .zero)).congr fun i p m => ?_
  split_ifs with k; · rfl
  have zero (e : ℝ) : max (min e (F i p - c * e)) 0 = 0 := max_eq_right (min_le_iff.2 ((le_total e 0).imp_right fun _ => by nlinarith [not_lt.1 (mt (h.mem i p m) k)]))
  exact (zero _).trans (zero _).symm

variable (ϖ : Projection (deg (P := P)))

theorem exists_cusp_in_tube_of_cutoff (R : ι → ℝ) (j : I) (B : ℝ) : ∃ ε > 0, ∃ V ∈ 𝓝 (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ), ∃ y, Mono (own ϖ j) (2 * (n j - 1)) y ∧ ∀ᶠ N in wide R,
    ∀ {S F X Y}, Cutoff R (above N) S F X Y B j → ∃ U y' θ, letI W i := part j fun p : P => F i p - 1 * lasts j p
      (∀ i p, 0 ≤ θ i p) ∧ Normed R U ∧ (whole R (above N)).Near W U ∧ Moves R (above N) U y' θ (fun i => (-cl (X i) * cl (Y i)) ^ (n j - 1)) ∧
      (∀ C : ι → Cls P, (∀ {u v}, Normed R v → (whole R (above N)).Near u v → (∀ i, ∀ p ∈ above N i, u i p ≠ 0 → z' p = 0) → IsNegligibleClass R fun i => C i * cl (v i)) →
        Agree R C (fun _ => y) y') ∧
      (∀ {T a}, Within R (above N) T a → Within R (above N) (fun i => {p ∈ T i | ∀ σ, |σ| < ε → tau p σ ≤ W i p}) fun i => a i * y' i) ∧
      ∀ i, ∀ p ∈ above N i, ∀ g ∈ V, ∀ t ∈ timesAt (chain j p) (-log |g.det|), (points (chain j p) t : Set (Euc (Fin (n j)))) = spanOf g →
        spot 0 p = -log |g.det| ∧ Reaches 2 (chain j p) (spot 0 p) ∧ W i p = lasts j p ∧ 16⁻¹ ^ (n j - 1) ≤ θ i p := by
  obtain ⟨b, o, ne⟩ := (Fin.nontrivial_iff_two_le.2 (two_le P j)).exists_pair_ne
  obtain ⟨ε, pos, cusp⟩ := exists_cusp ne
  choose φ spike using fun a : Fin (n j) => exists_spike (FormsAsCovers.Tube.ι (Pi.single a 1)) (lt_min pos one_pos)
  have zero (a) : φ a 0 = 0 := by_contra fun h => by simpa using (PiLp.norm_apply_le _ a).trans_lt (lt_min_iff.1 ((spike a).support h).2).2
  obtain ⟨w, w0, A, halved, ex⟩ := exists_halved_and_mem_own ϖ j (lt_min (half_pos pos) (inv_pos.2 (Hodge.scale_pos (n := n j) (B := B))))
  choose M u mem val using ex
  have bu (φ) : Normed R fun _ => u φ := .const (isDivisor_of_mem_own ϖ (mem φ))
  have near : ∀ᶠ g : Matrix (Fin (n j)) (Fin (n j)) ℝ in 𝓝 1, |(-log |g.det|)| < 8⁻¹ :=
    (continuous_id.matrix_det.abs.continuousAt.log (by simp)).neg.abs.eventually_lt_const (by simp)
  refine ⟨min ε 8⁻¹, by positivity, _, near.and (eventually_all.2 fun a => eventually_slope (spike a)), ∏ a ∈ univ.erase o, -cl (u (Test.mirror (φ a))) * cl (u (φ a)), ?_, ?_⟩
  · refine (Mono.prod fun a _ => Mono.mul (j := 1) ?_ (.of (mem _))).cast (by simp [mul_comm])
    let _ := @ratField _ (Factors.neZero P j)
    obtain ⟨v, d, e⟩ := mem (Test.mirror (φ a))
    exact map_neg cl (u _) ▸ Mono.of ⟨(-1 : ℝ) • v, d.out.const_mul _, by rw [lift_smul, e, neg_one_smul]⟩
  filter_upwards [wide_bounded, eventually_halves P j (.const B), wide_ge (.const (2 / w)), wide_ge (.const ((scale (n j) B / w + 1) ^ n j)),
    eventually_all.2 fun a => wide_ge (.const (M (φ a) : ℝ)), eventually_all.2 fun a => wide_ge (.const (M (Test.mirror (φ a)) : ℝ))] with N bN halves l₁ l₂ l₃ l₄ S F X Y h
  have nonneg (p : P) : 0 ≤ lasts j p := FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..
  have graph {i p} (m : p ∈ above N i) {σ b} (r : Reaches b (chain (P := P) j p) σ) : tau p σ ≠ 0 := (r.dwell_pos.trans_le (dwell_le_tau m.choose_spec.2.2 r)).ne'
  have early (a i p m) := val (φ a) p (above_nat (l₃ a) i m)
  have late (a i p m) := val (Test.mirror (φ a)) p (above_nat (l₄ a) i m)
  have tube {i p} (m : p ∈ above N i ∩ S i) {φ : Test (Fin (n j)) ℝ} (l : φ.level ∣ 1) : (chain j p).before 1 (finish (chain j p) (spot 0 p)) φ = A p φ := by
    have r := h.times.reaches i p m
    obtain ⟨q, big, pr, z⟩ := m.1
    obtain ⟨x, k⟩ := halved p q z
    have e := finish_eq r w0 k.clean (k.dirty.mono (min_le_right ..) le_rfl) (by rw [leg_eq_of_zp_pos pr (by rwa [chain_fibreAt])]; exact (l₂ i).trans_lt big)
    rw [k.eq_before r e l, e]
  obtain ⟨U, bU, eU⟩ := h.good_part zero_le_one
  obtain ⟨U', bU', eU'⟩ := h.good_part le_rfl
  simp only [zero_mul, sub_zero] at eU'
  have wider (a) := (halves h.times (carried_part eU' h.mem) (spike a).level (bu (φ a))).1 (.of_eq fun i p m => (tube m (spike a).level).trans (early a i p m.1).symm)
  choose v bv _ ev _ using fun a => (wider a).out bU'.normed .refl
  replace ev (a) := ((wider a).near eU').trans (ev a)
  have t : Times R _ (above N) (fun i => {p ∈ S i | lasts j p ≤ F i p}) X Y j := h.times.mono fun _ _ m => ⟨m.1, m.2.1⟩
  have c : Carried R (above N) (fun i => {p ∈ S i | lasts j p ≤ F i p}) U j := carried_part eU fun i p m l => ⟨h.mem i p m (by linarith [nonneg p]), by linarith⟩
  have full {i p} (l : lasts j p ≤ F i p) : part j (F i) p = lasts j p := by rw [part, min_eq_left l, max_eq_left (nonneg p)]
  have first (a) {i p} (m : p ∈ above N i ∩ {p ∈ S i | lasts j p ≤ F i p}) : (chain j p).before 1 (onset (chain j p) (spot 0 p)) (φ a) =
      u (φ a) p - (above N i ∩ S i).indicator (fun p => slope (chain j p) (spot 0 p) (φ a)) p * part j (F i) p := by
    have k : p ∈ above N i ∩ S i := ⟨m.1, m.2.1⟩
    rw [early a i p m.1, ← tube k (spike a).level, Set.indicator_of_mem k, full m.2.2, before_eq (t.reaches i p m) (spike a).level ⟨sub_le_self _ (nonneg p), le_rfl⟩]; ring
  have inside {i p} (m : p ∈ above N i) {σ} (l : |σ| < 8⁻¹) (r : Reaches 2 (chain j p) σ) :
      spot 0 p = σ ∧ p ∈ above N i ∩ {p ∈ S i | lasts j p ≤ F i p} ∧ part j (fun p => F i p - 1 * lasts j p) p = lasts j p := by
    obtain rfl := spot_eq (α := 0) (graph m r) (by rw [sub_zero]; linarith)
    have := h.big i p m l r
    have pos : 0 < lasts j p := r.dwell_pos
    exact ⟨rfl, ⟨m, h.mem i p m (by linarith), by linarith⟩, by rw [part, min_eq_left (by linarith), max_eq_left pos.le]⟩
  have moves := Moves.prod (s := univ.erase o) fun a _ => ((halves t c (spike a).level_mirror (bu (Test.mirror (φ a)))).1
    (.of_eq fun i p m => (tube ⟨m.1, m.2.1⟩ (spike a).level_mirror).trans (late a i p m.1).symm)).neg.mul
    ((halves t c (spike a).level ((bu (φ a)).sub (bv a))).2 (.trans (.of_eq fun _ _ => first a) (Near.refl.sub (NegligibleOn.mono (ev a) fun _ _ => (·.1)))))
  simp only [prod_const, card_erase_of_mem (mem_univ _), card_fin] at moves
  refine ⟨U, _, _, fun i p => prod_nonneg fun a _ => have k (p m) := (spike a).mass_nonneg (t.reaches i p m).start_mem
    mul_nonneg (Set.indicator_nonneg (fun p m => (k p m).2) p) (Set.indicator_nonneg (fun p m => (k p m).1) p),
    bU.normed, eU, moves, fun C kills => .prod fun a _ => (Agree.refl (Bdd.cl (bu _)).neg).mul ⟨.cl (bu _), .cl ((bu _).sub (bv a)), ?_⟩, fun k => ?_,
    fun i p m g ⟨near, big⟩ t T e => ?_⟩
  · simpa only [cl_sub, sub_sub_cancel] using kills (bv a) (ev a) fun i p m ne =>
      z'_of_tau (graph m (h.times.reaches i p (Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul ne))))
  · have dies (a) := Within.of_near (G := above N) ((Normed.const (.of_unit ((chains P j).unit (Test.mirror (φ a))))).sub (bu (Test.mirror (φ a)))) .refl
    simp only [cl_sub, cl_unit ((chains P j).unit _), zero_sub] at dies
    refine (k.mul_prod fun a => (dies a).mul (.of_near ((bu _).sub (bv a)) (Near.refl.sub (ev a)))).mono fun i p m ⟨T, all⟩ => ⟨T, fun σ l => ?_⟩
    obtain e | ne := eq_or_ne (tau p σ) 0; · exact e.trans_le (le_max_right ..)
    have ⟨q, big, pr, z⟩ := m
    obtain ⟨x, k⟩ := halved p q z
    replace all (a) (h : a ≠ o) := all a (by simpa)
    have key {y} (le : y ≤ x) (old : ∀ a ≠ o, ∃ t < y, ∃ v ∈ points (chain j p) t, ‖v - FormsAsCovers.Tube.ι (Pi.single a 1)‖ < min ε 1) :
        Reaches 2 (chain j p) σ ∧ finish (chain j p) σ = x ∧ (y ≤ x - densityTime (chain j p) σ → densityTime (chain j p) σ = tau p σ) := by
      choose! t lt v mv nv using old
      obtain ⟨r, top, lt⟩ := (((eventually_all.2 fun a => eventually_imp_distrib_left.2 fun h => eventually_gt_nhds (lt a h)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := .Iio y))).exists
      refine (cusp (r := r) pr ((div_le_iff₀' w0).1 ((l₁ i).trans big.le)) (by rwa [chain_fibreAt]) (by rwa [chain_zp', zp'_pos_iff pr ne]) (Factors.obeys j z)
        (fun _ => (tau_ne_zero_iff pr z ne).1) (lt_min_iff.1 l).1 k.clean (fun X => ?_) (lt_of_lt_of_le lt le) fun a h => ⟨⟨v a, FormsAsCovers.Tube.points_mono _ (top a h).le (mv a h),
          (lt_min_iff.1 (nv a h)).1⟩, ?_⟩).imp_right (.imp_right fun f l => f (lt_of_lt_of_le lt l))
      · exact (k.dirty X).imp fun _ h => ⟨h.1, h.2.1, (le_min_iff.1 h.2.2).1.trans_lt (half_lt_self pos)⟩
      exact (k.exists_mem_perp_norm_sub_lt (spike a) (zero a) (late a i p m ▸ (sub_ne_zero.1 (all a h).1).symm)).imp fun _ h => ⟨h.1, h.2.1, (lt_min_iff.1 h.2.2).1⟩
    obtain ⟨r, rfl, -⟩ := key le_rfl fun a ne => k.exists_mem_points_norm_sub_lt (spike a) (zero a) fun e => (all a ne).2 <| by
      by_cases s : p ∈ above N i ∩ S i
      swap; · simp [Set.indicator_of_notMem s, early a i p m, e]
      have r := h.times.reaches i p s
      have old := Label.le_before (N := .sym 1) k.sharp r.start_mem.2.1 (FormsAsCovers.Tube.fits (spike a).level) (spike a).nonneg
      have sum := (tube s (spike a).level).trans e
      rw [before_eq r (spike a).level ⟨sub_le_self _ (nonneg p), le_rfl⟩, sub_sub_cancel] at sum
      rw [zero, zero_mul] at old
      have : slope (chain j p) (spot 0 p) (φ a) = 0 := ((spike a).mass_nonneg r.start_mem).1.eq_of_not_lt' fun l => (add_pos_of_nonneg_of_pos old (mul_pos l r.dwell_pos)).ne' sum
      simp [Set.indicator_of_mem s, early a i p m, e, this]
    obtain ⟨rfl, s, e⟩ := inside m (lt_min_iff.1 l).2 r
    exact ((key (sub_le_self _ (nonneg p)) fun a ne => (spike a).exists_of_before k.sharp r.start_mem.2.1 (zero a) ((first a s).trans_ne (all a ne).2)).2.2 le_rfl).ge.trans e.ge
  obtain ⟨eq, s, all⟩ := inside m near (big o T e).1
  refine ⟨eq, eq ▸ (big o T e).1, all, (prod_le_prod₀ (f := fun _ => 16⁻¹) (by simp) fun a _ => ?_).trans_eq' (by simp)⟩
  rw [Set.indicator_of_mem s, Set.indicator_of_mem s, eq, mul_comm]; exact (big a T e).2

theorem not_negligible [Nonempty I] {S : I → ι → Set P} {F X Y : I → ι → P → ℝ} {B : I → ℝ} (large : ∀ T, ∃ i, T ≤ R i) (bN : Bounded R N)
    (h : ∀ j, Cutoff R (above N) (S j) (F j) (X j) (Y j) (B j) j) {H} {S' : I → ι → Set P} (bH : Bounded R H) (times : ∀ j, Times R H (above N) (S' j) (X j) (Y j) j)
    {V W} (bV : Normed R V) (c : ∀ j, Carried R (above N) (S' j) V j) (e : (whole R (above N)).Near W V)
    (pos : ∀ i, ∀ p ∈ above N i, 0 ≤ W i p) {K : ℝ} (big : ∀ i, ∀ p ∈ above N i, (∀ j, lasts j p < F j i p) → ∃ j, lasts j p ≤ K * W i p) :
    ¬Negligible R fun i => deg (cl z * (cl (V i) * corners X Y univ i)) := fun small => by
  obtain ⟨ϖ⟩ := Setting.projection P
  obtain ⟨T, nef, single, joint⟩ := exists_rest ϖ
  choose ε ε0 U hU y mono cusp using fun j => exists_cusp_in_tube_of_cutoff ϖ R j (B j)
  obtain ⟨ρ, ρ0, ρ1, ρε⟩ := ((eventually_le_nhds (by simp : (0 : ℝ) < 1 / 8)).and (eventually_all.2 fun j => eventually_lt_nhds (half_pos (ε0 j)))).exists_gt
  obtain ⟨Γ, based, band⟩ := exists_mem_based_eq_band ϖ contDiff_plateau (plateau_compact (a := 0 - ρ) (b := 0 + ρ) (by linarith) ρ0) fun _ => plateau_nonneg (by linarith) ρ0
  choose M C D X' Y' dD dX dY ne where_ using fun j => single j _ (inter_mem (hU j)
    (((continuous_id (X := Matrix (Fin (n j)) (Fin (n j)) ℝ)).matrix_det.abs.continuousAt.log (by simp)).neg.abs.eventually_le_const (u := ρ) (by simpa)))
  obtain ⟨L, bL, le, high, cusp⟩ := (wide_bounded.and ((wide_ge bN).and ((eventually_all.2 fun j => wide_ge (.const (M j : ℝ))).and (eventually_all.2 cusp)))).exists
  have sub := above_anti (P := P) le
  have prime := hasPrime_above (P := P) bL
  replace h (j) := (h j).mono sub
  choose A y' θ θ0 bA eA moves agree within lower using fun j => cusp j (h j)
  have bΓ : Normed R fun _ => Γ := .const (divisor_of_based ϖ based)
  have eΓ : (whole R (above L)).Near (fun _ => strip ρ 0) fun _ => Γ := .of_eq fun _ p m => (band p _ m.choose_spec.2.2).symm
  replace agree (j) := agree j (fun _ => cl z * cl Γ) fun {u v} b e fin => by
    have slim : (whole R fun i => {p ∈ above L i | u i p ≠ 0}).Slim fun i p => |u i p| :=
      slim_of_normed_of_near b.abs (NegligibleOn.mono (e.max e.neg) fun _ _ => (·.1)) (by simp)
    have null := (hasVerticalGraphs_full (𝒯 := whole R fun i => {p ∈ above L i | u i p ≠ 0}) (L := fun _ => 1) (fun _ _ m => z_of_over m.1) (by simp) (.const _)).null_strip
      (α := fun _ => 0) ρ0 (fun _ => by simp; linarith) slim fun i p m _ => fin i p m.1 m.2
    obtain ⟨_, -, -, -, k⟩ := (prime.moves (θ := fun _ _ => 0) (x := fun _ _ => 0) (V := v) (.const slim (.const _)) (fun _ _ m => abs_pos.2 m.2) (null.congr (by simp)) bΓ
      (NegligibleOn.mono eΓ fun _ _ => (·.1)) (.const .zero) .refl (.near (.of_le .refl fun _ _ _ => le_rfl) (NegligibleOn.mono e.symm fun _ _ => (·.1)))
      ((NegligibleOn.mono e.symm fun _ => Set.sdiff_subset).congr fun i p m => by simp [not_not.1 (m.2 ⟨m.1, ·⟩)])).out b .refl
    exact k.congr fun _ => by simp; ring
  have key (J : Finset I) : ∃ W V : ι → P → ℝ, Normed R V ∧ (∀ j ∈ J, (whole R (above L)).Below V (A j)) ∧ (whole R (above L)).Near (fun i p => (∏ j ∈ J, θ j i p) * W i p) V ∧
      (∀ i p t, t ≤ W i p ↔ t ≤ strip ρ 0 p ∧ ∀ j ∈ J, t ≤ part j (fun p => F j i p - 1 * lasts j p) p) ∧
      IsNegligibleClass R fun i => cl z * (cl Γ * ∏ j ∈ J, y j) - cl z * (cl (V i) * corners X Y J i) := by
    obtain ⟨W, V, b, e, least⟩ : ∃ W V, Normed R V ∧ (whole R (above L)).Near W V ∧ (∀ j ∈ J, ∀ i p, |V i p| ≤ |A j i p|) ∧
        ∀ i p t, t ≤ W i p ↔ t ≤ strip ρ 0 p ∧ ∀ j ∈ J, t ≤ part j (fun p => F j i p - 1 * lasts j p) p := by
      induction J using cons_induction with
      | empty => exact ⟨_, _, bΓ, eΓ, by simp⟩
      | cons j J _ ih =>
        obtain ⟨W, V, b, e, le, least⟩ := ih
        have z (i p) := (least i p 0).2 ⟨strip_nonneg ρ0 p, fun _ _ => le_max_right ..⟩
        refine ⟨fun i p => min (part j (fun p => F j i p - 1 * lasts j p) p) (W i p), _, (bA j).abs.min b.abs,
          .trans (.of_eq fun i p _ => (congrArg₂ min (abs_of_nonneg (le_max_right ..)) (abs_of_nonneg (z i p))).symm) (((eA j).max (eA j).neg).min (e.max e.neg)), ?_, ?_⟩
        · simp +contextual [abs_of_nonneg, le]
        simp only [le_min_iff, least, forall_mem_cons, and_left_comm, implies_true]
    have all := Moves.prod (V := V) fun j m => (⟨(moves j).1, (moves j).2, (moves j).3, fun b u => (moves j).out b (u.trans ⟨_, _, .const 1, .zero, by simpa using least.1 j m⟩)⟩ : Moves R (above L) V _ (θ j) _)
    obtain ⟨V', b', ⟨Q, δ, bQ, d, u⟩, e', three⟩ := all.out b .refl
    refine ⟨W, V', b', fun j m => .trans ⟨Q, δ, bQ, d, fun i p _ => u i p⟩ (Below.refl.abs.of_le fun i p _ => least.1 j m i p), (all.near e).trans e', least.2, ?_⟩
    have inside (J : Finset I) : Within R (above L) (fun i => {p | strip ρ 0 p - W i p ≠ 0 ∧ ∀ j ∈ J, ∀ σ, |σ| < ε j → tau p σ ≤ part j (fun p => F j i p - 1 * lasts j p) p})
        fun i => cl (fun p => Γ p - V i p) * ∏ j ∈ J, y' j i := by
      induction J using cons_induction with
      | empty => simpa using Within.of_near (bΓ.sub b) (eΓ.sub e)
      | cons j J _ ih => simp only [prod_cons, mul_comm (y' j _), ← mul_assoc, forall_mem_cons]; exact (within j ih).mono fun _ _ _ m => ⟨m.1.1, m.2, m.1.2⟩
    have two := (inside J).isNegligibleClass_cl_mul prime fun i p _ ⟨ne, all⟩ => ne <| sub_eq_zero.2 <| ((least.2 i p _).1 le_rfl).1.antisymm' <| (least.2 i p _).2 ⟨le_rfl, fun j m => by
      obtain e | ne := eq_or_ne (strip ρ 0 p) 0; · exact e.trans_le (le_max_right ..)
      obtain ⟨σ, l, -, le⟩ := exists_of_strip ρ0 ρ1 ne
      exact le.trans (all j m σ (by rw [sub_zero] at l; linarith [ρε j]))⟩
    exact (((Agree.prod (s := J) fun j _ => agree j).negl.add two).add three).congr fun _ => by rw [cl_sub, corners]; ring
  have carried (j) : Carried R (above L) (S j) (A j) j := carried_part (eA j) fun i p m l => (h j).mem i p m (by linarith [FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg (chain j p) (spot 0 p)])
  obtain ⟨j, zero⟩ := joint Γ based y mono <| by
    obtain ⟨w, v, b, -, near, least, negl⟩ := key univ
    choose Q bQ top using fun j => (moves j).bound
    have := negligible_of_below bL (fun _ => bH) (fun j => (times j).mono fun i => Set.inter_subset_inter_left _ (sub i)) .one (J := univ) bV
      (fun j _ => (c j).shrink sub) (NegligibleOn.mono e sub)
      (fun i p m => pos i p (sub i m)) b (.near (.of_le_mul ((Bounded.prod (s := univ) fun j _ => bQ j).mul (.const |K|)) fun i p m => ?_) near.symm) (by simpa)
    · exact Negligible.eq_zero ((negl.deg.add this).congr (by simp)) large
    have z := (least i p 0).2 ⟨strip_nonneg ρ0 p, fun _ _ => le_max_right ..⟩
    have le (j) := ((least i p _).1 le_rfl).2 j (mem_univ _)
    have pos := pos i p (sub i m)
    rw [mul_assoc]
    refine norm_mul_le_of_le (α := ℝ) ((abs_prod ..).trans_le (prod_le_prod₀ (by simp) fun j _ => top j i p m)) ((abs_of_nonneg z).trans_le ?_)
    obtain e | z := z.eq_or_lt; · rw [← e]; positivity
    obtain ⟨j, l⟩ := big i p (sub i m) fun j => by linarith [(pos_of_part (z.trans_le (le j)).ne').2]
    grw [le j, le_abs_self (part ..), part_le, l, ← le_abs_self K]
  obtain ⟨w, v, b, below, near, least, negl⟩ := key {j}
  simp only [prod_singleton, mem_singleton, forall_eq] at below near least negl
  have there (i p) (m : p ∈ above L i) (ne : D j p ≠ 0) : p ∈ S j i ∧ X' j p = finish (chain j p) (spot 0 p) ∧ Y' j p = onset (chain j p) (spot 0 p) ∧
      |D j p| ≤ 16 ^ (n j - 1) * |C j| * (θ j i p * w i p) := by
    obtain ⟨lt, le, g, ⟨mem, short⟩, span, times⟩ := where_ j p (above_nat (high j) i m) ne
    obtain ⟨eq, r, all, big⟩ := lower j i p m g mem _ (times.ge ⟨le_rfl, lt⟩) span
    rw [← eq, timesAt_eq, Set.Ico_eq_Ico_iff (.inr lt)] at times
    have pos : 0 < lasts j p := r.dwell_pos
    refine ⟨(h j).mem i p m (by linarith [(pos_of_part (all.trans_ne pos.ne')).2]), times.2.symm, times.1.symm, ?_⟩
    have := (least i p (lasts j p)).2 ⟨have le := dwell_le_tau m.choose_spec.2.2 r; le.trans (strip_eq ρ0 ρ1 (pos.trans_le le).ne' (by simpa [eq] using short)).ge, all.ge⟩
    rw [← times.1, ← times.2, sub_sub_cancel] at le
    have z := pos.le.trans this
    grw [le, ← big, ← this, ← le_abs_self (C j)]
    exact le_of_eq (by rw [inv_pow]; field_simp)
  have z (i p) := mul_nonneg (θ0 j i p) ((least i p 0).2 ⟨strip_nonneg ρ0 p, le_max_right ..⟩)
  have := negligible_of_below bL (fun _ => .const _) (fun j => (h j).times) (nef j).choose_spec (J := {j}) b (by simpa using below.trans (carried j)) near
    (fun i p _ => z i p) (.const (dD j)) (.of_le_mul (.const (16 ^ (n j - 1) * |C j|)) fun i p m => (eq_or_ne (D j p) 0).elim
      (fun e => by rw [e, abs_zero]; exact mul_nonneg (by positivity) (z i p)) fun ne => (there i p m ne).2.2.2)
    ((negl.mul (nef j).choose_spec.bdd).deg.neg.congr fun _ => by simp [sub_mul, zero])
  have t := (h j).times
  have same {u v x} (du : IsDivisor u) (b : Normed R v) (e : (whole R fun i => above L i ∩ S j i).Near x v) (eq : ∀ i, ∀ p ∈ above L i, D j p ≠ 0 → u p = x i p) :=
    prime.agree (.const (dD j)) (.const du) b <| negligibleOn_of_inter_of_diff (fun _ => {p | D j p ≠ 0})
      ((NegligibleOn.mono e fun i p m => ⟨m.1, (there i p m.1 m.2).1⟩).of_le fun i p m => by simp [abs_of_nonneg, eq i p m.1 m.2]) (.of_eq_zero fun i p m => by simp [not_not.1 m.2])
  have last := (((same (dX j) t.1 t.finish fun i p m ne => (there i p m ne).2.1).neg.mul (same (dY j) t.2 t.onset fun i p m ne => (there i p m ne).2.2.1)).pow (n j - 1)).negl
  exact ne j (Negligible.eq_zero (((last.mul (nef j).choose_spec.bdd).deg.add this).congr fun _ => by rw [← map_add, corners, prod_singleton]; congr 1; ring) large)

end GaussianTensorProducts.Volume
