import Gln.GaussianModel.Foundations.Moduli.Height.ConjugateKernels
import Gln.GaussianModel.Foundations.Moduli.Height.DirectImage

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Galois Topology Set GaussianFoundations.Flow
open Filter (Tendsto atTop)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {X Z H : L.Sub Unit} {F : SubField L} {s ε : ℝ}

namespace Height

theorem exists_bounded (x : c.Alg X) (o : On c.σ.sitesᶜ X) (pos : 0 < ε) : ∃ Z, Off c Z ∧ dist X Z < ε ∧ ∃ s > 0, h1 ⊥ Z s ≤ 0 := by
  obtain ⟨B, o, near⟩ := exists_off c x o pos
  have b : IsSubbundlePair ⊥ B := ⟨Bdl.bot, o.bdl, bot_le⟩
  obtain ⟨a, near, l⟩ := (((tendsto_const_nhds.dist (tendsto_step_atBot b)).eventually_lt_const near).and (Filter.eventually_lt_atBot 0)).exists
  exact ⟨_, ⟨c.reg_le_alg (Constants.regular_step b (Class.bot _) (c.reg_of_alg o.alg) a), bundle_step b a, on_step b (Class.bot _) o.on a⟩,
    near, -a, neg_pos.2 l, (slopesGe_iff (subquotient_left_step b a)).1 (slopesGe_step b a)⟩

theorem h1_flow (o : Off c Z) (h : h1 ⊥ Z s ≤ 0) {ξ w : ℝ} (l : ξ.exp * s ≤ w) : h1 ⊥ (c.flow ξ Z) w ≤ 0 := by
  refine (h1_anti ⟨Bdl.bot, (o.tr _).bdl, bot_le⟩ l).trans (le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos ξ.exp_pos.le h))
  have e : h0 ⊥ (c.flow ξ Z) (ξ.exp * s) = ξ.exp * h0 ⊥ Z s := c.square.h0_tr o.alg (line.real ξ) s
  have high := h0_sub_h1 ⊥ (c.flow ξ Z) (ξ.exp * s); have low := h0_sub_h1 ⊥ Z s
  simp only [(c.bundle_translate_and_height o.alg o.bdl _).2, Curve.rk_tr, ht_bot, exp_real] at high low
  linear_combination e - high + ξ.exp * low

variable {L' : Lin} [World L'] {τ : PartialFieldEmb c.field L'}

structure Measures (τ : PartialFieldEmb c.field L') : Prop where
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → Neutral (τ X)
  flow {ι : Type} [Finite ι] {X : L.Sub ι} : c.Alg X → Bdl (τ X) → ∀ u, Bdl (τ (c.tr u X)) ∧ ht (τ (c.tr u X)) = line.exp u * ht (τ X)
  dense {ι : Type} [Finite ι] {X : L.Sub ι} {ε : ℝ} : c.Alg X → 0 < ε → ∃ B, c.Alg B ∧ Bdl (τ B) ∧ dist X B < ε

theorem measures_self : Measures c ((SitedFieldEmbedding.id L).toPartialFieldEmb _) := ⟨fun x => c.C.neutral x, c.bundle_translate_and_height, fun x pos =>
  (Constants.exists_regular_subbundle_near c.bdl (c.reg_of_alg x) pos).imp fun _ h => ⟨c.reg_le_alg h.1.1, h.1.2, h.2⟩⟩

variable {c} in
theorem Measures.exists_off (M : Measures c τ) (X : L.Sub Unit) (x : c.Alg X) (o : On c.σ.sitesᶜ X) (ε : ℝ) (pos : 0 < ε) :
    ∃ B, (c.Alg B ∧ Bdl (τ B)) ∧ c.Alg B ∧ On c.σ.sitesᶜ B ∧ dist X B < ε := by
  obtain ⟨B, a, b, near⟩ := M.dense x pos
  obtain ⟨g, e, o⟩ := exists_perm_off c.σ.countable o B
  exact ⟨perm g B, by simp [a, τ.map_perm g a, b], c.alg_perm.2 a, o, by rwa [← e, Emb.dist_eq]⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding L Ω} {N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {c} (f : c.Flowing F) (E : GalExt (F.image j) N G) (le : c.field.image j ≤ N)
include le

omit [Complete Ω] [DiscreteTopology G] in
theorem exists_core (z : c.Alg Z) : ∃ H, F H ∧ j H = inter (E · (j Z)) ∧ ∀ A, F A → (A ≤ H ↔ A ≤ Z) := by
  have n : N (j Z) := le ⟨Z, z, rfl⟩
  obtain ⟨H, h, e⟩ := (E.fixed_iff (X := inter (E · (j Z)))).2 ⟨N.inter (E.mem · n), fun g => by
    rw [(E g).map_inter (E.mem · n)]; ext x; simp only [Lin.Sub.mem_inter, ← E.mul_apply _ _ n]
    exact (Equiv.mulRight g).forall_congr_right (q := (x ∈ E · (j Z)))⟩
  refine ⟨H, h, e, fun A a => ?_⟩
  obtain ⟨m, fix⟩ := E.fixed_iff.1 ⟨A, a, rfl⟩
  have (g : G) : j A ≤ E g (j Z) ↔ A ≤ Z := by rw [← fix g, (E g).le_iff m n, j.le_iff]
  rw [← j.le_iff, e]; simp [this]

include f E in
theorem exists_gauges (M : Measures c τ) : ∃ p : ℝ → Gauge Ω, (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Tendsto (p · X) atTop (𝓝 0)) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {ξ a}, c.Alg X → (a ≤ p ξ (j X) ↔ ∀ B, c.Alg B → Bdl (τ B) → a ≤ ht (τ B) / ξ.exp + dist B X) := by
  obtain ⟨H, ⟨E'⟩⟩ := exists_subExt E ((c.rich f.consts_le f.le).image j) ((SubField.gc j).monotone_l f.le) le
  obtain ⟨ρ, image⟩ := exists_image E' ((c.rich c.consts_le le_rfl).image j)
  choose q hq using fun ξ : ℝ => Cost.exists_gauge (P := τ.toPHom.preimage Bdl) ⟨fun B => ht (τ B) / ξ.exp,
    fun b => div_nonneg (ht_nonneg b.2) ξ.exp_pos.le, by simp, fun f _ b => by grw [τ.map_map f b.1, ht_map_le f b.2],
    fun f _ b => by grw [τ.map_comap f b.1, ht_comap_le f b.2],
    fun b b' => by grw [← add_div, τ.map_sup b.1 b'.1, τ.map_inf b.1 b'.1, ht_sup_add_inf b.2 b'.2, add_div]⟩ j.toEmb
  choose p hp using fun ξ => (q ξ).exists_pull ρ
  refine ⟨p, fun x => Metric.tendsto_nhds.2 fun ε pos => ?_, @fun ι _ X ξ a x => ?_⟩
  · obtain ⟨A, a, e⟩ := image.1 x
    obtain ⟨B, r, b, near⟩ := M.dense a pos
    filter_upwards [((Real.tendsto_exp_atTop.const_div_atTop (ht (τ B))).add_const (dist A B)).eventually_lt_const (u := ε) (by simpa)] with ξ l
    refine lt_of_le_of_lt ?_ l
    simpa [hp ξ x, ← e, abs_of_nonneg, dist_comm B] using (hq ξ (X := j A)).1 le_rfl B ⟨r, b⟩
  · obtain ⟨g, e⟩ := image.2 ⟨X, x, rfl⟩
    rw [hp ξ (le ⟨X, x, rfl⟩), hq, e, (show Function.Surjective fun B : L.Sub ι => perm g B from fun B => ⟨perm g⁻¹ B, by simp⟩).forall]
    simp +contextual [ht_perm, τ.map_perm]

include f E in
theorem bdl_apply_of_largest (T : Measures c τ) (o : Off c Z) (s₀ : 0 < s) (slopes : h1 ⊥ Z s ≤ 0) (h : F H) (largest : ∀ A, F A → (A ≤ H ↔ A ≤ Z)) :
    Bdl (τ H) := by
  have := Fintype.ofFinite G
  have alg : c.Alg H := f.le h
  let i (g : G) : PartialFieldEmb c.field Ω := (E g).comp (j.toPartialFieldEmb _) fun _ _ X x => le ⟨X, x, rfl⟩
  have mem g {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.Alg X) : N (i g X) := E.mem g (le ⟨X, x, rfl⟩)
  have core ξ : j (c.flow ξ H) = inter (i · (c.flow ξ Z)) := by
    obtain ⟨H', h', e, largest'⟩ := exists_core E le (o.tr (line.real ξ)).alg
    have back {A} (a : c.Alg A) : c.flow (-ξ) H' ≤ A ↔ H' ≤ c.flow ξ A := by
      rw [← (c.flow ξ).le_iff (c.alg_tr _ (f.le h')) a]; simp [real_neg]
    exact le_antisymm ((largest' _ (f.flow ξ h)).2 ((c.flow ξ).mono alg o.alg ((largest H h).1 le_rfl)))
      ((back alg).1 ((largest _ (f.flow _ h')).2 ((back o.alg).2 ((largest' H' h').1 le_rfl)))) ▸ e
  obtain ⟨p, lim, price⟩ := exists_gauges f E le T
  have height ξ {ι : Type} [Finite ι] {B : L.Sub ι} (a : c.Alg B) (b : Bdl (τ B)) : p ξ (j B) ≤ ht (τ B) / ξ.exp := by
    simpa using (price a).1 le_rfl B a b
  have free ξ {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.C X) : p ξ (j X) = 0 :=
    le_antisymm (by simpa [(T.neutral x).2] using height ξ (c.alg_of_const x) (T.neutral x).1) (by simp)
  obtain ⟨δ, ⟨δ₀, δ₁⟩, C, n, oC, cheap⟩ := exists_conjugate_kernels_le c j le (((Theory.out Ω).facts E ((c.rich f.consts_le f.le).image j)).swaps
    ((SubField.gc j).monotone_l f.consts_le) ((c.swaps_field.mono le_rfl f.le).image j)) i (fun g _ => mem g)
    (fun g _ _ X x => (E.fixed_iff.1 ⟨X, f.consts_le x, rfl⟩).2 g) (fun X x => (exists_core E le x).imp fun _ h => ⟨f.le h.1, h.2.1⟩)
    T.exists_off
  choose q hq using fun ξ g => (p ξ).exists_pull (i g).toPartialRankEmbedding
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / (δ * δ))
  obtain ⟨M, bound⟩ : ∃ M, ∀ t, p t (j H) ≤ M / t.exp := by
    refine ⟨Fintype.card G * (m * (n * ((s + 2) * ht (τ C)) + 1)), fun t => ?_⟩
    rw [mul_div_assoc, mul_div_assoc, ← div_le_iff₀' (by positivity)]
    have lim g {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.Alg X) : Tendsto (fun ξ => p (t + ξ) (i g X)) atTop (𝓝 0) :=
      (lim (mem g x)).comp (Filter.tendsto_atTop_add_const_left _ t Filter.tendsto_id)
    have mean ξ {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.Alg X) : Gauge.mean (q ξ) X = (∑ g, p ξ (i g X)) / Fintype.card G := by
      simp [Gauge.mean, hq _ _ x, Finset.expect_eq_sum_div_card]
    refine le_of_kernel c (fun ξ => .mean (q (t + ξ))) (fun ξ _ _ X x => ?_) (fun φ => ?_) o δ₀ δ₁ ((div_le_iff₀ (by positivity)).1 hm)
      (k := fun ξ => ⌈ξ.exp * s⌉₊) (fun ξ => h1_flow c o slopes (Nat.le_ceil _)) (fun ξ η l => ?_) ?_
    · simp [mean _ (c.alg_of_const x), i, (E.fixed_iff.1 ⟨X, f.consts_le x, rfl⟩).2, free _ x]
    · simpa [mean] using (tendsto_finsetSum .univ fun g _ => lim g (c.alg_K 1 φ)).div_const (Fintype.card G : ℝ)
    · grw [mean _ (o.tr _).alg, ← Gauge.inter_sum, ← core]; gcongr
      refine (price (c.alg_tr _ alg)).2 fun B a b => ?_
      obtain ⟨b', e⟩ := T.flow a b (line.real (ξ + η))⁻¹
      refine ((price alg).1 le_rfl _ (c.alg_tr _ a) b').trans (add_le_add ?_ ?_)
      · rw [e, exp_inv, exp_real, inv_mul_eq_div, div_div, ← Real.exp_add]; gcongr _ / Real.exp ?_; exacts [ht_nonneg b, by linarith]
      · rw [← (c.flow (ξ + η)).dist_eq (c.alg_tr _ a) alg]; simp
    · filter_upwards [Filter.eventually_ge_atTop 0, Filter.eventually_all.2 (cheap (fun ξ => p (t + ξ)) (fun ξ => ⌈ξ.exp * s⌉₊ + 1)
        ((Filter.tendsto_add_atTop_nat 1).comp (tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.atTop_mul_const s₀))) (fun _ => free _) @lim
        (1 / t.exp) (by positivity))] with ξ l cheap
      have width : ((⌈ξ.exp * s⌉₊ + 1 : ℕ) : ℝ) ≤ ξ.exp * (s + 2) := by
        push_cast; linarith [Nat.ceil_lt_add_one (mul_pos ξ.exp_pos s₀).le, Real.one_le_exp l]
      refine Finset.expect_le Finset.univ_nonempty fun g _ => ?_
      have := (p (t + ξ)).nonneg (j C)
      grw [hq _ g (c.alg_K _ _), cheap g, width, height _ oC.1 oC.2, Real.exp_add]
      apply le_of_eq; field_simp
  refine (bdl_and_height_le_of_approximation (a := M + 1) fun ε pos => ?_).1
  obtain ⟨t, small⟩ := ((Real.tendsto_exp_atTop.const_div_atTop (M + 1)).eventually_le_const pos).exists
  have := ((bound t).trans_lt (div_lt_div_of_pos_right (lt_add_one M) t.exp_pos)).not_ge
  rw [price alg] at this; push Not at this
  obtain ⟨B, a, b, l⟩ := this
  have := (div_lt_div_iff_of_pos_right t.exp_pos).1 ((le_add_of_nonneg_right dist_nonneg).trans_lt l)
  exact ⟨τ B, b, by linarith [τ.dist_eq a alg, div_nonneg (ht_nonneg b) t.exp_pos.le], by linarith⟩

end Height
open _root_.GaussianFoundations.Moduli.Height

variable {c} in
theorem SmoothCurve.Flowing.exists_bdl_dist_lt [Finiteness] (f : c.Flowing F) (x : F X) (pos : 0 < ε) : ∃ B, F B ∧ Bdl B ∧ dist X B < ε := by
  obtain ⟨Ω, _, _, j, N, G, _, _, _, _, ⟨E⟩, le⟩ := Finiteness.out c f
  have := Fintype.ofFinite G
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (Fintype.card G : ℝ)
  obtain ⟨π, o⟩ := exists_on_compl c.σ.countable X
  obtain ⟨Z, o, near, s, s₀, slopes⟩ := exists_bounded c (c.alg_perm.2 (f.le x)) o pos
  obtain ⟨H, h, e, largest⟩ := exists_core E le o.alg
  obtain ⟨n, fix⟩ := E.fixed_iff.1 ⟨_, F.perm_mem π x, rfl⟩
  refine ⟨perm π⁻¹ H, by simpa, Invariant.bdl_perm _ (bdl_apply_of_largest f E le (measures_self c) o s₀ slopes h largest), lt_of_le_of_lt ?_ small⟩
  have := dist_inter (E · (j (perm π X))) (E · (j Z))
  simp only [PartialRankEmbedding.dist_eq _ n (le ⟨Z, o.alg, rfl⟩)] at this
  simp only [fix, ← e, inter_eq_inf fun _ : G => j (perm π X), Finset.inf_const Finset.univ_nonempty, Emb.dist_eq] at this
  grw [← (perm π).dist_eq, perm_perm_inv, this, ← near]; simp

instance [Finiteness] : HasSubbundlesInSubfields := by
  refine ⟨@fun L _ _ _ c F f => ?_⟩
  obtain ⟨X, ξ, x, moves⟩ : ∃ (X : L.Sub Unit) (ξ : ℝ), F X ∧ c.flow ξ X ≠ X := by
    obtain ⟨ι, _, X, ξ, x, moves⟩ := f.moves
    obtain _ | _ := isEmpty_or_nonempty ι
    · exact (moves (by ext v; simp [Subsingleton.elim v 0])).elim
    obtain ⟨S, s, o⟩ := exists_on X
    obtain ⟨Φ, p, const, off⟩ := c.C.ample.exists_packing ι s
    refine ⟨pack Φ X, ξ, Class.pack _ (f.consts_le const) x, ?_⟩
    have : c.flow ξ (pack Φ X) = pack Φ (c.flow ξ X) := by
      have := c.alg_of_const const; have : c.Alg X := f.le x
      simp (disch := in_class) [pack]
    rw [this, ← dist_pos, p.dist_pack (On.indep_compl (c.on_tr _ o) off) (On.indep_compl o off)]
    exact div_pos (dist_pos.2 moves) (by simp)
  obtain ⟨B, m, b, near⟩ := f.exists_bdl_dist_lt x (half_pos (dist_pos.2 moves))
  refine ⟨B, ξ, m, b, fun e => ?_⟩
  linarith [e ▸ (c.flow ξ).dist_eq (f.le x) (f.le m), dist_triangle_right (c.flow ξ X) X B]

end GaussianFoundations.Moduli
