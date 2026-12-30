import Gln.GaussianModel.QuaternionForms.Completion.Twist.BorelSection
import Gln.GaussianModel.QuaternionForms.Completion.Twist.PiecewiseTranslate
import Gln.GaussianModel.QuaternionForms.Completion.Twist.Coranks
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Lemmas

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Global Translations
open PowerSeries (X C coeff constantCoeff)
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries PowerSeries.WithPiTopology

section
variable {R k : Type} [Ring R] [OpField k] (G : Gauge Rᵐᵒᵖ) {p q a b : R} {I J : RIdeal R}

theorem corner_le (i : p * p = p) (h : I ≤ J.colon p) : G (img p) J ≤ G (img p) I := by
  rw [G.img_left, G.img_left]; exact G.anti_right fun x m => by simpa [← mul_assoc, i] using h m

theorem img_le_colon (h : p * a = b * q) (m : b ∈ J) : img a ≤ J.colon p := by simpa [h] using RIdeal.mul_mem m q

theorem gauge_pad (i : p * p = p) (r : a * p = a) : G ⊤ (img (a + (1 - p)) ⊔ J) = G (img p) (img (a + (1 - p)) ⊔ J) := by
  rw [← G.sup_self (img p)]; congr
  exact (RIdeal.eq_top_iff.2 (mem_img_sup.2 ⟨1, Submodule.mem_sup_left (mem_img.2 ⟨1 - p, by simp [mul_sub, add_mul, sub_mul, i, r]⟩)⟩)).symm

theorem tendsto_seriesRank_sup {f : ℕ → k⟦X⟧} {g b : k⟦X⟧} (t : Tendsto f atTop (𝓝 g)) (fin : SRk ⊤ (img b) ≠ ∞) (I) :
    Tendsto (fun n => SRk I (img (f n) ⊔ img b)) atTop (𝓝 (SRk I (img g ⊔ img b))) := by
  refine (ENNReal.tendsto_nhds (SRk.ne_top_of_le fin le_top le_sup_right)).2 fun δ p => ?_
  obtain ⟨N, tail⟩ := ((tendsto_SRk_X_pow_zero fin).eventually_le_const (ENNReal.half_pos p.ne')).exists
  obtain ⟨ε, q, small⟩ := exists_small fin (ENNReal.half_pos p.ne')
  have := tendsto_finsetSum (.range N) fun i _ => tendsto_iff_norm_sub_tendsto_zero.1 ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).1 t i)
  filter_upwards [this.eventually_le_const (u := ε) (by simpa)] with n l
  obtain ⟨c, u, w, r, e⟩ := Small.sum (s := .range N) fun i _ => (Small.const (c := cst k) (coeff i (f n) - coeff i g)).mul_right (X ^ i)
  have : SRk (img (f n - g)) (img b) ≤ δ := by
    grw [img_le.2 (show f n - g ∈ img (u * C c) ⊔ img (X ^ N) from mem_img_sup.2 ⟨w, ?_⟩), SRk.sup_le_add, tail, small c u (r.trans l), ENNReal.add_halves]
    rw [← cst_apply, ← e]
    simp +contextual [-Series.constHom_apply, cst_apply, mem_img, PowerSeries.X_pow_dvd_iff, sub_mul, PowerSeries.coeff_X_pow]
  have near (f g) (h : SRk (img (f - g)) (img b) ≤ δ) : SRk I (img g ⊔ img b) ≤ SRk I (img f ⊔ img b) + δ := by
    grw [SRk.triangle I (img (f - g) ⊔ (img g ⊔ img b)), SRk.sup_self, ← h]
    exact add_le_add (SRk.anti_right (sup_le (img_le.2 (mem_img_sup.2 ⟨1, Submodule.mem_sup_left (by simp)⟩)) (by order))) (SRk.anti_right le_sup_right)
  exact ⟨tsub_le_iff_right.2 (near _ _ this), near _ _ (by rwa [← neg_sub, img_neg])⟩

end

variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {o : α.Place} (A : o.Germ) {T : Line L} (e : T.Parts) {μ : Measure Z}
  {a b : Entire L} {V : Set (RankType (Entire L))} {ε s : ℝ}

theorem exists_gcd {γ : Type*} [MulAction 𝔖 γ] {z : γ} (p : a ⫫ z) (q : b ⫫ z) : ∃ d, d ⫫ z ∧ img a ⊔ img b = img d := by
  obtain ⟨c, x, m, h⟩ := (eventually_entire_row (a : L) b).exists
  have d : a + b * (entire L).ofConst c ∣ b := ⟨.mk x m, CSubring.Ty.ext h⟩
  have : img a ⊔ img b = img (a + b * (entire L).ofConst c) :=
    (sup_le (img_le_img.2 ((dvd_add_left (d.mul_right _)).1 dvd_rfl)) (img_le_img.2 d)).antisymm (img_le.2 (mem_img_sup.2 ⟨1, by simp⟩))
  obtain ⟨g, e, f⟩ := exists_img_apart (this ▸ RIdeal.sup_apart (img_apart p) (img_apart q))
  exact ⟨_, f, this.trans e.symm⟩

theorem scales (σ : o.D) : Scales (expo σ) (A.S σ) := ⟨expPosition_pos σ, A.S.v_apply σ⟩

variable (T o) in
theorem exists_deep (p : 0 < ε) : ∃ b : Entire L, b ⫫ T.act ∧ SRk ⊤ (img (T.act b)) ≠ ∞ ∧ ‖T.fibre.event o.orbit * T.fibre b‖ ≤ ε ∧
    ∀ z ∈ o.orbit, z.rank b ≤ ε := by
  obtain ⟨θ, d, pos⟩ := Cocompact.exists_pos (D := o.D)
  obtain ⟨K, l, c⟩ := exists_isClasses (isCompact_singleton (x := θ)) (by rintro rfl; simp at pos)
  obtain ⟨a, u, h⟩ := exists_singular α c.compact c.one one_half_pos
  have half : ∀ z ∈ o.orbit, z.rank a ≤ 1 / 2 := forall_mem_range.2 fun σ => h _ <|
    c.type_action_mem_periodic ⟨θ, l rfl, fun a => by rw [Special.tp, RankType.rank_type_hom, map_sub]; simp [o.mem_D.1 d]⟩ σ
  have m := measurableSet_orbit o
  obtain ⟨ρ, _, -, split, one, spec, -⟩ := Act.exists_event (ρ := T.fibre) m apart_unit
  choose x pow fresh using fun n => exists_isPow a n (ρ, T.act, T.fibre)
  simp only [apart_prod] at fresh
  have t := Act.tendsto_rank_pow pow fun n => (fresh n).1
  rw [spec, measureReal_restrict_apply' m, show {x : RankType _ | x.rank a = 1} ∩ o.orbit = ∅ from eq_empty_of_forall_notMem fun z h => by linarith [half z h.2, h.1.out], measureReal_empty] at t
  obtain ⟨n, r, r'⟩ := ((t.eventually_le_const (half_pos p)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).eventually_le_const (half_pos p))).exists
  obtain ⟨b, q, near, fin⟩ := T.finite (((pow n).map (entire L).incl).isUnit u) (fresh n).2.1 (half_pos p)
  rw [norm_sub_rev] at near
  refine ⟨b, q, fin, ?_, fun z i => ?_⟩
  · have k := rank_coeff_le (small_part (Classical.choice T.nonempty_parts) .univ (sub_apart q (fresh n).2.1) near.le) 0
    rw [Line.Parts.univ, ← Act.rank_event .univ] at k
    have := split.quot.apply (fresh n).2.2 (fresh n).1 (Act.apply_apart (fresh n).1.symm one_apart).symm
    grw [← sub_add_cancel b (x n), map_add, mul_add, norm_add_le, ← one, ← this, rank_mul_le_right, rank_mul_le_left]
    simp at k ⊢; linarith
  · have : z.rank (x n) = z.rank a ^ n := by
      obtain ⟨E, _, y, rfl⟩ := z.exists_eq_type
      obtain ⟨f, -⟩ := exists_frame ()
      obtain ⟨g, e⟩ := (isPow_tensorPower f n a).exists_smul (pow n)
      simp only [← e, RankType.rank_type_hom, map_smul, rank_smul, map_tensorPower]
      exact n.rec (by simp) fun n i => by rw [standardTensorPower_succ, (tensorPower_apart_fresh f le_rfl _ _).rank_mul, i, rank_fresh, pow_succ]
    linarith [pow_le_pow_left₀ (z.rank_nonneg a) (half z i) n, le_of_abs_le (z.abs_rank_sub_le b (x n))]

structure Measured (μ : Measure Z) : Prop where
  finite : IsFiniteMeasure μ
  compact : ∃ K, IsCompact K ∧ ∀ᵐ σ ∂μ, σ ∈ K
  eq {a : Entire L} {V : Set _} : a ⫫ T.act → MeasurableSet V → V ⊆ o.orbit → SRk (img (e V)) (img (T.act a)) = ∫⁻ σ in spot o ⁻¹' V, len (A.ι (α σ a)) ∂μ

def row (a b : Entire L) (σ : Z) : ℝ≥0∞ := Len ⊤ (img (α.move σ A.y a) ⊔ img (α.move σ A.y b))

theorem row_le {F : Type} [VField F] (a b : 𝒪 F) (r : ℝ) : Len ⊤ (img a ⊔ img b) + .ofReal (lenTo r (b : F)) ≤ .ofReal (lenTo r (a : F)) + len (b : F) := by
  rw [← Len_top_mulϖ_sup_img, ← Len_top_mulϖ_sup_img, ← Len_top_img, ← Len.add_of_le (le_top (a := mulϖ r ⊤ ⊔ img b)) (le_sup_right (b := img b))]
  grw [Len.triangle ⊤ (mulϖ r ⊤ ⊔ img a) (img a ⊔ img b), sup_comm (img a), Len.sup_sup]
  simp [add_comm, add_left_comm]

theorem le_row {F : Type} [VField F] (a b : 𝒪 F) {r : ℝ} (p : 0 ≤ r) : .ofReal (lenTo r (a : F) + lenTo r (b : F) - r) ≤ Len ⊤ (img a ⊔ img b) := by
  obtain ⟨d, h⟩ := exists_isRow (a : F) b
  let c : 𝒪 F := .mk d (by simp [h.v_eq])
  grw [← Len.anti_right (sup_le (img_le_img.2 ((𝒪.coe_divides (a := c)).1 h.left)) (img_le_img.2 (𝒪.coe_divides.1 h.right))), h.add_le_lenTo p]
  simpa [c] using lenTo_le_len r d

variable (R : Return o)

def Return.act (n : ℕ) (a : Entire L) : (Const L)⟦X⟧ := glue e o.orbit (R.step n) fun σ => T.act (α.ent σ a)

def Return.factor (μ : Measure Z) : ℝ≥0∞ := ∫⁻ σ, .ofReal (expo (R.t (spot o σ) * σ)) ∂μ

namespace Measured
variable {A e} (H : Measured A e μ)
include H

theorem seriesRank_act_eq_lintegral (p : a ⫫ T.act) (q : b ⫫ T.act) (n) :
    SRk (img (e o.orbit)) (img (R.act e n a) ⊔ img (T.act b)) = ∫⁻ σ, row A (α.ent (R.step n (spot o σ)) a) b σ ∂μ := by
  have m := measurableSet_orbit o
  have ms := (continuous_spot o).measurable
  have stab {V} (k : MeasurableSet V) : Commute (e V) (R.act e n a) := .sum_right _ _ _ fun σ _ =>
    .mul_right (by simp [Commute, SemiconjBy, e.mul, k, piece _ m, inter_comm V]) (e.commute V ((α.ent σ).apart p))
  rw [← setLIntegral_univ, ← show spot o ⁻¹' o.orbit = univ from preimage_range _]
  refine (sum_pieces (R.step n) m (fun V => SRk (img (e V)) _) (by simp [part_empty]) fun V W k l d => ?_).symm.trans <|
    (Finset.sum_congr rfl fun x _ => ?_).trans <| sum_pieces (R.step n) m (fun V => lintegral (μ.restrict (spot o ⁻¹' V)) _) (by simp)
      fun V W _ l d => (lintegral_union (ms l) (d.preimage _)).symm
  · have : img (e (V ∪ W)) = img (e V) ⊔ img (e W) := (img_le.2 (e.add k l d ▸ Submodule.add_mem_sup (by simp) (by simp))).antisymm <|
      sup_le (img_le_img.2 ⟨e V, by simp [e.mul, k, l, union_inter_cancel_left]⟩) (img_le_img.2 ⟨e W, by simp [e.mul, k, l, union_inter_cancel_right]⟩)
    rw [this, SRk.sup_left]; congr 1
    exact (SRk.anti_right le_sup_right).antisymm' <| corner_le _ (part_idem e l) <| sup_le (by simp [e.mul l k, d.symm.inter_eq, part_empty])
      (RIdeal.mem_stab_sup (stab l).mem_stab (e.commute W q).mem_stab)
  · have k := piece (R.step n) m x
    have same : _ * R.act e n a = _ := part_glue e _ m k le_rfl
    obtain ⟨d, r, h⟩ := exists_gcd ((α.ent x).apart p) q
    trans SRk (img (e (o.orbit ∩ R.step n ⁻¹' {x}))) (RIdeal.push T.act (img (α.ent x a) ⊔ img b))
    · simp only [RIdeal.push_sup, RIdeal.push_img]
      apply le_antisymm <;> refine corner_le _ (part_idem e k) (sup_le (img_le_colon (q := e (o.orbit ∩ R.step n ⁻¹' {x})) ?_
        (Submodule.mem_sup_left (self_mem_img _))) (img_le_colon (e.commute _ q) (Submodule.mem_sup_right (by simp))))
      exacts [same.symm.trans (stab k), same.trans (e.commute _ ((α.ent x).apart p))]
    · rw [h, RIdeal.push_img, H.eq r k inter_subset_left]
      refine setLIntegral_congr_fun (ms k) fun σ ⟨_, (i : _ = x)⟩ => ?_
      simpa [row, i] using congrArg (fun I => Len ⊤ (RIdeal.push (α.move σ A.y).hom I)) h.symm

theorem bounded : ∃ M, ∀ᵐ σ ∂μ, expo (R.t (spot o σ) * σ) ≤ M := by
  obtain ⟨⟨K, c, h⟩, M, l⟩ := H.compact, R.bounded
  obtain ⟨N, b⟩ := c.bddAbove_image continuous_expMap₂.continuousOn
  exact ⟨M * N, h.mono fun σ m => exponent_mul₂ _ σ ▸ mul_le_mul (l _) (b ⟨_, m, rfl⟩) (by simp) ((expPosition_nonneg _).trans (l (spot o σ)))⟩

theorem eventually_lenTo (w : Within 0 s (A.ι a)) : ∀ᶠ r : ℕ in atTop, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ σ ∂μ,
    |lenTo r (A.ι (α σ (α (R.step n (spot o σ)) a))) - expo (R.t (spot o σ) * σ) * lenTo s (A.ι a)| ≤ ε := by
  obtain ⟨M, b⟩ := H.bounded R
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M * s)] with r big ε p
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p r
  filter_upwards [R.near a q] with n near
  filter_upwards [b] with σ b
  have : lenTo r (A.ι (α σ (α (R.t (spot o σ)) a))) = expo (R.t (spot o σ) * σ) * lenTo s (A.ι a) := by
    have c := scales A ⟨_, R.mem σ⟩
    rw [← α.mul_apply, ← A.equivariant ⟨_, R.mem σ⟩, ← ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp), ENNReal.ofReal_mul (by simp),
      ← len_eq_lenTo (w.rks_eq_one le_rfl), ← len_eq_lenTo ((c.within w).rks_eq_one ((mul_le_mul_of_nonneg_right b w.le_bound).trans big))]
    exact c.len_map _
  grw [← this, abs_lenTo_sub_le r.cast_nonneg, rks_le_rank, ← map_sub, ← map_sub, A.ι.rank_map, OpHom.rank_map, near, l]

variable {f : (Const L)⟦X⟧} (p : a ⫫ T.act) (w : Within 0 s (A.ι a)) (t : Tendsto (R.act e · a) atTop (𝓝 f))

omit H in
theorem le_of_errors {x y c : ℝ≥0∞} (fin : c ≠ ∞) (h : ∀ ε > 0, x ≤ y + .ofReal ε * c) : x ≤ y := by
  have := ((ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (.inr fin)).const_add y).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

include p w t

theorem row_limit_le (q : b ⫫ T.act) (fin : SRk ⊤ (img (T.act b)) ≠ ∞) : SRk (img (e o.orbit)) (img f ⊔ img (T.act b)) ≤ R.factor μ * len (A.ι a) := by
  have := H.finite
  have total := H.eq q (measurableSet_orbit o) le_rfl
  rw [show spot o ⁻¹' o.orbit = univ from preimage_range _, setLIntegral_univ] at total
  have mono := lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun (r : ℕ) σ => .ofReal (lenTo r (A.ι (α σ b))))
    (fun r => .ennreal_ofReal (Continuous.aemeasurable (by fun_prop))) (.of_forall fun _ _ _ l => by dsimp; gcongr)
    (.of_forall fun _ => (tendsto_lenTo _).comp tendsto_natCast_atTop_atTop)
  refine ENNReal.le_of_add_le_add_right (total ▸ SRk.ne_top_of_le fin le_top le_rfl) (le_of_tendsto (mono.const_add _) ?_)
  filter_upwards [H.eventually_lenTo R w] with r h
  refine le_of_errors (measure_ne_top μ univ) fun ε pos => le_of_tendsto ((tendsto_seriesRank_sup t fin _).add_const _) ((h ε pos).mono fun n h => ?_)
  have m : Measurable fun σ => ENNReal.ofReal (expo (R.t (spot o σ) * σ)) := by have := R.measurable; have := (continuous_spot o).measurable; fun_prop
  rw [H.seriesRank_act_eq_lintegral R p q, add_right_comm, Return.factor, ← lintegral_mul_const _ m, ← lintegral_const, ← lintegral_add_left (m.mul_const _),
    ← lintegral_add_left ((m.mul_const _).add_const _)]
  refine (le_lintegral_add ..).trans (lintegral_mono_ae (h.mono fun σ h => (row_le ..).trans (add_le_add ?_ le_rfl)))
  grw [len_eq_lenTo (w.rks_eq_one le_rfl), ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add_le]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (le_of_abs_le h))

theorem level_le (N : ℕ) : SRk (img (e o.orbit)) (img f ⊔ img (X ^ N)) ≤ R.factor μ * len (A.ι a) := by
  refine le_of_errors (ENNReal.natCast_ne_top N) fun ε pos => ?_
  obtain ⟨b, q, fin, small, -⟩ := exists_deep o T pos
  have m := measurableSet_orbit o
  grw [← H.row_limit_le R p w t (b := b ^ N) (by apart) (by rw [act_pow, seriesRank_pow]; finiteness),
    SRk.triangle _ (img f ⊔ img ((e o.orbit * T.act b) ^ N)), SRk.sup_sup, seriesRank_pow_X_pow_le, map_mul, e.constantCoeff m, ← T.fibre_apply, small]
  refine add_le_add (corner_le _ (part_idem e m) (sup_le (img_le_colon (q := 1) ?_ (Submodule.mem_sup_left (self_mem_img _)))
    (img_le_colon (q := e o.orbit) ?_ (Submodule.mem_sup_right (self_mem_img _))))) (by simp [mul_comm])
  · exact tendsto_nhds_unique (t.const_mul _) (by simpa [Return.act, whole_glue e _ m] using t)
  · rw [(e.commute _ q).eq, (e.commute _ q).symm.mul_pow, mul_assoc, ← pow_succ, IsIdempotentElem.pow_succ_eq _ (part_idem e m), act_pow]
    exact (e.commute _ q).pow_right N

theorem factor_mul_len_le_seriesRank : R.factor μ * len (A.ι a) ≤ SRk (img (e o.orbit)) (img f) := by
  have := H.finite
  obtain ⟨r, h⟩ := (H.eventually_lenTo R w).exists
  obtain ⟨K, c, inside⟩ := H.compact
  refine le_of_errors (c := .ofReal (2 * r + 1) * μ univ) (by finiteness) fun ε pos => ?_
  obtain ⟨b, q, fin, -, small⟩ := exists_deep o T pos
  obtain ⟨N, cover⟩ := c.elim_directed_cover (fun N : ℕ => {σ | rks (r / (N + 1)) (A.ι (α σ b)) < 2 * ε}) (fun _ => isOpen_lt (by fun_prop) (by fun_prop))
    (fun σ _ => by
      have l : rks 0 (A.ι (α σ b)) < 2 * ε := by
        rw [← add_sub_cancel (A.ι (o.z (α σ b))) (A.ι _), rks_add_of_rks_eq_zero (A.value (a := α σ b) (o.z.coe_entire_mem (α.ent σ b)))]
        exact (rks_le_rank ..).trans_lt (((A.ι.rank_map _).trans_le (small _ ⟨σ, rfl⟩)).trans_lt (by linarith))
      refine mem_iUnion.2 (((tendsto_rks_right 0 _).comp (tendsto_nhdsWithin_iff (l := atTop) (f := fun N : ℕ => (r / (N + 1) : ℝ)) |>.2
        ⟨?_, .of_forall fun _ => mem_Ici.2 (by positivity)⟩)).eventually_lt_const l).exists
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Monotone.directed_le fun _ _ l _ (m : _ < _) => lt_of_le_of_lt (rks_mono _ (by gcongr)) m)
  refine le_trans ?_ (add_le_add (SRk.anti_right (le_sup_left (b := img (T.act (b ^ (N + 1)))))) le_rfl)
  refine ge_of_tendsto ((tendsto_seriesRank_sup t (by rw [act_pow, seriesRank_pow]; finiteness) _).add_const _) ((h ε pos).mono fun n h => ?_)
  rw [H.seriesRank_act_eq_lintegral R p (by apart), ← mul_assoc, ← lintegral_const, ← lintegral_add_right _ measurable_const, len_eq_lenTo (w.rks_eq_one le_rfl)]
  refine (lintegral_mul_const_le ..).trans (lintegral_mono_ae ?_)
  filter_upwards [h, inside] with σ h m
  grw [row, ← le_row _ _ r.cast_nonneg, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul pos.le, ← ENNReal.ofReal_add_le]
  have pow (x : 𝒪 A.F) {u : ℝ} (p : 0 ≤ u) (n : ℕ) : n * u * (1 - rks u (x : A.F)) ≤ lenTo (n * u) ((x ^ n : 𝒪 A.F) : A.F) := by
    induction n with
    | zero => simp
    | succ n i =>
      grw [Nat.cast_succ, add_mul, one_mul, add_mul, i, mul_le_lenTo, pow_succ]
      exact add_le_lenTo_mul (𝒪.v_nonneg _) x.v_nonneg (by positivity) p
  have := pow (α.move σ A.y b) (u := r / (N + 1)) (by positivity) (N + 1)
  rw [← map_pow, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)] at this
  have l := (cover m).out
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [move_hom, NHom.comp_apply, Place.Germ.coe_y, coe_ent] at this ⊢
  nlinarith [neg_le_of_abs_le h, (r.cast_nonneg : (0 : ℝ) ≤ r)]

end Measured
end QuaternionForms.Twist
