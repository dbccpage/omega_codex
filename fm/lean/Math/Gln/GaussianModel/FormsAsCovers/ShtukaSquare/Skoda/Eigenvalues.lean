import Gln.GaussianModel.AllRanks.ModeratePlaces.LatticeEigenvalues

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Filter Topology MeasureTheory Polynomial
open scoped ENNReal

section Shift
variable {E : Type} [VField E] {u b c : E} {ω r : ℝ} (h : Within ω ω u) (e : c = u * b)
include h e

private theorem rks_shift (s) : rks s b = rks (s + ω) c := by simp [e, h.rks_mul_left]

private theorem le_shift (l : (r + ω : ℝ) ≤ v c) : r ≤ v b := le_v_iff_rks.2 fun s k => (rks_shift h e s).trans (rks_eq_zero_of_le l (by linarith))

private theorem len_shift (p : 0 ≤ ω) : len b ≤ len c := lintegral_mono fun s => by rw [rks_shift h e]; gcongr; linarith

private theorem mean_shift (p : 0 ≤ v c) (f : len c ≠ ∞) : mean b = (len c).toReal - ω := by
  have k := mean_mul h.hasMean.inverse (b := c) ⟨f, by simp [pole_eq_zero.2 p]⟩
  rw [mean_eq_len p, mean_inverse h.unit, e, Ring.inverse_mul_cancel_left _ _ h.unit, ← e] at k
  linarith [h.mean_mem.1, h.mean_mem.2]

end Shift

theorem exists_points {R F : Type} [NRing R] [VField F] (ρ : Act R (𝒪 F)) [ρ.Unital] {p : R} (h : Within 1 5 (ρ p : F)) (o : p ⫫ ρ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (E : X → Type) (_ : ∀ x, VField (E x)) (y : ∀ x, R →ᵣ E x),
      (∀ x a, 0 ≤ v (y x a)) ∧ (∀ a, LawMeasurable (y · a)) ∧ (∀ x, Within 1 5 (y x p)) ∧ (∀ a, Measurable (‖y · a‖)) ∧
      (∀ a, a ⫫ ρ → len (ρ a : F) = ∫⁻ x, len (y x a) ∂μ ∧ ∫ x, ‖y x a‖ ∂μ ≤ ‖(ρ a : F)‖ ∧ ∀ᵐ x ∂μ, v (ρ a : F) ≤ v (y x a)) ∧
      ∀ (a) (c : ℕ → R), (∀ n, IsPow a n (c n)) → (∀ n, c n ⫫ ρ) →
        Tendsto (fun n : ℕ => lenTo (n * 2) (ρ (c n) : F) / n) atTop (𝓝 (∫⁻ x, min (len (y x a)) (.ofReal 2) ∂μ).toReal) := by
  classical
  have good : ∀ᵐ x : Pt _ ∂ρ.measure, Within 1 5 (x p) := ρ.ae_mem_support.mono fun x m => Act.within_of_support m o h
  obtain ⟨y, my, ey, hy⟩ : ∃ y : Pt R → Pt R, Measurable y ∧ (∀ᵐ x ∂ρ.measure, y x = x) ∧ ∀ x, Within 1 5 (y x p) :=
    ⟨fun x => if Within 1 5 (x p) then x else good.exists.choose, .ite (Pt.isClosed_within ..).measurableSet measurable_id measurable_const,
      good.mono fun _ h => by simp [h], fun x => iteInduction (motive := fun x : Pt _ => Within 1 5 (x _)) id fun _ => good.exists.choose_spec⟩
  have same {α : Type} (f : Pt R → α) : (fun x => f (y x)) =ᵐ[ρ.measure] f := ey.mono fun _ => congrArg f
  refine ⟨_, _, ρ.measure, inferInstance, fun x => (y x).Field, inferInstance, fun x => (𝒪.incl _).comp (y x).hom, fun _ _ => 𝒪.v_nonneg _,
    fun a s => (Pt.upperSemicontinuous_rks s a).measurable.comp my, hy, fun a => (Pt.lowerSemicontinuous_rank a).measurable.comp my, fun a o => ⟨?_, ?_, ?_⟩, fun a c i o => ?_⟩
  all_goals simp only [NHom.comp_apply, 𝒪.incl_apply, Pt.len_hom]
  · rw [Act.len_apply o, lintegral_congr_ae (same (·.len a))]
  · exact (integral_congr_ae (same fun x => ‖x a‖)).trans_le (Act.integral_rank_le o)
  · filter_upwards [ey, ρ.ae_mem_support] with x e m using Act.v_le_of_support (x := y x) (by rwa [e]) o
  · rw [lintegral_congr_ae (same fun x => min (x.len a) (.ofReal 2))]; simpa only [Act.pad_eq] using Act.tendsto_lenTo_pow i o 2

variable {L : Type} [CField L] {B : CSubring L} (M : Grand.Place.Filtered B) {ζ : M.E} (hζ : Within (-2) 2 ζ) (comm : ∀ b, Commute (M.act b) ζ)
include hζ comm

theorem exists_act : ∃ (F : Type) (_ : VField F) (j : M.E →ᵥ F) (w : F) (ρ : Act M.rees (𝒪 F)), Within 1 5 w ∧
    (∀ (a : ℕ) s c, poleAt s (w ^ a * j c) = poleAt (s - a * 3) (ζ ^ a * c)) ∧ ∀ {a b} (p : M.rees), p.1 = monomial a b → (ρ p : F) = w ^ a * j (M.act b) := by
  obtain ⟨F, _, -, j, w, f, k, -⟩ := exists_scalars M.E
  have central (x) : Commute (w 3) x := (Apart.of_fixed (f 3)).commute
  have c (b) : Commute (j (M.act b)) (w 3 * j ζ) := (central _).symm.mul_right ((comm b).map j)
  have hw : Within 1 5 (w 3 * j ζ) := by
    convert (k 3).mul (within_of_mul_eq_one (s := -2) (s' := 2) (map_mul_eq_one j (Ring.mul_inverse_cancel _ hζ.unit)) (j.v_map _ ▸ hζ.le) (j.v_map _ ▸ hζ.inv)) <;> norm_num
  let e : B.Ty[X] →+* F := eval₂RingHom' (j.toRingHom.comp M.act.toRingHom) _ c
  have m (a b) : e (monomial a b) = (w 3 * j ζ) ^ a * j (M.act b) := (eval₂_monomial ..).trans ((c b).pow_right _)
  refine ⟨F, _, j, _, .of (M.act, ζ) (fun p => .mk (e p) ?_) (fun _ _ => 𝒪.ext (map_add e ..)) (fun _ _ => 𝒪.ext (map_mul e ..)) fun g h p => 𝒪.ext ?_,
    hw, fun a s x => ?_, fun p q => (congrArg e q).trans (m ..)⟩
  · rw [p.1.as_sum_support, map_sum]
    exact le_v_sum fun a _ => m a _ ▸ le_v_mul_of_le (r := 0) (s' := -a) (hw.pow a).le (by simpa using p.2 a 1) (by simp)
  swap; · rw [(central _).mul_pow, mul_assoc, ((k 3).pow a).poleAt_mul_left, ← map_pow, ← map_mul, j.poleAt_map]
  obtain ⟨h, i⟩ : g • M.act = M.act ∧ g • ζ = ζ := Prod.ext_iff.1 h
  change e (g • p.1) = g • e p.1
  induction p.1 using Polynomial.induction_on' with
  | add _ _ p q => simp [p, q]
  | monomial a b => simp [smul_monomial, m, smul_pow', f, show g • j ζ = j ζ by rw [← map_smul, i], Act.smul_eq_iff.1 h]

open Grand.Place.Filtered in
set_option maxHeartbeats 600000 in
theorem exists_eigen : ∃ (S : Eigen B) (w : S.X → Set.Icc (-3 : ℝ) 1), Measurable w ∧ ∀ b,
    (∀ a, M.Degree a b → (∀ x, (-(a * 5) : ℝ) ≤ v (S.val x b)) ∧ (IsUnit (b : L) → ∫⁻ x, len (S.val x b) ∂S.μ ≤ .ofReal (a * 5))) ∧
    (∀ k t : ℕ, M.Degree (k + t) b → (∀ g : 𝔖, (-(k + t : ℕ) : ℝ) ≤ v (ζ ^ k * M.act (g • b))) → ∀ᵐ x ∂S.μ, (k * w x - 5 * t : ℝ) ≤ v (S.val x b)) ∧
    (M.Degree 1 b → ∀ δ : ℝ, (∀ (n : ℕ) c, IsPow b n c → .ofReal (n * δ) ≤ poleAt (-n) (ζ ^ n * M.act c)) → .ofReal δ ≤ ∫⁻ x, .ofReal (w x - mean (S.val x b)) ∂S.μ) := by
  classical
  obtain ⟨F, _, j, w, ρ, hw, poles, hρ⟩ := exists_act M hζ comm
  have : ρ.Unital := ⟨𝒪.ext (by simpa using hρ (a := 0) (b := 1) 1 (by simp))⟩
  have away {a b} (h : M.Degree a b) (p : b ⫫ ρ) : h.term ⫫ ρ := p.of fun g e => Subtype.ext (by simp [Degree.term, smul_monomial, e])
  obtain ⟨X, _, μ, _, E, _, y, int, laws, hy, ranks, spec, powers⟩ := exists_points ρ (p := degree_one.term) (by simpa [hρ degree_one.term rfl]) (away _ one_apart)
  choose z hz using fun x => exists_value (y x) (hy x).unit
  obtain ⟨ω, mω, mem, pure⟩ : ∃ ω : X → ℝ, Measurable ω ∧ (∀ x, ω x ∈ Set.Icc 1 5) ∧ ∀ x (a : ℕ), Within (a * ω x) (a * ω x) (y x degree_one.term ^ a) :=
    ⟨_, (laws degree_one.term).mean, fun x => (hy x).mean_mem, fun x => (within_mean (g := 1) (hy x).unit (.of_fixed fun g => by
      rw [← map_smul]; exact congrArg _ (Subtype.ext (by simp [Degree.term, smul_monomial]))) (by simp [Ring.mul_inverse_cancel _ (hy x).unit])).pow⟩
  have bound : ∀ b, ∃ a, M.Degree a b := M.bounded
  have copy {a b} (h : M.Degree a b) (g : 𝔖) : M.Degree a (g • b) := fun k => by simpa only [mul_smul] using h (k * g)
  have meas (b) : LawMeasurable (z · b) := fun s => by
    obtain ⟨a, h⟩ := bound b
    have := (laws h.term).uncurry.comp (show Measurable fun x => (x, s + a * ω x) by fun_prop)
    simpa only [fun x => rks_shift (pure x a) (hz x h), Function.comp_def] using this
  have up {a b} (h : M.Degree a b) (u : IsUnit (b : L)) : ∫⁻ x, len (z x b) ∂μ ≤ .ofReal (a * 5) := by
    obtain ⟨g, p⟩ := exists_apart_copy b ρ
    have k := len_mul_add_pole (w ^ a) (j (M.act (g • b)))
    rw [← hρ (copy h g).term rfl, pole_eq_zero.2 (𝒪.v_nonneg _), zero_add, j.len_map, j.pole_map, (spec _ (away _ p)).1] at k
    refine ENNReal.le_of_add_le_add_right (Valued.LengthLaw.pole_ne_top (h g)) (le_trans ?_ (k.trans_le (add_le_add (hw.pow a).len_le (M.len_le (by simpa)))))
    refine add_le_add (le_add_right (lintegral_mono fun x => ?_)) le_rfl
    exact le_trans (by simp) (len_shift (pure x a) (hz x (copy h g)) (mul_nonneg (by simp) (by linarith [(mem x).1])))
  have low (b : B.Ty) : ∀ᵐ x ∂μ, ‖(b : L)‖ ≤ ‖z x b‖ := by
    obtain ⟨u, i, k⟩ := exists_witness b
    filter_upwards [ae_lt_top (meas _).len (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (up (bound u).choose_spec i))] with x l
    exact k _ _ (isUnit_of_len l.ne)
  have least {a b} (h : M.Degree a b) (x) : (-(a * 5) : ℝ) ≤ v (z x b) :=
    le_shift (pure x a) (hz x h) (le_v_of_le (s := 0) (int x _) (by grw [(mem x).2]; simp))
  refine ⟨⟨X, μ, E, z, meas, fun x c => ?_, fun b => ?_⟩, fun x => ⟨2 - ω x, by linarith [(mem x).2], by linarith [(mem x).1]⟩, (mω.const_sub 2).subtype_mk,
    fun b => ⟨fun a h => ⟨least h, up h⟩, fun n t h k => ?_, fun h l k => ?_⟩⟩
  · simpa using least (a := 0) (b := B.ofConst c) (fun g => by simpa using M.const (g • c)) x
  · obtain ⟨g, p⟩ := exists_apart_copy b ρ
    obtain ⟨a, h⟩ := bound (g • b)
    have e (x) : ‖y x h.term‖ = ‖z x b‖ := by simp [hz x h, rank_unit_mul ((hy x).unit.pow a)]
    have i : Integrable (‖z · b‖) μ := .of_bound (by simpa only [e] using (ranks h.term).aestronglyMeasurable) 1 (by simp [GaussianFoundations.Laurent.rank_le_one])
    have u := (spec _ (away h p)).2.1
    grw [hρ h.term rfl, rank_mul_le_right, j.rank_map, M.rank_le] at u
    exact ((integral_eq_iff_of_ae_le (integrable_const _) i (low b)).1 ((integral_mono_ae (integrable_const _) i (low b)).antisymm (by simpa [e] using u))).symm
  · obtain ⟨g, p⟩ := exists_apart_copy b ρ
    have l : (2 * n : ℝ) ≤ v (ρ (copy h g).term : F) := by
      rw [← poleAt_eq_zero, hρ _ rfl, poles, poleAt_eq_zero, add_comm, pow_add, mul_assoc]
      exact le_v_mul_of_le (hζ.pow t).le (k g) (by push_cast; linarith)
    refine (spec _ (away (copy h g) p)).2.2.mono fun x m => ?_
    exact (le_shift (r := n * (2 - ω x) - 5 * t) (pure x _) (hz x (copy h g)) (le_v_of_le (l.trans m)
      (by push_cast; nlinarith [(mem x).2, t.cast_nonneg (α := ℝ)]))).trans_eq (by simp)
  choose p i o using fun n => exists_isPow h.term n ρ
  have q {n p} (i : IsPow h.term n p) : ∃ c, IsPow b n c ∧ p.1 = monomial n c := by
    induction i with
    | zero => exact ⟨1, .zero, by simp⟩
    | succ g _ o k =>
      obtain ⟨c, k, e⟩ := k
      have f {p : M.rees} {a c} (e : p.1 = monomial a c) (g : 𝔖) (f : g • p = p) : g • c = c := by simpa [e] using congrArg (·.1.coeff a) f
      exact ⟨_, k.succ g ((o.of (f e)).symm.of (f (smul_monomial ..))).symm, by simp [e, Degree.term, smul_monomial, monomial_mul_monomial]⟩
  have t := le_of_tendsto (b := 2 - l) (powers _ p i o) <| (eventually_gt_atTop 0).mono fun n o => by
    obtain ⟨c, i, e⟩ := q (i n)
    have := k n c i
    rw [show (-n : ℝ) = n * 2 - n * 3 by ring, ← poles, ← hρ _ e, poleAt_eq_sub_lenTo (𝒪.v_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (lenTo_le (by positivity) _))] at this
    rw [div_le_iff₀ (by simpa)]; linarith
  refine (ENNReal.ofReal_le_ofReal (le_sub_comm.1 t)).trans ?_
  dsimp only
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_le_const (.of_forall fun _ => min_le_right ..))),
    tsub_le_iff_left, ← lintegral_add_left ((laws _).len.min measurable_const)]
  refine le_trans (b := ∫⁻ _, .ofReal 2 ∂μ) (by simp) (lintegral_mono fun x => ?_)
  obtain k | k := le_total (.ofReal 2) (len (y x h.term))
  · exact le_add_right (le_min k le_rfl)
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top k
  rw [min_eq_left k, mean_shift (pure x 1) (hz x h) (int x _) f]
  nth_rw 1 [← ENNReal.ofReal_toReal f]
  exact (ENNReal.ofReal_le_ofReal (by simp)).trans ENNReal.ofReal_add_le

end FormsAsCovers.Blur.Skoda
