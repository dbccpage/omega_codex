import Gln.GaussianModel.QuaternionForms.Completion.Twist.SeriesSpaceExistence
import Gln.GaussianModel.QuaternionForms.Completion.Twist.GreenFunction
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Global Translations
open PowerSeries (X C coeff)
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L F : Type} [CField L] [VField F] {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α}
  {κ : Measure Z} {Ω : Set (RankType (Entire L))} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {s : ℝ}

local macro_rules | `(tactic| apart_step) => `(tactic| with_reducible_and_instances first
  | exact NHom.toAct_apart | apply Act.apply_apart | apply Act.comp_apart | apply NHom.apart)

structure IsLevel (s : ℝ) (y : Act (𝒪 F) (Const F)) : Prop where
  const {q} : q ⫫ y → y (𝒪.ofConst F q) = q
  rank (a : 𝒪 F) : s * (1 - ‖y a‖) = lenTo s (a : F)

theorem exists_isLevel_le (T : SeriesSpace F) (pos : 0 < s) (le : s ≤ 1) : ∃ y : Act (𝒪 F) _, IsLevel s y := by
  obtain ⟨ι, p, -, -, h⟩ := T.exists_complements
  obtain ⟨r, b⟩ := h s ⟨pos.le, le⟩
  obtain ⟨τ, -, one, act⟩ := b.exists_act₁ (by simp) (ρ := T.act) (z := ())
    (Act.preserves_of_apart T.frame fun a d f m => by simpa using T.act_mul_mem_order (s := 0) d a.v_nonneg m)
    (by simp [T.lies_order.of_frame (apart_unit (z := T.frame)).symm |>.symm])
  have base : b.rem (ι * C (p s)) () = p s := by simpa using b.rem_basis () ()
  replace one : τ 1 = p s := by simpa using one
  obtain ⟨y, q, u, u', unital, -, d, -, rank, uq, up, e⟩ := Act.exists_unital (.id _) τ (b.idem ()) (norm_pos_iff.1 (r.symm ▸ pos)) one apart_unit apart_unit
  let z := (T.frame, T.act, (fun _ : Unit => p s), (fun _ : Unit => ι * C (p s)), τ, y, q, u, u')
  have act (a) (h : a ⫫ z) : τ a = b.matrix (T.act a) () () := by
    have := (T.lies_order (s := s)).of_frame (apart_prod.1 h).1
    exact act a (by unfold z at h; apart!) (by unfold z at h; apart!)
  replace e (a) (h : a ⫫ z) : q * y a = u * τ a * u' := e a (by unfold z at h; apart!)
  refine ⟨y, fun {c} h => Act.agrees_of_apart (ρ := y.comp (𝒪.ofConst F).toAct) (τ := (NHom.id _).toAct) z (fun c h => ?_) (by apart) (by apart), fun a => ?_⟩
  · have k := (𝒪.ofConst F).apart h
    unfold z at h; simp only [apart_prod] at h
    have : q * (y (𝒪.ofConst F c) - c) = 0 := by
      rw [mul_sub, e _ k, act _ k, b.matrix_apply, T.const h.1, (Series.C_apart₁ (h.2.2.2.1.symm.apart_apply_dependent ()).symm).comm.eq, b.rem_mul, base,
        ← mul_assoc, (by apart! : c ⫫ u').comm.right_comm, ← one, ← e 1 (by apart)]; simp
    simpa [(by apart! : q ⫫ y (𝒪.ofConst F c) - c).rank_mul, rank, r, pos.ne', sub_eq_zero] using norm_eq_zero.2 this
  obtain ⟨g, -, h⟩ := (apart_unit (z := a)).exists_away z
  obtain ⟨θ, unit, -, swap⟩ := (VField.serves F) g ∅ (fun _ => a) countable_empty (by simp)
  replace unit : IsUnit (y (𝒪.ofConst F θ)) := (unit.map (𝒪.ofConst F)).map y.toRingHom
  have : ‖y a‖ = ‖y (g • a)‖ := by simpa only [map_mul, rank_unit_mul unit, rank_mul_unit unit] using congrArg (‖y ·‖) (swap 0)
  rw [this, ← lenTo_smul g, ← 𝒪.coe_smul]
  generalize g • a = a at h
  have : ‖τ a‖ = s * ‖y a‖ := by
    rw [← r, ← rank, ← (by unfold z at h; apart! : q ⫫ y a).rank_mul, e a h]
    refine (rank_mul_le_mid ..).antisymm' (le_trans (le_of_eq ?_) (rank_mul_le_mid u' _ u))
    simp [mul_assoc, ← mul_assoc u', up, ← one]
  have stab : T.act a ∈ RIdeal.stab (T.order s) := fun f m => by simpa using T.act_mul_mem_order (s := 0) (apart_prod.1 h).1 a.v_nonneg m
  have mul (f) : b.rem (T.act a * f) () = τ a * b.rem f () := by simp [b.rem_stab stab, Matrix.mulVec, dotProduct, act a h]
  let π : (Const F)⟦X⟧ →ₗ[(Const F)ᵐᵒᵖ] Const F := ⟨⟨(b.rem · ()), by simp⟩, fun c f => (congrArg (b.rem · ()) (op_smul_series c.unop f)).trans (b.rem_mul ..)⟩
  have onto : π.range = img (p s) := le_antisymm (fun _ ⟨f, e⟩ => mem_img.2 ⟨_, e.symm.trans (b.idem_rem f ()).symm⟩) (img_le.2 ⟨_, base⟩)
  have ker : down (T.order s ⊔ img (T.act a)) = (img (τ a)).comap π := Submodule.ext fun f => by
    rw [mem_down, sup_comm, mem_img_sup, Submodule.mem_comap, mem_img]
    simp only [← b.rem_eq_zero, map_sub, sub_eq_zero, funext_iff, Unique.forall_iff, mul]
    exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ => ⟨ι * C (p s) * C x, by rw [b.rem_mul, base, ← mul_assoc, show τ a * p s = τ a by simp [← one]]; exact e⟩⟩
  have k := T.rk_order_sup (apart_prod.1 h).1 pos.le
  rw [seriesRank_eq_rankGauge_down, ker, ← Rk.range_left, onto] at k
  have sum := Rk.real_add_of_le (img_le_img.2 ⟨τ a, by simp [← one]⟩ : img (τ a) ≤ img (p s)) bot_le
  rw [Gauge.real, k] at sum
  simp at sum; linarith

theorem exists_isLevel (T : SeriesSpace A.F) (pos : 0 < s) (z : γ) : ∃ y : Act (𝒪 A.F) _, IsLevel s y ∧ y ⫫ z := by
  obtain ⟨σ, big⟩ := exists_lt_pos (D := o.D) s
  obtain ⟨y, h⟩ := exists_isLevel_le T (mul_pos (expPosition_pos σ⁻¹) pos) (by
    rw [discExp_inv, inv_mul_le_one₀ (expPosition_pos σ)]; exact le_trans (by linarith) (Real.add_one_le_exp _))
  refine (apart_unit (z := z)).symm.exists_fresh ⟨y.comp (A.S.int σ⁻¹).toAct, fun {q} p => ?_, fun a => ?_⟩ fun g _ y h => ⟨fun {q} p => ?_, fun a => ?_⟩
  · exact Act.agrees_of_apart (ρ := (y.comp (A.S.int σ⁻¹).toAct).comp (𝒪.ofConst _).toAct) (τ := (NHom.id _).toAct) y
      (fun q p => by simpa using h.const p) (by apart) (by apart)
  · simpa [-discExp_inv, (scales A σ⁻¹).lenTo_map, mul_assoc] using h.rank (A.S.int σ⁻¹ a)
  · simpa [Act.smul_apply] using congrArg (g • ·) (h.const (q := g⁻¹ • q) (by simpa using p.smul g⁻¹))
  · simpa [Act.smul_apply] using h.rank (g⁻¹ • a)

theorem IsLevel.spectrum {y : Act (𝒪 A.F) _} (h : IsLevel s y) (pos : 0 < s) : (y.comp A.y.hom.toAct).spectrum = .dirac o.z.tp := by
  rw [Special.tp, ← Act.spectrum_toAct]
  refine RankType.measure_ext_invertible fun a => ?_
  choose b pow fresh using fun n => exists_isPow a n (y.comp A.y.hom.toAct)
  refine (measureReal_eq_measureReal_iff).1 (tendsto_nhds_unique (Act.tendsto_rank_pow pow fresh) ?_)
  have rank (n) : ‖y.comp A.y.hom.toAct (b n)‖ = 1 - lenTo s (A.ι (b n)) / s := by rw [← A.coe_y, ← h.rank]; simp [pos.ne']
  replace pow (n) : IsPow (A.ι a) n (A.ι (b n)) := (pow n).map ((𝒪.incl _).comp A.y.hom)
  simp only [rank, Act.spectrum_toAct, Measure.real, Measure.dirac_apply]
  by_cases u : ‖o.z a‖ = 1
  · have (n : ℕ) : lenTo s (A.ι (b n)) = 0 := (lenTo_nonneg ..).antisymm' <| by
      simpa [(pow n).rks_zero_eq (A.y a).v_nonneg, rks_zero, u] using lenTo_le_mul pos.le (A.ι (b n))
    simp [u, this]
  · obtain ⟨r, p, l⟩ := EReal.exists_between_coe_real (show 0 < ell (A.ι a) by
      rwa [ell_eq_len (a := A.ι a) (A.y a).v_nonneg, EReal.coe_ennreal_pos_iff_ne_zero, Ne, len_eq_zero_iff, rks_zero])
    rw [indicator_of_notMem (by exact u)]
    refine squeeze_zero' (.of_forall fun n => rank n ▸ norm_nonneg _) ?_ (tendsto_rks_isPow_zero pow (ne_of_eq_of_ne (A.y a).pole_coe (by simp)) l)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (EReal.coe_pos.1 p)).eventually_ge_atTop s] with n l
    grw [← mul_le_lenTo, ← l]; simp [pos.ne']

theorem IsLevel.mul_seriesRank_le_seriesLength {y : Act (𝒪 F) _} (h : IsLevel s y) (pos : 0 < s) (J : RIdeal (𝒪 F)⟦X⟧) (N : ℕ) :
    .ofReal s * SRk ⊤ (J.push y.series ⊔ img (X ^ N)) ≤ SLen ⊤ (J ⊔ deep s ⊔ img (X ^ N)) := by
  have : y.Unital := ⟨by simpa using h.const (q := 1) (by apart)⟩
  refine level_le (G' := ENNReal.ofReal s • Rk) y.toRingHom (fun I I' l => ?_) (Submodule.mem_sup_right (self_mem_img _))
    (show _ ≤ (J.push y.series ⊔ img (X ^ N)).pull y.series from sup_le (sup_le (fun f m => ?_) fun f m => ?_) (img_le.2 ?_))
  · rw [Len_top]
    refine le_iInf₂ fun a m => ?_
    grw [Gauge.smul_apply, Rk.anti_right (img_le.2 (l a m)), Rk_top_img, ← ENNReal.ofReal_mul pos.le, ← lenTo_le_len s, ← h.rank]; rfl
  · exact Submodule.mem_sup_left (RIdeal.mem_push _ m)
  · have : y.series f = 0 := MvPowerSeries.ext fun n => by simpa [lenTo_eq_self pos.le (m n), pos.ne'] using h.rank (MvPowerSeries.coeff n f)
    simp [this]
  · exact Submodule.mem_sup_right (by simp [act_pow])

theorem colength_le (T : SeriesSpace F) (J : RIdeal (𝒪 F)) : colength J ≤ ⨆ N, SRk ⊤ (J.push T.act ⊔ img (X ^ N)) := iSup_le fun r => by
  obtain ⟨ξ, s, s', N, -, pos, w, -, d⟩ := T.cofinal
  obtain ⟨n, big⟩ := exists_nat_ge (r / s)
  have : HasConst (𝒪 F) := ⟨_, _, _, VField.serves F⟩
  have rk {a : 𝒪 F} {s} (w : Within 0 s (a : F)) : SRk ⊤ (img (T.act a)) = len (a : F) := by
    obtain ⟨g, -, p⟩ := (apart_unit (z := a)).exists_away T.frame
    exact (seriesRank_map_smul T.act.toRingHom.toMonoidHom g a).symm.trans ((T.rk_eq p ⟨s, w.smul g⟩).trans (by simp))
  have (a : 𝒪 F) : ∃ c : 𝒪 F, img a ⊔ img (ξ ^ n) = img c ∧ Within 0 (n * s') (c : F) := (Bezout.exists_row a _).imp fun c e =>
    ⟨e, within_iff_rks.2 ⟨c.v_nonneg, (rks_le_one ..).antisymm <| ((w.pow n).rks_eq_one le_rfl).ge.trans <|
      (𝒪.coe_divides.2 (img_le_img.1 (le_sup_right.trans e.le))).rks_le _⟩⟩
  choose c row within using this
  have dir : Directed (· ≤ ·) fun a : J => (img a.1 ⊔ img (ξ ^ n)).push T.act := fun a b => let ⟨c, e⟩ := Bezout.exists_row a.1 b
    ⟨⟨c, img_le.1 (e ▸ by simp)⟩, RIdeal.push_mono _ (sup_le_sup_right (le_sup_left.trans e.le) _), RIdeal.push_mono _ (sup_le_sup_right (le_sup_right.trans e.le) _)⟩
  refine le_iSup_of_le (N * n) (le_trans ?_ (SRk.anti_right (show _ ≤ ⨆ a : J, (img a.1 ⊔ img (ξ ^ n)).push T.act from sup_le ?_ ?_)))
  · rw [SRk.iSup_right dir (i := 0) (by rw [row, RIdeal.push_img, rk (within _)]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (within _).len_le)]
    refine le_iInf fun a => iInf₂_le_of_le a a.2 ?_
    grw [row, RIdeal.push_img, rk (within _), ← Len_top_img, ← row, ← Len_top_mulϖ_sup_img, sup_comm]
    exact Len.anti_right (sup_le_sup_left (img_le.2 (mem_mulϖ_top.2 (le_v_of_le (within_iff_rks.1 (w.pow n)).1 ((div_le_iff₀ pos).1 big)))) _)
  · exact (RIdeal.push_le _).2 fun a m => Submodule.mem_iSup_of_mem ⟨a, m⟩ (RIdeal.mem_push _ (Submodule.mem_sup_left (by simp)))
  · refine le_iSup_of_le 0 (le_trans ?_ (RIdeal.push_mono _ le_sup_right))
    rw [RIdeal.push_img, img_le_img, act_pow]
    refine n.rec (by simp) fun n i => ?_
    rw [Nat.mul_succ, pow_add _ _ N, pow_succ']
    exact (mul_dvd_mul_left _ i).trans ((PowerSeries.commute_X_pow (T.act ξ) _).eq ▸ mul_dvd_mul_left _ d)

theorem jets (U : Chart Γ κ Ω) (h : o.orbit ⊆ Ω) (n : A.Normal Γ) (T : SeriesSpace A.F) : A.Jets Γ T := fun χ ⟨z, joint⟩ P s => by
  obtain l | pos := le_or_gt s 0
  · simp [ENNReal.ofReal_of_nonpos l]
  obtain ⟨y, level, p⟩ := exists_isLevel T pos (T.frame, T.act, U.act)
  obtain ⟨ψ, left, right⟩ := exists_inverse A.const A.surjective_const
  let M := ψ.toNHom.toAct.comp (y.comp A.y.hom.toAct)
  have agree : (M.comp (entire L).ofConst.toAct).Agrees (NHom.id _).toAct := Act.agrees_of_apart y fun q d =>
    (congrArg ψ (level.const (q := A.const q) (by apart))).trans (left q)
  have fresh : M ⫫ U.act := by unfold M; apart!
  obtain ⟨μ, q, -, hx, hy⟩ : ∃ μ : Act (Two L) (Entire L), μ ⫫ U.act ∧ μ 1 = 1 ∧ (μ.comp (Two.x L).hom.toAct).Agrees (NHom.id _).toAct ∧
      (μ.comp (Two.y L).hom.toAct).Agrees ((entire L).ofConst.toAct.comp M) :=
    RTensor₂.exists_act (entire L).ofConst (entire L).ofConst (NHom.id _).toAct ((entire L).ofConst.toAct.comp M)
      (agree.comp_left (entire L).ofConst.toAct).symm (Apart.commutes (by apart)) (by apart) (by apart)
  have j (a) (d : a ⫫ (μ, M)) : μ (Two.x L a) = a ∧ μ (Two.y L a) = (entire L).ofConst (M a) :=
    ⟨hx.apply_hom (by apart!) (by apart), hy.apply_hom (by apart!) (by apart!)⟩
  grw [mass_le_colength U h n (fun q d => agree (by apart) (by apart)) fresh ?_ q _ j, colength_le T, ENNReal.mul_iSup]
  swap
  · rw [Act.spectrum_toAct_comp, level.spectrum pos]; exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  refine iSup_mono fun N => le_trans (mul_le_mul_right ?_ _) (level.mul_seriesRank_le_seriesLength pos _ N)
  let φ := T.act.comp (A.y.hom.toAct.comp μ)
  have same : φ.Agrees (y.series.comp χ) := agrees_two ((μ, M), z, y, T.frame) fun a d => by
    simp only [φ, Act.comp_apply, NHom.coe_toAct, j a (apart_prod.1 d).1, joint a (by apart!)]
    refine ⟨PowerSeries.ext fun n => (level.const (q := coeff n (T.act (A.y a))) (by apart!)).symm, ?_⟩
    rw [Act.series_C₁, ← T.const (by apart!)]
    exact congrArg (fun q => T.act (𝒪.ofConst _ q)) (right _)
  obtain ⟨g, fresh, mem, gen⟩ := Γ.exists_generators P (φ, y.series.comp χ)
  rw [RIdeal.push_push (A.y.hom.toAct.comp μ) T.act φ fun _ => rfl, RIdeal.push_push χ y.series (y.series.comp χ) fun _ => rfl]
  refine (SRk.triangle ⊤ _ _).trans ((congrArg (_ + ·) (SRk_hull_eq_zero A.const (Submodule.mem_sup_right (self_mem_img _)) ?_)).trans_le ?_)
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (by simpa using seriesRank_pow_X_pow_le (1 : (Const A.F)⟦X⟧) N)
  rw [add_zero]
  refine SRk.anti_right (sup_le (push_le_hull (z, y) (fun q d => ?_) gen fun n => ?_) (le_sup_right.trans le_hull))
  · rw [← (Two.y L).const, Act.comp_apply, (joint _ (by apart!)).2, Act.series_C₁]
    exact congrArg C (level.const (q := A.const q) (by apart!))
  · obtain ⟨a, b⟩ := apart_prod.1 (fresh.apart_apply_dependent n)
    exact same a b ▸ Submodule.mem_sup_left (RIdeal.mem_push _ (mem n))

end Twist

open Global Translations in
theorem Global.Chart.exists_seriesSpace {L : Type} [CField L] {Z : GaussianFoundations.Flow} {α : Translations L Z} {o : α.Place} {Γ : Ideals α} {κ Ω}
    (T : Chart Γ κ Ω) (h : o.orbit ⊆ Ω) {A : o.Germ} (n : A.Normal Γ) : ∃ T, A.Jets Γ T :=
  let ⟨S⟩ := Twist.nonempty_seriesSpace T h n; ⟨S, Twist.jets T h n S⟩

end QuaternionForms
