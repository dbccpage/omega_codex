import Gln.GaussianModel.QuaternionForms.Cover.SeriesQuotients
import Gln.GaussianModel.QuaternionForms.Cover.OperatorMatrices

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Covering
open PowerSeries (X C coeff)
open scoped PowerSeries

variable {F L N D D' : Type} [VField F] [VField L] [VField N]

structure Covering.Extends (T : SeriesSpace F) (T' : SeriesSpace N) (j : F →ᵥ N) : Prop where
  lies : Lies (range T'.frame) T.frame
  act {a : 𝒪 F} : a ⫫ T'.frame → T'.actOver (𝒪.ofConst N) (j.int a) = j.int.series (T.actOver (𝒪.ofConst F) a)
  stable {K} {a : 𝒪 N} : T.IsKernel K → a ⫫ T'.frame → T'.actOver (𝒪.ofConst N) a ∈ RIdeal.stab (RIdeal.push j.int.series K)

theorem Covering.exists_ringHom {B : Type} [Ring B] (α : (ℕ → 𝒪 F) →+* B) (zero : ∀ a, (ulim (hyperfilter ℕ)).intHom a = 0 → α a = 0)
    (unit : ∀ a, IsUnit ((ulim (hyperfilter ℕ)).intHom a) → IsUnit (α a)) {ξ : 𝒪 F} (p : 0 < v (ξ : F)) (r : IsRightRegular (α fun _ => ξ)) :
    ∃ f : 𝒪 (HyperfilterUltrapower F) →+* B, ∀ a, f ((ulim _).intHom a) = α a := by
  set ι := (ulim (hyperfilter ℕ) (E := fun _ => F)).intHom
  have eq {a b} (h : ι a = ι b) : α a = α b := by simpa [sub_eq_zero, h] using zero (a - b)
  have onto (x : 𝒪 (HyperfilterUltrapower F)) {m} (h : 0 < v (ι m : HyperfilterUltrapower F)) : ∃ a, x * ι m = ι a :=
    let ⟨a, _, l, e⟩ := Ultra.exists_le_v (s := 0) (h.trans_le (v_le_mul_left x.v_nonneg _)); ⟨fun n => .mk _ (l n), 𝒪.ext e.symm⟩
  have ex x : ∃ y, ∀ m a, 0 < v (ι m : HyperfilterUltrapower F) → x * ι m = ι a → y * α m = α a := by
    obtain ⟨a, d, -, -, u, (e : x * ι d = ι a)⟩ := Ultra.exists_fraction x
    obtain ⟨w, l⟩ := (unit d u).exists_left_inv
    obtain ⟨z, (i : ι d * z = 1)⟩ := u.exists_right_inv
    refine ⟨α a * w, fun m b h k => ?_⟩
    obtain ⟨c, q⟩ := onto z h
    have t : ι m = ι (d * c) := by rw [map_mul, ← q, ← mul_assoc, i, one_mul]
    rw [eq t, map_mul, mul_assoc, ← mul_assoc w, l, one_mul, ← map_mul]
    exact eq (by rw [← k, t, map_mul, map_mul, ← e, mul_assoc])
  choose f sp using ex
  have pos : 0 < v (ι (fun _ => ξ) : HyperfilterUltrapower F) := by simpa [ι] using p
  have val a : f (ι a) = α a := r ((sp _ _ _ pos (map_mul ..).symm).trans (map_mul ..))
  choose g k using (onto · pos)
  have s x := sp x _ _ pos (k x)
  refine ⟨.mk' ⟨⟨f, by simpa using val 1⟩, fun x y => r ?_⟩ fun x y => r ?_, val⟩
  · simp only [mul_assoc, s]
    exact (sp _ _ _ (k y ▸ pos.trans_le (v_le_mul_left y.v_nonneg _)) (by rw [← k, ← k, mul_assoc])).symm
  · change f _ * _ = (f x + f y) * _
    rw [add_mul, s, s, s, ← map_add]; exact eq (by simp [← k, add_mul])

theorem Covering.exists_ultra [VComplete F] (T : SeriesSpace F) : ∃ T' : SeriesSpace (HyperfilterUltrapower F), Extends T T' (Ultra.diag _) := by
  obtain ⟨τ, -, one, val, all⟩ := Act.exists_of_partial T.act (apart_unit (z := T.frame))
    (fun g e a _ => Act.smul_eq_iff.1 (T.lies.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))) a) (by simp) (by simp)
  have : τ.Unital := ⟨by simp [one]⟩
  choose g gp ge using all
  obtain ⟨fr, l⟩ := exists_frame (T.frame, τ)
  obtain ⟨l, l'⟩ := lies_prod.1 l
  replace val {a} (h : a ⫫ fr) := val a (l.of_frame h) (l'.of_frame h)
  let ι := (ulim (hyperfilter ℕ) (E := fun _ => F)).intHom
  let α := (limSeries ((Ultra.ofConsts (hyperfilter ℕ) F).toRingHom.comp (UltraPower.mk _))).comp (τ.toRingHom.compLeft ℕ)
  have co a i : (coeff i (α a)).val = ulim _ fun n => (coeff i (τ (a n))).val := by simp [α]
  obtain ⟨M, -, cof⟩ := T.exists_cofinal
  have dvd {a : 𝒪 F} {s} (w : Within 0 s (a : F)) : ∃ N, (α fun _ => a) ∣ X ^ N ∧ X ^ N ∈ T.order s := by
    obtain ⟨M, p, cof⟩ := T.exists_cofinal
    obtain ⟨N, h⟩ := exists_nat_ge ((s + 1) * M)
    have d (b : 𝒪 F) z (w : Within 0 s (b : F)) := (cof b N z).2 (w.mono le_rfl (le_sub_iff_add_le.2 ((le_div_iff₀ p).2 h)))
    refine ⟨N, ?_, by simpa [SeriesSpace.order, mem_img] using d⟩
    have := map_dvd ((Ultra.ofConsts (hyperfilter ℕ) F).comp (UltraPower.diag _)).toNHom.series (ge a ▸ d _ (gp a) (w.smul _))
    rw [map_pow, NHom.series_X₁] at this
    convert this; exact PowerSeries.ext (by simp [α])
  have lim (a : ℕ → 𝒪 F) {s} (p : 0 ≤ s) : Tendsto (fun n => SRk ⊤ (T.order s ⊔ img (τ (a n)))) (hyperfilter ℕ) (𝓝 (.ofReal (lenTo s (ι a : HyperfilterUltrapower F)))) :=
    (ENNReal.tendsto_ofReal (((ulim _).lawTo (.int a)).tendsto_lenTo s)).congr fun n => by rw [ge, T.rk_order_sup (gp _) p]; simp
  have upper a N {s} (w : Within 0 s (ι a : HyperfilterUltrapower F)) : SRk ⊤ (img (X ^ N) ⊔ img (α a)) ≤ len (ι a : HyperfilterUltrapower F) := by
    obtain ⟨b, k, z⟩ := exists_within_apart F (lt_add_one (max s (M * N))) T.frame
    have p := w.le_bound.trans (le_max_left s (M * N))
    lift b to 𝒪 F using le_v_of_le (r := 0) k.le p
    rw [len_eq_lenTo (w.rks_eq_one (r := max s (M * N) + 1) (by grind))]
    exact le_of_tendsto_of_tendsto' (tendsto_rk_level _ _ N) (lim a (by linarith)) fun n => SRk.anti_right <| sup_le_sup_right
      ((T.order_le_img (by simpa using z) (k.mono p le_rfl)).trans (img_le_img.2 ((cof b N (by simpa using z)).1 (le_v_of_le k.le (le_max_right ..))))) _
  obtain ⟨ξ, s, s', n, z, p, w, d⟩ := T.cofinal
  obtain ⟨f, fa⟩ := exists_ringHom α (fun a h => PowerSeries.ext fun i => by
      have t := ((ulim _).lawTo (.int a)).eq_zero_iff.1 (congrArg 𝒪.val h)
      have := (T.continuousOn_act i 0 zero_apart).tendsto.comp (tendsto_nhdsWithin_iff (f := fun n => g (a n) • a n) |>.2
        ⟨𝒪.tendsto_iff.2 (by simpa [TendstoM] using t), .of_forall fun _ => gp _⟩)
      simp only [map_zero, comp_def, ← ge] at this
      simp [α, (UltraPower.mk_eq_zero _).2 this])
    (fun a u => Series.isUnit_of_constantCoeff <| isUnit_iff_rank.2 <| (GaussianFoundations.Laurent.rank_le_one _).antisymm <| by
      have := upper a 1 (𝒪.isUnit_iff_within.1 u)
      rw [𝒪.len_eq_zero.2 u, pow_one, Gauge.along_eq_pull _ le_top fun b _ =>
        ⟨PowerSeries.constantCoeff b, Submodule.mem_sup_left (mem_img.2 (PowerSeries.X_dvd_iff.2 (sub_self _)))⟩] at this
      replace := (Rk.anti_right (Y := img (PowerSeries.constantCoeff (α a))) fun b m =>
        let ⟨_, y, e⟩ := mem_img_sup_img.1 (RIdeal.mem_pull _ |>.1 m); mem_img.2 ⟨PowerSeries.constantCoeff y, (congrArg PowerSeries.constantCoeff e).trans (by simp)⟩).trans this
      exact show 1 ≤ ‖PowerSeries.constantCoeff (α a)‖ by simpa [Rk_top_img] using show Rk ⊤ (img (PowerSeries.constantCoeff (α a))) ≤ 0 from this)
    (lt_of_lt_of_le (by simpa using p) w.le) (let ⟨N, ⟨q, e⟩, _⟩ := dvd (w.mono p.le le_rfl)
      fun x y h => PowerSeries.mul_X_pow_cancel (k := N) (by rw [e, ← mul_assoc, ← mul_assoc]; exact congrArg (· * q) h))
  change ∀ a, f (ι a) = α a at fa
  have sm (g : 𝔖) a : ι (g • a) = g • ι a := 𝒪.ext (Lim.map_smul ..)
  have frac (x : 𝒪 (HyperfilterUltrapower F)) : ∃ a : (ℕ → 𝒪 F) × (ℕ → 𝒪 F), IsUnit (ι a.2) ∧ x * ι a.2 = ι a.1 := let ⟨a, d, _, _, h⟩ := Ultra.exists_fraction x; ⟨(a, d), h⟩
  have eqv (g : 𝔖) (e : g • τ = τ) x : f (g • x) = g • f x := by
    have k a : f (g • ι a) = g • f (ι a) := by rw [← sm, fa, fa]; ext; simp [co, Act.smul_eq_iff.1 e, Lim.map_smul]
    obtain ⟨a, u, q⟩ := frac x
    refine ((isUnit_copy_iff (g := g)).2 (u.map f)).mul_right_cancel ?_
    rw [← smul_mul', ← k, ← map_mul, ← map_mul, ← smul_mul', q, k]
  have diag {a} (h : a ⫫ fr) i : (coeff i (f ((Ultra.diag _).int a))).val = Ultra.diag _ (coeff i (T.act a)).val := by
    rw [show (Ultra.diag _).int a = ι fun _ => a from 𝒪.ext (Ultra.ultralimit_const₃ _).symm, fa, co, val h, Ultra.ultralimit_const₃]
  refine ⟨{ frame := fr, act := .of τ f (map_add f) (map_mul f) eqv, unital := ⟨map_one f⟩, lies := l'.of fun g e => Act.smul_eq_iff.2 (eqv g e)
            const := fun {c} h => ?_, rk_eq := fun {x} _ ⟨s, w⟩ => ?_, cofinal := ?_ }, l, fun h => ?_, fun {K x} k h => ?_⟩
  · obtain ⟨a, e, z⟩ := h.exists_fresh (P := fun a : ℕ → Const F => ulim _ (fun n => (a n : F)) = c.val) ((Ultra.mem_consts.1 c.mem).imp fun _ => And.right)
      fun g e a q => (Lim.map_smul ..).trans (by rw [q]; exact congrArg Const.val e)
    rw [show 𝒪.ofConst _ c = ι fun n => 𝒪.ofConst F (a n) from 𝒪.ext e.symm, Act.coe_of, fa]
    ext i
    simp only [co, fun n => val ((𝒪.ofConst F).apart (z.apply n)), fun n => T.const (l.of_frame (z.apply n)), PowerSeries.coeff_C]
    split_ifs <;> simp [e]
  · obtain ⟨⟨a, d⟩, u, q⟩ := frac x
    have w' : Within 0 s (ι a : HyperfilterUltrapower F) := by simpa [← q] using w.mul (𝒪.isUnit_iff_within.1 u)
    have e : len (x : HyperfilterUltrapower F) = len (ι a : HyperfilterUltrapower F) := by simp [← q, len_mul, 𝒪.len_eq_zero.2 u]
    obtain ⟨b, k⟩ := exists_within F (lt_add_one s)
    lift b to 𝒪 F using le_v_of_le (r := 0) k.le w.le_bound
    obtain ⟨N, d, m⟩ := dvd (k.mono w.le_bound le_rfl)
    have := map_dvd f ((𝒪.coe_divides (b := ι fun _ => b)).1 (w'.divides (by simpa [ι] using k.le)))
    rw [fa, fa] at this
    rw [Act.coe_of, ← img_mul_unit (u.map f), ← map_mul, q, fa, e, ← sup_eq_right.2 (img_le_img.2 (this.trans d))]
    refine (upper a N w').antisymm ?_
    rw [len_eq_lenTo (w'.rks_eq_one (lt_add_one s).le)]
    exact le_of_tendsto_of_tendsto' (lim a (by linarith [w.le_bound])) (tendsto_rk_level _ _ N) fun n => SRk.anti_right (sup_le_sup_right (img_le.2 m) _)
  · obtain ⟨h, e, q⟩ := (T.act_apart z.symm).symm.exists_away fr
    let κ := ((Ultra.ofConsts (hyperfilter ℕ) F).comp (UltraPower.diag _)).toNHom.series.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 (Const F)⟦X⟧ h)
    have : f ((Ultra.diag _).int (h • ξ)) = κ (T.act ξ) := by ext; rw [diag q]; simp [κ, Act.smul_eq_iff.1 e, ← UltraPower.mk_const]
    refine ⟨(Ultra.diag _).int (h • ξ), s, s', n, NHom.apart _ q, p, (ValuedFieldHom.within_map _).2 (w.smul h), ?_⟩
    rw [Act.coe_of, this, show X = κ X by simp [κ], ← map_pow κ, ← map_pow κ]
    exact ⟨map_dvd κ d.1, map_dvd κ d.2⟩
  · ext; simp [SeriesSpace.actOver_apply, diag h]
  obtain ⟨⟨a, d⟩, ⟨u, q⟩, z⟩ := h.exists_fresh (frac x) fun g e a k => by
    simp only [Prod.smul_snd, Prod.smul_fst, sm]; exact ⟨isUnit_copy_iff.2 k.1, by rw [← k.2, smul_mul', e]⟩
  let φ := (𝒪.ofConst (HyperfilterUltrapower F)).series.toRingHom.comp f
  have st {a} (z : a ⫫ fr) : φ (ι a) ∈ RIdeal.stab (RIdeal.push (Ultra.diag _).int.series K) := by
    obtain ⟨b, -, -, -, -, rfl, -⟩ := k.exists_division
    choose q e using fun n => RIdeal.mem_stab_img.1 (k.stable (l.of_frame (z.apply n)))
    rw [RIdeal.push_img, RIdeal.mem_stab_img]
    convert map_dvd (limSeries ι) (show (fun _ => b) ∣ (fun n => T.actOver (𝒪.ofConst F) (a n)) * fun _ => b from ⟨q, funext e⟩) using 1
    · ext; simp [ι]
    rw [map_mul]; congr 1 <;> ext
    · simp [φ, fa, co]; simp [ι, SeriesSpace.actOver_apply, fun n => val (z.apply n)]
    · simp [ι]
  obtain ⟨_, _, _, B⟩ := exists_basis k
  have := mul_mem (st (prod_apart.1 z).1) (inv_mem_stab (B _) (u := (u.map φ).unit) (st (prod_apart.1 z).2))
  rwa [← q, map_mul, mul_assoc, IsUnit.mul_val_inv, mul_one] at this

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {φ : F →ᵥ L} {π : ScaledHom D' D}

theorem Scaling.Covers.exists_space [VComplete F] (c : S'.Covers S φ π) (T : SeriesSpace F) : ∃ T', Extends T T' ((Hat.of L).comp φ) := by
  obtain ⟨U, h⟩ := exists_ultra T
  obtain ⟨A, ⟨law, val⟩, p⟩ := (apart_unit (z := U.frame)).symm.exists_fresh c.exists_direct fun g _ A k =>
    ⟨by simp [Act.smul_apply, k.1], fun a z => by rw [Act.smul_apply, ← map_smul c.hatMap, k.2 _ (by simpa using z.smul g⁻¹)]; simp⟩
  have w a : v (A a) = v a := (v_le_v_of_rks fun s => (law s a).ge).antisymm (v_le_v_of_rks fun s => (law s a).le)
  let B : Act (𝒪 (Hat L)) (𝒪 (HyperfilterUltrapower F)) := .of A (fun a => .mk (A a) (by simp [w])) (by intros; ext; simp) (by intros; ext; simp)
    fun g e a => 𝒪.ext (Act.smul_eq_iff.1 e a)
  obtain ⟨fr, l⟩ := exists_frame (U.frame, A)
  have ap {a : 𝒪 (Hat L)} (z : a ⫫ fr) : B a ⫫ U.frame := 𝒪.coe_apart_iff.1 (Act.apply_apart p (𝒪.coe_apart (apart_prod.1 (l.of_frame z)).1))
  let Φ := Ultra.map (hyperfilter ℕ) fun _ => φ
  obtain ⟨κ, k⟩ := (Φ.toOpHom.comp (Const.incl _)).exists_comp_eq ((Hat.incl L).toOpHom.comp (Const.incl _)) fun a =>
    let ⟨b, m, e⟩ := (Hat.consts_iff _).1 (Ultra.map_mem_consts (φ := fun _ => φ) (fun _ _ => c.map_const) a.mem); ⟨.mk b m, e⟩
  replace k a : Hat.incl L (κ a) = Φ a := DFunLike.congr_fun k a
  have old {a : 𝒪 F} (z : a ⫫ fr) : B (((Hat.of L).comp φ).int a) = (Ultra.diag _).int a := 𝒪.ext <| by
    simpa [B] using val (Hat.of F a) ((Hat.of F).apart (𝒪.coe_apart (apart_prod.1 (l.of_frame z)).2))
  obtain ⟨M, m, cof⟩ := U.exists_cofinal
  have dvd {a : 𝒪 (Hat L)} {s} (z : a ⫫ fr) (w : Within 0 s (B a : HyperfilterUltrapower F)) : ∃ N, U.act (B a) ∣ X ^ N :=
    (exists_nat_ge ((s + 1) * M)).imp fun N h => (cof _ N (ap z)).2 (w.mono le_rfl (le_sub_iff_add_le.2 ((le_div_iff₀ m).2 h)))
  have within {a : 𝒪 (Hat L)} {s s'} (h : Within s s' (a : Hat L)) : Within s s' (B a : HyperfilterUltrapower F) := by simpa [within_iff_rks, B, w, law] using h
  have fixed {γ : Type} [MulAction 𝔖 γ] {x : γ} (i : Lies (range U.frame) x) {g : 𝔖} (e : g • (U.frame, A) = (U.frame, A)) : g • x = x :=
    i.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 (congrArg Prod.fst e)))
  have : B.Unital := ⟨by simpa using old one_apart⟩
  refine ⟨{ frame := fr, act := κ.toNHom.series.toAct.comp (U.act.comp B), lies := l.of fun g e => ?_
            const := fun {a} z => ?_, rk_eq := fun {a} z ⟨s, w⟩ => ?_, cofinal := ?_ }, l.of fun _ => fixed h.lies, fun {a} z => ?_, fun {K a} i z => ?_⟩
  · rw [Act.smul_comp, Act.smul_comp, NHom.smul_toAct, fixed U.lies e,
      show g • B = B from Act.smul_eq_iff.2 fun a => 𝒪.ext (Act.smul_eq_iff.1 (congrArg Prod.snd e) a)]
  · obtain ⟨b, n, e⟩ := Hat.mem_consts_of_le φ (fun _ => c.map_const) (fun _ => c.mem_consts.1) _ a.mem
    have q : B (𝒪.ofConst _ a) = 𝒪.ofConst _ (.mk _ (Hat.incl_mem_consts.2 n)) := 𝒪.ext <| show A a = _ by
      rw [← e]; exact val b (c.hatMap.toOpHom.apart_iff.1 (show c.hatMap b ⫫ A from e ▸ Const.coe_apart (apart_prod.1 (l.of_frame z)).2))
    have r := ap ((𝒪.ofConst _).apart z)
    rw [q] at r
    rw [Act.comp_apply, Act.comp_apply, q, U.const (Const.coe_apart_iff.1 (𝒪.coe_apart r)), NHom.coe_toAct, NHom.series_C₁]
    exact congrArg C (Const.ext (Hat.incl_inj.1 ((k _).trans (by simp [← e, Φ]))))
  · obtain ⟨N, d⟩ := dvd z (within w)
    have e := U.rk_eq (ap z) ⟨s, within w⟩
    have d' : κ.toNHom.series (U.act (B a)) ∣ X ^ N := by simpa using map_dvd κ.toNHom.series d
    rw [← sup_eq_right.2 (img_le_img.2 d), rk_level, ← Mx.rk_map (φ := κ) κ.rank_map] at e
    rw [Act.comp_apply, Act.comp_apply, NHom.coe_toAct, ← sup_eq_right.2 (img_le_img.2 d'), rk_level]
    convert e using 1
    · congr 3; ext i j; simp [apply_ite κ]
    · simp [len, B, law]
  · obtain ⟨ξ, w, z⟩ := exists_within_apart (Hat L) (lt_add_one M) fr
    lift ξ to 𝒪 (Hat L) using le_v_of_le (r := 0) w.le m.le
    rw [𝒪.coe_apart_iff] at z
    obtain ⟨N, d⟩ := dvd z (within (w.mono m.le le_rfl))
    refine ⟨ξ, M, _, N + 1, z, m, w, dvd_pow ?_ N.succ_ne_zero, .trans ?_ (pow_dvd_pow _ N.le_succ)⟩
    · simpa using map_dvd κ.toNHom.series ((cof _ 1 (ap z)).1 (by simpa using (within w).le))
    · simpa using map_dvd κ.toNHom.series d
  · ext i
    have := congrArg (fun f => Φ (coeff i f).val) (h.act (apart_prod.1 (l.of_frame z)).1)
    simp only [SeriesSpace.actOver_apply, Act.comp_apply, old z] at this ⊢
    exact Hat.incl_inj.1 (by simpa [k, Φ] using this)
  have s := h.stable i (ap z)
  obtain ⟨f, -, -, -, -, rfl, -⟩ := i.exists_division
  rw [RIdeal.push_img, RIdeal.mem_stab_img] at s ⊢
  rw [← mem_img, ← RIdeal.push_img]
  refine mem_of_push i _ (Hat.incl L) ?_
  rw [RIdeal.push_img, mem_img]
  convert map_dvd Φ.int.series s using 1
  · ext; simp [Φ]
  rw [map_mul, map_mul]; congr 1 <;> ext <;> simp [SeriesSpace.actOver_apply, k, Φ]

end QuaternionForms
