import Gln.GaussianModel.QuaternionForms.Completion.Kernels.Ideals

noncomputable section
namespace QuaternionForms.Kernels
open GaussianFoundations.Laurent Set Function Filter Topology Global MeasureTheory
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries

variable {F E L : Type} [VField F] [VField E] [CField L]

theorem ae_eq_zero [VComplete F] {T : SeriesSpace F} {K a} (h : T.IsKernel K) (d : a ⫫ T.frames) (m : T.pair a ∈ K) :
    ∀ᵐ p ∂T.measure K, p.hom a = 0 := by
  suffices ∀ n : ℕ, ∀ᵐ p : Pt _ ∂T.measure K, (n : ℝ) ≤ v (p a) from
    (ae_all_iff.2 this).mono fun p l => 𝒪.ext (eq_zero_of_forall_le_v fun s => le_v_of_le (l _) (Nat.le_ceil s))
  intro n
  obtain ⟨τ, w, far⟩ := exists_within_apart F (lt_add_one (n : ℝ)) T.frames
  lift τ to 𝒪 F using le_v_of_le w.le n.cast_nonneg
  replace far := (ConfigurationRing.var F (1 : Fin 2)).hom.apart (𝒪.coe_apart_iff.1 far)
  obtain ⟨γ, -, g, row⟩ := ConfigurationRing.serves_base.exists_row far d
  have W : ∀ᵐ p : Pt _ ∂T.measure K, Within n (n + 1) (p (ConfigurationRing.var F 1 τ)) := h.ae_depth.mono fun p e => by
    simpa using ((ConfigurationRing.var F 1).map p.hom).hom.within_depth (t := 1) (e.2.trans (by simp)) zero_le_one w
  have e := h.len_eq (a := ConfigurationRing.var F 1 τ + a * ConfigurationRing.base F _ γ) (by apart)
  have l (p : Pt (Pair F)) : p.len (ConfigurationRing.var F 1 τ + a * ConfigurationRing.base F _ γ) ≤ p.len (ConfigurationRing.var F 1 τ) := by
    simpa only [Pt.len_hom] using (row _ p.hom).left.len_le
  have fin : ∫⁻ p, p.len (ConfigurationRing.var F 1 τ + a * ConfigurationRing.base F _ γ) ∂T.measure K ≠ ∞ := by
    obtain ⟨_, _, _, b⟩ := h.lattice
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (W.mono fun p w => (l p).trans ((p.len_hom _).ge.trans w.len_le)))
    rw [lintegral_const, h.measure_univ, seriesRank_eq_sum_of_isBasisMod b]; exact ENNReal.mul_ne_top (by simp) (by simp)
  have := ae_eq_of_ae_le_of_lintegral_le (.of_forall l) fin (Measurable.aemeasurable (by fun_prop)) <| by
    rw [← e, ← h.len_eq far, map_add, map_mul, add_comm]
    exact Gauge.anti_right _ (sup_le le_sup_left (img_le.2 (Submodule.add_mem_sup (RIdeal.mul_mem m _) (by simp))))
  filter_upwards [this, W] with p e w
  obtain ⟨u, k⟩ := 𝒪.coe_divides.1 (row _ p.hom).left
  simp only [← Pt.len_hom] at e
  have : IsUnit u := 𝒪.len_eq_zero.1 <| (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top w.len_le)).1 <| by
    rw [add_zero]; nth_rw 1 [← e, k, Levels.len_coe_mul]
  exact w.le.trans ((𝒪.coe_divides.2 (k ▸ this.mul_right_dvd.2 dvd_rfl)).trans (row _ p.hom).right).v_le

variable {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α} {T : SeriesSpace A.F} {P : Profile Z}

theorem hom_ext {x y : 𝒪 A.F →ᵣ 𝒪 E} (p : x.depth ≠ 0) (q : y.depth ≠ 0) (h : ∀ a, x (A.y a) = y (A.y a)) (b) : x b = y b := by
  choose a l using fun n : ℕ => A.dense (b : 𝒪 A.F) n
  have i (n : ℕ) : 0 ≤ v (A.ι (a n)) := by simpa using le_v_sub b.v_nonneg (le_v_of_le (l n) n.cast_nonneg)
  change b ∈ {b | x b = y b}
  refine (isClosed_eq (x.continuous_depth p) (y.continuous_depth q)).mem_of_tendsto (f := fun n => .mk _ (i n)) (b := atTop)
    (𝒪.tendsto_iff.2 (tendstoM_of_v fun s => (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun n k =>
      (le_v_of_le (l n) k).trans_eq (v_sub_comm ..))) (.of_forall fun n => ?_)
  obtain ⟨d, m, u, k⟩ := o.z.exists_fraction (A.finite.1 (i n))
  obtain ⟨c, f, e⟩ := o.z.exists_inverse u
  refine ((IsUnit.of_mul_eq_one (a := A.y (.mk d m)) (.mk _ (A.finite.2 f)) (𝒪.ext (by simpa using congrArg A.ι e))).map x).mul_right_cancel ?_
  nth_rw 2 [h]
  rw [← map_mul, ← map_mul, show 𝒪.mk _ (i n) * A.y (.mk d m) = A.y (.mk _ k) from 𝒪.ext (by simp), h]

theorem ae_translate (h : T.IsKernel (ker Γ T P)) :
    ∀ᵐ p ∂T.measure (ker Γ T P), ∃ σ : o.D, σ.1 ∈ tsupport P ∧ p = ((A.S.move σ (.id _)).pair (.id _)).pt := by
  obtain ⟨s, d, m, l⟩ := Γ.exists_generators P T.frames
  filter_upwards [h.ae_depth, ae_all_iff.2 fun n => ae_eq_zero h ((two A).apart (d.apply n)) (mem_ker (m n))] with p ⟨d₀, d₁⟩ z
  let φ := (𝒪.incl _).comp p.hom
  let x (i : Fin 2) := pt A ((ConfigurationRing.var A.F i).map φ)
  obtain ⟨σ, m, e⟩ : ∃ σ ∈ tsupport P, x 0 = α.move σ (x 1) := by
    by_contra! h
    obtain ⟨f, m, n⟩ := Γ.exists_ne_zero h
    have k : ⨆ n, img (s n) ≤ RIdeal.pull ((x 0).pair (x 1)) ⊥ := iSup_le fun n => img_le.2 <|
      (Var.map_pair φ (x := pt A (ConfigurationRing.var _ 0)) (y := pt A (ConfigurationRing.var _ 1)) (x 0) (x 1) _ (fun _ => rfl) fun _ => rfl).symm.trans (congrArg 𝒪.val (z n))
    obtain ⟨a, m, q, u, w, l, e⟩ := l m (‖(x 0).pair (x 1) f‖ / 2) (by positivity)
    have := congrArg (‖(x 0).pair (x 1) ·‖) e |>.le
    simp only [map_sub, show (x 0).pair (x 1) a = 0 from k m, sub_zero, map_mul, Var.pair_base] at this
    grw [rank_mul_le_left, rank_mul_le_right, NHom.rank_map, l] at this
    linarith [norm_pos_iff.2 n]
  replace e (a) : p.hom (ConfigurationRing.var _ 0 (A.y a)) = p.hom (ConfigurationRing.var _ 1 (A.y (α.ent σ a))) := 𝒪.ext (congrArg (· a) e)
  have d₂ := d₁.trans_ne one_ne_zero
  have r (i : Fin 2) (d : (ConfigurationRing.var _ i).depthAt p ≠ 0) (a) : red (p.hom (ConfigurationRing.var _ i (A.y a))) = red (p.hom (ConfigurationRing.base _ _ (A.const (o.z a)))) :=
    red_eq_red.2 (by simpa using (NHom.rks_zero_depth _ d (A.y a - 𝒪.ofConst _ (A.const (o.z a)))).trans (rks_y a))
  lift σ to o.D using fun a => by
    refine (o.smul_apply a).symm.trans (congrArg (Special.toFun · a) (Special.ext_entire fun a m => ?_))
    have := congrArg red (e (.mk a m)).symm
    rw [r 0 d₀, r 1 d₂] at this
    exact (o.smul_apply a).trans (((red.comp p.hom).comp ((ConfigurationRing.base _ _).comp A.const.toNHom)).toOpHom.injective this)
  have := hom_ext (y := ((ConfigurationRing.var A.F 1).map p.hom).hom.comp (A.S.int σ)) d₀
    ((A.S.depthAt_move (σ := σ) (p := p) (ConfigurationRing.var _ 1)).trans_ne (by simp [d₁])) (by simpa [int_y] using e)
  obtain ⟨j, e⟩ := NHom.exists_vHom _ d₁
  refine ⟨σ, m, p.pt_hom.symm.trans (Eq.trans (congrArg _ (ConfigurationRing.hom_ext (by simp [e]) fun i a => ?_)) (j.pt_comp _))⟩
  fin_cases i
  · simpa [e] using this a
  · simp [e]

end QuaternionForms.Kernels
