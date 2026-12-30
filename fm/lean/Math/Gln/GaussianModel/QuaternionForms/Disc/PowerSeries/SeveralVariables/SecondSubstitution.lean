import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Division
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.Theorems

noncomputable section
namespace QuaternionForms.DiscSeries
open GaussianFoundations.Laurent Set Function Filter Topology Series
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries MvPowerSeries.WithPiTopology

variable {F E R A σ τ : Type} [VField F] [VField E] [NRing R] [Ring A] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} (T : SeriesSpace F) {m n : ℕ} {i j l : Fin n}
  {a : 𝒪 F} {s : ℝ}

theorem subst_without {φ : A →ₙ+* MvPowerSeries τ R} {d : σ ↪ τ} {l : τ} {f} (h : ∀ a, φ a ∈ without l) (k : ∀ i, d i = l → f ∈ without i) :
    Series.subst φ d f ∈ without l := fun n z => (Series.coeff_subst ..).trans <| Finset.sum_eq_zero fun m _ => by
  by_cases o : m.embDomain d l = 0
  · exact h _ _ (by simpa [o])
  obtain ⟨i, rfl⟩ := not_imp_comm.1 (Finsupp.embDomain_of_notMem_range d m l) o
  simp [k i rfl m (by simpa using o)]

theorem subst_injective {φ : A →ₙ+* MvPowerSeries τ R} {d : σ ↪ τ} (h : ∀ a i, φ a ∈ without (d i)) (k : Injective φ) : Injective (Series.subst φ d) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun f z => MvPowerSeries.ext fun m => (map_eq_zero_iff φ k).1 (MvPowerSeries.ext fun n => by_contra fun o => o ?_)
  have e (i) : n (d i) = 0 := not_imp_comm.1 (h _ i n) o
  have := Series.coeff_subst φ d f (m.embDomain d + n)
  rw [z, Finset.sum_eq_single m (fun m' l q => ?_) (by simp)] at this
  · simpa using this.symm
  obtain ⟨i, q⟩ := Finsupp.ne_iff.1 q
  simp only [Finset.mem_preimage, Finset.mem_Iic] at l
  have := l (d i)
  exact h _ i _ (by simp [e] at this ⊢; omega)

theorem exists_conj (a : ℕ → 𝒪 F) : ∃ (g : 𝔖) (u : (𝒪 F)ˣ), ∀ n, g • a n ⫫ T.frame ∧ a n = ↑u⁻¹ * g • a n * u := by
  obtain ⟨g, h⟩ := exists_apart_copy a T.frame
  obtain ⟨θ, u, -, e⟩ := VField.serves F g ∅ a countable_empty (by simp)
  obtain ⟨u, k⟩ := u.map (𝒪.ofConst F)
  exact ⟨g, u, fun n => ⟨h.apply n, by rw [mul_assoc, k, ← e, ← k]; simp⟩⟩

theorem continuous_act : Continuous T.act := continuous_of_tendsto_nhds_zero T.act <| tendsto_of_seq_tendsto fun a t => by
  obtain ⟨g, u, h⟩ := exists_conj T a
  have : Tendsto (fun n => T.act (g • a n)) atTop (𝓝 (T.act 0)) := tendsto_pi_nhds.2 fun m => by
    rw [Finsupp.unique_single m]
    exact (T.continuousOn_act _ 0 zero_apart).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using t.const_smul g, .of_forall fun n => (h n).1⟩)
  simpa [← map_mul, ← (h _).2, comp_def] using (this.const_mul (T.act ↑u⁻¹)).mul_const (T.act u)

theorem injective_act : Injective T.act := (injective_iff_map_eq_zero _).2 fun a z => by
  obtain ⟨g, u, h⟩ := exists_conj T fun _ => a
  rw [(h 0).2, ← T.act.coe_toRingHom, map_mul, map_mul, (u.isUnit.map _).mul_left_eq_zero, (u⁻¹.isUnit.map _).mul_right_eq_zero] at z
  exact (smul_eq_zero_iff_eq g).1 ((T.act_eq_zero (h 0).1).1 z)

theorem exists_mul_act (w : Within 0 s (a : F)) : ∃ q n, q * T.act a = X ^ n := by
  obtain ⟨g, u, h⟩ := exists_conj T fun _ => a
  obtain ⟨M, p, k⟩ := T.exists_cofinal
  obtain ⟨n, l⟩ := exists_nat_ge ((s + 1) * M)
  obtain ⟨q, e⟩ := (k _ n (h 0).1).2 ((w.smul g).mono le_rfl (by rwa [le_sub_iff_add_le, le_div_iff₀ p]))
  have := sub_eq_zero.1 (T.act_regular (h 0).1 (w.smul g) (f := q * T.act (g • a) - X ^ n) (by rw [mul_sub, ← mul_assoc, ← e, PowerSeries.X_pow_mul, sub_self]))
  refine ⟨T.act ↑u⁻¹ * q * T.act u, n, ?_⟩
  rw [mul_assoc, ← map_mul, show u * a = g • a * u by nth_rw 1 [(h 0).2]; simp [mul_assoc], map_mul, mul_assoc, ← mul_assoc q, this, PowerSeries.X_pow_mul,
    ← mul_assoc, ← map_mul]; simp

theorem top_unit_mul (G : Gauge Aᵐᵒᵖ) {u : A} (h : IsUnit u) (a) : G ⊤ (img (u * a)) = G ⊤ (img a) := by
  nth_rw 1 [← img_unit h, Gauge.img_left]
  congr 1; ext
  rw [RIdeal.mem_colon, mem_img, mem_img, h.isRegular.left.dvd_cancel_left]

theorem rk_act (w : Within 0 s (a : F)) : SRk ⊤ (img (T.act a)) = len (a : F) := by
  obtain ⟨g, u, h⟩ := exists_conj T fun _ => a
  rw [← len_smul g, ← 𝒪.coe_smul, ← T.rk_eq (h 0).1 ⟨s, w.smul g⟩]
  nth_rw 1 [(h 0).2]
  rw [← T.act.coe_toRingHom, map_mul, img_mul_unit (u.isUnit.map _), map_mul, top_unit_mul _ (u⁻¹.isUnit.map _)]

theorem rank_const (e : Const F →ᵣ 𝒪 E) (a) : ‖(e a : E)‖ = ‖a‖ :=
  tendsto_nhds_unique (tendsto_rks_atTop _) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ p => (e.rks_field a p).symm))

theorem injective_series [Nontrivial R] (c : Const F →ᵣ R) : Injective (c.series (σ := σ)) :=
  fun _ _ h => funext fun m => Valued.Generic.injective c (congrFun h m)

theorem injective_arg [Nontrivial R] : Injective (T.arg (.var j : Arg n c)) := fun a b h => by
  simp only [T.arg_var] at h
  simpa [(injective_act T).eq_iff] using injective_series c (rename_injective _ h)

theorem arg_without {y : Arg n c} (o : y ≠ .var i) (a) : T.arg y a ∈ without i := by
  cases y
  exacts [inVar_mem_without (by grind), C_mem_without _]

theorem subst_mem_without {y : Arg n c} (d : l ≠ i) (o : y ≠ .var l) (f) : T.subst i y f ∈ without l := by
  rw [subst_apply, Act.subst_apply]; exact subst_without (arg_without T o) fun _ h => (d h.symm).elim

theorem arg_ne_var {y : Arg n e} (o : y.IsSubstitutable₂ i) : y ≠ .var i := by rintro rfl; exact o rfl

theorem isSubst_var [UniformSpace R] (h : Continuous c) (d : i ≠ j) : IsSubst i (T.subst i (.var j : Arg n c)) := by
  refine ⟨by simp, by simp, fun a => by rw [T.subst_C]; exact arg_without T (by grind) _, ?_⟩
  simp only [T.subst_C, T.arg_var]
  have : Continuous fun a => T.act (T.perm j • T.perm i • a) := (continuous_act T).comp (by fun_prop)
  exact continuous_inVar.comp (continuous_pi fun m => h.comp (((continuous_apply m).comp this).const_smul (T.perm j)))

theorem isSubst {y : Arg n e} (o : y.IsSubstitutable₂ i) : IsSubst i (T.subst i y) := by
  obtain j | x := y
  · exact isSubst_var T e.lipschitz_field.continuous (Ne.symm o)
  refine ⟨by simp, by simp, by simp [T.subst_C], ?_⟩
  simp only [T.subst_C, T.arg_pt]
  exact MvPowerSeries.WithPiTopology.continuous_C.comp ((x.hom.continuous_depth o).comp (continuous_const_smul _))

theorem isSubst_const (d : i ≠ j) : IsSubst i (T.subst i (.var j : Arg n (.id _))) := isSubst_var T continuous_id d

theorem flat {y : Arg n e} (o : y.IsSubstitutable₂ i) (t : ∀ x, y = .pt x → x.depth ≠ ∞) (a) (h : rkOf a = 1) : IsLeftRegular ((isSubst T o).base a) := by
  have reg {a : 𝒪 F} {s} (w : Within 0 s (a : F)) {z} (k : T.arg y a * z = 0) : z = 0 := by
    obtain j | x := y
    · obtain ⟨q, m, f⟩ := exists_mul_act T (a := T.perm j • a) (w.smul _)
      have := congrArg (inVar j (e.series (T.perm j • q)) * ·) k
      simp only [← mul_assoc, T.arg_var, ← map_mul, ← smul_mul', f] at this
      rw [smul_pow', copy_X₁, map_pow, NHom.series_X₁] at this
      exact slice_ext j fun d => PowerSeries.X_pow_mul_cancel (k := m) (by rw [← slice_mul, this, mul_zero, map_zero, mul_zero])
    · have u := isUnit_iff_rank.2 ((x.hom.rank_depth (t x rfl) a).trans (isUnit_iff_rank.1 w.unit))
      ext m; exact u.mul_left_cancel (by simpa using congrArg (fun z => ((MvPowerSeries.coeff m z : 𝒪 E) : E)) k)
  refine isLeftRegular_iff_right_eq_zero_of_mul.2 fun z k => ?_
  choose b p using fun n : ℕ => exists_splits n (a : F)
  have l : Tendsto (fun n => 1 - 𝒪.mk (b n * a) (p n).right) atTop (𝓝 0) := 𝒪.tendsto_iff.2 <| tendstoM_of_rank <| tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa [rank_one_sub (p _).idem_right, (p _).rank_right, show ‖(a : F)‖ = 1 from h] using
      ((tendsto_rks_atTop (a : F)).comp tendsto_natCast_atTop_atTop).const_sub 1
  have (n : ℕ) : (isSubst T o).base (.mk (b n * a) (p n).right) * z = 0 := by
    obtain ⟨d, w⟩ := Levels.exists_near (E := F) n.cast_nonneg (lt_add_one _)
    refine reg (a := T.perm i • d) ((w.mono n.cast_nonneg le_rfl).smul _) ?_
    rw [← T.subst_C, ← (isSubst T o).base_apply, ← mul_assoc, ← map_mul,
      show d * .mk _ (p n).right = .mk (d * b n) (le_v_mul_of_le (r := 0) w.le (p n).inv (by simp)) * a from 𝒪.ext (mul_assoc ..).symm, map_mul, mul_assoc, k, mul_zero]
  have c : Continuous (isSubst T o).base := (isSubst T o).continuous
  simpa [-IsSubst.base_apply, sub_mul, this] using ((c.tendsto 0).comp l).mul_const z

end QuaternionForms.DiscSeries
