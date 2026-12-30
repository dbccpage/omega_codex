import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.ParameterExpansion

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X C coeff)
variable {L k : Type} [CField L] [OpField k] {Z : Flow} {α : Translations L Z} {κ : MeasureTheory.Measure Z} {T : Kernels α} {b : Entire L}
  {γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ}

theorem small_series {U} (m : U ∈ 𝓝 (0 : (Const L)⟦X⟧)) : ∃ ε > 0, ∀ f, Small (cs L) ε f → f ∈ U := by
  have : Tendsto (fun p : Const L × _ × _ => p.2.1 * C p.1 * p.2.2) ((𝓝 0).comap Prod.fst) (𝓝 (0 : (Const L)⟦X⟧)) := by
    refine (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => ?_
    simp only [PowerSeries.coeff_mul n, PowerSeries.coeff_mul_C]
    exact (tendsto_finsetSum _ fun i _ => squeeze_zero_norm (fun _ => rank_mul_le_mid ..) (tendsto_norm_zero.comp tendsto_comap)).mono_right (by simp)
  obtain ⟨ε, p, h⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 (this m)
  exact ⟨ε, p, fun _ ⟨q, u, w, l, e⟩ => e ▸ @h (q, u, w) (by simpa)⟩

theorem exists_extra {f f' : Frame} {x : δ} (p : x ⫫ f') (q : z ⫫ (f, f')) :
    ∃ e : Frame, e ⫫ (f, f') ∧ Lies (range e) z ∧ ∀ g : 𝔖, g • f = f → g • e = e → g • x = x := by
  obtain ⟨S, s, c, l⟩ := apart_frame_iff.1 p
  have : Lies (S \ range f) (Subtype.val : ↥(S \ range f) → Site) := ⟨_, le_rfl, c.mono sdiff_le, fun g h => funext fun s => h s s.2⟩
  obtain ⟨e, a, o⟩ := (q.prod (apart_prod.2 ⟨apart_frame_iff.2 (this.mono fun _ m => m.2), apart_frame_iff.2 (this.mono fun _ m => s m.1)⟩)).exists_frame
  refine ⟨e, a, (lies_prod.1 o).1, fun g u w => l g fun t m => ?_⟩
  by_cases h : t ∈ range f
  · obtain ⟨n, rfl⟩ := h; exact Frame.smul_eq_iff.1 u n
  · exact congrFun ((lies_prod.1 o).2.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 w))) ⟨t, m, h⟩

theorem exists_tame_unit (T : Kernels α) {a : Entire L} (u : IsUnit (a : L)) {ε : ℝ} (p : 0 < ε) :
    ∃ b : Entire L, (b : L) ∈ T.tame ∧ IsUnit (b : L) ∧ ‖(a : L) - b‖ < ε := by
  obtain ⟨b, t, l, -⟩ := T.exists_tame (a := a) (half_pos p) apart_unit
  obtain ⟨s, e, sb, ⟨x, bx⟩, se, es, n⟩ := Polys.exists_projection (b : L)
  obtain ⟨γ, h⟩ := (CField.serves L).exists_generic (A := {(b : L), 1 - (e : L)}) (by simp)
  obtain ⟨⟨y, one⟩, w, two⟩ := h.row
  have i : (e * e : L) = e := by nth_rw 1 [← es]; rw [mul_assoc, se, es]
  refine ⟨b + (entire L).ofConst ((1 - e) * γ), add_mem t (T.tame.coe_const_mem _), isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ?_), ?_⟩
  · refine le_trans (le_of_eq ?_) (rank_mul_le_left (b + (1 - e) * (Const.incl L).toNHom γ : L) (y * x + w * (1 - s)))
    rw [mul_add, ← mul_assoc, ← one, ← mul_assoc, ← two, ← bx]; simp [mul_sub, sub_mul, es]
  · have a₁ := norm_sub_le (a - b : L) ((1 - e) * γ)
    have a₂ := (rank_mul_le_left (1 - e : L) γ).trans_eq (rank_one_sub i)
    have a₃ := isUnit_iff_rank.1 u ▸ norm_sub_norm_le (a : L) b
    change ‖(e : L)‖ = _ at n
    change ‖(a - (b + (1 - e) * γ) : L)‖ < ε
    rw [← sub_sub]; linarith

theorem corank_copy_le (ρ : Act (Entire L) k⟦X⟧) [ρ.Unital] (g : 𝔖) (a) : SRk ⊤ (img (ρ (g • a))) ≤ SRk ⊤ (img (ρ a)) := by
  obtain ⟨θ, u, -, e⟩ := HasConst.serves (Entire L) g ∅ (fun _ => a) countable_empty (by simp)
  refine (SRk.mono ?_ ?_).trans (SRk.smul_le (ρ θ) ..)
  · rw [← img_one, smul_img, mul_one, img_le_img]; exact (u.map ρ.toRingHom).dvd
  · rw [smul_img, ← map_mul, show θ * a = g • a * θ from e 0]; simp

theorem Rescaled.nonempty_expansion (R : Rules α κ) (S : Rescaled R.T b) : Nonempty (Expansion R.T b) := by
  obtain ⟨Φ, h, p⟩ := S.exists_basis
  have off := S.off; have := S.apart; have := S.apart'; have := R.apart
  let G : Subring (Entire L × (Const L)⟦X⟧) :=
    { carrier := {x | ∀ v ∈ S.M, (x.1 : L) • v ∈ S.M ∧ Φ ((x.1 : L) • v) = x.2 * Φ v}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by simp
      add_mem' a b v m := by simp [add_smul, add_mul, a v m, b v m, add_mem]
      mul_mem' a b v m := by simp [mul_smul, mul_assoc, a _ (b v m).1, b v m] }
  have total (a : Entire L) (t : (a : L) ∈ R.tame) (o : a ⫫ (R.frame, S.F, S.q)) :
      (∀ v ∈ S.M, (a : L) • v ∈ S.M) ∧ S.Hom (Φ ∘ₗ left a) := by
    have into v := S.fresh (v := v) t (by apart!) (by apart!)
    refine ⟨into, fun m => ?_, fun m => ?_⟩
    · simpa [smul_smul, (S.lies.of_frame (x := (a : L)) (by apart!)).comm.eq] using h.shift (into _ m)
    · simpa [smul_smul, (by apart! : (a : L) ⫫ (S.q : L)).comm.eq] using h.scale (into _ m)
  obtain ⟨ρ, o, const, mem⟩ := exists_act R.T (cs L) (w := ((R.frame, S.F, S.q), coords Φ)) (z := R.swap • R.frame)
    (fun g => continuous_pi fun n => (continuous_apply n).const_smul g) (fun _ => small_series) G (by apart!)
    (fun g e a r k v m => by
      obtain ⟨e, c⟩ : g • (R.frame, S.F, S.q) = _ ∧ g • coords Φ = _ := Prod.mk.inj e
      have e' := inv_smul_eq_iff.2 e.symm
      obtain ⟨n, k⟩ := k _ (S.copy (g := g⁻¹) (congrArg (·.1) e') (congrArg (·.2.1) e') m)
      have eq {v} (m : v ∈ S.M) := (h.conj e).ext h.1 (coords_conj.trans c) m
      replace n := S.copy (g := g) (congrArg (·.1) e) (congrArg (·.2.1) e) n
      rw [show ((g • a, g • r).1 : L) • v = g • (a : L) • g⁻¹ • v by ext; simp]
      exact ⟨n, by rw [← eq n, ← eq m]; simpa [conj_apply] using congrArg (g • ·) k⟩)
    (fun a t o => let ⟨m, k⟩ := total a t (apart_prod.1 o).1; (h.exists_factor k).imp fun _ e v n => ⟨m v n, e v n⟩)
    (fun r k => h.cancel fun v m => by simpa using (k v m).2.symm) fun q o v m => by
      obtain ⟨n, k⟩ := total ((entire L).ofConst q) (by simp) (NHom.apart _ (apart_prod.1 o).1)
      refine ⟨n v m, k.ext (Φ := times (C q) ∘ₗ Φ) ⟨fun m => by simp [h.shift m, (PowerSeries.commute_X (C q)).left_comm], fun m => by simp [h.scale m]⟩
        (funext fun i => ?_) m⟩
      refine Eq.trans ?_ (Series.C_apart₁ ((apart_prod.1 o).2.symm.apply i).symm).comm.eq.symm
      exact (congrArg Φ (by ext; simp [Finsupp.single_apply])).trans ((Φ.map_smul (op q) (.single i 1)).trans (series_smul ..))
  obtain ⟨e, a, l, fixed⟩ := exists_extra (f := R.frame) (z := (S.F, S.q)) (o.prod p) (by apart!)
  rw [lies_prod] at l; rw [apart_prod] at a
  have act {a : Entire L} (t : (a : L) ∈ R.tame) (p : a ⫫ R.frame) (q : a ⫫ e) φ : Φ ((a : L) • toField φ) = ρ a * Φ (toField φ) := by
    have := p.symm.of₂ q.symm fixed; have := l.1.of_frame q; have := l.2.of_frame q
    exact (mem a t (by apart!) (by apart!) _ (S.poly φ)).2
  have van {v} (k : R.T.Vanishes v) : Φ v = 0 := PowerSeries.ext fun n => by
    have := h.pow (S.van (k.mul (inverse_apart ((lies_pow (n := n + 1) S.lies).of_frame S.apart.symm).symm))) (n + 1)
    rw [smul_smul, Ring.mul_inverse_cancel _ (S.unit.pow _), one_smul] at this
    rw [this]; simp [PowerSeries.coeff_X_pow_mul']
  have dense (s N) {a : Entire L} {ε : ℝ} (t : (a : L) ∈ R.tame) (p : a ⫫ R.frame) (q : a ⫫ e) (o : 0 < ε) :
      ∃ φ ∈ R.T.dom a, ∃ p, ‖1 - p‖ < ε ∧ X ^ N ∣ s * C p - row (cs L) (coords Φ) φ := by
    obtain ⟨p, r, m⟩ := mem_cl_iff.1 (h.dense_dom N s t p (l.1.of_frame q)) ε o
    obtain ⟨_, ⟨φ, m, rfl⟩, f, d, e⟩ := Submodule.mem_sup.1 m
    exact ⟨φ, m, p, r, by simpa [eq_sub_of_add_eq' e, row_coords] using d⟩
  have pos : 0 < ‖S.q‖ := norm_pos_iff.2 fun z => by simpa [z, Rk.eq_zero] using S.rk_one
  have : ρ.Unital := ⟨by simpa using const 1 one_apart⟩
  refine ⟨⟨ρ, const, ‖S.q‖⁻¹, by simpa using pos, fun {a ε} u q p => ?_⟩, coords Φ, S.q, S.idem, inv_mul_cancel₀ pos.ne', fun n => ?_, e, a.1, a.2,
    fun x y => Prod.mk.inj (fixed _ x y), l.2, fun m a φ ψ t k => ?_, fun s N _ o => ?_, dense, fun n => ?_⟩
  · refine q.wlog (P := fun a : Entire L => IsUnit (a : L) → ∃ b : Entire L, b ⫫ ρ ∧ ‖(a : L) - b‖ < ε ∧ SRk ⊤ (img (ρ b)) ≠ ∞) (R.frame, e)
      (fun g f k u => ?_) (fun a q o u => ?_) u
    · obtain ⟨b, p, l, n⟩ := k (isUnit_copy_iff.2 u)
      replace f := inv_smul_eq_iff.2 f.symm
      exact ⟨g⁻¹ • b, f ▸ p.smul g⁻¹, by rw [← rank_smul g, smul_sub]; simpa using l, ne_top_of_le_ne_top n (corank_copy_le ρ ..)⟩
    obtain ⟨b, ⟨t, u, l⟩, p⟩ := (apart_prod.2 ⟨q, o⟩).exists_fresh (exists_tame_unit R.T u p) fun g f b k => by
      rw [← f]; simpa [← smul_sub] using k
    refine ⟨b, by apart!, l, ne_top_of_le_ne_top (R.finite (R.inverse_tame t) (by apart!)) ((corank_eq_iSup _).trans_le (iSup_le fun N => ?_))⟩
    let i : (Const L)⟦X⟧ →ₛₗ[(C (R := Const L)).op] (Const L)⟦X⟧ := ⟨.id _, series_smul⟩
    have ei f : i f = f := rfl
    have low : level (Const L) N ≤ (img (ρ b) ⊔ img (X ^ N)).comap i := fun _ m => Submodule.mem_sup_right m
    refine (Rk.comap_apply i (X := ⊤) (by simp) fun f _ => ⟨f, by simp [ei]⟩).trans_le ?_
    have d : ⊤ ≤ Rk.closure ((Φ ∘ₗ embed L).range ⊔ level _ N) := fun s _ =>
      Rk.closure_mono (sup_le_sup_right LinearMap.map_le_range _) (h.dense_dom N s (a := 1) (one_mem _) one_apart one_apart)
    grw [Rk.mono_left d, Rk.closure_left, Rk.sup_le_add, Rk.eq_zero low, add_zero, Rk.range_left]
    refine Rk.anti_right fun φ m => Submodule.mem_sup_left (mem_img.2 ?_)
    obtain ⟨ψ, k⟩ := Polys.mem_dom.1 m
    refine ⟨Φ (toField ψ), Eq.symm ?_⟩
    simpa [smul_sub, smul_smul, Ring.mul_inverse_cancel _ u, sub_eq_zero, act t (by apart!) (by apart!), ei] using van (k.mul (a := (b : L)) (by apart!))
  · change _ * MvPowerSeries.C S.q = _
    simpa [row_left, ← row_coords, ← toField_mul] using h.scale (S.poly (.single n 1))
  · simpa [sub_eq_zero, row_coords, fun i => act (t i).1 (t i).2.1 (t i).2.2] using van k
  · exact (dense s N (a := 1) (one_mem _) one_apart one_apart o).imp fun _ => And.right
  · obtain ⟨m, c, k, p, o, s⟩ := S.kernel n
    refine ⟨n, m, c, k, p, o.mono (Frame.lies_iff.1 l.1), o.of_frame (by apart!), fun φ d => mem_cl.1 (Rk.closure_mono s ?_)⟩
    simpa [Rk.closure_comap, toField_mul] using h.kernel n (S.poly φ) (row_coords φ ▸ d)

end QuaternionForms.Global.Charts
