import Gln.GaussianModel.RationalPoints.ProfileCalculus.SymmetryLeadingTerms

noncomputable section
namespace GaussianFoundations
open Lin.Sub Rules Filter Topology Points
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {y : c.Point} {φ : Z → ℝ} {η : ℝ}

structure Curve.Point.General (y : c.Point) : Prop where
  fine : y.Fine
  values {F H : Axis c} {φ : Z → ℝ} : Disjoint F.sites H.sites → OpenProfile φ → ∀ η > 0, ∀ᶠ α in c.square.thin,
    exc (H.Γ (F.K φ)) (H.value y α ⊔ F.value y φ) ≤ η * mass α

namespace Points.Value
open Graphs MeasureTheory GaussianFoundations.Flow
variable {ι : Type} [Finite ι] {X : L.Sub ι}

def Still (y : c.Point) (X Y : L.Sub ι) : Prop := ∀ η > 0, ∀ᶠ α in c.square.thin, excMod (y.graph α) X Y ≤ η * mass α

theorem isClosed_still (f : y.Fine) : IsClosed {x : L.Sub ι × L.Sub ι | Still y x.1 x.2} := by
  refine isClosed_of_closure_subset fun x m η p => ?_
  obtain ⟨x', h, near⟩ := Metric.mem_closure_iff.1 m (η / 3) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at near
  filter_upwards [h (η / 3) (by positivity), c.square.eventually_diagonal one_pos] with α h d
  have r := f.regular d.1.1; have _ := d.mass_pos.le
  grw [excMod_le r.integrable r.nonneg _ _ x'.1 x'.2, f.integral_graph d.1.1.2.1, ← mass, h, excess_le_dist₂, excess_le_dist₂, dist_comm x'.2, near.1, near.2]
  linarith

theorem eventually_still (a : c.Alg X) : ∀ᶠ y : c.Point in c.generic, Still y X (y X) := by
  filter_upwards [c.normal, c.eventually_drift a a] with y n e η pos
  obtain ⟨δ, pos, h⟩ := c.exists_drift_le a pos
  filter_upwards [c.square.eventually_diagonal (half_pos pos)] with α d
  have p := d.1.1; have i := n.integrable_graph p.integrable
  rw [mass, ← n.integral_graph p.integrable.1, mul_comm, ← integral_mul_const]
  refine integral_mono (integrable_excessUpToDepth _ _ i) (i.mul_const _) fun v => (excessUpToDepth_le_mul _ _ v (y.graph_nonneg p v)).trans ?_
  obtain z | q := (y.graph_nonneg p v).eq_or_lt
  · simp [← z]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h (y.offset v)⁻¹ ?_ (α (y.offset v)) (by linarith [d.1.2 (y.offset v)]))) q.le
  · simpa [Curve.Point.graph] using e v (pos_of_mul_pos_left q (p.nonneg _)) 1 1 (α (y.offset v))
  · rw [← dist_inv_inv, inv_inv, inv_one]; linarith [d.1.3 (pos_of_mul_pos_right q (y.unit_nonneg v)).ne']

theorem still_K (p : Profile φ) : ∀ᶠ y in c.generic, ∀ F : Axis c, Still y (F.K φ) (F.value y φ) := by
  filter_upwards [Curve.fine, eventually_countable_forall.2 fun n : ℕ × ℕ => eventually_still (c.alg_K n.1 (cut n.2 φ))] with y f h F
  suffices k : ∀ n, Still y (perm F.g (F.frame.K (cut n φ))) (perm F.g (F.frame.van (y.graph (cut n φ)))) from
    ((isClosed_still f).mem_of_tendsto (x := (F.K φ, F.value y φ)) ((F.extends_K.tendsto p).prodMk_nhds ((F.extends_value f).tendsto p)) (.of_forall k) :)
  intro n η pos
  filter_upwards [h (F.n, n) η pos, c.square.eventually_diagonal one_pos] with α h d
  have r := f.regular d.1.1
  rw [f.apply_K (p.cut n)] at h
  rw [excMod_perm r.integrable r.nonneg, Frame.K, Frame.van, excMod_pack r.integrable r.nonneg F.frame.packing (c.C.neutral F.frame.const) F.frame.countable
    F.frame.on (F.frame.off (c.on_K ..)) (F.frame.off_van _) (c.C.bundle_of_constant (c.σ.vanLaws.const ..))]
  exact (div_le_self (excMod_nonneg ..) (by simpa [Nat.succ_le_iff] using F.frame.pos)).trans h

theorem still_all : ∀ᶠ y in c.generic, ∀ φ, Profile φ → ∀ F : Axis c, Still y (F.K φ) (F.value y φ) := by
  obtain ⟨T, f, e⟩ : ∃ (T : Type) (f : T → Z → ℝ), Set.range f = {φ | Profile φ} := ⟨_, _, Subtype.range_coe⟩
  have p t : Profile (f t) := e.le ⟨t, rfl⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  have lim t : Tendsto (fun s => Z.dist₁ (f s) (f t)) (𝓝 t) (𝓝 0) := (tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 t))).congr fun s =>
    (dist_eq_norm ((p s).2.toL1 _) ((p t).2.toL1 _)).trans (L1.norm_of_fun_eq_integral_norm ((p s).2.sub (p t).2))
  refine (eventually_closed (p := fun y t => ∀ F : Axis c, Still y (F.K (f t)) (F.value y (f t))) (Curve.fine.mono fun y fine => ?_)
    fun t => still_K (p t)).mono fun y h φ q => (e.ge q).elim fun t e => e ▸ h t
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun F => (isClosed_still fine).preimage (f := fun t => (F.K (f t), F.value y (f t)))
    (continuous_iff_continuousAt.2 fun t => (F.tendsto_K p (p t) (lim t)).prodMk_nhds (F.tendsto_value fine p (p t) (lim t)))

end Points.Value

theorem Curve.general : ∀ᶠ y in c.generic, y.General := by
  filter_upwards [Curve.fine, Value.still_all] with y f h
  refine ⟨f, fun {F H φ} n o η p => ?_⟩
  filter_upwards [h φ o.1 F _ (mul_pos H.width_pos p), c.square.eventually_diagonal one_pos] with α h d
  have r := f.regular d.1.1; have s := n.subset_compl_right
  have k := H.factor.excess_le_length (c.reg_of_alg (c.alg_peak (F.alg_K φ) H.width)) (subbundle_peak ..) (on_peak (F.on_K s) _) (F.const_value y φ) (F.on_value s) 0
    (c.square.graph ⟨y, f⟩ α)
  rw [Factor.van_zero, inf_top_eq, zero_add, ← H.value_eq f d.1.1, H.factor_Γ, H.Γ_peak (by in_class), sup_comm] at k
  refine le_of_mul_le_mul_left (k.trans ?_) H.width_pos
  exact (congrArg (Graphs.excMod · _ _) (c.square_graph ⟨y, f⟩ d.1.1)).trans_le
    ((Graphs.excMod_mono r.integrable r.nonneg (peak_le ..) le_rfl).trans (h.trans_eq (mul_assoc ..)))

theorem Points.Axis.value_near (F : Axis c) (g : y.General) (o : OpenProfile φ) (b : Bdl (F.K φ)) (p : 0 < η) :
    ∃ W, ∀ H : Axis c, Disjoint F.sites H.sites → W ≤ H.width → ∀ᶠ α in c.square.thin, ∀ ψ, Profile ψ → ∀ w ≤ F.width,
      H.width * dist (H.Γ (F.K φ) ⊓ (F.K ψ ⊓ F.T w) ⊔ H.value y α) (F.value y φ ⊓ (F.K ψ ⊓ F.T w) ⊔ H.value y α) ≤ η * mass α := by
  refine ⟨ht (F.K φ) / (η / 2) + 2, fun H n wide => ?_⟩
  have pos := H.width_pos
  filter_upwards [g.values n o (η / 4 / H.width) (by positivity), c.square.eventually_diagonal one_pos,
    c.square.eventually_mass_le one_pos] with α near d m ψ q w l
  rw [div_mul_eq_mul_div, le_div_iff₀' pos, sup_comm] at near
  have l' := (sub_le_self w q.mass_nonneg).trans l
  have count {J e} (j : H.Ideal J e) : H.width * rk (H.Γ (F.K φ) ⊓ (F.K ψ ⊓ F.T w) ⊓ J) = h0 ⊥ (F.K φ ⊓ F.T (w - mass ψ)) (H.width - e) := by
    have _ := j.const; have oJ := On.compl j.on n
    have h := Axis.h0_swap (ι := Unit) n.symm o.adj j (Class.top _) (Class.top _) le_rfl l'
    simp only [Lax.map_top, top_inf_eq, pow_unit, H.T_width, inf_top_eq, adj_adj] at h
    rw [← F.rk_Γ_K (by in_class) q l, F.Γ_inf, F.Γ_const j.const oJ, ← Axis.symm n o, pow_unit, mul_left_comm, inf_assoc, inf_comm J] at h
    exact mul_left_cancel₀ F.width_pos.ne' h
  have e : rk (F.value y φ ⊓ (F.K ψ ⊓ F.T w)) = rk (F.K φ ⊓ F.T (w - mass ψ)) := mul_left_cancel₀ F.width_pos.ne' (by
    rw [F.rk_K_T o.1 l', sub_right_comm]; simpa [inf_assoc] using (F.ideal_value g.1 o.1).rk_eq (Class.top (ι := Unit) _) q l)
  have j := H.ideal_value g.1 d.1.1.profile
  have i {X : L.Sub Unit} (h : On F.sites X) : Indep X (H.value y α) := On.indep h j.on n
  have x := ht_inf_neutral b (c.C.neutral (F.const_T (w - mass ψ)))
  have low := le_h0_bot (Bdl.inf b (c.C.bundle_of_constant (F.const_T (w - mass ψ)))) le_rfl (H.width - mass α)
  generalize F.K φ ⊓ F.T (w - mass ψ) = B at count e x low
  have big : 0 < H.width - mass α := by linarith [div_nonneg (ht_nonneg b) (half_pos p).le]
  have r : H.width * rk (H.value y α) = H.width - mass α := by simpa [big.le] using j.rk_eq (Class.top (ι := Unit) _) .zero le_rfl
  have most : rk B ≤ rk (peak B (H.width - mass α)) + η / 2 := le_of_mul_le_mul_left (by
    have : ht (F.K φ) ≤ (H.width - mass α) * (η / 2) := (div_le_iff₀ (half_pos p)).1 (by linarith)
    linarith [h0_eq_peak B (H.width - mass α), ht_nonneg (subbundle_peak B (H.width - mass α))]) big
  have le : exc (H.Γ (F.K φ) ⊓ (F.K ψ ⊓ F.T w) ⊔ H.value y α) (F.value y φ ⊓ (F.K ψ ⊓ F.T w) ⊔ H.value y α) ≤
      exc (H.Γ (F.K φ)) (F.value y φ ⊔ H.value y α) := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero, inf_sup_indep (i (by in_class)) (i (by in_class)), excess_inf_inf, excess_eq_zero₂.2 le_sup_left, add_zero]
  have top := count H.ideal_top
  rw [inf_top_eq, sub_zero] at top
  grw [dist_eq_two_mul_excess, le, (i (X := F.value y φ ⊓ _) (by in_class)).rk_sup, e]
  linear_combination 2 * near - H.width * rk_sup_add_inf (H.Γ (F.K φ) ⊓ (F.K ψ ⊓ F.T w)) (H.value y α) + count j - top - rk B * r +
    mul_le_mul_of_nonneg_left most d.mass_pos.le + h0_eq_peak B (H.width - mass α) + le_h0_bot (subbundle_peak B (H.width - mass α)) (peak_le ..) H.width

end GaussianFoundations
