import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Modules

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Global Pointwise
open GaussianFoundations (Flow)
open PowerSeries (X C constantCoeff)
open scoped ENNReal PowerSeries
variable {L E B : Type} [CField L] [OpField E] [NRing B] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {e : Const L →ᵣ E} {Γ : Ideals α}
  {Ω : Set (RankType (Entire L))} {U V : Set Z} {P Q A : Profile Z}

variable (T : Chart Γ κ Ω) (z : Var e) (orbit : ∀ σ, α.tp σ z.hom.tp ∈ Ω)
include T orbit

theorem not_onto {τ : Act (Ext e) E} (fix : ∀ᶠ u in far E, τ (Ext.j e u) = u * τ 1) (cV : IsCompact V) (cU : IsCompact U) (ne : P ≠ 0)
    (sub : tsupport P * V ⊆ U) (ae : ∀ᵐ t ∂τ.spectrum, t ∈ near α V (Ext.x e).hom (up z).hom)
    (onto : ∀ ε > 0, ∃ f ∈ Γ.I P, ∀ σ ∈ U, ‖τ 1‖ - ε ≤ ‖τ ((up (α.move σ z)).pair (Ext.x e) f)‖) : τ 1 = 0 := by
  by_contra n
  have pos := norm_pos_iff.2 n
  obtain ⟨χ, j⟩ := exists_joins_id T.toLine e
  obtain ⟨w, hw⟩ := j.fibre_j
  obtain ⟨ρ, p, fix, rank⟩ := exists_rescaled fix n (T.act, w)
  obtain ⟨p, q⟩ := apart_prod.1 p
  replace ae : ∀ᵐ t ∂ρ.spectrum, t ∈ near α V (Ext.x e).hom (up z).hom :=
    Act.spectrum_eq_of_rank (z := ()) (by positivity) (fun a _ => rank a) ▸ Measure.ae_smul_measure ae _
  obtain ⟨ω, k⟩ := exists_joins (T := T.toLine) (c := Ext.base e) (e := e) (far_comp fix e) p
  have supp : (ρ.comp (Ext.x e).hom.toAct).spectrum.support ⊆ Ω := by
    have cl := (cV.image (f := (α.tp · z.hom.tp)) (continuous_type_action.comp (continuous_id.prodMk continuous_const))).isClosed
    refine (Measure.support_subset_of_isClosed cl ?_).trans (image_subset_iff.2 fun σ _ => orbit σ)
    rw [Act.spectrum_eq_map (ρ := ρ) (φ := (Ext.x e).hom) (z := ()) fun _ _ => rfl, mem_ae_map_iff (by fun_prop) cl.measurableSet]
    exact ae.mono fun _ => comap_of_near
  set δ := Rk.real ⊤ (RIdeal.push (fibre ω) (Γ.of P (Ext.x _) (up (Ext.x e))))
  have big : 0 < δ := (Rk.real_nonneg ..).lt_of_ne' fun h => by
    obtain ⟨f, m, fin⟩ := k.exists_finite _ supp P
    have := seriesRank_eq_zero_of_rankGauge_eq_zero m fin (by rwa [push_fibre, ← Rk.real_eq_zero_iff])
    exact (div_pos (Profile.mass_pos.2 ne) T.unit_pos).not_ge (by rwa [k.jets _ supp, ENNReal.ofReal_eq_zero] at this)
  obtain ⟨f, m, onto⟩ := onto (δ / 2 * ‖τ 1‖) (by positivity)
  obtain ⟨Φ, x, y⟩ : ∃ Φ : Act (Two L) (Ext e), (∀ᶠ a in far _, Φ (Two.x L a) = Ext.x e a) ∧ ∀ᶠ a in far _, Φ (Two.y L a) = Ext.j e (ρ (Ext.x e a)) :=
    exists_pair _ _ (Ext.x e).hom.toAct ((Ext.j e).toAct.comp (ρ.comp (Ext.x e).hom.toAct)) ((far_comp fix e).mono (by simp +contextual)) (by apart)
  have same := agrees_pair (ρ := (fibre ω).comp ((Ext.x _).pair (up (Ext.x e))).toAct) (τ := (fibre χ).comp Φ)
    (show ∀ᶠ a in far _, fibre ω ((Ext.x _).pair _ (Two.x L a)) = fibre χ (Φ (Two.x L a)) by filter_upwards [x, j.x, k.x]; simp +contextual)
    (show ∀ᶠ a in far _, fibre ω ((Ext.x _).pair _ (Two.y L a)) = fibre χ (Φ (Two.y L a)) by
      filter_upwards [y, far_comp k.fibre_j (Ext.x e).hom, far_apart w] with a y h p
      rw [y, Var.pair_y]; exact h.trans (hw _ (Act.apply_apart q (NHom.apart _ p))).symm)
  obtain ⟨g, same, fr⟩ := far_copy ((agrees_iff.1 same).and (far_apart (Φ, ρ))) f
  obtain ⟨ι, ιx, ιj⟩ : ∃ ι : Ext e →ᵣ Ext (Ext.base e), (∀ a, ι (Ext.x e a) = Ext.x _ a) ∧ ∀ a, ι (Ext.j e a) = Ext.j _ (Ext.j e a) :=
    ⟨Ext.lift ((Ext.j _).comp (Ext.j e)) (Ext.x _) fun _ => rfl, Ext.lift_x _ _ _, Ext.lift_j _ _ _⟩
  set W := near α U (Ext.x e).hom (up z).hom
  have mW : MeasurableSet W := (isClosed_near cU ..).measurableSet
  have mW' := mW.preimage (RankType.continuous_comap ι).measurable
  obtain ⟨u, hu⟩ := agrees_iff.1 (agrees_pair (ρ := fibre χ) (τ := (fibre ω).comp ι.toAct)
    (show ∀ᶠ a in far _, fibre χ (Ext.x e a) = fibre ω (ι (Ext.x e a)) by filter_upwards [j.x, k.x]; simp +contextual [ιx])
    (show ∀ᶠ a in far _, fibre χ (Ext.j e a) = fibre ω (ι (Ext.j e a)) by filter_upwards [j.j, far_comp k.j (Ext.j e), fix]; simp +contextual [ιj]))
  have le := corank_add_le k.fibre_base (Ext.x _) (up (Ext.x e)) mW' ?_ (Γ.smul_mem g m)
  swap
  · obtain ⟨u, hu⟩ := k.fibre_j
    rw [Act.spectrum_eq_map fun a p => (hu a p).symm] at ae
    refine (ae_of_ae_map (by fun_prop) ae).mono fun t a b => ?_
    obtain ⟨K, _, ψ, rfl⟩ := t.exists_eq_type
    obtain ⟨⟨σ, s, a⟩, θ, t, b⟩ := And.intro ((tp_mem_near_iff (ψ := ψ.comp _)).1 a) (tp_mem_near_iff.1 b)
    exact (tp_mem_near_iff (ψ := ψ.comp ι)).2 ⟨θ * σ, sub (mul_mem_mul t s), fun r => by simpa [ιx, ιj, α.ent_mul] using (b r).trans (a _)⟩
  obtain ⟨χ', part, sp⟩ := exists_summand (fibre χ) mW
  rw [← Act.rank_event mW', ← Act.event_comap (τ := fibre ω) (φ := ι) hu mW, Act.rank_event mW] at le
  have low := (setIntegral_ge_of_const_le_real (c := 1 - δ / 2) mW (measure_ne_top _ _) ?_ (Plain.integrable_rank ..).integrableOn).trans
    (sp ▸ integral_le χ' (Φ (g • f)))
  · change fibre ω ((Ext.x _).pair (up (Ext.x e)) (g • f)) = fibre χ (Φ (g • f)) at same
    rw [part, ← same] at low
    nlinarith [(Act.rank_event (ρ := fibre χ) mW).ge.trans (rank_le_one _)]
  intro t m
  obtain ⟨K, _, ψ, rfl⟩ := t.exists_eq_type
  obtain ⟨σ, m, h⟩ := tp_mem_near_iff.1 m
  have : ψ (Φ (g • f)) = (ψ.comp (Ext.j e)) (ρ ((up (α.move σ z)).pair (Ext.x e) (g • f))) :=
    agrees_pair (ρ := ψ.toAct.comp Φ) (τ := (ψ.comp (Ext.j e)).toAct.comp (ρ.comp ((up (α.move σ z)).pair (Ext.x e)).toAct))
      ((x.and (far_comp fix (α.move σ z).hom)).mono fun a k => show ψ (Φ (Two.x L a)) = ψ (Ext.j e (ρ (Var.pair _ _ (Two.x L a)))) by
        rw [k.1, Var.pair_x]; exact (h a).trans congr(ψ (Ext.j e $(k.2.symm))))
      (y.mono fun a k => show ψ (Φ (Two.y L a)) = ψ (Ext.j e (ρ (Var.pair _ _ (Two.y L a)))) by rw [k, Var.pair_y])
      (Act.comp_apart NHom.toAct_apart (apart_prod.1 fr).1.symm).symm (Act.comp_apart NHom.toAct_apart (Act.comp_apart (apart_prod.1 fr).2.symm NHom.toAct_apart)).symm
  rw [RankType.rank_type_hom, this, NHom.rank_map, map_smul, rank_copy, rank, le_inv_mul_iff₀ pos]
  linarith [onto σ m]

variable {T z} {χ : Act (Ext e) E⟦X⟧} (j : Joins T.toLine e (NHom.id E).toAct χ)
include j

theorem rk_step {f ε σ} {g : 𝔖} (h : IsEquation T (Q.mass + ε * T.unit) f) (o : 0 ≤ ε) (m : f ∈ Γ.I P) (l : Q ⋐ P) (p : g • f ⫫ χ) (A) :
    Rk.real (RIdeal.push (fibre χ) (Γ.of (A + Q.shift σ) (Ext.x e) (up z)))
      (fibre χ ((Ext.x e).pair (up (α.move σ z)) (g • f)) • RIdeal.push (fibre χ) (Γ.of A (Ext.x e) (up z))) ≤ ε := by
  have u := T.unit_pos
  have all := j.jets z (support_point (by simpa [Translations.tp] using orbit 1))
  replace h := h j (α.move σ z) (support_point (orbit σ)) g p
  set b := χ ((Ext.x e).pair (up (α.move σ z)) (g • f))
  let J A := RIdeal.push χ (Γ.of A (Ext.x e) (up z))
  have le : b • J A ≤ J (A + Q.shift σ) := smul_push_le fun r i => by
    have := RIdeal.mem_push χ (RIdeal.mem_push ((Ext.x e).pair (up z)) (mul_mem_add (l.shift σ) (Γ.shift_mem σ (Γ.smul_mem g m)) i))
    rwa [map_mul, map_mul, Var.map_pair ((Ext.x e).pair (up z)) (Ext.x e) (up (α.move σ z))] at this
  have top : b • (⊤ : RIdeal E⟦X⟧) = img b := by simp [← img_one]
  have sum := (SRk.add_of_le le_top le).trans_le ((SRk.triangle _ _ _).trans (add_le_add (top ▸ h) (SRk.smul_le b ⊤ (J A))))
  refine ENNReal.toReal_le_of_le_ofReal o (le_trans ?_ ((ENNReal.add_le_add_iff_left (a := SRk ⊤ (J (A + Q.shift σ))) (by simp [J, all])).1 (sum.trans ?_)))
  · rw [← push_fibre, ← push_fibre]
    exact (Rk.anti_right ((RIdeal.push_le _).2 (RIdeal.smul_le (J := RIdeal.pull (cc E) _) |>.2 fun r i => by
      rw [RIdeal.mem_pull, map_mul]; exact RIdeal.mul_mem_smul _ (RIdeal.mem_push (cc E) i)))).trans ((rk_cc _ (b • J A)).trans_le (SRk.anti_right le_sup_left))
  · have := Q.mass_nonneg; have := A.mass_nonneg
    rw [all, all, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_trans (by simp [add_div, u.ne', add_comm, add_assoc]) ENNReal.ofReal_add_le

theorem exists_thick (cV : IsCompact V) (cU : IsCompact U) (ne : Q ≠ 0) (sub : tsupport Q.adj * V ⊆ U) (le : ∀ σ ∈ U, Q.shift σ ≤ P) {δ : ℝ} (o : 0 < δ) :
    ∃ n : ℕ, ∀ r ∈ Γ.of (n • P) (Ext.x e) (up z), ‖(fibre χ).event (near α V (Ext.x e).hom (up z).hom) * fibre χ r‖ ≤ δ := by
  set W := near α V (Ext.x e).hom (up z).hom
  have mW : MeasurableSet W := (isClosed_near cV ..).measurableSet
  let N A := RIdeal.push (fibre χ) (Γ.of A (Ext.x e) (up z))
  have anti : Antitone N := fun _ _ l => RIdeal.push_mono _ (RIdeal.push_mono _ (Γ.anti l))
  let M := ⨅ n : ℕ, Rk.closure (N (n • P))
  have below (n : ℕ) : Rk.real M (N (n • P)) = 0 := Rk.real_eq_zero_iff.2 (Rk.le_closure_iff.1 (iInf_le _ n))
  have lim {ε : ℝ} (o : 0 < ε) : ∃ n : ℕ, Rk.real (N (n • P)) M ≤ ε := by
    by_contra! k
    have sum (n : ℕ) := Rk.add_of_le le_top (iInf_le _ n : M ≤ _)
    have := (add_le_add_left (rk_iInf (fun n : ℕ => Rk.closed_closure (N (n • P))) (fun _ _ l => Rk.closure_mono (anti (nsmul_le_nsmul_left P.zero_le l))) ⊤)
      (.ofReal ε)).trans ((ENNReal.iSup_add _).trans_le (iSup_le fun n => le_trans (by grw [ENNReal.ofReal_le_of_le_toReal (k n).le]; simp [M]) (sum n).le))
    exact this.not_gt (ENNReal.lt_add_right (by finiteness) (by simpa))
  obtain ⟨ρ, ρ', d, i⟩ := exists_isSummandQuotient (fibre χ) (by simp [j.one]) (N := M) (.iInf fun _ => Rk.closed_closure _) fun r =>
    by simpa only [M, Submodule.mem_iInf] using fun m k n => mul_mem_closure j.fibre_base _ _ _ r m (k n)
  obtain ⟨τ, part, sp⟩ := exists_summand ρ mW
  have sub' : ∀ᶠ r in far _, ρ r = fibre χ r * ρ 1 := ((far_apart _).and (far_apart _)).mono fun _ p => d.sub_apply p.1 p.2
  have zero := not_onto T z orbit (τ := τ) ?_ cV cU (P := Q.adj) (by simpa) sub (sp ▸ ae_restrict_mem mW) ?_
  · refine (lim o).imp fun n l r m => le_trans ?_ ((Rk.real_mono (img_le.2 (RIdeal.mem_push _ m)) le_rfl).trans l)
    replace zero : (fibre χ).event W * ρ 1 = 0 := by rw [← d.sub.mul_event mW, (Plain.cuts ρ mW).comm, ← part, zero]
    simpa [← i, zero, -Act.comp_apply, Gauge.real] using ENNReal.toReal_mono (by finiteness) (Rk.smul_le ((fibre χ).event W) (img (fibre χ r)) M)
  · filter_upwards [far_comp sub' (Ext.j e), j.fibre_j, far_apart (ρ.event W)] with u a b p
    rw [part, part, a, b]; exact p.comm.symm.left_comm _
  intro ε o
  obtain ⟨A, room, mass⟩ := Q.exists_mass_outside (lt_add_of_pos_right _ (mul_pos (half_pos o) T.unit_pos))
  obtain ⟨f, m, h⟩ := exists_isEquation T mass
  obtain ⟨g, p⟩ := exists_apart_copy f (χ, ρ)
  obtain ⟨p, q⟩ := apart_prod.1 p
  obtain ⟨n, l⟩ := lim (half_pos o)
  refine ⟨_, Γ.adj_mem (Γ.smul_mem g (Γ.anti room.le m)), fun σ s => ?_⟩
  have step := (Rk.real_mono (anti (show n • P + Q.shift σ ≤ (n + 1) • P by grw [succ_nsmul, le σ s])) le_rfl).trans
    (rk_step orbit j h (half_pos o).le m room p _)
  rw [Var.map_pair ((up (α.move σ z)).pair (Ext.x e)) (Ext.x e) (up (α.move σ z))]
  have b := d.sub_apply (((Ext.x e).pair (up (α.move σ z))).apart (Act.comp_apart NHom.toAct_apart p.symm).symm) (NHom.apart _ q)
  generalize (Ext.x e).pair (up (α.move σ z)) (g • f) = r at b step
  have h₁ := Rk.real_triangle M (N ((n + 1) • P)) (fibre χ r • N (n • P))
  have h₂ := Rk.real_triangle M (fibre χ r • N (n • P)) (fibre χ r • M)
  have h₃ : Rk.real _ _ ≤ Rk.real _ _ := ENNReal.toReal_mono (by finiteness) (Rk.smul_le (fibre χ r) (N (n • P)) M)
  have h₄ : ‖ρ 1‖ ≤ Rk.real M (fibre χ r • M) + ‖ρ r‖ := by simpa [← i, b] using Rk.real_triangle M (fibre χ r • M) ⊥
  have h₅ := rank_frobenius (ρ.event W) (ρ 1) (ρ r)
  rw [mul_assoc, Act.one_mul_apply, ← part, ← part] at h₅
  linarith [below (n + 1)]

omit orbit in
theorem exists_contracts (a : Entire L) {ε : ℝ} (o : 0 < ε) : ∃ V ∈ 𝓝 (1 : Z), ∀ z : Var e, (∀ σ, α.tp σ z.hom.tp ∈ Ω) → ∀ δ > 0, ∀ᶠ t in atTop,
    ∀ W ⊆ near α V (Ext.x e).hom (up z).hom, MeasurableSet W →
      ‖(fibre χ).event W * fibre χ (Ext.x e (α.ent (Z.real t) a) - up z (α.ent (Z.real t) a))‖ ≤ ε * (fibre χ).spectrum.real W + δ := by
  obtain ⟨P, pos, f, mem, small⟩ := Γ.values a o
  obtain ⟨Q, q, l⟩ := ((Profile.frequently_thin_pos 1).and_eventually (Profile.thin_inside pos)).exists
  obtain ⟨U, ⟨n, cU⟩, le⟩ := (compact_basis_nhds (1 : Z)).mem_iff.1 (((by fun_prop : Continuous (Q.shift ·)).tendsto' 1 Q (by simp)) l.eventually_left)
  obtain ⟨V, ⟨n, cV⟩, s⟩ := (compact_basis_nhds (1 : Z)).prod_self.mem_iff.1 (nhds_prod_eq.ge (continuous_mul.tendsto' (1, 1) 1 (by simp) n))
  obtain ⟨β, ne, sub, q⟩ := ((Profile.thin_ne_zero 1).and ((Profile.tendsto_adj_thin_one.eventually (Profile.thin_subset n)).and (Profile.thin_inside q))).exists
  refine ⟨V, n, fun z orbit δ o => ?_⟩
  obtain ⟨n, thick⟩ := exists_thick orbit j (P := P) cV cU ne (mul_subset_iff.2 fun σ m θ i => s (a := (σ, θ)) ⟨sub m, i⟩)
    (fun σ m => (Profile.shift_mono q.le σ).trans (Profile.Inside.le (le m))) o
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop n] with t big W sub m
  let φ := (α.move (Z.real t) (Ext.x e)).pair (α.move (Z.real t) (up z))
  have i : φ f ∈ Γ.of P (α.move _ _) (α.move _ _) := RIdeal.mem_push _ mem
  rw [← Γ.of_shift, ← Γ.of_sharp] at i
  replace thick := thick _ (RIdeal.push_mono _ (Γ.anti fun σ => by
    simpa [← Profile.natCast_smul, expo, pos_flow, Z.real_comm t σ] using mul_le_mul_of_nonneg_right big (P.nonneg σ)) i)
  obtain ⟨q, u, w, l, eq⟩ := small.map φ (Var.pair_base _ _)
  rw [map_sub, map_sub, Var.pair_x, Var.pair_y, sub_eq_iff_eq_add] at eq
  obtain ⟨τ, part, -⟩ := exists_summand (fibre χ) m
  obtain ⟨g, fix, p⟩ := far_copy (j.fibre_base.and (far_apart ((fibre χ).event W))) q
  rw [← part]
  refine congr(‖τ $eq‖).trans_le ?_
  rw [map_add, map_mul, map_mul]
  refine norm_add_le_of_le ((rank_mul_le_mid ..).trans ?_) (le_trans ?_ thick)
  · grw [← rank_copy τ g, ← map_smul, part, fix, (e.apart p).symm.rank_mul, Act.rank_event m, NHom.rank_map, rank_smul, l, mul_comm]
  · rw [part, ← inter_eq_left.2 sub, ← Act.event_mul m (isClosed_near cV ..).measurableSet, mul_assoc]; exact rank_mul_le_right ..

end QuaternionForms.Periods
