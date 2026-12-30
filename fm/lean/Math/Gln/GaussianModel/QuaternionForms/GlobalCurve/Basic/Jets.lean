import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.QuotientParts

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
open PowerSeries (C constantCoeff)
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {V Ω : Set (RankType (Entire L))}
  {T : Line L} {c : Const L →ₒ E} {y : Act (Entire L) E} {χ : Act (Two L) E⟦X⟧} {z : RankType (Entire L)}

theorem Joint.exists_unit (j : Joint (fun a => c.toNHom.series (T.act a)) y χ) (Γ : Ideals α) (s : y.spectrum.support ⊆ {z}) (k : IsClosed V)
    {P : Profile Z} (d : ∀ σ ∈ tsupport P, α.tp σ z ∉ V) : ∃ f ∈ Γ.I P, ∀ g : 𝔖, g • f ⫫ χ →
      IsUnit (constantCoeff (χ (g • f)) * c (T.fibre.event V) + (1 - c (T.fibre.event V))) := by
  obtain ⟨w, j⟩ := j
  let ρ : Act (Two L) E := (Series.constantCoeffHom Unit E).toAct.comp χ
  have r a : ρ a = constantCoeff (χ a) := rfl
  have : ρ.Unital := ⟨by have := (j 1 (by simp)).1; simp_all⟩
  obtain ⟨f, m, u⟩ := exists_rank_one Two.serves (I := Γ.I P) (fun r _ => Γ.mul_mem r)
    ((k.preimage (RankType.continuous_comap (Two.x L).hom)).inter ((isClosed_singleton (x := z)).preimage (RankType.continuous_comap (Two.y L).hom))).isCompact <| by
      rintro p ⟨a, rfl⟩
      obtain ⟨K, _, p, rfl⟩ := p.exists_eq_type
      obtain ⟨f, m, n⟩ := Γ.exists_ne_zero (x := (Two.x L).map p (p.comp (Two.base L))) (y := (Two.y L).map p (p.comp (Two.base L))) (P := P)
        fun σ m e => d σ m (mem_of_eq_of_mem (congrArg (·.hom.tp) e.symm) a)
      refine ⟨f, m, norm_pos_iff.2 ?_⟩
      refine fun z => n ((Var.map_pair (x := Two.x L) (y := Two.y L) p _ _ f (fun _ => rfl) fun _ => rfl).symm.trans (by simpa))
  refine ⟨f, m, fun g a => ?_⟩
  rw [← coe_toNHom, Act.map_event _ k.measurableSet, Act.event_comap (τ := ρ) (φ := (Two.x L).hom) (z := w)
    (fun a p => by rw [r, (j a p).1]; rfl) k.measurableSet, ← r]
  refine isUnit_event (k.preimage (RankType.continuous_comap _)).measurableSet (a.symm.of (by simp +contextual [ρ])).symm ?_
  have : ∀ᵐ x ∂y.spectrum, x = z := mem_of_superset Measure.support_mem_ae_of_regular s
  rw [Act.spectrum_eq_map (ρ := ρ) (φ := (Two.y L).hom) (z := w) fun a p => by simp [r, j a p]] at this
  filter_upwards [ae_of_ae_map (RankType.continuous_comap _).aemeasurable this] with x e m
  rw [← u x ⟨m, e⟩]
  obtain ⟨K, _, x, rfl⟩ := x.exists_eq_type; simp

theorem Joint.exists_commute (j : Joint (fun a => c.toNHom.series (T.act a)) y χ) (e : T.Parts) (d : y ⫫ T.act) :
    ∃ w : Frame, ∀ f, f ⫫ w → f ⫫ χ ∧ ∀ V, Commute (c.toNHom.series (e V)) (χ f) := by
  obtain ⟨z, j⟩ := j
  obtain ⟨w, o⟩ := exists_frame (z, χ, T.act)
  refine ⟨w, fun f a => ⟨by have := o.of_frame a; apart!, fun V => ?_⟩⟩
  have p (b : Entire L) := o.of_frame (fresh_apart w 0 b)
  have : f ∈ (Subring.centralizer {c.toNHom.series (e V)}).comap (RingHom.comp { χ.toNonUnitalRingHom with
      map_one' := by simpa using (j 1 (by simp)).1 } (freshHom w 0)) := by
    refine RTensor₂.mem (fun b => ?_) (fun b => ?_) f <;> rintro _ rfl <;> have p := p b
    · change Commute _ (χ (fresh w 0 (Two.x L b)))
      rw [← map_fresh, (j _ (by apart!)).1]; exact (e.commute V (by apart!)).map _
    · change Commute _ (χ (fresh w 0 (Two.y L b)))
      rw [← map_fresh, (j _ (by apart!)).2]
      exact Apart.comm (.of (x := T.act) (Series.C_apart₁ (Act.apply_apart d (by apart!))).symm fun g h => by rw [← map_smul, e.smul V h])
  have : Commute _ (χ (fresh w 0 f)) := this _ rfl
  obtain ⟨g, q⟩ := exists_fresh_eq w 0 f
  obtain ⟨k, u, t⟩ := (o.of_frame a).exists_glue (g := g) (h := 1) (by simpa only [← q, one_smul] using o.of_frame (fresh_apart w 0 f))
  simp only [one_smul, Prod.smul_mk, Prod.mk.injEq] at t
  rw [q, ← u, Act.smul_eq_iff.1 t.2.1, ← e.smul V t.2.2, map_smul] at this
  simpa [commute_iff_eq, ← smul_mul'] using this

theorem Chart.jets_part {Γ : Ideals α} (T : Chart Γ κ Ω) (e : T.Parts) (c : Const L →ₒ E) {y : Act (Entire L) E} {χ} {z} (o : Over c y) (d : y ⫫ T.act)
    (h : z ∈ Ω) (s : y.spectrum.support ⊆ {z}) (j : Joint (fun a => c.toNHom.series (T.act a)) y χ) (P : Profile Z) (m : MeasurableSet V) :
    .ofReal T.unit * SRk (img (c.toNHom.series (e V))) (RIdeal.push χ (Γ.I P)) = P.measure {σ | α.tp σ z ∈ V} := by
  have total := T.jets c o d (s.trans (by simpa)) j
  obtain ⟨w, com⟩ := j.exists_commute e d
  have small {I : RIdeal (Two L)} {J} (l : I.push χ ≤ J) : (hull (Two.base L) I).push χ ≤ hull ((Series.constHom Unit E).comp c.toNHom) J :=
    (RIdeal.push_le _).2 fun f m ε p => by
      obtain ⟨a, k, q, u, t, r, x⟩ := m ε p
      obtain ⟨z, j⟩ := j
      obtain ⟨g, p⟩ := exists_apart_copy q (z, y)
      obtain ⟨u, t, x⟩ := Small.through (p := g • q) ⟨q, u, t, le_rfl, x⟩ (by simp)
      refine ⟨χ a, l (RIdeal.mem_push _ k), g • q, χ u, χ t, by simpa, ?_⟩
      rw [← map_sub, x, map_mul, map_mul, ← (Two.y L).const, (j _ (NHom.apart _ (apart_prod.1 p).1)).2, o _ (apart_prod.1 p).2]; rfl
  have fin P : ∃ f ∈ Γ.I P, f ⫫ w ∧ SRk ⊤ (img (χ f)) ≠ ∞ := by
    obtain ⟨f, m, l⟩ := T.equation P one_pos
    obtain ⟨g, a⟩ := exists_apart_copy f w
    exact ⟨_, Γ.smul_mem g m, a, fun t => by simpa [t, T.unit_pos] using l c o d (s.trans (by simpa)) j g (com _ a).1⟩
  have cont : Continuous (α.tp · z) := continuous_type_action.comp (.prodMk_left z)
  have compact {V} (k : IsClosed V) : .ofReal T.unit * SRk (img (c.toNHom.series (e V))) (RIdeal.push χ (Γ.I P)) ≤ P.measure {σ | α.tp σ z ∈ V} := by
    refine le_of_forall_gt_imp_ge_of_dense fun r l => ?_
    obtain ⟨U, u, op, l⟩ := exists_isOpen_lt_of_lt _ _ l
    have cl := (k.preimage cont).isOpen_compl
    obtain ⟨B, b, sub, le⟩ := Profile.exists_eqOn (P.isCompact_tsupport.diff op) cl (fun _ a b => a.2 (u b)) P.continuous.continuousOn (by simp)
    obtain ⟨Q, i, q⟩ := Profile.exists_inside_subset cl sub
    obtain ⟨f, m, un⟩ := j.exists_unit Γ s k (P := Q) q
    obtain ⟨t, a, mem, gen⟩ := Γ.exists_generators (P - B) w
    obtain ⟨g, p⟩ := exists_apart_copy f (t, w)
    rw [apart_prod] at p
    obtain ⟨x, dv⟩ := dvd_of_isUnit (e.idem c.toNHom k.measurableSet) ((com _ p.2).2 V)
      (by convert un g (com _ p.2).1 <;> exact congrArg c (e.constantCoeff k.measurableSet))
    have : (⨆ n, img (t n)).push χ ≤ ((Γ.I P).push χ).colon (c.toNHom.series (e V)) := by
      simp only [RIdeal.push_iSup, RIdeal.push_img, iSup_le_iff, img_le, RIdeal.mem_colon]
      intro n
      rw [(com _ (a.apply n)).2 V, dv, ← mul_assoc, ← map_mul, (p.1.symm.apply n).comm]
      exact RIdeal.mul_mem (RIdeal.mem_push _ (Γ.anti le_tsub_add (Γ.closed _ (Γ.mul_mem_add i (Γ.smul_mem g m) (mem n) (p.1.symm.apply n).symm)))) _
    obtain ⟨f, m, -, fin⟩ := fin P
    have zero := (Gauge.mono_left SRk (RIdeal.smul_le.2 fun b m => mul_mem_hull (small this (RIdeal.push_mono χ gen m)) _ fun a m =>
      le_hull (RIdeal.mem_colon.1 m))).trans (SRk_hull_eq_zero c (RIdeal.mem_push χ m) fin).le
    rw [← e.idem c.toNHom k.measurableSet, ← smul_img]
    grw [Gauge.triangle _ _ (c.toNHom.series (e V) • (Γ.I (P - B)).push χ), zero, add_zero, Gauge.smul_le, Gauge.mono_left _ le_top, total, ← l]
    rw [← Profile.lintegral_haar, Profile.measure, withDensity_apply _ op.measurableSet, ← lintegral_indicator op.measurableSet]
    refine lintegral_mono fun σ => ?_
    by_cases x : σ ∈ U
    · simp [x]
    by_cases n : σ ∈ tsupport P
    exacts [by simp [b ⟨n, x⟩], by simp [P.eq_zero_of_notMem n, x]]
  obtain ⟨f, mem, a, fin⟩ := fin P
  let J : RIdeal E⟦X⟧ := ⨆ (f) (_ : f ∈ Γ.I P ∧ f ⫫ w), img (χ f)
  have inJ {f} (m : f ∈ Γ.I P) (a : f ⫫ w) : χ f ∈ J := img_le.1 (le_iSup₂_of_le f ⟨m, a⟩ le_rfl)
  have eq (I : RIdeal E⟦X⟧) : SRk I ((Γ.I P).push χ) = SRk I J := by
    obtain ⟨t, p, m, gen⟩ := Γ.exists_generators P w
    refine le_antisymm (Gauge.anti_right _ (iSup₂_le fun _ m => img_le.2 (RIdeal.mem_push _ m.1))) ?_
    grw [Gauge.triangle _ _ (hull ((Series.constHom Unit E).comp c.toNHom) J), SRk_hull_eq_zero c (inJ mem a) fin, add_zero]
    exact Gauge.anti_right _ ((RIdeal.push_mono χ gen).trans (small (by simpa using fun n => inJ (m n) (p.apply n))))
  have add {V W} := e.seriesRank_union₂ (V := V) (W := W) c.toNHom (J := J) <|
    RIdeal.mem_stab_iSup fun f => RIdeal.mem_stab_iSup fun m => ((com f m.2).2 W).mem_stab
  have le {V} (m : MeasurableSet V) : .ofReal T.unit * SRk (img (c.toNHom.series (e V))) J ≤ P.measure {σ | α.tp σ z ∈ V} := by
    refine ENNReal.le_of_forall_pos_le_add fun δ p _ => ?_
    obtain ⟨ε, q, l⟩ := e.exists_delta c.toNHom (inJ mem a) fin (δ := δ / .ofReal T.unit) (by simpa using p.ne')
    obtain ⟨K, u, k, t⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top T.fibre.spectrum _) q.ne'
    nth_rw 1 [← union_sdiff_cancel u]
    grw [add k.measurableSet (m.diff k.measurableSet) disjoint_sdiff_right, mul_add, l _ (m.diff k.measurableSet) t.le, ENNReal.mul_div_le, ← eq,
      compact k.isClosed]
    gcongr
  rw [eq]
  refine (le m).antisymm (ENNReal.le_of_add_le_add_right (measure_ne_top P.measure {σ | α.tp σ z ∈ Vᶜ}) ?_)
  refine (measure_add_measure_compl (m.preimage cont.measurable)).trans_le ?_
  grw [← le m.compl]
  rw [← mul_add, ← add m m.compl disjoint_compl_right, ← eq]; simp [e.univ, total]

end QuaternionForms.Global
