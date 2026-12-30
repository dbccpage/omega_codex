import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.TiltedHeights
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.SubsheafHeights

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Filter Topology Varieties

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {u : Label Ω ℝ} {A : ℝ → Ω.Sub Unit} {X : Ω.Sub Unit}
  {x : GaussianFoundations.Flag (Ω.Sub Unit)} {a b : ℝ} {ξ : V.family.Cl}

theorem abs_height_le (α : V.family.Cl) (X) : |height α X| ≤ ‖α‖ * height V.family.rulings X := by
  grw [height, abs_dot_le, (nef_chern _).length_le, height]

theorem measurable_height (m : StronglyMeasurable A) (s : ∀ t, V.Subsheaf (A t)) (α : V.family.Cl) : Measurable fun t => height α (A t) := by
  borelize (Ω.Sub Unit)
  obtain ⟨β, γ, b, c, rfl⟩ := α.exists_sub
  have f : Measurable fun t => (⟨A t, s t⟩ : {Y : Ω.Sub Unit // V.Subsheaf Y}) := m.measurable.subtype_mk
  have g := ((lowerSemicontinuous_height b).measurable.sub (lowerSemicontinuous_height c).measurable).comp f
  simpa [height, Function.comp_def] using g

section
variable (h : u.HasIntegral A X) (c : u.In V.const.toClass)
include h c

theorem subsheaf_integral (f : ∀ t, V.field (A t)) (s : ∀ᵐ t ∂u.law, V.Subsheaf (A t)) (i : ∀ α : V.family.Cl, Integrable (fun t => height α (A t)) u.law) :
    V.Subsheaf X := ⟨h.mem V.field.closed (fun _ => V.le (c _)) f, fun j => by
  obtain ⟨v, e, n, k⟩ := exists_label (V.height j) h c f
  rw [← e] at s i
  exact bdl_of_integrable_ht k n (s.mono fun _ h => h.2 j) ((i _).congr (s.mono fun _ h => height_ruling h j))⟩

theorem degree_integral (f : ∀ t, V.field (A t)) (x : V.Subsheaf X) : (∀ᵐ t ∂u.law, V.Subsheaf (A t)) ∧
    Integrable (fun t => height V.family.rulings (A t)) u.law ∧ height V.family.rulings X = ∫ t, height V.family.rulings (A t) ∂u.law := by
  choose v e n k using fun j => exists_label (V.height j) h c f
  choose b i q using fun j => e j ▸ ht_integral (k j) (n j) (x.2 j)
  have s : ∀ᵐ t ∂u.law, V.Subsheaf (A t) := (eventually_all.2 b).mono fun t h => ⟨f t, h⟩
  have a := s.mono fun _ h => height_rulings h
  refine ⟨s, (integrable_congr a).2 (integrable_finsetSum _ fun j _ => i j), ?_⟩
  simp only [integral_congr_ae a, integral_finsetSum _ fun j _ => i j, height_rulings x, q]

theorem height_integral (f : ∀ t, V.field (A t)) (x : V.Subsheaf X) (l : ∀ s t, A s ≤ A t ∨ A t ≤ A s) (α : V.family.Cl) :
    Integrable (fun t => height α (A t)) u.law ∧ height α X = ∫ t, height α (A t) ∂u.law := by
  classical
  obtain ⟨ae, i, e⟩ := degree_integral h c f x
  wlog s : ∀ t, V.Subsheaf (A t) generalizing A
  · obtain ⟨U, n, m, s⟩ := ae.exists_measurable_mem
    have a : ∀ᵐ t ∂u.law, U.piecewise A ⊤ t = A t := mem_of_superset n fun t m => by simp [m]
    have k := u.hasIntegral_of_off (A := U.piecewise A ⊤) (h.measurable.piecewise m stronglyMeasurable_const) fun t => by
      by_cases m : t ∈ U <;> simp [m, h.off]
    rw [(k.eq_iff h).2 a] at k
    have s t : V.Subsheaf (U.piecewise A ⊤ t) := by by_cases m : t ∈ U <;> simp [m, s]
    obtain ⟨p, q, r⟩ := degree_integral k c (fun t => (s t).1) x
    have := this k (fun t => (s t).1) (fun s t => by by_cases m : s ∈ U <;> by_cases n : t ∈ U <;> simp [m, n, l]) p q r s
    have a := a.mono fun _ => congrArg (height α)
    rwa [integrable_congr a, integral_congr_ae a] at this
  have m := measurable_height h.measurable s
  have j (β : V.family.Cl) : Integrable (fun t => height β (A t)) u.law := (i.const_mul ‖β‖).mono' (m β).aestronglyMeasurable (.of_forall fun _ => abs_height_le ..)
  let F t := (rk (A t), height V.family.rulings (A t), height α (A t))
  have mF : Measurable F := (continuous_rk.comp_stronglyMeasurable h.measurable).measurable.prodMk ((m _).prodMk (m _))
  have iF : Integrable F u.law := (integrable_rk h.measurable).prodMk ((j _).prodMk (j _))
  let P := SimpleFunc.approxOn F mF (range F) (F 0) ⟨0, rfl⟩
  have p n t : F (F.invFun (P n t)) = P n t := Function.invFun_eq (SimpleFunc.approxOn_mem mF (mem_range_self 0) n t)
  let C n := (P n).map (A ∘ F.invFun)
  have o n t W : Indep (C n t) (u W) := h.apart _ W
  have T := h.tendsto_sum o fun t => tendsto_iff_dist_tendsto_zero.2 <| by
    refine (tendsto_iff_dist_tendsto_zero.1 (SimpleFunc.tendsto_approxOn mF (mem_range_self 0) (subset_closure (mem_range_self t))).fst_nhds).congr fun n => ?_
    rw [← p n t]
    change |rk (C n t) - rk (A t)| = _
    obtain l | l : C n t ≤ A t ∨ A t ≤ C n t := l ..
    · rw [dist_of_le l, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
    · rw [dist_comm, dist_of_le l, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
  have mix n : V.Subsheaf (u.sum (C n)) ∧ ∀ β : V.family.Cl, height β (u.sum (C n)) = ∫ t, height β (C n t) ∂u.law := by
    let g t : (P n).range := ⟨P n t, (P n).mem_range_self t⟩
    have mg : Measurable g := (P n).measurable.subtype_mk
    have m a := mg (measurableSet_singleton a)
    rw [(Label.hasIntegral_sum (o n)).unique (Label.hasIntegral_mix g m fun a => h.off (F.invFun a)) fun _ => rfl]
    refine ⟨Partition.In.mix (fun _ => subsheaf_of_const (c _)) fun _ => s _, fun β => ?_⟩
    rw [height_mix (fun _ => c _) (fun _ => s _) fun _ => Label.off_partition (h.off _)]
    refine .trans ?_ (integral_map (f := fun a : (P n).range => height β (A (F.invFun a))) mg.aemeasurable .of_discrete)
    simp [integral_fintype .of_finite, map_measureReal_apply mg, u.rk_eq (m _)]
  have lim (β : V.family.Cl) (π : ℝ × ℝ × ℝ →L[ℝ] ℝ) (q : ∀ t, height β (A t) = π (F t)) :
      Tendsto (fun n => height β (u.sum (C n))) atTop (𝓝 (∫ t, height β (A t) ∂u.law)) := by
    have := (π.continuous.tendsto _).comp (tendsto_integral_approxOn_of_measurable iF mF (.of_forall fun t => subset_closure (mem_range_self t))
      (mem_range_self 0) (integrable_const _))
    simp only [q, π.integral_comp_comm iF]
    refine this.congr fun n => ?_
    rw [(mix n).2, Function.comp, SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _), ← π.integral_comp_comm (SimpleFunc.integrable_of_isFiniteMeasure _)]
    congr 1 with t; exact ((q _).trans (congrArg π (p n t))).symm
  exact ⟨j α, tendsto_nhds_unique (tendsto_height x (fun n => (mix n).1) T (fun _ => le_rfl) (e ▸ lim _ (.comp (.fst ..) (.snd ..)) fun _ => rfl) α)
    (lim α (.comp (.snd ..) (.snd ..)) fun _ => rfl)⟩

end

theorem affine (l : a < b) : MeasurableEmbedding (fun t => a + (b - a) * t) ∧
    (volume.restrict (Ioc 0 1)).map (fun t => a + (b - a) * t) = ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Ioc a b) := by
  have p := sub_pos.2 l
  have m : MeasurableEmbedding fun t => a + (b - a) * t := (measurableEmbedding_addLeft a).comp (measurableEmbedding_mulLeft₀ p.ne')
  refine ⟨m, ?_⟩
  rw [show Ioc 0 1 = (fun t => a + (b - a) * t) ⁻¹' Ioc a b by ext; simp [p, ← le_sub_iff_add_le'], ← m.restrict_map, ← Function.comp_def (a + ·),
    ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left p.ne']
  simp [map_add_left_eq_self, abs_of_pos p]

theorem ae_affine (l : a < b) (P : ℝ → Prop) : (∀ᵐ t ∂volume.restrict (Ioc 0 1), P (a + (b - a) * t)) ↔ ∀ᵐ t ∂volume.restrict (Ioc a b), P t := by
  rw [← (affine l).1.ae_map_iff, (affine l).2, Measure.ae_ennreal_smul_measure_iff (by simpa)]

theorem integrable_affine (l : a < b) (f : ℝ → ℝ) : IntegrableOn (fun t => f (a + (b - a) * t)) (Ioc 0 1) ↔ IntegrableOn f (Ioc a b) :=
  (affine l).1.integrable_map_iff.symm.trans (by rw [(affine l).2, integrable_smul_measure (by simpa) (by simp)]; rfl)

variable (V) in
structure HasClass (x : GaussianFoundations.Flag (Ω.Sub Unit)) (ξ : V.family.Cl) : Prop where
  subsheaf : ∀ᵐ t, V.Subsheaf (x t)
  integrates (α) : Flag.Integrates (fun t => height α (x t)) (V.family.dot α ξ)

theorem HasClass.field (h : HasClass V x ξ) : ∀ t, V.field (x t) := x.in_of_ae (V.field.closed _) (h.subsheaf.mono fun _ h => h.1)

theorem total_window (x : GaussianFoundations.Flag (Ω.Sub Unit)) (s t) : x s ≤ x t ∨ x t ≤ x s := (le_total t s).imp (x.antitone ·) (x.antitone ·)

theorem HasClass.stack (h : HasClass V x ξ) (l : a < b) (s : IsStack V.const x a b X) :
    V.Subsheaf X ∧ ∀ α : V.family.Cl, (b - a) * height α X = ∫ t in a..b, height α (x t) := by
  obtain ⟨u, w, c, k⟩ := s
  have s := subsheaf_integral k c (fun _ => h.field _) (w ▸ (ae_affine l _).2 (ae_restrict_of_ae h.subsheaf)) fun α =>
    w ▸ (integrable_affine l _).2 (h.integrates α).integrable.integrableOn
  refine ⟨s, fun α => ?_⟩
  rw [(height_integral k c (fun _ => h.field _) s (fun _ _ => total_window ..) α).2, w.integral_eq]
  simpa using intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun t => height α (x t)) (b - a) a

theorem _root_.Maass.IsStack.hasClass (s : IsStack V.const x 0 b X) (l : 0 < b) (r : x.LawSupportedIn (Icc 0 b)) (y : V.Subsheaf X) :
    HasClass V x (b • V.family.chern fun _ => X) := by
  obtain ⟨u, w, c, k⟩ := s
  rw [Flag.lawSupportedIn_Icc_iff] at r
  have out t (m : t ∉ Ioc 0 b) : V.const (x t) := by
    obtain m | m : t ≤ 0 ∨ b < t := by grind
    exacts [top_unique (r.1 ▸ x.antitone m : ⊤ ≤ x t) ▸ Class.top _, r.2 t m ▸ Class.bot _]
  have all (P : Ω.Sub Unit → Prop) (p : ∀ Y, V.const Y → P Y) (h : ∀ᵐ t ∂u.law, P (x (0 + (b - 0) * t))) : ∀ᵐ t, P (x t) :=
    (ae_imp_of_ae_restrict ((ae_affine l fun t => P (x t)).1 (w ▸ h))).mono fun t h => by_cases h fun m => p _ (out t m)
  have f := x.in_of_ae (V.field.closed _) (all (V.field ·) (fun _ h => V.le h) ((k.mem_iff fun _ => V.le (c _)).1 y.1))
  refine ⟨all _ (fun _ => subsheaf_of_const) (degree_integral k c (fun _ => f _) y).1, fun α => ?_⟩
  obtain ⟨i, e⟩ := height_integral k c (fun _ => f _) y (fun _ _ => total_window ..) α
  have z t m := height_const (α := α) (out t m)
  refine ⟨((integrable_affine l fun t => height α (x t)).1 (by rwa [w] at i)).integrable_of_forall_notMem_eq_zero z, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z, ← intervalIntegral.integral_of_le l.le, map_smul, ← height, e, w.integral_eq]
  simpa using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => height α (x t)) b).symm

end Maass.Gauss
