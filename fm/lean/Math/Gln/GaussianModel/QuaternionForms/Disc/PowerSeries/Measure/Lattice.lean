import Gln.GaussianModel.QuaternionForms.Spectral.Quotient.Lengths
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Order.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F D ι : Type} [VField F] {γ : Type*} [MulAction 𝔖 γ] {z : γ}

namespace SeriesMeasure

theorem mem_of_apart_of_var_mem [Nonempty ι] (Q : Subring (ConfigurationRing F ι)) (h : ∀ i a, a ⫫ z → ConfigurationRing.var F i a ∈ Q) {x} (p : x ⫫ z) : x ∈ Q := by
  have k {b} := Subring.mem_closure_of_mem (s := {b | ∃ (i : ι) (a : _), ConfigurationRing.var F i a = b}) (x := b)
  refine Subring.closure_le.2 ?_ (Act.mem_closure_apart (s := {b | ∃ (i : ι) (a : _), ConfigurationRing.var F i a = b}) (by rintro g _ ⟨i, a, rfl⟩; exact ⟨i, g • a, by simp⟩)
    (RTensor.mem (fun c => k ⟨Classical.arbitrary _, _, Point.const _ c⟩) (fun i c => k ⟨i, c, rfl⟩) x) p)
  rintro _ ⟨⟨i, a, rfl⟩, p⟩
  obtain ⟨b, e, q⟩ := NHom.exists_preimage_apart _ p
  exact e ▸ h i b q

theorem above_iff {p : Pt (Pair F)} : p ∈ Pt.above (ConfigurationRing.var F 1).hom ↔ (ConfigurationRing.var F 1).depthAt p = 1 := by
  simp only [Pt.above, mem_preimage, mem_singleton_iff, Pt.comap_eq, NHom.pt_eq_iff_depth, NHom.depth_id]; rfl

variable {T : SeriesSpace F} [VComplete F] {K : RIdeal (𝒪 F)⟦X⟧} (h : T.IsKernel K)
include h

theorem pair_mem_stab (a) (p : a ⫫ T.frames 0) : T.pair a ∈ RIdeal.stab K := by
  refine mem_of_apart_of_var_mem ((RIdeal.stab K).comap T.pair.toRingHom) (Fin.forall_fin_two.2 ⟨fun a p => ?_, fun a p => ?_⟩) p
  · simpa [T.pair_fst p] using h.stable (T.apart_frame_of_zero p)
  · obtain ⟨f, rfl, l⟩ := h.exists_img
    simpa [T.pair_snd p] using (Series.C_apart₁ (l.of_frame p)).comm.mem_stab

theorem lat : Refine.Lat T.pair (Refine.sub K) := let ⟨_, _, _, B⟩ := h.lattice; .of_basis B h.lies _ (pair_mem_stab h)

theorem len_meas {a : Pair F} (k : a ⫫ T.frames 0) : SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂(Refine.meas T.pair (Refine.sub K)) := by
  obtain ⟨⟨m⟩⟩ := lat h
  obtain ⟨g, e, p⟩ := k.symm.exists_copy (m.frame, m.ρ)
  have p : g⁻¹ • a ⫫ m.frame ∧ g⁻¹ • a ⫫ m.ρ := by simpa only [inv_smul_smul, apart_prod] using p.symm.smul g⁻¹
  have e : ∀ s ∈ range (T.frames 0), g s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 e)
  have t := Act.smul_eq_iff.1 (inv_smul_eq_iff.2 (T.lies_pair.fixed e).symm) a
  rw [m.meas_eq, lintegral_smul_measure, ← lintegral_congr fun p : Pt _ => p.len_smul (a := a) g⁻¹, ← Act.len_pad p.2, ← len_smul g]
  refine (Refine.len_of_coords (e := g • m.ρ 1) (r := g • m.ρ (g⁻¹ • a)) ⟨⟨fun f k => g • m.j (g⁻¹ • f) k, by simp [funext_iff]⟩, fun c f => ?_⟩ (fun f => ?_)
    (fun c => ?_) (by simp [← smul_mul']) (by simp [← smul_mul']) (by simp [← t, m.act p.1])).trans ?_
  · ext k : 1; dsimp only; rw [Refine.smul_eq, smul_mul', Series.copy_C, ← unop_op (g⁻¹ • unop c), ← Refine.smul_eq]; simp
  · conv_rhs => rw [← (T.lies_frames_zero h.lies).fixed e]
    exact .trans (by simp [funext_iff, smul_eq_zero_iff_eq]) (m.ker (g⁻¹ • f))
  · obtain ⟨f, o⟩ := m.onto (g⁻¹ • c)
    exact ⟨g • f, by simp [o]⟩
  · rw [← smul_mul', Act.apply_mul_unit]; simp [Act.pad, smul_sub]

theorem ae_snd : ∀ᵐ p ∂(Refine.meas T.pair (Refine.sub K)), (ConfigurationRing.var F 1).depthAt p = 1 := by
  obtain ⟨⟨m⟩⟩ := lat h
  rw [m.meas_eq]
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty m.κ
  · simp
  refine Measure.ae_smul_measure ((Act.ae_mem_above (z := (T.frames 0, m.frame, m.ρ, m.basis k)) fun a p => ?_).mono fun _ => above_iff.1) _
  have := m.act (a := ConfigurationRing.var F 1 a) (by apart!) (m.basis k) k
  rw [T.pair_snd (by apart!), (show C a ⫫ m.basis k by apart!).comm.eq, show _ * C a = _ from (Refine.smul_eq (op a) _).symm] at this
  simpa [m.j_basis, (show a ⫫ m.ρ 1 by apart!).comm.eq] using this.symm

theorem meas_eq [Nominal γ] (z : γ) {μ : Measure (Pt (Pair F))} [μ.Regular] (d : ∀ᵐ p ∂μ, (ConfigurationRing.var F 1).depthAt p = 1)
    (k : ∀ a, a ⫫ z → SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂μ) : Refine.meas T.pair (Refine.sub K) = μ :=
  (lat h).meas_eq (ConfigurationRing.var F 1).hom (T.frames 0, z) (fun _ p => T.pair_snd (apart_prod.1 p).1) (d.mono fun _ => above_iff.2) fun a p => k a (apart_prod.1 p).2

theorem measure_def : T.measure K = Refine.meas T.pair (Refine.sub K) := by
  obtain ⟨r, d, k⟩ : (T.measure K).Regular ∧ _ := Classical.epsilon_spec (p := fun μ : Measure (Pt (Pair F)) =>
    μ.Regular ∧ (∀ᵐ p ∂μ, (ConfigurationRing.var F 1).depthAt p = 1) ∧ ∀ a, a ⫫ T.frames → a ⫫ K → SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂μ)
    ⟨_, inferInstance, ae_snd h, fun a p _ => len_meas h (T.apart_frames p 0)⟩
  exact (meas_eq h T.frames (μ := T.measure K) d fun a p => k a p (h.lies.of_frame (T.apart_frame p))).symm

theorem exists_small (m : Refine.Model T.pair (Refine.sub K)) (k : m.κ) {ε : ℝ} (p : 0 < ε) :
    ∃ a : 𝒪 F, a ⫫ m.ρ ∧ IsUnit (a : F) ∧ rks 1 (m.ρ (ConfigurationRing.var F 0 a) : F) ≤ ε := by
  obtain ⟨n, e, b, B⟩ := h.lattice
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt p n
  obtain ⟨N, s⟩ := (B.eventually_rem 1 o).exists
  obtain ⟨M, o, c⟩ := T.exists_cofinal
  obtain ⟨a, w, p⟩ := exists_within_apart (E := F) (lt_add_one (M * N)) (T.frames 0, m.frame, m.ρ)
  lift a to 𝒪 F using le_trans (EReal.coe_nonneg.2 (by positivity)) w.le
  simp only [𝒪.coe_apart_iff, apart_prod] at p
  obtain ⟨f, d⟩ := (c a N (T.apart_frame_of_zero p.1)).1 w.le
  have t := congrFun ((m.ker _).2 (B.sub_rem (T.pair (ConfigurationRing.var F 0 a) * m.basis k))) k
  have u (f : (𝒪 F)⟦X⟧) (a) : f * C a = op a • f := (Refine.smul_eq (op a) _).symm
  simp only [map_sub, map_sum, u, map_smul, Pi.sub_apply, m.act (NHom.apart _ p.2.1), m.j_basis, ite_true, Act.apply_mul_unit, Pi.zero_apply, sub_eq_zero] at t
  refine ⟨a, p.2.2, w.unit, ?_⟩
  rw [t, Finset.sum_apply, ← 𝒪.incl_apply, map_sum]
  refine (rks_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun i _ => (rks_int_mul_le (𝒪.v_nonneg _) ..).trans ?_).trans (by simpa using l.le))
  rw [T.pair_fst p.1, T.actOver_apply, d, map_mul (𝒪.ofConst F).series, map_pow, NHom.series_X₁, mul_assoc]; exact (s _ i).le

theorem ae_fst : ∀ᵐ p ∂(Refine.meas T.pair (Refine.sub K)), (ConfigurationRing.var F 0).depthAt p ≠ 0 := by
  obtain ⟨⟨m⟩⟩ := lat h
  rw [m.meas_eq]
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty m.κ
  · simp
  refine Measure.ae_smul_measure (ae_iff.2 ((measureReal_eq_zero_iff).1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε o => ?_) measureReal_nonneg))) _
  obtain ⟨a, p, u, s⟩ := exists_small h m k o
  have i := Act.integral_sub_lenTo_le ((ConfigurationRing.var F 0).hom.apart p) zero_le_one
  have j := mul_meas_ge_le_integral_of_nonneg (μ := m.ρ.measure) (f := fun x => 1 - x.lenTo 1 (ConfigurationRing.var F 0 a))
    (.of_forall fun x => sub_nonneg.2 (x.lenTo_le zero_le_one _)) (Act.integrable_measure (by fun_prop)) 1
  have l := mul_le_lenTo 1 (m.ρ (ConfigurationRing.var F 0 a) : F)
  rw [one_mul] at j
  refine ((measureReal_mono fun x d => ?_).trans j).trans (by linarith)
  have := NHom.lenTo_depth_zero _ (not_not.1 d) zero_le_one a
  simp_all [isUnit_iff_rank]

end SeriesMeasure

open SeriesMeasure

namespace SeriesSpace.IsKernel

variable {T : SeriesSpace F} [VComplete F] {K K' : RIdeal (𝒪 F)⟦X⟧}

theorem regular_measure (h : T.IsKernel K) : (T.measure K).Regular := measure_def h ▸ inferInstance
theorem measure_univ (h : T.IsKernel K) : T.measure K univ = SRk ⊤ K := by rw [measure_def h, (lat h).meas_univ, Refine.along_eq]; rfl

theorem ae_depth (h : T.IsKernel K) : ∀ᵐ p ∂T.measure K, (ConfigurationRing.var F 0).depthAt p ≠ 0 ∧ (ConfigurationRing.var F 1).depthAt p = 1 :=
  measure_def h ▸ (ae_fst h).and (ae_snd h)

theorem len_eq (h : T.IsKernel K) {a : Pair F} (k : a ⫫ T.frames) : SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂T.measure K :=
  measure_def h ▸ len_meas h (T.apart_frames k 0)

theorem measure_anti (h : T.IsKernel K) (k : T.IsKernel K') (l : K ≤ K') : T.measure K' ≤ T.measure K :=
  measure_def h ▸ measure_def k ▸ (lat h).meas_anti (lat k) l

theorem measure_eq [Nominal γ] (h : T.IsKernel K) (z : γ) {μ : Measure (Pt (Pair F))} [μ.Regular] (d : ∀ᵐ p ∂μ, (ConfigurationRing.var F 1).depthAt p = 1)
    (k : ∀ a, a ⫫ z → SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂μ) : T.measure K = μ := (measure_def h).trans (meas_eq h z d k)

end SeriesSpace.IsKernel

theorem SeriesSpace.len_eq_of_support (T : SeriesSpace F) [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D)
    {K : Profile D → RIdeal (𝒪 F)⟦X⟧} (h : ∀ P, T.IsKernel (K P)) (l : Antitone K) (r : ∀ P, SRk ⊤ (K P) = .ofReal P.mass)
    (k : ∀ P : Profile D, ∀ᵐ p ∂T.measure (K P), ∃ σ ∈ tsupport P, p = ((S.move σ (.id F)).pair (.id F)).pt) (P : Profile D) {a : Pair F} (f : a ⫫ T.frames) :
    SLen ⊤ (K P ⊔ img (T.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂P.measure := by
  let Φ (σ) := ((S.move σ (.id F)).pair (.id F)).pt
  have c : Continuous Φ := by
    refine ((S.continuousOn_move fun _ : Fin 2 => Point.id F).comp_continuous (f := fun σ => (![σ, 1], (NHom.id (𝒪 F)).pt)) (by fun_prop)
      (by simp [Point.depth])).congr fun σ => congrArg NHom.pt (ConfigurationRing.hom_ext (by simp) (by simp))
  have := (h P).regular_measure
  have e : P.measure.map Φ = T.measure (K P) := by
    refine Measure.eq_of_le_of_measure_univ_eq (fun V => ?_) (by simp [Measure.map_apply c.measurable, (h P).measure_univ, r])
    rw [V.measure_eq_iInf_isOpen (T.measure _)]
    refine le_iInf₂ fun U s => le_iInf fun o => (measure_mono s).trans ?_
    rw [Measure.map_apply c.measurable o.measurableSet, (o.preimage c).measurableSet.measure_eq_iSup_isCompact]
    refine iSup₂_le fun Z s => iSup_le fun z => ?_
    obtain ⟨Q, e, t, u⟩ := Profile.exists_eqOn z (o.preimage c) s P.continuous.continuousOn (by simp)
    have u : Q ≤ P := fun σ => (em (σ ∈ tsupport Q)).elim (fun m => u σ (t m)) fun m => by simp [image_eq_zero_of_notMem_tsupport m]
    calc P.measure Z = Q.measure Z := by
          simp only [Profile.measure, withDensity_apply _ z.measurableSet]; exact setLIntegral_congr_fun z.measurableSet fun σ m => by rw [e m]
      _ ≤ Q.measure univ := measure_mono (subset_univ _)
      _ = T.measure (K Q) univ := by simp [(h Q).measure_univ, r]
      _ ≤ T.measure (K Q) U := measure_mono_ae ((k Q).mono fun p ⟨σ, m, e⟩ _ => e ▸ t m)
      _ ≤ _ := (h P).measure_anti (h Q) (l u) U
  rw [(h P).len_eq f, ← e, lintegral_map (by fun_prop) c.measurable]; simp [Φ]

end QuaternionForms
