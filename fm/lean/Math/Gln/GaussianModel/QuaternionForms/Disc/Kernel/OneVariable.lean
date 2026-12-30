import Gln.GaussianModel.QuaternionForms.Disc.Kernel.IdealLevels
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory DiscKernel
open scoped ENNReal PowerSeries

variable {F E D R R' : Type} [VField F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] [NRing R'] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} {A B C P Q : Profile D} {σ : D} {s r : ℝ}

namespace DiscKernel

variable (S)

abbrev graph (σ : D) : Pt (Pair F) := ((S.move σ (.id F)).pair (.id F)).pt

theorem continuous_graph : Continuous (graph S) := by
  refine ((S.continuousOn_move fun _ : Fin 2 => Point.id F).comp_continuous (f := fun σ : D => (![σ, 1], (NHom.id (𝒪 F)).pt)) (by fun_prop)
    (by simp [Point.depth])).congr fun σ => ?_
  exact congrArg (fun x => (ConfigurationRing.lift x).pt) (funext fun i => by fin_cases i <;> simp)

theorem injective_graph : Injective (graph S) := fun σ τ h => by
  have k (τ) : (ConfigurationRing.var F 0).EqAt (S.move σ (ConfigurationRing.var F 1)) (graph S τ) ↔ S.move τ (.id F) = S.move σ (.id F) := by simp [Point.ext_iff]
  exact (S.move_injective (x := .id F) (by simp [Point.depth]) ((k τ).1 (h ▸ (k σ).2 rfl))).symm

theorem mem_stab_push {A B H : Type} [Ring A] [Ring B] [FunLike H A B] [NonUnitalRingHomClass H A B] (φ : H) {I : RIdeal A} {a} (h : a ∈ I.stab) :
    φ a ∈ (I.push φ).stab :=
  RIdeal.mem_stab_iff_le.2 ((RIdeal.push_le _).2 fun b m => by simpa using RIdeal.mem_push φ (h b m))

end DiscKernel

namespace PreDisc

variable [VComplete F] (Δ : PreDisc S)

theorem measure_K : Δ.measure (Δ.K P) = P.measure.map fun σ => ((S.move σ (.id F)).pair (.id F)).pt := by
  have m := (continuous_graph S).measurable
  have := Measure.InnerRegular.map_of_continuous (μ := P.measure) (continuous_graph S)
  refine (Δ.isKernel P).measure_eq (μ := P.measure.map (graph S)) Δ.frames ?_ fun a h => ?_
  · refine (ae_map_iff m.aemeasurable (measurableSet_eq_fun (Point.continuous_depthAt _).measurable measurable_const)).2 (.of_forall fun σ => ?_)
    rw [Point.depthAt_pt, ← NHom.depth_id (E := F), Point.depth]; congr 1; ext; simp
  · rw [Δ.len_eq P h, lintegral_map (by fun_prop) m]; simp

theorem rk_K : SRk ⊤ (Δ.K P) = .ofReal P.mass := by
  rw [← (Δ.isKernel P).measure_univ, measure_K, Measure.map_apply (continuous_graph S).measurable .univ]; simp

@[simp] theorem K_zero : Δ.K 0 = ⊤ := top_unique (Lat.closed (Δ.isKernel 0).lattice (by simp [rk_K]))

@[simp] theorem ker_id : Δ.ker P (.id F) = Δ.K P := by simp [ker, RIdeal.push, Set.image]
@[simp] theorem ker_zero (x : Point c) : Δ.ker 0 x = ⊤ := by simp [ker]
@[gcongr] theorem ker_anti (x : Point c) (h : P ≤ Q) : Δ.ker Q x ≤ Δ.ker P x := RIdeal.push_mono _ (Δ.anti h)
theorem ker_map (x : Point c) (φ : R →ᵣ R') : Δ.ker P (x.map φ) = RIdeal.push φ.series (Δ.ker P x) := (RIdeal.push_push _ _ _ (by simp)).symm

theorem _root_.QuaternionForms.DiscKernel.K_shift : Δ.K (P.shift σ) = RIdeal.push (S.int σ).series (Δ.K P) := by
  refine le_antisymm ?_ (Δ.shift_le σ P)
  rw [push_int, ← RIdeal.gc]; simpa using Δ.shift_le σ⁻¹ (P.shift σ)

theorem ker_move (x : Point c) : Δ.ker P (S.move σ x) = Δ.ker (P.shift σ) x := by
  rw [ker, ker, K_shift]; exact (RIdeal.push_push _ _ _ (by simp)).symm

theorem lies_ker (x : Point c) : Lies (range Δ.frame) (Δ.ker P x) := (Δ.isKernel P).lies.of fun g h => by
  obtain ⟨f, _, _, _, -, k, -⟩ := (Δ.isKernel P).exists_division
  rw [ker]; nth_rw 2 [← h]; simp [← k]

theorem actOver_mem_stab (x : Point c) {a : 𝒪 F} (h : a ⫫ Δ.frame) : Δ.actOver c a ∈ RIdeal.stab (Δ.ker P x) := by
  simpa [SeriesSpace.actOver_apply, ker] using mem_stab_push x.hom.series ((Δ.isKernel P).stable h)

theorem level_shift : SLen ⊤ (Δ.K (P.shift σ) ⊔ Δ.orderOver (𝒪.ofConst F) r ⊔ deep (expo σ * s)) =
    .ofReal (expo σ) * SLen ⊤ (Δ.K P ⊔ Δ.orderOver (𝒪.ofConst F) r ⊔ deep s) := by
  rw [← len_push S σ S.len_apply, RIdeal.push_sup, RIdeal.push_sup, push_deep, K_shift, SeriesSpace.orderOver,
    RIdeal.push_push _ _ (𝒪.ofConst F).series fun _ => by ext; simp]

variable {x : Point e}

theorem _root_.QuaternionForms.DiscKernel.lat_ker (P) (h : x.depth ≠ 0) : Lat (Δ.ker P x) ∧ SRk ⊤ (Δ.ker P x) = .ofReal P.mass := by
  obtain ⟨f, _, _, _, -, k, r, d⟩ := (Δ.isKernel P).exists_division
  have B := (d E e x h).1
  rw [← Δ.rk_K, r, ker, ← k, RIdeal.push_img]
  exact ⟨⟨_, _, _, B⟩, (rk_eq_sum B).trans (by congr 2; ext; exact Bezout.rkOf_hom e.toRingHom _)⟩

theorem rk_top_ker (h : x.depth ≠ 0) : SRk ⊤ (Δ.ker P x) = .ofReal P.mass := (lat_ker Δ P h).2

theorem _root_.QuaternionForms.DiscKernel.rk_layer (h : x.depth ≠ 0) (l : P ≤ Q) : SRk (Δ.ker P x) (Δ.ker Q x) = .ofReal (Q.mass - P.mass) := by
  rw [ENNReal.ofReal_sub _ P.mass_nonneg, ← Δ.rk_top_ker (P := Q) h, ← SRk.add_of_le le_top (Δ.ker_anti x l), Δ.rk_top_ker h]; simp

theorem _root_.QuaternionForms.DiscKernel.K_sup : Δ.K (P ⊔ Q) = Δ.K P ⊓ Δ.K Q := by
  have k := (Δ.isKernel P).inf (Δ.isKernel Q)
  refine (Lat.closed (Δ.isKernel _).lattice).eq_of_le' (Δ.anti.map_sup_le P Q) le_top ?_ (Lat.rk_ne_top k.lattice _)
  have c : IsCompact (tsupport P ∩ {σ | Q σ ≤ P σ}) := P.isCompact_tsupport.inter_right (isClosed_le Q.continuous P.continuous)
  have m := (c.image (continuous_graph S)).measurableSet
  rw [Δ.rk_K, ← k.measure_univ, ← measure_add_measure_compl m]
  refine le_trans ?_ (add_le_add (k.measure_anti (Δ.isKernel P) inf_le_left _) (k.measure_anti (Δ.isKernel Q) inf_le_right _))
  rw [measure_K, measure_K, Measure.map_apply (continuous_graph S).measurable m, Measure.map_apply (continuous_graph S).measurable m.compl,
    preimage_compl, (injective_graph S).preimage_image, ← Profile.lintegral_haar, ← lintegral_add_compl _ c.measurableSet]
  simp only [Profile.measure, withDensity_apply _ c.measurableSet, withDensity_apply _ c.measurableSet.compl]
  refine add_le_add (setLIntegral_mono (by fun_prop) fun σ h => ?_) (setLIntegral_mono (by fun_prop) fun σ h => ?_)
  · simpa using h.2
  · exact ENNReal.ofReal_le_ofReal (max_le (not_lt.1 fun l => h ⟨Profile.mem_tsupport ((Q.nonneg σ).trans_lt l), l.le⟩) le_rfl)

theorem rk_ker_le (h : x.depth ≠ 0) : SRk (Δ.ker P x) (Δ.ker Q x) ≤ .ofReal (Q - P).mass := by
  rw [Profile.mass_sub, ← rk_layer Δ h le_sup_right]; exact SRk.anti_right (Δ.ker_anti x le_sup_left)

theorem _root_.QuaternionForms.DiscKernel.len_layer (h : x.depth ≠ 0) (l : P ≤ Q) (k : r ≤ s) :
    SLen (Δ.ker P x ⊔ deep r) (Δ.ker Q x ⊔ deep s) = .ofReal s * .ofReal Q.mass - .ofReal r * .ofReal P.mass := by
  have t (P s) : SLen ⊤ (Δ.ker P x ⊔ deep s) = .ofReal s * .ofReal P.mass := by rw [(lat_ker Δ P h).1.len_top, Δ.rk_top_ker h]
  rw [← t, ← SLen.add_of_le le_top (sup_le_sup (Δ.ker_anti x l) (deep_anti k)), t, ENNReal.add_sub_cancel_left (by finiteness)]

theorem len_ker (h : x.depth ≠ 0) (l : P ≤ Q) : SLen (Δ.ker P x) (Δ.ker Q x ⊔ deep s) = .ofReal s * .ofReal (Q.mass - P.mass) := by
  rw [ENNReal.ofReal_sub _ P.mass_nonneg, ENNReal.mul_sub (by simp), ← len_layer Δ h l le_rfl, Gauge.sup_left,
    SLen.eq_zero (X := deep s) (le_sup_of_le_right le_sup_right), add_zero]

theorem le_ker_sup_deep (h : x.depth ≠ 0) {I} (k : ∀ ε > 0, ∃ Q, (P - Q).mass < ε ∧ I ≤ Δ.ker Q x ⊔ deep (s - ε)) : I ≤ Δ.ker P x ⊔ deep s := by
  have t (a : ℝ) : Tendsto (fun ε => ENNReal.ofReal (a - ε)) (𝓝[>] 0) (𝓝 (.ofReal a)) :=
    ENNReal.tendsto_ofReal (((continuous_sub_left a).tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds)
  have t := ENNReal.Tendsto.sub (tendsto_const_nhds (x := .ofReal s * .ofReal P.mass)) (ENNReal.Tendsto.mul (t s) (by simp) (t P.mass) (by simp))
    (.inl (by finiteness))
  rw [tsub_self] at t
  refine (lat_ker Δ P h).1.closed_deep s (bot_unique (ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε p => ?_)))
  obtain ⟨Q, m, l⟩ := k ε p
  grw [l, Δ.ker_anti x (inf_le_right (a := P) (b := Q)), len_layer Δ h inf_le_left (sub_le_self _ (le_of_lt p))]
  gcongr
  linarith [P.mass_sub Q, P.mass_sup_add_inf Q]

theorem le_ker (h : x.depth ≠ 0) {I} (k : ∀ ε > 0, ∃ Q, (P - Q).mass < ε ∧ I ≤ Δ.ker Q x) : I ≤ Δ.ker P x :=
  (lat_ker Δ P h).1.le_of_deep fun _ => Δ.le_ker_sup_deep h fun ε p => (k ε p).imp fun _ q => ⟨q.1, le_sup_of_le_left q.2⟩

end PreDisc
end QuaternionForms
