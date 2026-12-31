import Gln.GaussianModel.QuaternionForms.Cover.KernelTransport
import Gln.GaussianModel.QuaternionForms.Cover.Group
import Gln.GaussianModel.QuaternionForms.Cover.Refinement.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.Theorems

noncomputable section
namespace QuaternionForms.Covering
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped PowerSeries

variable {F L N D D' : Type} [VField F] [VField L] [VField N] {φ : F →ᵥ L}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {π : ScaledHom D' D}

theorem measure_ext (s : Surjective π) {μ ν : Measure D'} [SFinite μ] [SFinite ν] (h : ∀ g : π.gal, μ.map (· * (g : D')) = μ)
    (k : ∀ g : π.gal, ν.map (· * (g : D')) = ν) (e : μ.map π = ν.map π) : μ = ν := Measure.ext_of_lintegral _ fun f m => by
  have m' : Measurable fun p : D' × π.gal => f (p.1 * p.2) := by fun_prop
  let a σ := ∫⁻ g : π.gal, f (surjInv s σ * g) ∂haarLaw _
  have q σ : a (π σ) = ∫⁻ g : π.gal, f (σ * g) ∂haarLaw _ := by
    rw [← lintegral_mul_left_eq_self _ (⟨σ⁻¹ * surjInv s (π σ), by simp [surjInv_eq s]⟩ : π.gal)]; simp [a, mul_assoc]
  have n : Measurable a := (π.continuous.measurable.measurable_comp_iff_of_surjective s).1 (by simpa only [comp_def, q] using m'.lintegral_prod_right')
  have key (μ : Measure D') [SFinite μ] (h : ∀ g : π.gal, μ.map (· * (g : D')) = μ) : ∫⁻ σ, a σ ∂μ.map π = ∫⁻ σ, f σ ∂μ := by
    simp only [lintegral_map n π.continuous.measurable, q]
    rw [lintegral_lintegral_swap m'.aemeasurable]; simp [← lintegral_map m (measurable_mul_const _), h]
  rw [← key μ h, e, key ν k]

def graphPt (S : Scaling F D) (σ : D) : Pt (Pair F) := ((S.move σ (.id F)).pair (.id F)).pt

theorem continuous_graphPt (S : Scaling F D) : Continuous (graphPt S) := by
  refine ((S.continuousOn_move fun _ : Fin 2 => Point.id F).comp_continuous (f := fun σ : D => (![σ, 1], (NHom.id (𝒪 F)).pt)) (by fun_prop)
    fun _ _ => by simp [Point.depth]).congr fun σ => congrArg NHom.pt (congrArg ConfigurationRing.lift (funext (Fin.forall_fin_two.2 (by simp))))

theorem eqAt_graphPt {σ τ : D} : (ConfigurationRing.var F 0).EqAt (S.move τ (ConfigurationRing.var F 1)) (graphPt S σ) ↔ σ = τ := by
  rw [← (S.move_injective (x := .id F) (by simp [Point.depth])).eq_iff, graphPt, Point.eqAt_pt]; simp [Point.ext_iff]

theorem embedding_graphPt (S : Scaling F D) : MeasurableEmbedding (graphPt S) :=
  (continuous_graphPt S).measurableEmbedding fun _ _ e => by rw [← eqAt_graphPt (S := S), e, eqAt_graphPt]

theorem pt_eq_graphPt {x : Pair F →ᵣ 𝒪 N} (y : F →ᵥ N) {σ} (h : ∀ a, (x (ConfigurationRing.var F 0 a) : N) = y (S σ a)) (k : ∀ a, (x (ConfigurationRing.var F 1 a) : N) = y a) :
    x.pt = graphPt S σ := by
  obtain rfl : x = y.int.comp ((S.move σ (.id F)).pair (.id F)) :=
    ConfigurationRing.hom_ext (fun a => 𝒪.ext (by simpa using k (𝒪.ofConst F a))) (Fin.forall_fin_two.2 ⟨fun a => 𝒪.ext (by simp [h]), fun a => 𝒪.ext (by simp [k])⟩)
  ext; simp [graphPt]

def pairMap (j : F →ᵥ N) (c : ∀ a ∈ consts F, j a ∈ consts N) : Pair F →ᵣ Pair N :=
  ConfigurationRing.lift (c := (ConfigurationRing.var N 0).hom.comp (j.int.comp (𝒪.ofConst F))) fun i =>
    ⟨(ConfigurationRing.var N i).hom.comp j.int, fun a => ((ConfigurationRing.var N i).const (.mk _ (c _ a.mem))).trans ((ConfigurationRing.var N 0).const (.mk _ (c _ a.mem))).symm⟩

@[simp] theorem pairMap_var (j : F →ᵥ N) (c i a) : pairMap j c (ConfigurationRing.var F i a) = ConfigurationRing.var N i (j.int a) := ConfigurationRing.lift_var ..

theorem Extends.pair {T : SeriesSpace F} {T' : SeriesSpace N} {j} (h : Extends T T' j) (c) (a) (p : a ⫫ (T.frames 0, T'.frames 0)) :
    T'.pair (pairMap j c a) = j.int.series (T.pair a) := by
  refine pair_eq (Fin.forall_fin_two.2 ⟨fun a p => ?_, fun a p => ?_⟩) p <;> obtain ⟨p, q⟩ := apart_prod.1 p
  · rw [pairMap_var, T.pair_fst p, T'.pair_fst (j.int.apart q), h.act (T'.frames_zero_fst ▸ Frame.apart_fst q)]
  · rw [pairMap_var, T.pair_snd p, T'.pair_snd (j.int.apart q), NHom.series_C₁]

theorem scales_gal (S' : Scaling L D') (g : π.gal) : Scales 1 (S' g) := by simpa [expo] using scales S' g

theorem measure_invariant [VComplete L] {T : SeriesSpace L} {K} (k : T.IsKernel K) (g : π.gal) (q : K.push (S'.int g).series = K) :
    (T.measure K).map (Pt.comap ((ConfigurationRing.var L 0).pair (S'.move g (ConfigurationRing.var L 1)))) = T.measure K := by
  obtain ⟨t, e⟩ : ∃ t : L →ᵥ L, t.int = S'.int g := ⟨(scales_gal S' g).toVHom, by ext; simp⟩
  have := measure_map (T' := T) (j := t) (z := T.frames 0) (m := (ConfigurationRing.var _ 0).pair (S'.move g (ConfigurationRing.var _ 1))) k (by rwa [e, q])
    (fun a => pair_eq (Fin.forall_fin_two.2 ⟨fun a p => by ext; simp [T.pair_fst p, SeriesSpace.actOver_apply, e],
      fun a p => by simp [T.pair_snd p, T.pair_snd ((S'.int g).apart p), e]⟩)) (by simp [e])
  rwa [e, q] at this

theorem measure_eq {μ : Measure (Pt (Pair L))} {P : Profile D} (s : Surjective π) (c) (eqv : ∀ σ a, S' σ (φ a) = φ (S (π σ) a))
    (graph : ∀ᵐ p ∂μ, p ∈ range (graphPt S')) (down : μ.map (Pt.comap (pairMap φ c)) = P.measure.map (graphPt S))
    (inv : ∀ g : π.gal, μ.map (Pt.comap ((ConfigurationRing.var L 0).pair (S'.move g (ConfigurationRing.var L 1)))) = μ) : μ = (P.comap π).measure.map (graphPt S') := by
  have E := embedding_graphPt S'
  obtain ⟨ν, rfl⟩ : ∃ ν : Measure D', ν.map (graphPt S') = μ := ⟨_, (E.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem graph)⟩
  have base : ν.map π = P.measure := (embedding_graphPt S).map_injective <| by
    rw [← down, Measure.map_map (embedding_graphPt S).measurable π.continuous.measurable, Measure.map_map (Pt.measurable_comap _) E.measurable]
    refine congrArg ν.map (funext fun σ => .symm ?_)
    rw [comp_apply, comp_apply, graphPt, Pt.comap_pt]; exact pt_eq_graphPt φ (by simp [eqv]) (by simp)
  have : IsFiniteMeasure ν := ⟨by rw [← preimage_univ (f := π), ← Measure.map_apply π.continuous.measurable .univ, base]; simp⟩
  refine congrArg (Measure.map _) (measure_ext s (fun g => E.map_injective ?_) (fun g => ?_) (base.trans (P.map_measure_comap s).symm))
  · nth_rw 1 [← inv g⁻¹]
    rw [Measure.map_map E.measurable (measurable_mul_const _), Measure.map_map (Pt.measurable_comap _) E.measurable]
    refine congrArg ν.map (funext fun σ => .symm ?_)
    rw [comp_apply, comp_apply, graphPt, Pt.comap_pt]; exact pt_eq_graphPt (scales_gal S' g⁻¹).toVHom (by simp [S'.mul_apply]) (by simp)
  · rw [← Profile.measure_shift]; congr 1; ext; simp

variable (c : S'.Covers S φ π)
include c

theorem hat_const : ∀ a ∈ consts F, (Hat.of L).comp φ a ∈ consts (Hat L) := fun _ m => Hat.of_mem_consts.2 (c.map_const m)

theorem mem_range_graphPt {p : Pt (Pair (Hat L))} (d : (ConfigurationRing.var _ 1).depthAt p = 1) (h : p.comap (pairMap _ (hat_const c)) ∈ range (graphPt S)) :
    p ∈ range (graphPt S'.hat) := by
  obtain ⟨σ, h⟩ := h
  set j := (Hat.of L).comp φ
  have e a : p.hom (ConfigurationRing.var _ 0 (j.int a)) = p.hom (ConfigurationRing.var _ 1 (j.int (S.int σ a))) := by
    rw [← pairMap_var j (hat_const c), ← pairMap_var j (hat_const c)]
    exact Point.ext_iff.1 ((Point.eqAt_comap ..).1 (h ▸ (eqAt_graphPt (S := S) (σ := σ)).2 rfl)) a
  obtain ⟨y, q⟩ := ((ConfigurationRing.var _ 1).map p.hom).hom.exists_vHom d
  replace q a : p.hom (ConfigurationRing.var _ 1 a) = y.int a := (DFunLike.congr_fun q a).symm
  have t : ((ConfigurationRing.var _ 0).map p.hom).hom.depth = .ofReal (expo σ) := by
    have := congrArg NHom.depth (show ((ConfigurationRing.var _ 0).map p.hom).hom.comp j.int = (y.comp j).int.comp (S.int σ) from NHom.ext fun a => (e a).trans (q _))
    rwa [NHom.depth_comp _ _ (by simp), NHom.depth_comp (S.int σ) _ (by simp), ValuedFieldHom.depth_int, ValuedFieldHom.depth_int, mul_one, one_mul, S.depth_int] at this
  obtain ⟨x, r, w⟩ := NHom.exists_opHom _ (t ▸ ENNReal.ofReal_ne_top)
  obtain ⟨τ, -, k⟩ := c.exists_comp (x := x.comp (Hat.of L).toOpHom) (y := (y.comp (Hat.of L)).toOpHom) (σ := σ) <| DFunLike.congr_fun <|
    𝒪.opHom_ext (φ := x.comp j.toOpHom) (ψ := (y.comp j).toOpHom.comp (S σ)) fun a => (r (j.int a)).trans (congrArg 𝒪.val ((e a).trans (q _)))
  obtain rfl : x = y.toOpHom.comp (S'.hat τ) := Hat.ext ⟨expPosition_pos σ, fun a => (w _ (expPosition_pos σ) t a).1⟩ (y.scales.comp (scales _ τ))
    (fun a => (r (𝒪.ofConst _ _)).trans (by simpa using congrArg 𝒪.val (q (𝒪.ofConst _ (Hat.seq L a))))) (by simpa using k)
  exact ⟨τ, (pt_eq_graphPt y (x := p.hom) (fun a => (r a).symm) fun a => congrArg 𝒪.val (q a)).symm.trans (by simp)⟩

variable [VComplete F]

theorem coarse (Δ : PreDisc S) {T} (h : Extends Δ.toSeriesSpace T ((Hat.of L).comp φ)) :
    T.Coarse S'.hat π fun P => (Δ.K P).push ((Hat.of L).comp φ).int.series := by
  have co := hat_const c
  have eqv σ a : S'.hat σ ((Hat.of L).comp φ a) = (Hat.of L).comp φ (S (π σ) a) := by simp [c.apply_map]
  have k P := h.isKernel (Δ.isKernel P)
  have shift τ P : RIdeal.push (S'.hat.int τ).series ((Δ.K P).push ((Hat.of L).comp φ).int.series) = (Δ.K (P.shift (π τ))).push ((Hat.of L).comp φ).int.series := by
    rw [← Δ.ker_id (P := P.shift _), ← Δ.ker_move, ← Δ.ker_map]
    exact RIdeal.push_push _ _ _ fun f => MvPowerSeries.ext fun _ => 𝒪.ext (eqv ..)
  obtain ⟨ψ, e⟩ := h.exists_hom
  choose f f' p p' l l' e using fun P => e (Δ.isKernel P)
  have var P {i j : Fin 2} (n : i ≠ j) : T.ideal ((Δ.K P).push ((Hat.of L).comp φ).int.series) i (.var j : Arg 2 (𝒪.ofConst _)) =
      (Δ.𝒦 i P (.var j : Arg 2 (𝒪.ofConst F))).push ψ := by
    rw [PreDisc.𝒦, SeriesSpace.IsKernel.ideal_eq (p P) (l P), SeriesSpace.IsKernel.ideal_eq (p' P) (l' P), (e P i).2 j n.symm, RIdeal.push_img]
  refine ⟨c.surjective, k, fun P => ?_, fun _ _ l => RIdeal.push_mono _ (Δ.anti l), shift, fun P i j n => by rw [var _ n, var _ n.symm, Δ.𝒦_adj n],
    fun {B C P} A i j n fit => ?_⟩
  · have down := (measure_map (Δ.isKernel P) (k P) (h.pair co) (by simp)).trans (Δ.measure_K (P := P))
    refine measure_eq c.surjective co eqv ?_ down fun g => measure_invariant (k P) g (by simpa using shift g P)
    filter_upwards [(k P).ae_depth, ae_of_ae_map (p := (· ∈ range (graphPt S))) (Pt.measurable_comap _).aemeasurable
      (ae_mono down.le ((embedding_graphPt S).ae_map_iff.2 (.of_forall mem_range_self)))] with p d using mem_range_graphPt c d.2
  have o {F : Type} [VField F] (i : Fin 2) : (Arg.pt (.id F)).IsSubstitutable₂ i := by simp [Point.depth]
  have := RIdeal.push_mono ψ (Δ.binomial_inf (A := A) fit n (o i) (o j))
  rw [RIdeal.push_sup, ← var _ n, PreDisc.𝒦, PreDisc.𝒦, PreDisc.𝒦,
    (Δ.isKernel P).ideal_inf_ideal (Δ.isKernel A) (p P) (p A) (lies_prod.2 ⟨l P, l A⟩) n (o i) (o j) nofun, SeriesSpace.IsKernel.ideal_eq (p _) (l _)] at this
  rw [(k P).ideal_inf_ideal (k A) (p' P) (p' A) (lies_prod.2 ⟨l' P, l' A⟩) n (o i) (o j) nofun, SeriesSpace.IsKernel.ideal_eq (p' (A + C)) (l' _)]
  simpa only [RIdeal.push_img, map_mul, (e _ _).1] using this

end QuaternionForms.Covering
