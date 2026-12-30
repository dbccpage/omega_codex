import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Rescale
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {s c : ℝ}

section
variable {K K' K'' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor K''] [ValuedField K'']

theorem Tests.excess_of_ultrapower (X Y : K.Sub ι) (p : 0 < s := by positivity) : (Tests.of K).exc s X Y = excMod s X Y := (excMod_eq_test X Y p).symm

theorem Tests.dist_of (X Y : K.Sub ι) (p : 0 < s := by positivity) : (Tests.of K).dist s X Y = distMod s X Y := by
  rw [Tests.dist, excess_of_ultrapower X Y p, excess_of_ultrapower Y X p, distMod]

theorem Tests.len_eq {μ : Type} [Finite μ] (f : Mat ι κ) (g : Mat μ κ) (X : K.Sub ι) (Z : K.Sub μ) (p : 0 < s) :
    len ((lat X).map f) ((lat Z).map g ⊔ ball s) = s * (test s (f.comp .fst + g.comp .snd) (X.prod Z) - test s g Z) := by
  have e (Y : K.Mod ι) (Z : K.Mod μ) : (Y.prod Z).map (f.comp .fst + g.comp .snd) = Y.map f ⊔ Z.map g := by
    ext; simp [Lin.Sub.mem_sup, (Equiv.sumArrowEquivProdArrow ι μ _).symm.surjective.exists, and_assoc]
  rw [mul_sub, mul_test _ _ p, mul_test _ _ p, lat_prod, e, len_sup_eq .., add_sub_cancel_right]

theorem Tests.mono_of : (Tests.of K).Mono := fun _ _ p l _ _ _ _ f X => test_mono f X l p

structure IsScalingEmbedding (σ : SitedFieldEmbedding K K') (c : ℝ) : Prop where
  pos : 0 < c
  test_eq {s : ℝ} {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι) : 0 < s → test s f (σ X) = test (s * c) f X

namespace IsScalingEmbedding
variable {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ c) (f : Mat ι κ) (X Y : K.Sub ι)

protected theorem id : IsScalingEmbedding (.id K) 1 := ⟨one_pos, fun _ _ _ => by rw [mul_one]; rfl⟩

include h

protected theorem comp {τ : SitedFieldEmbedding K' K''} {d} (k : IsScalingEmbedding τ d) : IsScalingEmbedding (τ.comp σ) (d * c) :=
  ⟨mul_pos k.pos h.pos, fun f X p => (k.test_eq f _ p).trans (by rw [← mul_assoc]; exact h.test_eq f X (mul_pos p k.pos))⟩

theorem excMod_eq (p : 0 < s := by positivity) : excMod s (σ X) (σ Y) = excMod (s * c) X Y := by
  rw [excMod_eq_test _ _ p, excMod_eq_test _ _ (mul_pos p h.pos), ← h.test_eq _ _ p, Lax.map_prod, σ.rk_eq]

theorem distMod_eq (p : 0 < s := by positivity) : distMod s (σ X) (σ Y) = distMod (s * c) X Y := by
  rw [distMod, h.excMod_eq X Y p, h.excMod_eq Y X p, distMod]

theorem rk_map_red : rk ((red (σ X)).map f) = rk ((red X).map f) :=
  tendsto_nhds_unique ((tendsto_test_zero f (σ X)).congr' (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun _ p => h.test_eq f X p)) <|
    (tendsto_test_zero f X).comp <| by simpa using TendstoNhdsWithinIoi.mul_const (c := (0 : ℝ)) h.pos tendsto_id

theorem exists_res : ∃ τ : SitedFieldEmbedding K.Res K'.Res, ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), τ (red X) = red (σ X) := by
  obtain ⟨z, e⟩ := exists_point_factor red ((red.toPPoint ⊤).after σ fun _ _ _ => trivial) red_surjective fun _ _ _ _ f X => (h.rk_map_red f X).le
  refine ⟨z.toSitedFieldEmbedding fun ι _ X Y => ?_, e⟩
  obtain ⟨Z, r⟩ := red_surjective (X.prod Y)
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← z.map_prod, ← r, e]
  exact (h.rk_map_red ..).ge

def res : SitedFieldEmbedding K.Res K'.Res := h.exists_res.choose

theorem res_red : h.res (red X) = red (σ X) := h.exists_res.choose_spec X

end IsScalingEmbedding
end

def ValuedLimit.congr {F : I → Lin} [∀ i, Tensor (F i)] {t t' : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)
    (h : ∀ s > 0, ∀ᶠ i in 𝒰, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, t i s f X = t' i s f X) : ValuedLimit 𝒰 F t' :=
  { V with tendsto_test := fun f X _ _ p => (V.tendsto_test f X p).congr' ((h _ p).mono fun _ h => h f _) }

section
variable {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {θ : I → ℝ}

variable (𝒰 K θ) in
abbrev ValuedProd := ValuedLimit 𝒰 K fun i s => Tests.of (K i) (s * θ i)

variable (𝒰 K) in
theorem exists_valuedProd [ValuedLimits] [Unbounded (𝒰 : Filter I)] (p : ∀ᶠ i in 𝒰, 0 < θ i) :
    ∃ V : ValuedProd 𝒰 K θ, ∀ s, scalarGraph s = V.lim fun i => scalarGraph (s * θ i) := by
  obtain ⟨V, e⟩ := ValuedLimits.of_prevaluations 𝒰 K (fun i => .of (K i)) p
  simp only [Prevaluation.val_power_of, graph_scalarMap, Prevaluation.scalarRel_unit] at e
  exact ⟨V.congr fun s q => p.mono fun i p _ _ _ _ f X => Prevaluation.test_of f X (mul_pos q p), e⟩

namespace ValuedProd
variable (V : ValuedProd 𝒰 K θ) (p : ∀ᶠ i in 𝒰, 0 < θ i) (X Y : ∀ i, (K i).Sub ι) [HasLim X] [HasLim Y]
include p

theorem tendsto_excMod_lim (q : 0 < s := by positivity) : Tendsto (fun i => excMod (s * θ i) (X i) (Y i)) 𝒰 (𝓝 (excMod s (V.lim X) (V.lim Y))) :=
  (V.tendsto_excMod X Y q).congr' (p.mono fun _ p => Tests.excess_of_ultrapower _ _ (mul_pos q p))

theorem tendsto_distMod_lim (q : 0 < s := by positivity) : Tendsto (fun i => distMod (s * θ i) (X i) (Y i)) 𝒰 (𝓝 (distMod s (V.lim X) (V.lim Y))) :=
  (V.tendsto_excMod_lim p X Y q).add (V.tendsto_excMod_lim p Y X q)

theorem tendsto_len {μ : Type} [Finite μ] (Z : ∀ i, (K i).Sub μ) [HasLim Z] (f : Mat ι κ) (g : Mat μ κ) (q : 0 < s := by positivity) :
    Tendsto (fun i => len ((lat (X i)).map f) ((lat (Z i)).map g ⊔ ball (s * θ i)) / θ i) 𝒰
      (𝓝 (len ((lat (V.lim X)).map f) ((lat (V.lim Z)).map g ⊔ ball s))) := by
  rw [Tests.len_eq _ _ _ _ q, ← V.lim_prod]
  refine (((V.tendsto_test _ _ q).sub (V.tendsto_test g Z q)).const_mul s).congr' (p.mono fun i p => ?_)
  simp only [Tests.len_eq _ _ _ _ (mul_pos q p)]; field_simp

theorem exists_point_res : ∃ z : Galois.Point V.K.Res (FieldUltraproduct 𝒰 fun i => (K i).Res),
    ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], z (red (V.lim X)) = ulim 𝒰 fun i => red (X i) := by
  refine (exists_point_factor V.redPoint (.uprod 𝒰 fun _ => red) V.redPoint_surjective fun ι κ _ _ f X => ?_).imp
    fun z e _ _ X _ => (e _).trans (Point.uprod_ultralimit ..)
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [Point.uprod_ultralimit, ← ultralimit_map₂]
  exact ge_of_tendsto (V.depths_test f X).zero (eventually_nhdsWithin_of_forall fun s q =>
    le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) (V.tendsto_test f X q) (p.mono fun i p => rk_map_red_le_test f _ (mul_pos q p)))

end ValuedProd
end

def ValuedLimit.diagPoint {L : Lin} [Tensor L] {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t) : Galois.Point L V.K :=
  (V.point.toPPoint ⊤).after (udiag 𝒰 L) fun _ _ _ => trivial

theorem ValuedLimit.diagPoint_apply {L : Lin} [Tensor L] {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t) (X : L.Sub ι) :
    V.diagPoint X = V.lim fun _ => X := by rw [lim, ulim_const_eq_ultrapowerDiagonal]; rfl

variable {K : Lin} [Tensor K] [ValuedField K] {θ : I → ℝ} (f : Mat ι κ) (X : K.Sub ι)

theorem ValuedProd.test_of_atTop (V : ValuedProd 𝒰 (fun _ => K) θ) (h : Tendsto θ 𝒰 atTop) (p : 0 < s := by positivity) :
    test s f (V.lim fun _ => X) = rk (X.map f) := V.test_lim_eq ((tendsto_test_atTop f X).comp (h.const_mul_atTop p)) p

theorem ValuedProd.test_of_zero (V : ValuedProd 𝒰 (fun _ => K) θ) (h : Tendsto θ 𝒰 (𝓝[>] 0)) (p : 0 < s := by positivity) :
    test s f (V.lim fun _ => X) = rk ((red X).map f) :=
  V.test_lim_eq ((tendsto_test_zero f X).comp (by simpa using TendstoNhdsWithinIoi.const_mul p h)) p

variable (𝒰 K c) in
abbrev ValuedPow := ValuedProd 𝒰 (fun _ => K) fun _ => c

namespace ValuedPow

def diag (V : ValuedPow 𝒰 c K) (p : 0 < c) : SitedFieldEmbedding K V.K := V.diagPoint.toSitedFieldEmbedding fun ι _ X Y => by
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, V.diagPoint_apply]
  exact le_of_tendsto ((tendsto_test_atTop _ _).comp (tendsto_id.atTop_mul_const p))
    ((eventually_gt_atTop 0).mono fun s q => (V.depths_test _ _).le_top_of q (.of_forall fun _ => le_rfl))

variable (V : ValuedPow 𝒰 c K) (p : 0 < c)

theorem diag_apply (X : K.Sub ι) : V.diag p X = V.lim fun _ => X := V.diagPoint_apply X

theorem isScalingEmbedding₂ : IsScalingEmbedding (V.diag p) c := ⟨p, fun f X q => V.diag_apply p X ▸ V.test_lim_eq tendsto_const_nhds q⟩

end ValuedPow

variable (𝒰 K) in
theorem exists_valuedPow [ValuedLimits] [Unbounded (𝒰 : Filter I)] (p : 0 < c) :
    ∃ V : ValuedPow 𝒰 c K, ∀ s, scalarGraph s = V.diag p (scalarGraph (s * c)) := by
  simpa only [ValuedPow.diag_apply] using exists_valuedProd 𝒰 (fun _ => K) (.of_forall fun _ => p)

end RankTwoForms
