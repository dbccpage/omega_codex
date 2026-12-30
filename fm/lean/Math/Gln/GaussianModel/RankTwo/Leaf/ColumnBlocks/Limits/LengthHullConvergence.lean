import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.HullAsReducedTest
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Weight

variable {I P : Type} {𝒰 : Ultrafilter I} {θ Λ : ℝ}

theorem ae_pow {w : Weight P} [w.IsMean] {p : P → Prop} (h : ∀ᶠ z in w.ae, p z) (n) : ∀ᶠ y in (w.pow n).ae, ∀ k, p (y k) :=
  eventually_all.2 fun k => by
    have : (w.pow n).map (· k) = w := by ext f; exact pow_eval ..
    rwa [← this, ae_map] at h

theorem tendsto_of_ae {μ : I → Weight P} {w} (l : IsLimit 𝒰 μ w) {f : I → P → ℝ} {F} {C : ℝ} (b : ∀ i z, |f i z| ≤ C) (B : Bdd F)
    (h : ∀ᶠ z in w.ae, Tendsto (fun i => f i (z i)) 𝒰 (𝓝 (F z))) : Tendsto (fun i => μ i (f i)) 𝒰 (𝓝 (w F)) := by
  have t (z : I → P) := tendsto_ultrafilterLimitMean (𝒰 := 𝒰) (f := fun i => f i (z i)) ⟨C, fun _ => b ..⟩
  have B' : Bdd fun z : I → P => ultrafilterLimitMean 𝒰 fun i => f i (z i) := ⟨C, fun z => le_of_tendsto' (t z).abs fun _ => b ..⟩
  exact w.congr_ae (h.mono fun z => tendsto_nhds_unique (t z)) ▸ l.tendsto t

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : K.Mod Unit}

theorem abs_len_le (l : Y ≤ ball 0) (p : 0 < θ) (a) : |len Y (ball θ ⊔ sub a)| ≤ θ := by
  rw [abs_of_nonneg (len_nonneg ..)]
  exact (len_mono l le_sup_left).trans (by simpa using (len_lat_ball (⊤ : K.Sub Unit) p.le).le)

theorem len_spans (l : Y ≤ ball 0) (p : 0 < θ) (a) : len (ball 0) (Y ⊔ ball θ ⊔ sub a) = θ * exc ⊤ a - len Y (ball θ ⊔ sub a) := by
  have := len_target (ball 0) a p.le
  rw [len_eq_of_le_left l _] at this
  simp [← sup_assoc] at this ⊢; linarith

theorem abs_excMod_le {ι} [Finite ι] (p : 0 < θ) (X Z : K.Sub ι) : |excMod θ X Z| ≤ Nat.card ι := by
  rw [excMod_eq_excess _ _ p, abs_of_nonneg (exc_nonneg ..)]; exact (excess_le_rk₂ ..).trans (rk_le_card _)

theorem exists_presentation (l : Y ≤ ball 0) : ∃ X : K.Sub (Unit ⊕ Unit), rk X = rk (span Y) ∧ (lat X).map .snd = Y := by
  obtain ⟨b⟩ := nonempty_basis_span Y
  refine ⟨b.rel, ?_, by rwa [IsScalingEmbedding.lat_map_snd, b.image, inf_eq_left]⟩
  have k : b.rel ⊓ Lin.Sub.ker .fst = ⊥ := bot_unique fun v ⟨m, z⟩ => by
    have z : (fun j => v (.inl j)) = 0 := by simpa using z
    have y := b.iso.mem_slack.2 (z ▸ mem_iff_rel.1 m)
    rw [core_eq_bot, Lin.Sub.mem_bot] at y
    exact mem_bot.2 (funext (Sum.rec (congrFun z) (congrFun y)))
  have := rk_exact .fst b.rel
  simp [k, b.source] at this; linarith

theorem len_values_eq (l : Y ≤ ball 0) (p : 0 < θ) (a : K.Sub Unit) : len Y (lat a ⊔ ball θ) = len Y (ball θ ⊔ sub a) := by
  rw [← len_inf, sup_comm, lat, ← sup_inf_assoc_of_le _ (by gcongr), inf_comm _ (ball 0), ← inf_assoc, inf_of_le_left l, len_inf]

end

variable {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {K₀ : Lin} [Tensor K₀] [ValuedField K₀] {V : ValuedProd 𝒰 K fun _ => 1}
  {σ : SitedFieldEmbedding K₀ V.K} {w : I → Weight P} [∀ i, (w i).IsMean] {A : (I → P) → K₀.Sub Unit} {B : ∀ i, P → (K i).Sub Unit} {S : Set Site} {Y : K₀.Mod Unit}

variable (σ) in
structure Approach (Y : K₀.Mod Unit) (Z : ∀ i, (K i).Mod Unit) : Prop where
  le : Y ≤ ball 0
  le_ball (i) : Z i ≤ ball 0
  rank {r} : rk (span Y) < r → ∀ᶠ i in 𝒰, rk (span (Z i)) ≤ r
  tendsto {a b θ} [HasLim b] : 0 < θ → V.lim b = σ a → Tendsto (fun i => len (Z i) (ball θ ⊔ sub (b i))) 𝒰 (𝓝 (len Y (ball θ ⊔ sub a)))

theorem exists_approach (s : IsScalingEmbedding σ 1) (l : Y ≤ ball 0) : ∃ Z, Approach σ Y Z := by
  obtain ⟨X, r, e⟩ := exists_presentation l
  obtain ⟨Z, _, z⟩ := V.exists_lim (σ X)
  have k (i) : (lat (Z i)).map .snd ≤ ball 0 := by rw [IsScalingEmbedding.lat_map_snd]; exact inf_le_right
  refine ⟨_, l, k, fun h => ?_, fun {a b θ} _ p h => ?_⟩
  · filter_upwards [(V.tendsto_rk Z).eventually_le_const (u := _) (by rwa [z, σ.rk_eq, r])] with i h
    exact le_trans (by simpa [Hom.map_map] using rk_map_le ..) h
  · have := V.tendsto_len (s := θ) (.of_forall fun _ => one_pos) Z b .snd 1
    have m := s.len_mod (Y := Y) (Z := lat a ⊔ ball θ)
    simp only [← len_values_eq (k _) p, ← len_values_eq l p]
    rw [div_one] at m
    rw [← m]; simpa [z, h, ← e, Hom.map_map] using this

variable (σ w A B S) in
structure Tends : Prop where
  countable : S.Countable
  left (z) : On S (A z)
  right (i z) : On S (B i z)
  ae : ∀ᶠ z in (Weight.ulim 𝒰 w).ae, (V.lim fun i => B i (z i)) = σ (A z)

namespace Tends
variable (h : Tends σ w A B S)
include h

theorem hasLim (z : I → P) : HasLim fun i => B i (z i) := .of_on h.countable fun _ => h.right ..

theorem share : Tendsto (fun i => (w i).share (B i) ⊤) 𝒰 (𝓝 ((Weight.ulim 𝒰 w).share A ⊤)) := by
  refine tendsto_of_ae (isLimit_ultralimit 𝒰 w) (C := 1) (fun _ _ => ?_) (by fun_prop) (h.ae.mono fun z e => ?_)
  · rw [abs_of_nonneg (exc_nonneg ..)]; exact (excess_le_rk₂ ..).trans (rk_le_one _)
  · have := h.hasLim z
    simpa [e, excess_of_ge₂] using (V.tendsto_rk fun i => B i (z i)).const_sub 1

theorem length {Z} (y : Approach σ Y Z) (p : 0 < θ) :
    Tendsto (fun i => w i fun z => len (Z i) (ball θ ⊔ sub (B i z))) 𝒰 (𝓝 (Weight.ulim 𝒰 w fun z => len Y (ball θ ⊔ sub (A z)))) :=
  tendsto_of_ae (isLimit_ultralimit 𝒰 w) (fun i _ => abs_len_le (y.le_ball i) p _) ⟨θ, fun _ => abs_len_le y.le p _⟩
    (h.ae.mono fun z => have := h.hasLim z; y.tendsto p)

variable (s : IsScalingEmbedding σ 1) (p : 0 < θ)
include s p

theorem test {n} {G : K₀.Sub (Fin n)} {H} [HasLim H] (o : ∀ i, On Sᶜ (H i)) (e : V.lim H = σ G) :
    Tendsto (fun i => (w i).pow n fun y => excMod θ (tens ⊤ (H i)) (kernels fun k => B i (y k))) 𝒰
      (𝓝 ((Weight.ulim 𝒰 w).pow n fun y => excMod θ (tens ⊤ G) (kernels fun k => A (y k)))) := by
  refine tendsto_of_ae ((isLimit_ultralimit 𝒰 w).pow n) (F := fun y => excMod θ (tens ⊤ G) (kernels fun k => A (y · k))) (fun _ _ => abs_excMod_le p ..)
    ⟨_, fun _ => abs_excMod_le p ..⟩ ?_
  rw [ae_map, eventually_map]
  filter_upwards [ae_pow h.ae n] with y k
  have (j : Fin n) := h.hasLim (y j)
  have := V.tendsto_excMod_lim (s := θ) (.of_forall fun _ => one_pos) (fun i => (H i).right Unit) fun i => (Lin.Sub.pi fun k => B i (y k i)).reindex (.prodComm ..)
  rw [← mul_one θ, ← s.excMod_eq]
  simpa [e, k, kernels, tens] using this

theorem hullAt (l : 0 ≤ Λ) : Tendsto (fun i => (w i).hullAt θ Λ (ball 0) (B i)) 𝒰 (𝓝 ((Weight.ulim 𝒰 w).hullAt θ Λ (ball 0) A)) := by
  refine tendsto_order.2 ⟨fun c k => ?_, fun c k => ?_⟩
  · simp only [← lat_top, hullAt_eq_hull _ θ Λ (fun _ => le_top) p l] at k ⊢
    obtain o | o := le_total Λ 1
    · have e {K : Lin} [Tensor K] [ValuedField K] (a : K.Sub Unit) : excMod θ ⊤ a = exc ⊤ a := by
        rw [excMod_swap, excMod_of_le le_top, excess_of_ge₂ le_top, zero_add]
      simp only [hull_of_le_one _ _ l o, ← mean_excMod _ θ _ _ p, e] at k ⊢
      exact (h.share.const_mul Λ).eventually_const_lt k
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 k) 2
    obtain ⟨n, G, g, rfl, le⟩ := exists_hull_le_test (Weight.ulim 𝒰 w) h.countable h.left p o e
    obtain ⟨H, _, g, E⟩ := V.exists_lim_off h.countable (σ.on g)
    have r := V.tendsto_rk H
    rw [E, σ.rk_eq] at r
    have z : rk G ≠ 0 := fun z => by norm_num [z] at o
    have t := ((h.test s p g E).div r z).sub (((tendsto_const_nhds (x := (n : ℝ))).div r z).sub_const (n / rk G)).abs
    filter_upwards [t.eventually_const_lt (u := c) (by rw [sub_self, abs_zero]; linarith)] with i k
    refine k.trans_le (sub_le_comm.1 ((sub_le_sub_right ((w i).mean_excMod_le_hull θ h.countable (Class.top _) (h.right i) (g i)) _).trans ?_))
    refine (le_abs_self _).trans ((price_abs_hull_sub_le_share_mul ..).trans (mul_le_of_le_one_left (abs_nonneg _) ?_))
    exact (w i).le_const fun _ => (excess_le_rk₂ ..).trans (rk_le_one _)
  · simp only [Weight.hullAt, div_lt_iff₀ p] at k ⊢
    obtain ⟨J, j, b, k⟩ : ∃ J ≤ ball 0, ball θ ≤ J ∧ len (ball 0) J + Λ * (Weight.ulim 𝒰 w).lenShare (vanish (ball 0) A fun _ => θ) J < c * θ := by
      contrapose! k
      exact le_lenHull_of_le _ (Z := ball θ) (by simp [vanish]) (by gcongr) fun J j b _ => k J j b
    obtain ⟨Z, z⟩ := exists_approach s j
    have e {K : Lin} [Tensor K] [ValuedField K] {J : K.Mod Unit} (j : J ≤ ball 0) : len (ball 0) (J ⊔ ball θ) = θ - len J (ball θ) := by
      simpa using len_spans j p ⊥
    have t := ((z.tendsto (a := ⊥) (b := fun _ => ⊥) p (by simp)).const_sub θ).add ((h.length z p).const_mul Λ)
    filter_upwards [t.eventually_lt_const (u := c * θ) (by simpa [← e j, b, lenShare, vanish] using k)] with i k
    refine ((w i).lenHull_le Λ _ (J := Z i ⊔ ball θ) (sup_le (z.le_ball i) (by gcongr))).trans_lt ?_
    simpa [e (z.le_ball i), lenShare, vanish, len_sup_of_le] using k

end Tends
end RankTwoForms.Leaf.Near
