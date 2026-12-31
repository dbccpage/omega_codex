import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places On Bdl Neutral rk exc ht)
open GaussianFoundations.Motives (Aut Loc redAt imAt HasTotalLengthLeCost)
open GaussianFoundations.Sheaf (sat sheaf height ideal Lies)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L]

structure Eqns (L : Lin) [GaussianFoundations.World L] [Sheaves L] (T : Set GaussianFoundations.Site) (κ μ : Type) [Finite κ] [Finite μ] where
  r : ℝ
  F : L.Sheaf (κ × μ)
  J : L.Sub μ
  rk_le : rk (sat F) ≤ r
  lies : Lies T F
  neutral : Neutral J
  on : On T J
  sat_le : sat F ≤ J.right κ

namespace Eqns
variable {T : Set GaussianFoundations.Site} {κ μ : Type} [Fintype κ] [Finite μ] (E : Eqns L T κ μ) {P Q : κ → L.Sub Unit}

def tgt (P : κ → L.Sub Unit) : L.Sub (κ × μ) := .pi fun c => E.J ⊓ (P c).pow μ

def cost (P : κ → L.Sub Unit) : ℝ := height E.F + ∑ c, rk E.J * ht (P c)

def gen (P : κ → L.Sub Unit) : ℝ := E.r - exc (sat E.F) (E.tgt P)

theorem tgt_mono (h : P ≤ Q) : E.tgt P ≤ E.tgt Q := GaussianFoundations.Lin.Sub.pi_mono fun c => inf_le_inf_left _ (GaussianFoundations.Lin.Sub.pow_mono (h c))
theorem bundle_tgt (b : ∀ c, Bdl (P c)) : Bdl (E.tgt P) := Bdl.pi fun c => Bdl.inf E.neutral.1 (Bdl.pow (b c))
theorem ht_tgt (o : ∀ c, On Tᶜ (P c)) (b : ∀ c, Bdl (P c)) : ht (E.tgt P) = ∑ c, rk E.J * ht (P c) := by
  rw [tgt, GaussianFoundations.ht_pi fun c => Bdl.inf E.neutral.1 (Bdl.pow (b c))]
  exact Finset.sum_congr rfl fun c _ => by rw [GaussianFoundations.ht_inf_pow E.neutral.1 (b c) ⟨T, E.on, o c⟩, E.neutral.2, mul_zero, zero_add]

theorem gen_le (o : ∀ c, On Tᶜ (P c)) (o' : ∀ c, On Tᶜ (Q c)) : E.gen P ≤ E.gen Q + ∑ c, rk E.J * GaussianFoundations.exc (P c) (Q c) := by
  have e : exc (E.tgt P) (E.tgt Q) = ∑ c, rk E.J * GaussianFoundations.exc (P c) (Q c) := by
    rw [tgt, tgt, GaussianFoundations.excess_pi₂]
    exact Finset.sum_congr rfl fun c _ => by rw [GaussianFoundations.exc_inf_pow_eq_rk_mul ⟨T, E.on, o c⟩ ⟨T, E.on, o' c⟩]
  rw [gen, gen, ← e]
  linarith [GaussianFoundations.excess_triangle₄ (sat E.F) (E.tgt P) (E.tgt Q)]

theorem gen_map {τ : Aut L} (o : On Tᶜ (Aut.graph τ)) (P : κ → L.Sub Unit) : E.gen (fun c => τ • P c) = E.gen P := by
  have a : Aut.emb τ (sat E.F) = sat E.F := Aut.emb_eq_self (GaussianFoundations.Indep.symm ⟨T, GaussianFoundations.Sheaf.Lies.on_sat E.lies, o⟩)
  have b : Aut.emb τ E.J = E.J := Aut.emb_eq_self (GaussianFoundations.Indep.symm ⟨T, E.on, o⟩)
  have e : Aut.emb τ (E.tgt P) = E.tgt fun c => τ • P c := by
    rw [tgt, tgt, GaussianFoundations.Lax.map_pi]
    exact congrArg _ (funext fun c => by rw [GaussianFoundations.Hom.map_inf, GaussianFoundations.Lax.map_pow, b, Aut.emb_unit])
  rw [gen, gen, ← e, ← (Aut.emb τ).excess_hom_eq (sat E.F) (E.tgt P), a]

variable [Places L]

def loc (v : L.Place) (a : ℝ) (P : κ → L.Sub Unit) : ℝ := E.r - exc (imAt v a E.F) (redAt v a (E.tgt P))

theorem redAt_tgt (v : L.Place) (a : ℝ) (o : ∀ c, On Tᶜ (P c)) :
    redAt v a (E.tgt P) = .pi fun c => redAt v a E.J ⊓ (redAt v a (P c)).pow μ := by
  rw [tgt, GaussianFoundations.Lax.map_pi]
  exact congrArg _ (funext fun c => GaussianFoundations.Motives.redAt_inf_pow ⟨T, E.on, o c⟩)

theorem gen_le_loc (v : L.Place) (a : ℝ) (P) : E.gen P ≤ E.loc v a P :=
  sub_le_sub_left ((GaussianFoundations.excess_mono₃ (GaussianFoundations.Motives.imAt_le_redAt le_rfl) le_rfl).trans ((redAt v a).excess_spec_le ..)) _

theorem loc_mem (v : L.Place) (a : ℝ) (P) : E.loc v a P ∈ Set.Icc 0 E.r :=
  ⟨sub_nonneg.2 ((GaussianFoundations.excess_le_rk₂ ..).trans ((GaussianFoundations.rk_mono (GaussianFoundations.Motives.imAt_le_redAt le_rfl)).trans (((redAt v a).rk_eq _).trans_le E.rk_le))),
    sub_le_self _ (GaussianFoundations.exc_nonneg ..)⟩

theorem cost_bounds_loc_sub_gen (o : ∀ c, On Tᶜ (P c)) (b : ∀ c, Bdl (P c)) : HasTotalLengthLeCost (E.cost P) fun v a => E.loc v a P - E.gen P := by
  have t := E.bundle_tgt b
  refine (GaussianFoundations.Motives.cost_lengthBound_sat_sub_imAt (E.F ⊔ sheaf (E.tgt P))).mono ?_ fun v _ a _ => le_of_eq ?_
  · have := GaussianFoundations.Sheaf.height_sup_le E.F (sheaf (E.tgt P))
    rw [GaussianFoundations.Sheaf.height_sheaf t, E.ht_tgt o b] at this
    exact (sub_le_self _ (GaussianFoundations.ht_nonneg (GaussianFoundations.Sheaf.isBundle_sat _))).trans this
  · rw [GaussianFoundations.Motives.imAt_sup, GaussianFoundations.Motives.imAt_sheaf v a t, GaussianFoundations.Hom.map_sup, GaussianFoundations.Sheaf.sat_sheaf t, loc, gen, exc, exc,
      (redAt v a).rk_eq]
    ring

end Eqns

open GaussianFoundations.Motives (HasOrder)
open GaussianFoundations.Integers (PrimePlace placesOver)
open GaussianFoundations.Places (lenTo order)
variable [Places L] {Z : ModelOverPrimes.Zones L} {S : ModelOverPrimes.Sites Z.D}

theorem weighted_le {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {H s δ : ℝ} {φ : L.Place → ℝ → ℝ} (h : HasTotalLengthLeCost H φ) (w : Weight) (hs : 0 < s) (hδ : 0 < δ)
    {bad : Set 𝒲.Place} (k : ∀ ω ∈ bad, 0 < w.d (𝒲.pri ω) → δ < φ (I.site ω).v (s * w.d (𝒲.pri ω) * (I.site ω).ord)) :
    𝒲.weighted w bad ≤ .ofReal (H / (s * δ)) := by
  obtain ⟨l, i, z, b, h⟩ := h.exists_loss Z.D
  have q := mul_pos hs hδ
  let g : PrimePlace L → ℝ := fun ω => (i ω.1).1.mk (l ω.1) ω.2 / (s * δ)
  have mg : Measurable g := measurable_from_prod_countable_right fun r => (i r).1.measurable_mk.div_const _
  have π := ModelOverPrimes.Site.measurePreserving_x.comp I.law_site
  have md : Measurable fun ω => w.d (𝒲.pri ω) := by
    simp only [I.prime_site]
    exact w.simple.loc.measurable.comp (ModelOverPrimes.Site.measurePreserving_underlyingPrime.measurable.comp I.law_site.measurable)
  have a : ∀ᵐ ω ∂ModelOverPrimes.allPlaces Z.D, 0 ≤ g ω ∧ ∀ Δ > 0, Δ * φ ω.2 (Δ * Z.D.ord ω.1 ω.2) / (s * δ) ≤ g ω := (ModelOverPrimes.ae_allPlaces _).2 fun r => by
    filter_upwards [z r, h r, (i r).1.ae_eq_mk] with v z h e
    exact ⟨div_nonneg (e ▸ z) q.le, fun Δ p => div_le_div_of_nonneg_right (e ▸ h Δ p) q.le⟩
  have mB : MeasurableSet {ω | w.d (𝒲.pri ω) ≤ g (I.site ω).x} := measurableSet_le md (mg.comp π.measurable)
  have c : bad ≤ᵐ[volume] {ω | w.d (𝒲.pri ω) ≤ g (I.site ω).x} := by
    filter_upwards [π.quasiMeasurePreserving.ae a] with ω a m
    obtain e | p := (w.nonneg (𝒲.pri ω)).eq_or_lt
    · exact e.ge.trans a.1
    · refine le_trans ((le_div_iff₀ q).2 ?_) (a.2 _ (mul_pos hs p))
      exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (k ω m p).le (mul_pos hs p).le)
  calc 𝒲.weighted w bad ≤ 𝒲.weighted w {ω | w.d (𝒲.pri ω) ≤ g (I.site ω).x} := measure_mono_ae ((withDensity_absolutelyContinuous ..).ae_le c)
    _ ≤ ∫⁻ ω, .ofReal (g (I.site ω).x) :=
      (withDensity_apply _ mB).trans_le ((setLIntegral_mono' mB fun _ m => ENNReal.ofReal_le_ofReal m).trans (setLIntegral_le_lintegral ..))
    _ = ∑' r, .ofReal ((∫ v, l r v ∂placesOver Z.D r) / (s * δ)) := by
      refine (π.lintegral_comp mg.ennreal_ofReal).trans ((ModelOverPrimes.lintegral_allPlaces ..).trans (tsum_congr fun r => ?_))
      rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((i r).div_const _) ((z r).mono fun v z => div_nonneg z q.le)]
      exact lintegral_congr_ae ((i r).1.ae_eq_mk.mono fun v e => congrArg (fun x => ENNReal.ofReal (x / (s * δ))) e.symm)
    _ ≤ _ := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun T => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => div_nonneg (integral_nonneg_of_ae (z r)) q.le, ← Finset.sum_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (b T) q.le)

theorem lintegral_div_ord (D : GaussianFoundations.PrimeDivisors L Nat.Primes) {g : L.Place → ℝ} (m : Measurable g)
    (z : ∀ᵐ v, (∀ r, HasOrder v (D.div r) 0) → g v = 0) :
    ∫⁻ ω, .ofReal (g ω.2 / D.ord ω.1 ω.2) ∂ModelOverPrimes.allPlaces D = ∫⁻ v, .ofReal (g v) := by
  have o (r) : Measurable fun v => ENNReal.ofReal (D.ord r v) := (Places.measurable_order _).ennreal_ofReal
  have k (r) : Measurable fun v => ENNReal.ofReal (g v / D.ord r v) := (m.div (Places.measurable_order _)).ennreal_ofReal
  rw [ModelOverPrimes.lintegral_allPlaces]
  refine (tsum_congr fun r => lintegral_withDensity_eq_lintegral_mul _ (o r) (k r)).trans
    ((lintegral_tsum fun r => ((o r).mul (k r)).aemeasurable).symm.trans (lintegral_congr_ae ?_))
  filter_upwards [z, ae_all_iff.2 fun p => GaussianFoundations.Motives.ae_hasOrder (D.div_nonneg p)] with v z o
  simp only [Pi.mul_apply]
  by_cases! e : ∃ p, D.ord p v ≠ 0
  · obtain ⟨p, n⟩ := e
    rw [tsum_eq_single p fun q k => ?_, ← ENNReal.ofReal_mul (o p).nonneg, mul_div_cancel₀ _ n]
    rw [show D.ord q v = 0 from (o q).unique (GaussianFoundations.Motives.LiesOver.other ⟨(o p).nonneg.lt_of_ne' n, o p⟩ k), ENNReal.ofReal_zero, zero_mul]
  · simp [z fun r => (o r).congr (e r)]

theorem order_eq_zero {f : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) {v : L.Place} {t : ℝ} (o : HasOrder v (Z.div f) t)
    (z : ∀ r, HasOrder v (Z.D.div r) 0) : t = 0 := by
  obtain ⟨T, hT⟩ := h.supp
  obtain ⟨c, hc⟩ := (h.loc.finite_image T).bddAbove
  let u (T : Finset ℕ) (x : AlgebraicPrime) : ℝ := if x.p ∈ T then max c 0 else 0
  have s (T) : AlgebraicPrime.Simple (u T) := ⟨AlgebraicPrime.locConst_p fun n => if n ∈ T then max c 0 else 0, T, fun _ n => ite_eq_right n⟩
  have zero : HasOrder v (Z.div 0) 0 := Z.div_zero ▸ HasOrder.zero v
  have one (p : ℕ) : HasOrder v (Z.div (u {p})) 0 := by
    by_cases a : p = 0 ∨ p.Prime
    · have e : u {p} = max c 0 • ModelOverPrimes.oneOver (ModelOverPrimes.natOf (ModelOverPrimes.rationalPrimeOfIndex p)) := by
        ext x
        by_cases b : x.p = p <;> simp [u, ModelOverPrimes.oneOver, ModelOverPrimes.natOf_rpOf_of_prime a, b]
      rw [e, Z.div_smul _ (ModelOverPrimes.simple_over _)]
      exact ((z _).smul (le_max_right c 0)).congr (mul_zero _)
    · rwa [show u {p} = 0 from funext fun x => ite_eq_right fun m => a ((show x.p = p from Finset.mem_singleton.1 m) ▸ x.zero_or_prime)]
  have all (T : Finset ℕ) : HasOrder v (Z.div (u T)) 0 := by
    induction T using Finset.induction with
    | empty => exact zero
    | insert p T n ih =>
      have e : u (insert p T) = u {p} + u T := by
        ext x
        by_cases b : x.p = p <;> simp [u, b, n]
      rw [e, Z.div_add (s _) (s _)]
      exact ((one p).add ih).congr (add_zero _)
  refine (o.le (all T) (Z.div_mono h (s T) fun x => ?_)).antisymm o.nonneg
  by_cases m : x.p ∈ T
  · exact ((hc ⟨x, m, rfl⟩).trans (le_max_left c 0)).trans_eq (ite_eq_left m).symm
  · exact ((hT x m).trans (ite_eq_right m).symm).le

theorem lintegral_excess_eq_length (S : ModelOverPrimes.Sites Z.D) {ι : Type} [Finite ι] {f : AlgebraicPrime → ℝ} (h : AlgebraicPrime.Simple f) (n : 0 ≤ f) (F : L.Sheaf ι) {G : L.Sheaf ι}
    (l : (ideal (Z.div f)).pow ι ≤ G) :
    (Measurable fun ω : ModelOverPrimes.Site S => f ω.pri * exc (imAt ω.v (f ω.pri * ω.ord) F) (imAt ω.v (f ω.pri * ω.ord) G)) ∧
      ∫⁻ ω : ModelOverPrimes.Site S, .ofReal (f ω.pri * exc (imAt ω.v (f ω.pri * ω.ord) F) (imAt ω.v (f ω.pri * ω.ord) G)) =
        .ofReal (GaussianFoundations.Sheaf.len F G) := by
  have e (ω : ModelOverPrimes.Site S) : f ω.pri * exc (imAt ω.v (f ω.pri * ω.ord) F) (imAt ω.v (f ω.pri * ω.ord) G) =
      (lenTo (F ⊔ G) ω.v (f ω.pri * ω.ord) - lenTo G ω.v (f ω.pri * ω.ord)) / ω.ord := by
    obtain z | p := (show 0 ≤ f ω.pri from n _).eq_or_lt
    · rw [mul_eq_zero_of_left z.symm, mul_eq_zero_of_left z.symm, Places.lenTo_zero, Places.lenTo_zero, sub_self, zero_div]
    · have q := mul_pos p ω.ord_pos
      rw [← ω.regular.rk_imAt q, ← ω.regular.rk_imAt q, GaussianFoundations.Motives.imAt_sup, exc, eq_div_iff ω.ord_pos.ne']
      ring
  simp only [e]
  have mv : Measurable (ModelOverPrimes.Site.v : ModelOverPrimes.Site S → _) := measurable_snd.comp ModelOverPrimes.Site.measurableEmbedding_x.measurable
  have ma : Measurable fun ω : ModelOverPrimes.Site S => f ω.pri * ω.ord :=
    (h.loc.measurable.comp ModelOverPrimes.Site.measurePreserving_underlyingPrime.measurable).mul ModelOverPrimes.Site.measurable_ord
  refine ⟨((mv.lenTo ma).sub (mv.lenTo ma)).div ModelOverPrimes.Site.measurable_ord, ?_⟩
  have V := Z.div_nonneg h n
  have o := GaussianFoundations.Motives.ae_hasOrder V
  have i (F : L.Sheaf ι) := Places.integrable_lenTo F (Places.integrable_order (Z.div f))
  have j (F : L.Sheaf ι) : ∫ v, lenTo F v (order (Z.div f) v) = _ := Places.lenMod_order V F
  let g (v : L.Place) : ℝ := lenTo (F ⊔ G) v (order (Z.div f) v) - lenTo G v (order (Z.div f) v)
  have mg : Measurable g := (measurable_id.lenTo (Places.measurable_order _)).sub (measurable_id.lenTo (Places.measurable_order _))
  calc _ = ∫⁻ ω : ModelOverPrimes.Site S, .ofReal (g ω.x.2 / Z.D.ord ω.x.1 ω.x.2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ModelOverPrimes.Site.measurePreserving_x.quasiMeasurePreserving.ae (p := fun ω => HasOrder ω.2 (Z.div f) (order (Z.div f) ω.2))
          ((ModelOverPrimes.ae_allPlaces _).2 fun r => (GaussianFoundations.Integers.placesOver_ac Z.D r).ae_le o)] with ω a
        rw [(ω.hasOrder_div h n).unique a]
    _ = ∫⁻ v, .ofReal (g v) := (ModelOverPrimes.Site.lintegral_x fun ω => .ofReal (g ω.2 / Z.D.ord ω.1 ω.2)).trans
        (lintegral_div_ord _ mg (o.mono fun v a z => by simp only [g, order_eq_zero h a z, Places.lenTo_zero, sub_self]))
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f := g) ((i _).sub (i _)) (.of_forall fun v => sub_nonneg.2 (Places.lenTo_mono le_sup_right v le_rfl)),
          integral_sub (i _) (i _), j, j, GaussianFoundations.Sheaf.len_sup_eq, sup_eq_left.2 l, add_sub_cancel_right]

end ShtukaTheory.Theta.Mx
