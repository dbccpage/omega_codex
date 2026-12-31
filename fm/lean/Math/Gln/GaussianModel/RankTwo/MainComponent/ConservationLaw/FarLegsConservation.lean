import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RandomGrid
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {Λ : Levels W}
  (d : Disjoint P.low.sites Λ.sites) {π : ∀ i, LocalRingAtPrime (F.p i)} {A : F.Pt → F.K.Sub Unit} [HasLim A] {φ : F.K.Map Unit Unit} {σ a b : ℝ}

theorem conservation (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (basis : Function.Bijective φ)
    (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) (up : φ.act (ball 0) ≤ ball 0) (down : ball 0 ≲ φ.act (ball 0)) (hσ : 0 < σ) (ha : 0 ≤ a)
    (rank : Tendsto (rk <| A ·) F.typicalPt (𝓝 (1 - σ))) (column : ColumnBound Λ A ⊤ σ a) (row : F.Algebraic F.typicalPt A (σ * b))
    (row' : F.Algebraic F.typicalPt (φ.preimage <| A ·) (σ * b)) (μ : Type) [Finite μ] [Nonempty μ] {w : ℝ} (hw : 0 ≤ w) (r : ℕ) :
    ∃ i₀ : ℕ, ∀ D ≥ i₀, ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M], i₀ ≤ M → ∀ᶠ u : ℕ in atTop, ∀ (κ : Type) [Finite κ] (i : ℝ) (n),
      n ≤ r * u → 2 * D ≤ Nat.card κ → i₀ ≤ i → i ≤ Nat.card κ →
      (M * F.lattice fun l => F.slope.pow n fun y => F.slope.pow (D * q) fun x =>
        letI G := mesh M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) l y x
        G.rank μ (G.window κ μ i) (w / M) univ) ≤ σ * Nat.card μ * (w + a + 2 * b + 15 * Nat.card μ) := by
  have pm := Nat.card_pos (α := μ); have one : (1 : ℝ) ≤ Nat.card μ := mod_cast pm
  have off' (z : _) : On (P.low.sites ∪ Λ.sites)ᶜ (φ.preimage (A z)) := Class.HasMap.preimage o (off z)
  have rank' := rank.congr fun z => (rk_preimage basis (A z)).symm
  replace down := down.submodulePreimage_mono φ; rw [preact_act, φ.injective_iff.1 basis.1, Lax.map_bot, sup_bot_eq] at down; rw [act_le_iff] at up
  have big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
  obtain ⟨t, depth⟩ := id down; obtain ⟨k, hk, lk⟩ := ((eventually_gt_atTop 0).and (big t)).exists
  obtain ⟨Θ, large, hΘ, lΘ⟩ := ((eventually_suffices (a := a / Nat.card μ + 3) (by positivity) (b / Nat.card μ + 2) (w / Nat.card μ) k r).and
    ((eventually_gt_atTop 0).and (big (2 * a + 4)))).exists
  let Θ' : ℝ := Θ * Nat.card μ + 1; let V := σ * ((Θ' + 1) ^ 2 / 2 + a * (Θ' + 1)) + σ
  have column := column Θ' (by positivity) σ hσ
  obtain ⟨i₀, h⟩ := eventually_atTop.1 (column.and (big (2 * Θ' + w + 2 * k * Nat.card μ + Nat.card μ + r)))
  have pΘ : 0 ≤ (Θ * Nat.card μ : ℝ) := by positivity
  have pk : 0 ≤ (k * Nat.card μ : ℝ) := by positivity
  have pr := r.cast_nonneg (α := ℝ); have pV : 0 < V := by positivity
  refine ⟨i₀, fun D hD => ?_⟩; replace hD := (h D hD).2; unfold Θ' at hD
  have small : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [small.eventually ((Iic D).eventually_all.2 fun j _ => (count_of_tendsto P d prime off row rank D j.cast_nonneg hσ).and
    (count_of_tendsto P d prime off' row' rank' D j.cast_nonneg hσ)), big (2 * (1 + σ / V)), eventually_gt_atTop 0] with q count lq pq M _ hM
  have lM := (h M hM).2; unfold Θ' at lM; have pM := NeZero.pos M
  filter_upwards [(tendsto_atTop_mono (fun u => Nat.le_mul_of_pos_left u pM) tendsto_id).eventually (h M hM).1,
    (small.mono_right nhdsWithin_le_nhds).eventually_lt_const (by positivity : 0 < σ / V / q), eventually_gt_atTop 0] with u column lu pu κ _ i n few fit late early
  replace late := (h i₀ le_rfl).2.trans_le late; unfold Θ' at late
  have fit : (2 * D : ℝ) ≤ Nat.card κ := mod_cast fit
  have : NeZero (D * q) := .of_pos (Nat.mul_pos (Nat.cast_pos.1 (by linarith : (0 : ℝ) < D)) pq)
  have : Avoids (plane M P d).all (φ.submodulePreimage (ball 0)) := ⟨Lies.lies_submodulePreimage (by sites) o⟩
  have : Bounded (φ.submodulePreimage (ball 0)) := ⟨down⟩
  have : Full (φ.submodulePreimage (ball 0)) := ⟨0, by simpa using up⟩
  have le : n ≤ M * u := few.trans <| Nat.mul_le_mul_right _ (Nat.cast_le.1 (by linarith : (r : ℝ) ≤ M))
  have mass : (D * q : ℕ) * (q : ℝ)⁻¹ = D := by push_cast; field_simp
  have good := ae_good M P d (M * u) (M * u) (D * q) prime off' (by positivity : 0 < (q : ℝ)⁻¹)
  have key := Mesh.mean_rank_le (κ := κ) (μ := μ) (i := i) (δ := Nat.card μ) (s := Nat.card μ * u) (q := Nat.card μ * q) (S := univ.map (Fin.castLEEmb le)) (σ := σ) (drawMean F)
    (drawn M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) (M * u) (D * q)) (φ.submodulePreimage (ball 0)) large
  have points (σ') (l : σ' < σ) := good.and (ae_points (M * u) (D * q) (rank'.eventually_le_const (sub_lt_sub_left l 1)))
  replace key := key points hσ (by positivity) hk hΘ (by rw [plane_unit, mul_one]) up
  replace key := key ((twist_le_twist (lk.le.trans (le_mul_of_one_le_right k.cast_nonneg one)) le_rfl).trans depth) (by push_cast; field_simp) (by push_cast; field_simp)
  replace key := key (by rify; field_simp; linarith) (by field_simp; linarith) (by rw [Fintype.card_fin]; rify; field_simp; linarith) (by rw [Fintype.card_fin, mass]; linarith)
  replace key := key (forall_mem_map.2 fun x _ => (x.2.trans_le few).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pm))) (by field_simp; linarith) early
  rw [div_mul_cancel₀ w (by positivity)] at key; simp only [← rank_drawn] at key
  rw [← draw_apply]; refine (key (fun Y m x i z l => ?_) fun c => ?_).trans_eq (by field_simp; ring)
  · have c := Nat.ceil_le.2 (l.trans (by field_simp; linarith : _ ≤ (D : ℝ)))
    have f : (D + ⌈i⌉₊ : ℝ) ≤ Nat.card κ := by grw [c]; linarith
    refine ((drawMean F).mono (g := fun ω => ((drawn M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) (M * u) (D * q) ω).disc x).count κ Y ⌈i⌉₊)
      fun ω => Disc.count_mono _ _ (Nat.le_ceil i)).trans (le_trans (b := σ * ⌈i⌉₊ + σ * b + σ) ?_ (by grw [Nat.ceil_lt_add_one z]; field_simp; linarith))
    obtain rfl | rfl := m
    exacts [(count _ (mem_Iic.2 c)).2 _ _ _ _ _ _ mass.le f, by
      simp only [count_drawn M P d _ _ π A basis o]; exact (count _ (mem_Iic.2 c)).1 M (M * u) _ _ κ x mass.le f]
  have ε : 2 * ((1 + σ / V) / q) ≤ 1 := by rw [← mul_div_assoc, div_le_one (by positivity)]; exact lq.le
  rw [← Weight.const_mul]; refine ((drawMean F).mono_ae (good.mono fun ω g => columnLen_le M P d _ (ε' := (1 + σ / V) / q) (Θ := Θ') basis o ω.1.1 (ω.rows _) (ω.cols _) c
    (by rw [Nat.cast_mul, div_mul_cancel_left₀ (by positivity), add_div, one_div]; linarith) (by linarith) (by positivity) (by unfold Θ'; linarith) (by unfold Θ'; linarith))
    (by fun_prop) ((Bdd.const _).mul ((Bdd.const _).mul (bdd_lenAt (inf_le_of_right_le (lat_le_ball _)) (by positivity) _)))).trans ?_
  rw [Weight.const_mul, draw_apply fun l y x => columnLen F Λ M A ⊤ Θ' 1 (steps Θ' 1) l y (x c)]; simp only [Weight.pow_eval]
  refine (mul_le_mul_of_nonneg_left (c := V) column (by positivity : 0 ≤ (1 + σ / V) / q)).trans ?_
  field_simp; unfold V Θ'; field_simp
  nlinarith [mul_nonneg pΘ (sub_nonneg.2 one), mul_nonneg Θ.cast_nonneg (sub_nonneg.2 one)]

end RankTwoForms.Component.JetRanks
