import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Frames

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise

variable {F E ι : Type} [VField F] [VField E] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {s s' : ℝ} {n : ℕ}

namespace SeriesOrder
variable {a b : 𝒪 F}

theorem dvd_of_within (w : Within s' s (a : F)) (l : s ≤ v (b : F)) : a ∣ b := 𝒪.coe_divides.1 (w.divides l)

variable (F) in
theorem exists_pure [Nominal γ] (p : 0 ≤ s) (l : s < s') (z : γ) : ∃ a : 𝒪 F, a ⫫ z ∧ Within s s' (a : F) :=
  let ⟨a, w⟩ := Levels.exists_near F p l
  let ⟨g, h⟩ := exists_apart_copy a z
  ⟨_, h, w.smul g⟩

theorem exists_row_apart (h : a ⫫ z) (k : b ⫫ z) : ∃ d, d ⫫ z ∧ img a ⊔ img b = img d := by
  obtain ⟨d, -, e⟩ := Levels.exists_row a b
  obtain ⟨g, p, q⟩ := exists_img_apart (e ▸ RIdeal.sup_apart (img_apart h) (img_apart k))
  exact ⟨_, q, e.trans p.symm⟩

theorem within_of_dvd (d : a ∣ b) (w : Within s' s (b : F)) : Within 0 s (a : F) :=
  within_iff_rks.2 ⟨a.2, (rks_le_one ..).antisymm (w.rks_eq_one le_rfl ▸ (𝒪.coe_divides.2 d).rks_le s)⟩

theorem exists_split (h : a ⫫ z) (s : ℝ) : ∃ (x y : 𝒪 F) (c : Const F), (x, y, c) ⫫ z ∧ ‖c‖ = rks s (a : F) ∧ s ≤ v ((a - x * 𝒪.ofConst F c * y : 𝒪 F) : F) := by
  suffices ∃ (x y : 𝒪 F) (c : Const F), ‖c‖ = rks s (a : F) ∧ s ≤ v ((a - x * 𝒪.ofConst F c * y : 𝒪 F) : F) by
    obtain ⟨x, y, c, r, l⟩ := this
    obtain ⟨g, e, k⟩ := h.exists_copy (x, y, c)
    refine ⟨g • x, g • y, g • c, k, by simpa, ?_⟩
    rwa [← v_smul g, ← 𝒪.coe_smul, smul_sub, e, smul_mul', smul_mul', ← map_smul] at l
  obtain ⟨b, l, -, r⟩ := exists_le_v_rank s (a : F)
  obtain p | p := lt_or_ge s 0
  · exact ⟨0, 0, 0, by simp [rks_eq_zero_of_le (r := 0) a.v_nonneg p], Levels.le_v_int p.le _⟩
  lift b to 𝒪 F using le_v_of_le l p
  obtain ⟨e, i, q, m⟩ := Bezout.exists_support (a - b)
  obtain ⟨c, j, o⟩ := exists_idempotent (Const F) (rks_nonneg s (a : F)) (rks_le_one ..)
  obtain ⟨_, ⟨u, rfl⟩, w⟩ := Bezout.exists_conj i (f := 𝒪.ofConst F c) (by rw [← map_mul, j]) (by rw [q]; simp [r, o])
  exact ⟨u, ↑u⁻¹ * (a - b), c, o, by rwa [← w, mul_assoc, Units.mul_inv_cancel_left, m, sub_sub_cancel]⟩

end SeriesOrder
open SeriesOrder

theorem deep_anti : Antitone (deep : ℝ → RIdeal (MvPowerSeries ι (𝒪 E))) := fun _ _ l _ h m => le_v_of_le (h m) l
theorem deep_of_nonpos (h : s ≤ 0) : (deep s : RIdeal (MvPowerSeries ι (𝒪 E))) = ⊤ := top_unique fun _ _ _ => Levels.le_v_int h _

theorem mul_mem_deep {f g : MvPowerSeries ι (𝒪 E)} (h : f ∈ deep s) (k : g ∈ deep s') : f * g ∈ deep (s + s') := fun m => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact (Levels.atLeast E _).sum_mem fun _ _ => le_v_mul (h _) (k _)

theorem deep_le_img {w : 𝒪 E} (h : Within s' s (w : E)) : deep s ≤ img (MvPowerSeries.C w : MvPowerSeries ι (𝒪 E)) := fun f k => by
  choose g e using fun m => dvd_of_within h (k m)
  exact mem_img.2 ⟨g, MvPowerSeries.ext fun m => (e m).trans (MvPowerSeries.coeff_C_mul m g w).symm⟩

theorem LevelClosed.le {I J : RIdeal (MvPowerSeries ι (𝒪 E))} (h : LevelClosed J) (k : SLen I J = 0) : I ≤ J :=
  h I fun _ _ => nonpos_iff_eq_zero.1 (k ▸ Gauge.anti_right _ (le_sup_left.trans le_sup_left))

namespace SeriesSpace

variable (T : SeriesSpace F) {a b : 𝒪 F}

theorem rk_top_row (h : a ⫫ T.frame) (k : b ⫫ T.frame) (w : Within s' s (b : F)) : SRk ⊤ (img (T.act a) ⊔ img (T.act b)) = Len ⊤ (img a ⊔ img b) := by
  obtain ⟨d, p, e⟩ := exists_row_apart h k
  rw [← RIdeal.push_img, ← RIdeal.push_img, ← RIdeal.push_sup, e, RIdeal.push_img, Len_top_img,
    T.rk_eq p ⟨s, within_of_dvd (img_le_img.1 (e ▸ le_sup_right)) w⟩]

theorem rk_img (h : a ⫫ T.frame) (k : b ⫫ T.frame) (w : Within 0 s (b : F)) : SRk (img (T.act a)) (img (T.act b)) = Len (img a) (img b) := by
  have p := SRk.add_of_le le_top (le_sup_right : _ ≤ img (T.act a) ⊔ img (T.act b))
  have q := Len.add_of_le le_top (le_sup_right : _ ≤ img a ⊔ img b)
  rw [Len_top_img, Gauge.sup_self] at q
  rw [T.rk_top_row h k w, T.rk_eq k ⟨s, w⟩, ← q, Gauge.sup_self] at p
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_self_add.trans_eq q).trans w.len_le))).1 p

theorem act_eq_zero (h : a ⫫ T.frame) : T.act a = 0 ↔ a = 0 := by
  refine ⟨fun e => 𝒪.ext (eq_zero_of_forall_le_v fun s => ?_), fun e => by simp [e]⟩
  obtain ⟨b, k, w⟩ := exists_pure F (le_max_right s 0) (lt_add_one _) T.frame
  have := closed_of_fg (Submodule.fg_span_singleton b) ((T.rk_img h k (within_of_dvd dvd_rfl w)).symm.trans (by simp [e]))
  exact (le_v_of_le w.le (le_max_left ..)).trans (𝒪.coe_divides.2 (img_le_img.1 this)).v_le

theorem exists_cofinal : ∃ M > 0, ∀ (a : 𝒪 F) (n : ℕ), a ⫫ T.frame →
    ((M * n : ℝ) ≤ v (a : F) → X ^ n ∣ T.act a) ∧ (Within 0 (n / M - 1) (a : F) → T.act a ∣ X ^ n) := by
  obtain ⟨ξ, s, s', m, -, p, w, ⟨f, e⟩, g, d⟩ := T.cofinal
  obtain ⟨s, p, l, w⟩ : ∃ s > 0, s ≤ 1 ∧ Within s s' (ξ : F) := ⟨min s 1, by positivity, min_le_right .., w.mono (min_le_left ..) le_rfl⟩
  have pow (j : ℕ) : T.act ξ ^ j ∣ X ^ (j * m) := by
    induction j with
    | zero => simp
    | succ j i =>
      obtain ⟨h, i⟩ := i
      exact ⟨g * h, by rw [Nat.succ_mul, pow_add, i, mul_assoc, (PowerSeries.commute_X_pow h m).eq, d]; simp only [pow_succ, mul_assoc]⟩
  have map (j : ℕ) : T.act (ξ ^ j) = T.act ξ ^ j := map_pow T.act.toRingHom ξ j
  obtain ⟨M, u, t⟩ := exists_ge_ge (m * s') ((m + 1) / s)
  have o : 0 < M := lt_of_lt_of_le (by positivity) t
  refine ⟨M, o, fun a n _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine .trans ?_ (map_dvd T.act (dvd_of_within (a := ξ ^ (m * n)) (w.pow (m * n)) (le_v_of_le h (by push_cast; nlinarith [n.cast_nonneg (α := ℝ)]))))
    rw [map, pow_mul, e, (PowerSeries.commute_X f).symm.mul_pow]; exact dvd_mul_right ..
  · refine (map_dvd T.act (dvd_of_within (b := ξ ^ (n / (m + 1))) h (le_v_of_le (w.pow _).le ?_))).trans
      (map _ ▸ (pow _).trans (pow_dvd_pow _ ((Nat.mul_le_mul_left _ m.le_succ).trans (Nat.div_mul_le_self ..))))
    have q : (n : ℝ) ≤ (m + 1) * ((n / (m + 1) : ℕ) + 1) := mod_cast (Nat.lt_mul_div_succ n m.succ_pos).le
    generalize n / (m + 1) = j at *
    have : n / M ≤ s * (j + 1) := by rw [div_le_iff₀ ‹_›] at t ⊢; nlinarith [j.cast_nonneg (α := ℝ)]
    linarith

theorem act_dvd_X_pow (h : a ⫫ T.frame) (w : Within 0 s (a : F)) : ∃ n : ℕ, T.act a ∣ X ^ n := by
  obtain ⟨M, p, k⟩ := T.exists_cofinal
  obtain ⟨n, l⟩ := exists_nat_ge ((s + 1) * M)
  exact ⟨n, (k a n h).2 (w.mono le_rfl (by rwa [le_sub_iff_add_le, le_div_iff₀ p]))⟩

theorem act_regular (h : a ⫫ T.frame) (w : Within 0 s (a : F)) {f} : T.act a * f = 0 → f = 0 :=
  let ⟨_, d⟩ := T.act_dvd_X_pow h w
  let ⟨_, _, _, k⟩ := exists_division (z := ()) d apart_unit
  k.regular

theorem continuousOn_act (n) : ContinuousOn (fun a => coeff n (T.act a)) {a | a ⫫ T.frame} := by
  obtain ⟨M, -, k⟩ := T.exists_cofinal
  have le {a : 𝒪 F} (h : a ⫫ T.frame) : ‖coeff n (T.act a)‖ ≤ (n + 1) * rks (M * (n + 1 : ℕ)) (a : F) := by
    obtain ⟨x, y, c, p, r, l⟩ := exists_split h (M * (n + 1 : ℕ))
    simp only [prod_apart] at p
    obtain ⟨_, _, p⟩ := p
    have := PowerSeries.X_pow_dvd_iff.1 ((k _ _ (by apart)).1 l) n n.lt_succ_self
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [this, map_mul T.act, map_mul T.act, T.const p, PowerSeries.coeff_mul, ← r]
    exact (norm_sum_le_of_le _ (n := fun _ => ‖c‖) fun _ _ => by simpa using rank_mul_le_mid ..).trans (by simp)
  refine fun a h => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun b k => by simpa only [map_sub] using le (sub_apart k h)) (.mono_left ?_ nhdsWithin_le_nhds))
  exact Continuous.tendsto' (continuous_const.mul ((𝒪.continuous_rks _).comp (continuous_sub_right a))) _ _ (by simp)

end SeriesSpace
end QuaternionForms
