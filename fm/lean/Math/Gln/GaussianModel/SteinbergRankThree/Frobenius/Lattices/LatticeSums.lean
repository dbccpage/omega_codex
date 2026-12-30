import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ReductionCriterion

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

theorem exists_moved : ∃ (X : η.Metric) (g : x.unif.group), (g • X).weight ≠ x.unif.scale g * X.weight := by
  obtain ⟨φ, g, N, A, Y, e, good, a, y, ne⟩ := η.moved
  contrapose! ne
  set s := x.unif.special g.1 g.2
  have o : x.order s = 0 := x.order_eq ((Units.ext g.2).trans (zpow_zero x.ϖ).symm)
  have o' : x.order s⁻¹ = 0 := by simpa [o] using (Prime.order_mul s s⁻¹).symm
  obtain rfl : x.pair s = φ := Subtype.ext (by rw [x.val_pair, e, o, zpow_zero]; rfl)
  have y' : η.incl Y ≤ η.incl (η.old N) := by gcongr
  have lim {A} (a : A ≤ 𝓕.const N) : Tendsto (fun t => len (lat (η.incl (η.old N))) (lat (η.incl Y) ⊔ twist t (lat (η.incl (η.old N))) ⊔ sub (η.emb A)) / t) (𝓝[>] 0)
      (𝓝 (rk N - rk A - exc (red (η.incl Y)) (red (η.emb A)))) := by
    convert tendsto_gens (lat (η.incl (η.old N))) (lat (η.incl Y) ⊔ sub (η.emb A)) using 2
    · rw [sup_right_comm]
    · rw [gens_lat, inf_eq_left.2 (sup_le (by simpa) (by simpa [← η.emb_const])), fib_sup (lat_le_ball _)]; simp [exc, fib_sub]
  have n : 𝓕.act (x.pair s) (𝓕.const N) = 𝓕.const N := by rw [𝓕.act_const, e, Action.one_apply]
  suffices h : _ by simpa using tendsto_nhds_unique_of_eventuallyEq (lim (A := 𝓕.act (x.pair s) A) (by grw [a, n])) (lim a) h
  filter_upwards [self_mem_nhdsWithin] with t (p : 0 < t)
  have weight {X : η.Metric} {A} (h : X.IsRepresentedBy₃ N A (lat Y ⊔ twist t (lat (η.old N)))) :
      len (lat (η.incl (η.old N))) (lat (η.incl Y) ⊔ twist t (lat (η.incl (η.old N))) ⊔ sub (η.emb A)) = X.weight * X.rank := by
    rw [h.weight_eq_vol, div_mul_cancel₀ _ X.rank_pos.ne', vol_of_ge (sup_le_sup_right (by simpa [y] using twist_le _ p.le) _), len_sup_of_le (le_sup_right (b := sub (η.emb A)))]; simp
  obtain ⟨X, h⟩ := Metric.exists_of (Λ := lat Y ⊔ twist t (lat (η.old N))) good (by within [lat_mono y])
  have c (V : η.L.Mod Unit) : η.conj s⁻¹ V = V := by
    obtain ⟨R, rfl⟩ := exists_image V
    rw [conj, IsScalingEmbedding.mod_relImage, o']; simp
  rw [weight h, weight (X := s⁻¹ • X) (by simpa only [c, o', neg_zero, zpow_zero, Action.one_apply, map_inv, inv_inv] using h.smul s⁻¹), ne]; simp [s]

namespace Metric
variable {η} {X X' Y : η.Metric} {N : K.Sub Unit} {A : 𝓕.Fn.Sub Unit} {Λ Λ' : η.L.Mod Unit} {s t v v' d δ : ℝ}

def Spread (X : η.Metric) (v : ℝ) : Prop :=
  ∀ N A Λ, X.IsRepresentedBy₃ N A Λ → Concentrated (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)) X.weight v

theorem IsRepresentedBy₃.spread (h : X.IsRepresentedBy₃ N A Λ) (c : Concentrated (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)) X.weight v) : X.Spread v :=
  fun _ _ _ k => by obtain ⟨u, rfl, rfl, rfl⟩ := h.exists_perm k; simpa using c.move u

theorem exists_spread (X : η.Metric) : ∃ v > 0, X.Spread v := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  obtain ⟨t, p, a, b⟩ := Comm.exists_pos (M := lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (N := η.scales.mod Λ ⊔ sub (η.emb A)) (by within [h.comm_mod])
  exact ⟨_, by rw [sub_neg_eq_add]; positivity, h.spread (v := (t - -t) ^ 2 / 4) (h.weight_eq ▸ concentrated_of_le (twist_le_iff.1 b) a)⟩

theorem Spread.mul (c : X.Spread v) (c' : Y.Spread v') : (X * Y).Spread (v + v') := by
  obtain ⟨N, A, Λ, N', A', Λ', S, -, n, a, l, n', a', l', h, k⟩ := exists_pair X Y
  refine (h.mul k S).spread ?_
  have := η.incl.on (η.old.on n); have := η.incl.on (η.old.on n')
  rw [Hom.map_inf, Hom.map_inf, ← lat_mul_lat, Hom.map_sup η.emb.toHom, IsScalingEmbedding.mod_mul, weight_mul]
  exact (c _ _ _ h).mul_target (c' _ _ _ k) (by sites [η.emb.on a, η.emb.on a', η.scales.lies_mod.2 l, η.scales.lies_mod.2 l'])

theorem Spread.pow (c : X.Spread v) {m : ℕ} (p : 1 ≤ m) : (X ^ m).Spread (m * v) := by
  induction m, p using Nat.le_induction with
  | base => simpa
  | succ m _ ih => simpa [pow_succ, add_mul] using ih.mul c

theorem eventually_lack (X : η.Metric) (p : 0 < d) (q : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ N A Λ, (X ^ m).IsRepresentedBy₃ N A Λ →
    lack (twist (m * (X.weight + d)) (lat (η.incl (η.old N)) ⊔ sub (η.emb A))) (η.scales.mod Λ ⊔ sub (η.emb A)) ≤ δ * exc (𝓕.const N) A ∧
    lack (twist (m * (d - X.weight)) (η.scales.mod Λ ⊔ sub (η.emb A))) (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) ≤ δ * exc (𝓕.const N) A := by
  obtain ⟨v, pos, c⟩ := X.exists_spread
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (r := d ^ 2 / (2 * v)) (by positivity))).eventually_le_const q,
    eventually_gt_atTop 0] with m e m0 N A Λ h
  replace c := c.pow m0 _ _ _ h
  replace e : Real.exp (-(m * d) ^ 2 / (2 * (m * v))) ≤ δ := le_trans (le_of_eq (congrArg Real.exp (by field_simp))) e
  have r : freeRk (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) = exc (𝓕.const N) A := by simp [← η.emb_const]
  rw [weight_pow] at c
  generalize lat (η.incl (η.old N)) ⊔ sub (η.emb A) = M, η.scales.mod Λ ⊔ sub (η.emb A) = U at *
  have := c.comm
  rw [lack_eq_gens _ U, lack_eq_gens _ M, ← r, mul_comm δ]
  refine ⟨by grw [mul_add, c.gens_le (by positivity), e]; simp, ?_⟩
  grw [← e, ← c.expProb_le (by positivity), ← rkLead_eq_expProb]
  have := le_rkLead_add_swap M U (s := m * X.weight - m * d) (t := m * (d - X.weight)) (by linarith)
  rw [Comm.freeRk_eq (M := M ⊓ U) (N := U) (by within), rkLead.eq_1 U] at this
  all_goals first | linarith | simp

theorem Wide.enters {P : η.Metric} {κ : ℝ} (w : P.Wide κ δ) (p : 0 < κ) (h : Maps (δ * κ) δ (P * X) Y) : X.Enters (4 * δ) Y := by
  obtain ⟨T, t⟩ := P.exists_isRed
  obtain ⟨U, u⟩ := X.exists_isRed
  obtain ⟨V, v⟩ := Y.exists_isRed
  rw [← add_zero (4 * δ)]
  exact t.enters u v ⟨_, _, _, t.over.source, le_rfl, T.sys_source, T.sys_source⟩ t.over p ((t.wide_iff p.le).1 w) (by simp [h.1, t.rank_eq])
    (by simp [h.1, t.rank_eq]) (h.1 ▸ h.relates (t.mul u) v)

def Generates (δ : ℝ) (X Y : η.Metric) : Prop := ∃ N A Λ Λ' t, X.IsRepresentedBy₃ N A Λ ∧ Y.IsRepresentedBy₃ N A Λ' ∧ twist t Λ ≤ Λ' ∧
  gens (η.scales.mod Λ') (η.scales.mod (twist t Λ) ⊔ sub (η.emb A)) ≤ δ * X.rank

theorem Generates.enters : Generates δ X Y → X.Enters (4 * δ) Y := fun ⟨N, A, Λ, Λ', t, h, k, l, e⟩ => by
  obtain ⟨P, i⟩ := exists_of (η := η) (Λ := ball t) (IsRepresentedBy₃.one (η := η)).good (by simp [Comm])
  have j : (P * X).IsRepresentedBy₃ N A (twist t Λ) := by simpa using i.mul h ∅ (n' := by simp) (a' := by simp) (l' := by simp)
  have := P.rank_pos; have := (P * X).rank_pos; have := nonneg_of_mul_nonneg_left ((gens_nonneg ..).trans e) X.rank_pos
  refine Wide.enters (P := P) ⟨_, _, _, i, fun V _ => ?_⟩ one_pos
    ⟨by rw [j.rank_eq, k.rank_eq], _, _, _, _, _, _, relOfMat (1 : Mat Unit Unit), j, k, ?_, .of_forall fun s => ?_⟩
  · simp only [Lax.map_bot, sup_bot_eq, IsScalingEmbedding.gens_mod, one_mul, le_add_iff_nonneg_right]; positivity
  · rw [gens_of_le (by simpa)]; positivity
  · rw [j.rank_eq, ← h.rank_eq]
    rw [← lack_eq_gens _ _ (by within [k.comm_mod]), ← lack_twist s] at e
    simpa [lack_sup_of_le] using e

theorem Generates.smul {g : x.unif.group} (a : g.1 0 1 = 0) (b : g.1 0 2 = 0) : Generates δ X Y → Generates δ (g • X) (g • Y) :=
  fun ⟨N, A, Λ, Λ', t, h, k, l, e⟩ => ⟨_, _, _, _, x.unif.scale g * t, h.smul g, k.smul g, by grw [← l, conj_twist], by
    rwa [← conj_twist, ← modAt_apply, ← modAt_apply, ← embAt_apply, η.gens_parabolic a b, rank_smul]⟩

theorem Generates.mul (V : η.Metric) : Generates δ X Y → Generates δ (X * V) (Y * V) := fun ⟨N, A, Λ, Λ', t, h, k, l, e⟩ => by
  obtain ⟨S, c, _, a, i, j⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_lies Λ).and (eventually_lies Λ'))))
  obtain ⟨M, B, Γ, T, -, _, _, b, u, v⟩ := V.exists_off c
  rw [mul_comm X, mul_comm Y]
  refine ⟨_, _, _, _, t, v.mul h T, v.mul k T, by rw [← mul_twist]; gcongr, ?_⟩
  rw [rank_mul, mul_left_comm]
  refine le_trans (le_of_eq (tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun s => ?_))) (mul_le_mul_of_nonneg_left e V.rank_pos.le)
  rw [← η.scales.lies_mod] at i j u; rw [← η.emb.on_iff] at a b
  simp only [IsScalingEmbedding.mod_twist, IsScalingEmbedding.mod_mul]
  rw [← mul_div_assoc, ← v.freeRk_target, sup_right_comm, ← len_mul_target _ _ _ _ _, mul_sup_eq, sup_right_comm]; simp

theorem eventually_generates (l : X.weight + s < X'.weight + t) (p : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ (N A Λ Λ') (Y : η.Metric),
    (X ^ m).IsRepresentedBy₃ N A Λ → (X' ^ m).IsRepresentedBy₃ N A Λ' → Y.IsRepresentedBy₃ N A (twist (m * s) Λ ⊔ twist (m * t) Λ') → Generates δ (X ^ m) Y := by
  obtain ⟨d, q, rfl⟩ : ∃ d > 0, t = X.weight + s + 2 * d - X'.weight := ⟨(X'.weight + t - X.weight - s) / 2, by linarith, by ring⟩
  filter_upwards [X.eventually_lack q (half_pos p), X'.eventually_lack q (half_pos p)] with m a b N A Λ Λ' Y h k y
  refine ⟨_, _, _, _, _, h, y, le_sup_left, (gens_le_lack le_rfl _).trans ?_⟩
  replace a := (a _ _ _ h).1; replace b := (b _ _ _ k).2
  rw [← lack_twist (m * (X.weight + d))] at b
  have := (lack_triangle ..).trans (add_le_add b a)
  rw [← lack_twist (m * s)] at this
  simp only [Hom.map_sup, twist_twist, twist_sub, lack_sup_of_le, le_sup_right] at this
  rw [sup_comm (twist _ Λ), Hom.map_sup, lack_sup_of_le (by simp), h.rank_eq, IsScalingEmbedding.mod_twist, IsScalingEmbedding.mod_twist, div_one, div_one]
  convert this using 1
  · congr 4; ring
  · ring

end Metric

variable {η} {X X' : η.Metric} {a b δ : ℝ}

theorem glue_all (e : X'.base = X.base) (l : a < b) (d : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∃ Y : η.Metric, Y.base = X.base ^ m ∧ ∀ g : x.unif.group,
    ((g • X').weight - (g • X).weight ≤ x.unif.scale g * a → ∀ V, ((g • X') ^ m * V).Enters δ (g • Y * V)) ∧
    (x.unif.scale g * b ≤ (g • X').weight - (g • X).weight → ∀ V, ((g • X) ^ m * V).Enters δ (g • Y * V)) := by
  obtain ⟨t, lo, hi⟩ := exists_between l
  obtain ⟨R, -, c⟩ := Unif.exists_cosets (O := MulAction.stabilizer _ X ⊓ MulAction.stabilizer _ X') (X.isOpen_stabilizer.inter X'.isOpen_stabilizer)
  have ev (X X' : η.Metric) (s t) := R.eventually_all.2 fun k _ =>
    eventually_imp_distrib_left.2 fun l => Metric.eventually_generates (X := k • X) (X' := k • X') (s := s) (t := t) l (div_pos d four_pos)
  filter_upwards [ev X' X 0 t, ev X X' t 0] with m u v
  obtain ⟨N, A, Λ, h⟩ := (X ^ m).exists_is
  obtain ⟨Λ', h'⟩ := Metric.exists_of_base (X := X' ^ m) (by rw [map_pow, e, ← map_pow, h.base_eq])
  obtain ⟨Y, y⟩ := Metric.exists_of (Λ := twist (m * t) Λ ⊔ twist (m * 0) Λ') h.good (by within [h.comm, h'.comm])
  refine ⟨Y, Subtype.ext (by rw [← map_pow, y.base_eq, h.base_eq]), fun g => ?_⟩
  obtain ⟨s, p, q, g, i, rfl⟩ := Unif.iwasawa g
  rw [X.isWeight.left s g p q, X'.isWeight.left s g p q, map_mul, Unif.scale_of_mem i, mul_one, ← mul_sub, ← mul_div_cancel₀ δ four_ne_zero]
  simp only [mul_le_mul_iff_right₀ (Unif.scale_pos s), mul_smul, ← smul_pow' s]
  replace h := h.smul_of_mem i; replace h' := h'.smul_of_mem i; replace y := y.smul_of_mem i
  obtain ⟨k, r, o, ⟨f : o • X = X, f' : o • X' = X'⟩, rfl⟩ := c g i
  simp only [smul_pow' (k * o), mul_smul k o X, mul_smul k o X', f, f'] at h h' ⊢
  exact ⟨fun _ V => (((u k r (by linarith) _ _ _ _ _ h' h (by rwa [sup_comm])).smul p q).mul V).enters,
    fun _ V => (((v k r (by linarith) _ _ _ _ _ h h' y).smul p q).mul V).enters⟩

end
end SteinbergRankThree.Frobenius.Valuation
