import Gln.GaussianModel.RankTwo.FatPointMass.Statements
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.PowerHulls
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.PositiveVolumePair

noncomputable section
namespace RankTwoForms.Mass.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

theorem sys_ideal {K n s I B} (h : IsIdeal S K n s I B) : sys ⊤ B = S.prod s := by
  obtain ⟨E, E', A, A', U, T, g, r, e, e', -, c, a, a', rfl, -, rfl⟩ := h
  have := sys_pow_card c (Class.top _) a (range n)
  simp only [card_range, (perm _).map_top, inf_top] at this
  rw [S.prod_add, S.prod_nsmul, ← e.eq, ← e'.eq, this, mul_comm,
    sys_mul (Class.top _) a' (Class.top _) (Class.finsetSup _ fun i _ => On.compl (On.image a _) (c.shared i)), inf_idem, sup_comm]

theorem weight_nsmul (n : ℕ) (s) : Member.weight (n • s) = n * Member.weight s := by simp [Member.weight, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem Profile.gap {α : Type} [Fintype α] {w μ : α → ℝ} {h h' a b : ℝ → ℝ} {m D K δ Λ L : ℝ} (H : Profile m D h h') (r : Concentrated K w μ)
    (d : 0 ≤ D) (p : 0 ≤ Λ) (e : 0 ≤ δ) (q : 0 < L) (small : 5 * δ ≤ K⁻¹ * m) (le : K⁻¹ * m ≤ Λ) (high : 400 * D * K ≤ Λ)
    (l : D * Λ ^ 2 ≤ (δ / 2) ^ 2 * L ∨ K * Λ ≤ δ / 2 * L ∧ ∀ t ≥ 0, h t ≤ h' t + K)
    (A : ∀ t ∈ Set.Icc 0 Λ, |a t - ∑ i, w i * (μ i * h (t / μ i))| ≤ δ / 8) (B : |b Λ - ∑ i, w i * (μ i * h' (Λ / μ i))| ≤ δ / 8)
    (drop : 9 / 10 * (K⁻¹ * m) ≤ a (K⁻¹ * m) → a Λ ≤ Λ / 10 → b Λ + 7 / 8 * δ ≤ a Λ) : δ / 8 ≤ Λ / m * (h L - h' L) := by
  have z : 0 ≤ K⁻¹ * m := by linarith
  have lo := abs_le.1 (A _ ⟨z, le⟩)
  have hi := abs_le.1 (A _ ⟨p, le_rfl⟩)
  have := drop (by linarith [H.le_mean r z le_rfl, lo.1]) (by linarith [H.mean_le r d p high, hi.2])
  linarith [H.mean_sub_le r d p (by positivity) q l, hi.2, (abs_le.1 B).1]

theorem fills_ideal {k : Lin} [Tensor k] [Complete k] {T : Surf k} {z : SitedFieldEmbedding Ω k} (c : S.surf.IsChange T (z.comp S.const.incl)) (u) {s : ℕ → _} {I : ℕ → _} {B : ℕ → _}
    (h : ∀ᶠ n in hyperfilter ℕ, sys ⊤ (B n) = S.prod (s n))
    (share : Tendsto (fun n => exc (Fun.const k (I n)) (S.moving z (B n)) / (1 - rk (B n))) (hyperfilter ℕ) (𝓝 1)) :
    Fills (T.V.family.scale u) (fun n => sys (Fun.const k (I n)) (S.moving z (B n))) fun n => sys ⊤ (S.moving z (B n)) := by
  obtain ⟨e, E⟩ := exists_change c
  have x : (T.V.family.scale u).Over fun n => sys ⊤ (S.moving z (B n)) := h.mono fun n h => by
    have := e.over_sys (S.over_prod (s n))
    rwa [E, ← h, SitedFieldEmbedding.sysMap_sys, (S.moving z).map_top] at this
  refine ⟨x, fun l => ?_⟩
  filter_upwards [share.eventually_const_le l, x] with n h x
  exact ⟨Sys.isSub_sys (show T.V.const _ from T.const_eq ▸ ⟨_, trivial, rfl⟩) le_top _, (le_div_iff₀ x.3).1 (by simpa [exc] using h)⟩

theorem exists_gap (drop : HasDrop S) (products : S.HasProducts) : ∃ C : ℕ, ∀ i d : ℕ, ∀ᶠ K : ℕ in atTop,
    ∀ (k : Lin) [Tensor k] [Complete k] (T : Surf k) (z : SitedFieldEmbedding Ω k), S.surf.IsChange T (z.comp S.const.incl) →
    ∀ (u : ℕ → ℕ) (s : ℕ → _) (I B : ℕ → _), Tendsto u (hyperfilter ℕ) atTop →
    (∀ᶠ n in hyperfilter ℕ, IsIdeal S K (u n) (s n) (I n) (B n) ∧ Member.weight (s n) ≤ K ^ (i + d) * u n) →
    Tendsto (fun n => exc (Fun.const k (z (I n))) (S.moving z (B n)) / (1 - rk (B n))) (hyperfilter ℕ) (𝓝 1) → ∀ Λ > (0 : ℝ),
      letI H (Λ) (I : ℕ → _) := (T.V.family.scale u).hull (fun n => (S.moving z).sysMap (S.prod pair) ^ (K ^ i * u n) * sys (I n) (S.moving z (B n))) Λ
      K ^ (6 * i + (14 * d + C)) ≤ Λ ∨ K ^ (2 * i + (14 * d + C)) ≤ Λ ∧ (∀ t ≥ 0, H t (fun _ => ⊤) ≤ H t (fun n => Fun.const k (z (I n))) + K) →
      H Λ (fun n => Fun.const k (z (I n))) + 1 / K ^ (14 * d + C) ≤ H Λ fun _ => ⊤ := by
  obtain ⟨C, drop⟩ := drop
  obtain ⟨C', products⟩ := products
  refine ⟨2 * C + 19, fun i d => ?_⟩
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [drop (i + 2 * d + 3), large.eventually_ge_atTop 6400, large.eventually_ge_atTop (Member.weight pair + 2),
    (Real.tendsto_log_atTop.comp large).eventually_ge_atTop (100 * C'), eventually_gt_atTop 0] with K drop big heavy log K0 k _ _ T z c u s I B t ideal share L L0 l
  have K1 : (1 : ℝ) ≤ K := by linarith
  obtain ⟨e, E⟩ := exists_change c
  have ⟨fixed, vol⟩ := one_le_vol e E
  let 𝓕 := T.V.family.scale u
  let V (n) := (S.moving z).sysMap (S.prod pair) ^ (K ^ i * u n)
  let X (n) := sys ⊤ (S.moving z (B n))
  let Y (n) := sys (Fun.const k (z (I n))) (S.moving z (B n))
  have eq : ∀ᶠ n in hyperfilter ℕ, X n = (S.moving z).sysMap (S.prod (s n)) := ideal.mono fun n h => by simp [← sys_ideal h.1, X]
  have v : 𝓕.Over V := fixed.over.pows _
  have fills : Fills 𝓕 Y X := fills_ideal c u (ideal.mono fun _ h => sys_ideal h.1) share
  have ⟨r, deg⟩ := rational_prod e (u := u) (s := fun n => (K ^ i * u n) • pair + s n) (d := 4 * K ^ (i + d)) (by positivity) fun j => ideal.mono fun n h => by
    grw [Member.degree_add, Member.degree_nsmul, degree_pair, Member.degree_le_total, Member.total_le_weight, h.2, Nat.cast_mul, Nat.cast_pow,
      pow_le_pow_right₀ K1 (i.le_add_right d)]
    linarith
  have both : ∀ᶠ n in 𝓕.𝒰, e.sys (S.prod ((K ^ i * u n) • pair + s n)) = (V * X) n := eq.mono fun n h => by simp [E, h, V]
  have H := fills.profile v (r.congr both) (Varieties.deg_congr both ▸ deg) (by positivity) fun _ => le_hull_pow t fixed vol (pow_pos K0 i)
  rw [Nat.cast_pow] at H
  generalize hm : ((K : ℝ) ^ i) ^ 2 = m at H
  have m1 : 1 ≤ m := hm ▸ one_le_pow₀ (one_le_pow₀ K1)
  obtain ⟨Λ, p, hΛ⟩ : ∃ Λ > (0 : ℝ), Λ = K ^ (2 * d + 3) * ((K : ℝ)⁻¹ * m) := ⟨_, by positivity, rfl⟩
  obtain ⟨δ, q, hδ⟩ : ∃ δ > (0 : ℝ), δ = (K : ℝ)⁻¹ * m / K ^ (2 * (i + 2 * d + 3) + C) := ⟨_, by positivity, rfl⟩
  have le : (K : ℝ)⁻¹ * m ≤ Λ := hΛ ▸ le_mul_of_one_le_left (by positivity) (one_le_pow₀ K1)
  obtain ⟨ε, ε0, ε1, εδ, εν, εΛ⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ δ / 8 ∧ ε ≤ (K : ℝ)⁻¹ * m ∧ ε ≤ Λ⁻¹ :=
    ⟨min 1 (min (δ / 8) (min ((K : ℝ)⁻¹ * m) Λ⁻¹)), by positivity, by simp⟩
  classical
  have prod := products ℕ _ 𝓕 (fun _ => e) {V * X, V * Y} (by simp [v.mul fills.right, v.mul fills.left]) ε ε0
  obtain ⟨n, ⟨x, κ, _, w, μ, weight, unit, pos, sum, mean, near⟩, ideal, both, u1, share, y⟩ := (prod.and <| ideal.and <| both.and <|
    (t.eventually_ge_atTop 1).and <| (share.eventually_const_le (sub_lt_self _ (by positivity : 0 < δ / 8 / Λ))).and (v.mul fills.left)).exists
  have κ0 : 0 < κ := pos_of_mul_pos_right (one_pos.trans_le unit) ε0.le
  have near (Z o t) (h : t ∈ Set.Icc 0 Λ) := (near Z o t ⟨h.1, h.2.trans (le_inv_of_le_inv₀ ε0 εΛ)⟩).trans εδ
  have key := H.gap (b := fun t => (e.sys (S.prod x) * (V * Y) n).hull T.V.const (t * κ) / κ) (K := K)
    ⟨by linarith, pos, sum, by dsimp at log; linarith⟩ (by positivity) p.le q.le L0 ?_ le ?_ ?_
    (near _ (by simp)) (near _ (by simp) _ ⟨p.le, le_rfl⟩) ?_
  · rw [← div_le_iff₀' (by positivity)] at key
    refine le_sub_iff_add_le'.1 (le_trans ?_ key)
    calc (1 : ℝ) / K ^ (14 * d + (2 * C + 19)) ≤ 1 / K ^ (6 * d + C + 10) := one_div_pow_le_one_div_pow_of_le K1 (by omega)
      _ = δ / K / (Λ / m) := by rw [hδ, hΛ, ← hm]; field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · rw [hδ, ← le_div_iff₀' (by simp)]
    gcongr; grw [← le_self_pow₀ K1 (by omega)]; linarith
  · calc _ = 6400 * (K * (K ^ (i + d)) ^ 2 : ℝ) := by ring
      _ ≤ K * (K * (K ^ (i + d)) ^ 2) := by gcongr
      _ = Λ := by rw [hΛ, ← hm]; field_simp; ring
  · refine l.imp (fun l => ?_) (.imp_left fun l => ?_)
    · calc _ = (δ / 2) ^ 2 * (K ^ (6 * i + (14 * d + (2 * C + 18))) * 64) := by rw [hδ, hΛ, ← hm]; field_simp; ring
        _ ≤ (δ / 2) ^ 2 * (K ^ (6 * i + (14 * d + (2 * C + 18))) * K) := by gcongr; linarith
        _ ≤ _ := by gcongr _ * ?_; exact l
    · calc _ = δ / 2 * (K ^ (2 * i + 6 * d + C + 10) * 2) := by rw [hδ, hΛ, ← hm]; field_simp; ring
        _ ≤ δ / 2 * (K ^ (2 * i + 6 * d + C + 10) * K) := by gcongr; linarith
        _ ≤ _ := by gcongr _ * ?_; exact (pow_le_pow_right₀ K1 (m := _ + 1) (by omega)).trans l
  have hull {t} (l : 0 ≤ t) : (e.sys (S.prod x) * (V * X) n).hull (𝓕.const n) t = (S.prod (x + (K ^ i * u n) • pair + s n)).hull S.const t := by
    rw [← both, E, E, ← map_mul, ← S.prod_add, ← add_assoc, ← E]
    exact e.hull_sys (S.over_prod _) l
  rw [hull (by positivity), hull (by positivity), le_div_iff₀ κ0, div_le_iff₀ κ0, le_div_iff₀ κ0, add_mul, div_mul_cancel₀ _ κ0.ne']
  intro lo hi
  have drop := drop k T z c (u n) (x + (K ^ i * u n) • pair) _ _ _ ((K : ℝ)⁻¹ * m * κ) (Λ * κ) u1 ideal.1 ?_ (by grw [← εν, ← unit])
    ⟨by gcongr, by rw [hΛ, mul_assoc]; gcongr; omega⟩ (by linarith) (by linarith)
  · rw [show (S.moving z).sysMap (S.prod (x + (K ^ i * u n) • pair)) * Y n = e.sys (S.prod x) * (V * Y) n by simp [E, V, mul_assoc],
      mul_div_right_comm, ← hδ, Sys.rank_sys] at drop
    have o : Sys.hull _ T.V.const _ ≤ _ := ((e.over_sys (S.over_prod x)).mul y).hull_le (mul_pos p κ0).le
    have a := mul_le_mul_of_nonneg_right share (Sys.hull_nonneg (X := e.sys (S.prod x) * (V * Y) n) (k := T.V.const) (mul_pos p κ0).le)
    have b := mul_le_mul_of_nonneg_left o (by positivity : 0 ≤ δ / 8 / Λ)
    rw [← mul_assoc _ Λ, div_mul_cancel₀ _ p.ne'] at b
    linarith
  · rw [show 𝓕.unit n = u n by simp [𝓕, u1]] at weight
    grw [Member.weight_add, Member.weight_add, weight_nsmul, weight, ideal.2, ε1, ← pow_le_pow_right₀ K1 (show i + d + 1 ≤ i + 2 * d + 3 by omega)]
    have := (Member.total_nonneg _).trans (Member.total_le_weight pair)
    push_cast
    linear_combination (u n : ℝ) * (one_le_pow₀ K1 (n := i + d) + Member.weight pair * pow_le_pow_right₀ K1 (i.le_add_right d) + (K : ℝ) ^ (i + d) * heavy)

end RankTwoForms.Mass.Volumes
