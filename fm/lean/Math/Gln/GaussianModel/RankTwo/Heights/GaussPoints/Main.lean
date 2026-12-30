import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Defs
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Fibre
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.ThinFrame

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Real Set Gauss

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {g b θ : ℝ}

theorem Gauss.Rules.exists_block (h : Rules 𝓛.Q.toSample 𝓛.γ) (g0 : 0 < g) (g1 : g ≤ 1) (b0 : 0 < b) (t0 : 0 < θ) :
    ∃ (z : Member) (n : ℕ), 0 < n ∧ n * z.scale 0 = 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ {X a T ν}, Degrees S j a X → a 0 ≤ (1 - g ^ 3 / 4) * b →
      𝓛.IsLattice u X T → 0 < ν → T.BalancedAt 𝓛.γ θ (g ^ 3) (b * ν) →
      (X * prod S j (.replicate (n * m) z)).hull (surface S j).const (2 * (m * ν)) ≤ (1 + g ^ 3) * (m * ν) →
      (T * 𝓛.plain u (.replicate (n * m) z)).BalancedAt 𝓛.γ θ (11 * g) (m * ν) := by
  obtain ⟨η, e, key⟩ := Rules.eventually_balanced (S := S) (K := 𝓛.K) g0 g1 b0 t0 _ 𝓛.γ
  obtain ⟨n, n0, sharp⟩ := ((eventually_gt_atTop 0).and (h.sharpTurn η e)).exists
  have d : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  obtain ⟨r, r0, sharp⟩ := ((eventually_gt_atTop 0).and (sharp (max (exp 𝓛.hi * (n : ℝ)⁻¹) (exp 𝓛.lo * (n : ℝ)⁻¹)⁻¹) (by positivity))).exists
  have one : n * (Member.of (n : ℝ)⁻¹ r).scale 0 = 1 := by rw [Member.of_zero d]; field_simp
  refine ⟨_, n, n0, one, key.mono fun m key u leg X a T ν deg low l ν0 flat high => ?_⟩
  have ⟨lo, hi⟩ := fst_mem_of_legBox leg
  have twist {f} (e : f = ((𝓛.emb 0).comp j).comp (Symmetry.act S (ratio u)).const) :
      letI Q : Sample S f := ⟨_, (𝓛.sample u).value, (𝓛.sample u).on_value, (𝓛.sample u).rk_value⟩
      Rules Q 𝓛.γ ∧ ∀ M c, IsLow Q 𝓛.γ M c → IsLow 𝓛.Q.toSample 𝓛.γ M (exp u.1 * c) := by subst e; exact ⟨h.twist u, fun _ _ => (isLow_twist h.generic u).1⟩
  obtain ⟨rules, down⟩ := twist (𝓛.emb_comp u)
  have deg' : Degrees S ((𝓛.emb u).comp j) a ((Fun.map (𝓛.emb u)).sysMap X) := by
    obtain ⟨e, k⟩ := S.surf.along (f := j) (𝓛.emb u) rfl
    rw [show (Fun.map (𝓛.emb u)).sysMap X = e.sys X by rw [Change.sys, k]; rfl]
    exact ⟨e.over_sys deg.over, fun i Λ l => (e.tilt_sys i deg.over l).trans_le (deg.tilt i Λ l)⟩
  have whole := l.mul (𝓛.isLattice_plain u (.replicate (n * m) (.of (n : ℝ)⁻¹ r)))
  replace high := (whole.hull_le Huge.γ_mem (deg.over.mul (over_prod ..)).pos).trans (mul_le_mul_of_nonneg_right high (Sys.rank_nonneg _))
  rw [← whole.mean_rank Huge.γ_mem] at high
  rw [Huge.plain, Sample.plain_replicate, pow_mul] at high ⊢
  refine key rules one (fun M x c c0 rank low => ?_) deg' low (l.of_mem Huge.γ_mem) ν0 flat high
  have := sharp (exp u.1 * (n : ℝ)⁻¹) ⟨inv_le_of_inv_le₀ (by positivity) (le_max_of_le_right (by gcongr)), le_max_of_le_left (by gcongr)⟩ (0 + (u.2, 0)) (by positivity) rank (down _ _ low)
  rwa [← member_twist u d, Member.turn_zero, show exp u.1 * c / (n * (exp u.1 * (n : ℝ)⁻¹)) = c / 1 by field_simp] at this

theorem Legs.hasGauss (bases : 𝓛.HasBases) (sees : 𝓛.SeesPoints) (rules : Gauss.Rules 𝓛.Q.toSample 𝓛.γ) : 𝓛.HasGauss := by
  intro ε θ C ε0 t0
  obtain ⟨g, g0, small⟩ := exists_between (lt_min one_half_pos (by positivity : 0 < ε / 11))
  obtain ⟨g1, gε⟩ := lt_min_iff.1 small
  obtain ⟨η, e, eη⟩ : ∃ η > 0, g ^ 3 = 64 * η := ⟨g ^ 3 / 64, by positivity, by ring⟩
  have ηg : 64 * η ≤ g := eη ▸ pow_le_of_le_one g0.le (by linarith) three_ne_zero
  obtain ⟨ζ, z0, -, sees⟩ := sees.balancedAt.exists e (by linarith)
  obtain ⟨β, thin, ⟨β0, βg⟩, -, βθ⟩ := ((eventually_thin bases e (by linarith) t0).and <|
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (half_pos g0))).and (Ioo_mem_nhdsGT (half_pos (mul_pos z0 t0)))).exists
  obtain ⟨b, b0, eb⟩ : ∃ b > 0, (1 - 32 * η) * b = β := ⟨_, div_pos β0 (by linarith), mul_div_cancel₀ _ (by linarith)⟩
  obtain ⟨z, n, n0, one, power⟩ := rules.exists_block g0 (by linarith) b0 t0
  obtain ⟨q, q1, big⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((eventually_ge_atTop 1).and
    ((tendsto_id.atTop_mul_const (mul_pos e β0)).eventually_gt_atTop ((η + 1) * (η + n * z.scale 1))))).exists
  obtain ⟨⟨C', thin⟩, ξ, (ξ0 : 0 < ξ), upper⟩ := And.intro (thin q) (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 0) (eventually_hull_le S j z n0
    (L := q * β) (Λ := 2 * (q * β) / g) (c := (1 + 2 * η) * (q * β)) e (by positivity) (by rw [one]; linarith [show _ < (q : ℝ) * _ from big])).curry)).exists
  obtain ⟨C₁, _, sized⟩ := 𝓛.exists_hasSize_prod {z.g}
  have := z.size_pos
  have bound (i) : z.sizeIn i ≤ z.size := mul_le_mul_of_nonneg_right (by fin_cases i <;> simp [(z.pos _).le]) (by linarith [z.skew_nonneg])
  have ceil : Tendsto (fun s : ℝ => ⌈(|C| / ξ + 1) * s⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have linear : (fun s : ℝ => (⌈(|C| / ξ + 1) * s⌉₊ : ℝ)) =O[atTop] fun s => s :=
    (Asymptotics.isEquivalent_nat_ceil.isBigO.comp_tendsto (tendsto_id.const_mul_atTop (by positivity))).trans (Asymptotics.isBigO_const_mul_self ..)
  have cheap := (linear.mul_isLittleO (((isLittleO_log_rpow_atTop ε0).comp_tendsto (tendsto_natCast_atTop_atTop.comp ceil)).trans_isBigO
    (linear.rpow ε0.le (eventually_ge_atTop 0)))).const_mul_left (C' + C₁ * n * z.size)
  filter_upwards [ceil.eventually (thin.and (upper.and (power.and ((eventually_ge_atTop 1).and
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1))))), cheap.eventuallyLE, eventually_gt_atTop 0] with s all cheap s0 t
  have long := Nat.le_ceil ((|C| / ξ + 1) * s)
  dsimp only [Function.comp] at cheap
  generalize ⌈(|C| / ξ + 1) * s⌉₊ = m at all cheap long
  obtain ⟨⟨F, d, even, thin⟩, upper, power, m1, (l1 : 1 ≤ log m)⟩ := all
  replace m1 : (1 : ℝ) ≤ m := mod_cast m1
  classical
  obtain ⟨y, O, κ, a, base, deg, low, size, likely⟩ := thin ((insert 1 t).image (prod S j F * prod S j (.replicate (n * m) z) * ·))
  have κ0 := base.pos
  have high {X Λ} (x : X ∈ insert 1 t) (d : Degrees S j (fun _ => ξ * m) X) (p : 0 ≤ Λ) (l : Λ ≤ m * ((β + q * β * m) * κ) / g) :
      (O * prod S j F * prod S j (.replicate (n * m) z) * X).hull (surface S j).const Λ ≤ (1 + g ^ 3) * (m * ((β + q * β * m) * κ)) := by
    have h := (base.upper (a := fun _ => η * m) (Finset.mem_image_of_mem _ x) (((over_prod ..).mul (over_prod ..)).mul d.over) (fun _ => by gcongr; linarith)
      (by positivity)).trans (add_le_add (upper _ X _ (over_prod ..) even d) (show _ ≤ η * (q * β) * m ^ 2 by field_simp; linarith))
    rw [div_le_iff₀ κ0, ← mul_assoc O, ← mul_assoc O] at h
    refine (Sys.hull_mono p (l.trans ?_)).trans (h.trans ?_)
    · linear_combination m * β * κ / g * one_le_mul_of_one_le_of_one_le q1 m1
    · rw [eη]; linear_combination (by positivity : 0 ≤ m * β * κ * (1 + 64 * η + 61 * η * q * m))
  refine ⟨O * prod S j F * prod S j (.replicate (n * m) z), m * ((β + q * β * m) * κ), by positivity, fun i => ?_,
    fun X x d => (high (Finset.mem_insert_of_mem x) (d.mono fun _ => ?_) (by positivity) (by gcongr; linarith)).trans (by gcongr; linarith),
    (likely.mem.of_le (by linarith)).mono fun u ⟨leg, flat⟩ Y r => ?_⟩
  · refine ((size i).mul (sized i _ (by simp +contextual [Multiset.mem_replicate]))).mono ?_
    rw [rpow_add s0, rpow_one, ← norm_of_nonneg (by positivity : 0 ≤ s * s ^ ε)]
    grw [← cheap, ← le_norm_self, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, bound i]
    push_cast; linear_combination C₁ * n * m * z.size * l1
  · grw [← long, le_abs_self C]; field_simp; linarith
  obtain ⟨T, k⟩ := 𝓛.exists_reduces u deg.over
  replace flat := ((sees leg deg k.isLattice (flat T k) (by nlinarith) t0 (by positivity) _ Huge.γ_mem).raise (τ := 32 * η) (μ' := b * ((β + q * β * m) * κ))
    (by rw [← mul_assoc, eb])).mono le_rfl (show _ ≤ g ^ 3 by linarith)
  exact ((k.mul (𝓛.reduces_plain u _)).close r).balancedAt ((power u leg deg (by rw [eη]; linear_combination low - (1 + 3 * η) * eb + b * (13 + 96 * η) * e.le)
    k.isLattice (by positivity) flat (mul_one (O * _ * _) ▸ high (Finset.mem_insert_self ..) (Degrees.one.mono fun _ => (mul_pos ξ0 (by positivity)).le) (by positivity)
      (by rw [le_div_iff₀ g0]; linear_combination 2 * m * (β + q * β * m) * κ * g1.le))).mono le_rfl (by linarith))

end RankTwoForms.Heights
