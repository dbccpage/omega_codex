import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.SystemPowers
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Hypotheses
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.DegreeBound
import Gln.GaussianModel.RankTwo.Points.Cuts.YomdinForLengths
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies

noncomputable section
namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points ValuedField Samp

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  (γ : Weight Q.P) {b B g η : ℝ}

def IsFibre (Y : Samp K.Res Q.P) (x b : ℝ) : Prop := ∃ X a M, Degrees S f a X ∧ Q.IsLattice γ X M ∧ M.map red = Y ∧ X.rank = x ∧ a 0 = b

structure IsFrame (b ε : ℝ) (t : Finset (Sys (Fun K) × ℝ)) (X : Sys Ω) (N : Pad K.Res Q.P) : Prop where
  low : Low S (b + ε) X
  lattice : ∃ M, Q.IsLattice γ (sysOver S f X) M ∧ M.map red = N.sys
  rank : X.rank = N.rank
  lower : (1 - ε) * (b * N.unit) * N.rank ≤ N.sys.hull γ (b * N.unit)
  upper : ∀ p ∈ t, ∀ a, Degrees S f a p.1 → 0 ≤ p.2 → (sysOver S f X * p.1).hull (surface S f).const (p.2 * N.unit) ≤ (b + a 0 + ε) * N.unit

def frames (b : ℝ) : Filter (Pad K.Res Q.P) := (𝓝[>] 0).bind fun ε => atTop.bind fun t => 𝓟 {N | ∃ X, IsFrame Q γ b ε t X N}

def cuttingBlockFilter : Filter (Pad K.Res Q.P) := atTop.bind fun B => (hyperfilter ℕ : Filter ℕ).bind fun n => atTop.bind fun r =>
  𝓟 {V | ∃ p, ⟨(Q.member (.of (B / n) r) ^ n).map red, (1 / 2) ^ n, B, by positivity, p⟩ = V}

variable {Q γ}

theorem eventually_frames {p : Pad K.Res Q.P → Prop} :
    (∀ᶠ N in frames Q γ b, p N) ↔ ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ t in atTop, ∀ N X, IsFrame Q γ b ε t X N → p N := by
  simp only [frames, eventually_bind, eventually_principal, Set.mem_ofPred_eq, forall_exists_index]

theorem eventually_cuttingBlockFilter {p : Pad K.Res Q.P → Prop} : (∀ᶠ V in cuttingBlockFilter Q, p V) ↔ ∀ᶠ B in atTop, ∀ᶠ n : ℕ in hyperfilter ℕ, ∀ᶠ r in atTop,
    ∀ o, p ⟨(Q.member (.of (B / n) r) ^ n).map red, (1 / 2) ^ n, B, by positivity, o⟩ := by
  simp only [cuttingBlockFilter, eventually_bind, eventually_principal, Set.mem_ofPred_eq, forall_exists_index, forall_apply_eq_imp_iff]

theorem isFibre_pow (m : Member) (n : ℕ) : IsFibre Q γ ((Q.member m ^ n).map red) ((1 / 2) ^ n) (n * m.scale 0) :=
  ⟨_, _, Q.plain (.replicate n m), .prod (.replicate n m), sysMap_prod (S := S) (j := f) _ ▸ Q.isLattice_plain γ _, by simp, by rw [rank_prod]; simp, by simp⟩

def Fine (d g η : ℝ) : Prop := 0 < η ∧ η ≤ g ^ 4 ∧ (1 + η) * d + η < (1 + g ^ 2 / 2) * d

theorem exists_fine {d : ℝ} (p : 0 < d) (g0 : 0 < g) : ∃ η, Fine d g η :=
  (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (a := 0) (s := .Ioi 0) ((eventually_le_nhds (pow_pos g0 4)).and
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by linear_combination d / 2 * pow_pos g0 2))))).exists

namespace Rules
variable (h : Rules Q γ)
include h

theorem frames_neBot (b0 : 0 < b) : (frames Q γ b).NeBot := by
  refine ⟨fun no => ?_⟩
  obtain ⟨ε, (e : 0 < ε), no⟩ := (eventually_mem_nhdsWithin.and (eventually_frames.1 (eventually_false_iff_eq_bot.2 no))).exists
  obtain ⟨t, no⟩ := no.exists
  obtain ⟨X, u, u0, low, lower, upper⟩ := exists_frame S f t b0 e
  obtain ⟨M, l, -, flat⟩ := h.generic.exists_flat (over_sysOver S f low.over) (mul_pos low.over.pos (sub_pos.2 lower))
  refine no ⟨M.map red, _, u, low.over.pos, u0⟩ X ⟨low, ⟨M, l, rfl⟩, rfl, le_trans ?_ ((flat (b * u) (by positivity)).2 h.steady), upper⟩
  rw [l.hull_sysOver h.generic low.over]; linarith

theorem upper {Y x c} (y : IsFibre Q γ Y x c) : ∀ d > b + c, ∀ Λ ≥ 0, ∀ᶠ N in frames Q γ b, (N.sys * Y).hull γ (Λ * N.unit) ≤ d * N.unit * (N.rank * x) := by
  obtain ⟨X, a, M, deg, l, rfl, rfl, rfl⟩ := y
  refine fun d lt Λ p => eventually_frames.2 ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 lt)] with ε e
  filter_upwards [eventually_ge_atTop {(X, Λ)}] with t m N Z ⟨low, ⟨L, k, eq⟩, rank, _, upper⟩
  have := N.unit_pos; have := N.rank_pos; have := deg.over.pos
  rw [(S.surf.map f).const_eq] at upper
  grw [← eq, ← Samp.map_mul, (k.mul l).hull_fibre_le h.generic (by simp [*]), Sys.rank_mul, rank_sysOver, rank,
    upper (X, Λ) (m (by simp)) a deg p, e.2]
  exact le_of_eq (by ring)

theorem fills {m : Member} {n : ℕ} (deg : n * m.scale 0 = B) (b0 : 0 < b) (B0 : 0 < B) (g0 : 0 < g) (big : b < g ^ 2 * B) (fine : Fine (b / B) g η)
    (wears : ∀ ⦃X : Samp K Q.P⦄ ⦃x c⦄, 0 ≤ c → X.HasRank γ x → IsLow Q γ X c → (X.map red).SampledCutSharesBounded γ ((Q.member m ^ n).map red) ((1 + η) * (c / B) + η) η) :
    IsFibre Q γ ((Q.member m ^ n).map red) ((1 / 2) ^ n) B ∧ ∀ᶠ N in frames Q γ b, N.Fills γ ((Q.member m ^ n).map red) ((1 / 2) ^ n) B (8 * g) := by
  have := h.generic.isMean
  have v : IsFibre Q γ ((Q.member m ^ n).map red) ((1 / 2) ^ n) B := deg ▸ isFibre_pow m n
  refine ⟨v, (h.upper v ((1 + g ^ 2) * B) (by linarith) (2 * B) (by positivity)).mp (eventually_frames.2 ?_)⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos (pow_pos g0 2)), nhdsWithin_le_nhds (ContinuousAt.eventually_lt (x₀ := 0)
    (f := fun ε => (1 + η) * ((b + ε) / B) + η) (by fun_prop) continuousAt_const (by simpa using fine.2.2))] with ε ⟨e, small⟩ lt
  refine .of_forall fun t N Z ⟨low, ⟨L, k, eq⟩, rank, lower, _⟩ high => ?_
  have r := k.hasRank h.generic; have := N.unit_pos; have := N.rank_pos
  have w := (wears (by positivity) r ⟨Z, low, k⟩).mono (le_of_lt lt) fine.2.1
  replace r := r.map red
  rw [eq] at w r; rw [rank_sysOver, rank] at r
  have half (z) : ((Q.member m ^ n).map red).rank z = (1 / 2) ^ n := by simp
  have key := w.yomdin half (ν := B * N.unit)
  rw [(r.mul (.of_forall half)).mean_eq, r.mean_eq, Weight.IsMean.mass_eq, one_mul, one_mul,
    show (1 + g ^ 2 / 2) * (b / B) * (B * N.unit) = (1 + g ^ 2 / 2) * (b * N.unit) by field_simp] at key
  refine key (le_trans ?_ (lower.trans (hull_mono _ _ (le_mul_of_one_le_left (by positivity) (by nlinarith))))) (by simpa only [mul_assoc] using high)
  linear_combination b * N.unit * N.rank * (small + (pow_pos g0 4).le / 2)

def curve : Curve K.Res γ where
  Has := IsFibre Q γ
  one := ⟨1, 0, 1, .one, .one, by simp, by simp, rfl⟩
  mul := by rintro _ _ _ _ _ _ ⟨_, _, _, d, l, rfl, rfl, rfl⟩ ⟨_, _, _, d', l', rfl, rfl, rfl⟩; exact ⟨_, _, _, d.mul d', l.mul l', by simp, by simp, rfl⟩
  pos := fun ⟨_, _, _, d, _, _, e, _⟩ => e ▸ d.over.pos
  rank := by rintro _ _ _ ⟨_, _, _, -, l, rfl, rfl, -⟩; exact (l.hasRank h.generic).map red
  irreducible := by rintro _ _ _ _ ⟨_, _, _, -, l, rfl, -⟩; exact h.exists_hasRank l
  frames := frames Q γ
  neBot := h.frames_neBot
  has_frame _ lt := eventually_frames.2 <| mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 lt)) fun ε e => .of_forall fun _ _ Z ⟨low, ⟨L, k, eq⟩, rank, _, _⟩ =>
    ⟨_, _, L, (low.mono (le_sub_iff_add_le'.1 e.2.le)).degrees f, k, eq, by simpa, rfl⟩
  upper y _ := h.upper y
  blocks := cuttingBlockFilter Q
  blocks_neBot := ⟨fun no => by
    obtain ⟨B, p, no⟩ := ((eventually_gt_atTop 0).and (eventually_cuttingBlockFilter.1 (eventually_false_iff_eq_bot.2 no))).exists
    exact no.exists.choose_spec.exists.choose_spec p⟩
  block {ε} e := eventually_cuttingBlockFilter.2 <| .of_forall fun B => Nat.hyperfilter_le_atTop <| by
    filter_upwards [eventually_gt_atTop 0, ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul B).eventually_le_const
      (show _ < ε by simpa)] with n n0 small
    refine .of_forall fun r p => ⟨?_, by simp, small⟩
    convert isFibre_pow (Q := Q) (γ := γ) (.of (B / n) r) n; rw [Member.of_zero (by positivity)]; field_simp
  tendsto := tendsto_atTop.2 fun c => eventually_cuttingBlockFilter.2 <| (eventually_ge_atTop c).mono fun _ l => by simp [l]
  fills {b ε} b0 e := eventually_cuttingBlockFilter.2 <| by
    have g0 : 0 < ε / 8 := by positivity
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (pow_pos g0 2)).eventually_gt_atTop b] with B B0 big
    obtain ⟨η, fine⟩ := exists_fine (div_pos b0 B0) g0
    filter_upwards [Nat.hyperfilter_le_atTop ((eventually_gt_atTop 0).and (h.sharp η fine.1))] with n ⟨n0, sharp⟩
    have d : 0 < B / n := by positivity
    have eq : n * (B / n) = B := by field_simp
    filter_upwards [sharp (max (B / n) (B / n)⁻¹) (by positivity)] with r sharp _
    specialize sharp (B / n) ⟨inv_le_of_inv_le₀ d (le_max_right ..), le_max_left ..⟩
    rw [eq] at sharp
    simpa only [mul_div_cancel₀ ε (by norm_num : (8 : ℝ) ≠ 0)] using (h.fills (by rwa [Member.of_zero d]) b0 B0 g0 big fine sharp).2
  knife {b c ε} b0 lt e := eventually_cuttingBlockFilter.2 <| ((tendsto_id.const_mul_atTop e).eventually_ge_atTop _).mono fun _ big =>
    (h.knife b0 lt e big).mono fun _ k => k.mono fun _ ⟨M, ⟨_, low, l⟩, cut⟩ _ =>
      ⟨_, _, ⟨_, _, M, low.degrees f, l, rfl, (l.mean_rank h.generic).symm, rfl⟩, cut⟩

theorem old (z : Member) (n : ℕ) : ((Q.member z ^ n).map red).HasMeanExchangeableKernel γ := by
  have := h.generic.generic_values_condition_pieces (Q.values_member γ z)
  have : (Q.member z).HasMeanExchangeableKernel γ := inferInstanceAs ((sampledSystem₂ ⊤ (Q.value · z)).HasMeanExchangeableKernel γ)
  infer_instance

theorem balanced {z : Member} {n m : ℕ} {X a T} {c θ ν : ℝ} (g0 : 0 < g) (b0 : 0 < b) (t0 : 0 < θ) (c0 : 0 < c) (m0 : 0 < m)
    (power : ∀ᶠ N in h.curve.frames c, N.Fills γ ((Q.member z ^ n).map red ^ m) (((1 / 2) ^ n) ^ m) m (g ^ 4)) (d : Degrees S f a X) (lt : c + a 0 < b)
    (l : Q.IsLattice γ X T) (ν0 : 0 < ν) (flat : T.BalancedAt γ θ (g ^ 3) (b * ν))
    (high : (T * (Q.member z ^ n) ^ m).hull γ (2 * (m * ν)) ≤ (1 + g ^ 3) * (m * ν) * γ (T * (Q.member z ^ n) ^ m).rank) :
    (T * (Q.member z ^ n) ^ m).BalancedAt γ θ (11 * g) (m * ν) := by
  have := h.generic.isMean
  have eq : b / m * (m * ν) = b * ν := by field_simp
  rw [BalancedAt, ← mul_assoc] at flat ⊢
  refine (h.steady_lattice l).yomdin (θ := θ) (v := ((1 / 2) ^ n) ^ m) (d := b / m) (by simp) (fun Y i => ?_) (by rw [eq]; exact flat) high
  have t : h.curve.Has (Y.map red) X.rank (a 0) := ⟨X, a, Y, d, l.iso i, rfl, rfl, rfl⟩
  have := h.curve.neBot c0
  obtain ⟨N, frame, lo, hi⟩ := ((h.curve.has_frame c0 (lt_add_one c)).and (power.and (h.curve.upper t c0 b lt m m.cast_nonneg))).exists
  have := N.unit_pos
  rw [Samp.map_pow]
  exact wears (Λ := m * N.unit) (h.curve.rank t) (h.curve.rank frame) (.of_forall (x := ((1 / 2) ^ n) ^ m) (by simp)) (by simp) lo
    (hi.trans_eq (by field_simp)) N.rank_pos

omit h in
theorem eventually_balanced (g0 : 0 < g) (g1 : g ≤ 1) (b0 : 0 < b) {θ : ℝ} (t0 : 0 < θ) (P : Type) (γ : Weight P) [γ.IsMean] : ∃ η > 0, ∀ᶠ m : ℕ in atTop,
    ∀ {f value x y}, letI Q : Sample S f := ⟨P, value, x, y⟩; Rules Q γ → ∀ {z : Member} {n : ℕ}, n * z.scale 0 = 1 →
    (∀ ⦃X : Samp K P⦄ ⦃x c⦄, 0 ≤ c → X.HasRank γ x → IsLow Q γ X c → (X.map red).SampledCutSharesBounded γ ((Q.member z ^ n).map red) ((1 + η) * (c / 1) + η) η) →
    ∀ {X a T} {ν : ℝ}, Degrees S f a X → a 0 ≤ (1 - g ^ 3 / 4) * b → Q.IsLattice γ X T → 0 < ν → T.BalancedAt γ θ (g ^ 3) (b * ν) →
      (T * (Q.member z ^ n) ^ m).hull γ (2 * (m * ν)) ≤ (1 + g ^ 3) * (m * ν) * γ (T * (Q.member z ^ n) ^ m).rank →
      (T * (Q.member z ^ n) ^ m).BalancedAt γ θ (11 * g) (m * ν) := by
  obtain ⟨ε, e, eε⟩ : ∃ ε > 0, 15 * ε = g ^ 4 := ⟨g ^ 4 / 15, by positivity, by ring⟩
  have e' : 0 < ε ^ 4 / 64 := by positivity
  obtain ⟨c, c0, small⟩ := exists_between (lt_min (pow_pos e' 2) (lt_min e' (by positivity : 0 < g ^ 3 / 4 * b)))
  simp only [lt_min_iff] at small
  obtain ⟨η, fine⟩ := exists_fine (div_pos c0 one_pos) e'
  refine ⟨η, fine.1, ?_⟩
  filter_upwards [Curve.eventually_fills (K := K.Res) (w := γ) e (by linarith [pow_le_one₀ (n := 4) g0.le g1]), eventually_gt_atTop 0]
    with m power m0 f value x y h z n deg sharp X a T ν d low l ν0 flat high
  obtain ⟨fibre, fills⟩ := h.fills deg c0 one_pos e' (by linarith) fine sharp
  have block (Q : Sample S f) : ((Q.member z ^ n).map red).size = 1 ∧ ∀ x, ((Q.member z ^ n).map red).rank x = (1 / 2) ^ n := by simp
  specialize block ⟨P, value, x, y⟩
  rw [show 8 * (ε ^ 4 / 64) = ε ^ 4 / 8 by ring] at fills
  specialize @power h.curve _ _ _ (h.old z n) fibre block.1 block.2 c0 (by linarith) fills
  rw [eε] at power
  exact h.balanced g0 b0 t0 c0 m0 power d (by linarith) l ν0 flat high

end Rules
end RankTwoForms.Heights.Gauss
