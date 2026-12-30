import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.ApproximateMatching
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.FrobeniusCommutes

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop}

namespace Matching

theorem exists_tendsto {T : Type*} {F : Ultrafilter T} {u : T → RealAddress} {r : ℝ} (h : ∀ᶠ ω in F.1, ‖u ω‖ ≤ r) : ∃ x, Tendsto u F.1 (𝓝 x) :=
  ((isCompact_closedBall (0 : RealAddress) r).ultrafilter_le_nhds' (F.map u) (h.mono fun _ => mem_closedBall_zero_iff.2)).imp fun _ => And.right

theorem Pair.Fits.mono {ω : Pair 𝒞 good} {R ε ε' a μ ρ ρ'} (h : ω.Fits R ε a μ ρ) (e : ε ≤ ε') (l : ρ' ≤ ρ) : ω.Fits R ε' a μ ρ' :=
  fun u m => (h u (m.trans l)).trans e

namespace Laws
variable (H : Laws 𝒞 good)
include H

theorem exists_linear {F : Ultrafilter (Pair 𝒞 good)} (c : Collides F.1) {μ : Pair 𝒞 good → Addr} {ρ : Pair 𝒞 good → ℝ} (p : ∀ ω, 0 < ρ ω) {C : ℝ}
    (h : ∀ u : Pair 𝒞 good → RealAddress, (∀ᶠ ω in F.1, ‖u ω‖ ≤ 2 * ρ ω) → ∃ x, ‖x‖ ≤ C ∧ Matched F u fun ω => reRight (μ ω) (u ω) + x) :
    ∃ z, ∀ u : Pair 𝒞 good → RealAddress, (∀ᶠ ω in F.1, ‖u ω‖ ≤ 2 * ρ ω) → Matched F u fun ω => reRight (μ ω + re ((ρ ω)⁻¹ • z)) (u ω) := by
  obtain ⟨z, -, one⟩ := h (fun ω => ρ ω • realPart₂ 1) <| .of_forall fun ω => by
    rw [norm_smul_of_nonneg (p ω).le, ← size_eq]; nlinarith [p ω, size_one_le]
  refine ⟨z, fun u b => ?_⟩
  obtain ⟨x, -, m⟩ := h u b
  obtain ⟨v, t⟩ := exists_tendsto (u := fun ω => (ρ ω)⁻¹ • u ω) (r := 2) <| b.mono fun ω b => by
    rwa [norm_smul_of_nonneg (inv_pos.2 (p ω)).le, inv_mul_le_iff₀' (p ω)]
  have k (n : ℕ) : n * ‖x - reRight (re z) v‖ ≤ C + ‖reRight (re z)‖ * 1 := by
    obtain ⟨d, int, near⟩ := exists_rational_near one_ne_zero ((n : ℝ) • v) one_pos
    obtain ⟨y, a, k⟩ := h (fun ω => (n : ℝ) • u ω - reLeft (addr d) (ρ ω • realPart₂ 1)) <| by
      filter_upwards [((t.const_smul (n : ℝ)).const_sub (realPart₂ (addr d))).norm.eventually_le_const (near.trans one_lt_two)] with ω l
      have := p ω
      grw [← l, mul_comm, ← norm_smul_of_nonneg this.le, smul_sub, smul_comm (ρ ω), smul_inv_smul₀ this.ne', map_smul, ← realPart₂_mul_left, mul_one, norm_sub_rev]
    have e : (n : ℝ) • x - reLeft (addr d) z - y = 0 := (((m.nsmul H c n).sub H c (one.left d fun _ => integral_mul_mem_lattice int)).sub H c k).eq_zero H c (fun _ => sub_self _) fun ω => by
      have e v : reLeft (addr d) (reRight (μ ω) v) = reRight (μ ω) (reLeft (addr d) v) := re_injective (by simp [mul_assoc])
      simp only [Pi.sub_apply, Pi.smul_apply, map_add, map_sub, map_smul, smul_add, e]; abel
    grw [← a, ← (reRight (re z)).le_opNorm_of_le near.le, ← norm_add_le, ← sub_eq_zero.1 e, map_sub, ← realPart₂_mul_right, reLeft_apply, sub_add_sub_cancel, map_smul,
      ← smul_sub, norm_smul, Real.norm_natCast]
  obtain rfl : x = reRight (re z) v := by
    by_contra e
    obtain ⟨n, l⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 e) (C + ‖reRight (re z)‖ * 1)
    exact (k n).not_gt (by rwa [← nsmul_eq_mul])
  refine m.of_tendsto ((tendsto_sub_nhds_zero_iff.2 (((reRight (re z)).continuous.tendsto v).comp t)).congr fun ω => ?_)
  have : reRight (re z) ((ρ ω)⁻¹ • u ω) = reLeft (re (u ω)) ((ρ ω)⁻¹ • z) := by rw [map_smul, map_smul]; rfl
  rw [Function.comp, this]; simp only [reRight_apply, reLeft_apply, mul_add, map_add]; abel

theorem tendsto_of_fits : ∃ ε > 0, ∀ᶠ R in atTop, ∀ {F : Ultrafilter (Pair 𝒞 good)} {ν r}, Collides F.1 → (∀ᶠ ω in F.1, ‖ν ω‖ ≤ r) →
    (∀ ρ, ∀ᶠ ω in F.1, ω.Fits R ε 𝒞.ruler (1 + re (ν ω)) ρ) → Tendsto ν F.1 (𝓝 0) := by
  obtain ⟨δ, p, clear⟩ := H.windows.clear
  have q : 0 < δ / 4 := by positivity
  refine ⟨_, q, clear.mono fun R clear F ν _ c b fit => ?_⟩
  obtain ⟨x, t⟩ := exists_tendsto b
  obtain rfl | n := eq_or_ne x 0; exact t
  obtain ⟨k, m⟩ := exists_mem_shell n
  obtain ⟨r, r0, near⟩ := exists_gap_le good 𝒞.ruler q
  let u := realPart₂ (dil ^ k).1.1
  obtain ⟨ω, fit, c, t⟩ := ((fit ‖u‖).and <| (c.gap_le 𝒞.ruler R ‖u‖ q).and <| ((dilRe k).continuous.tendsto x).comp t (Metric.closedBall_mem_nhds _ r0)).exists
  specialize fit u le_rfl; specialize clear ω.P ω.y' ω.right (re u) _ m
  rw [← realPart₂_mul_right, mul_add, mul_one, map_add, dil_mul_comm, realPart₂_mul_dil, realPart₂_realAddress] at fit; rw [← map_add] at clear
  linarith [near ω R u (u + dilRe k x) (u + dilRe k (ν ω)) (by simpa using mem_closedBall_iff_norm'.1 t), c u le_rfl,
    𝒞.meanGap_triangle ω.P R 𝒞.ruler ω.y' ω.y ω.y' (re u) (re u) (re (u + dilRe k x)), 𝒞.meanGap_comm ω.P R 𝒞.ruler ω.y ω.y' (re u) (re u)]

theorem eventually_fits (ch : 𝒞.Charts (Fin 2)) : ∃ δ > 0, ∀ ε > 0, ε ≤ δ → ∀ s : Finset 𝒞.A, 𝒞.ruler ∈ s → (∀ a ∈ s, Plain a) → ∀ᶠ R in atTop, ∀ r > 0,
    ∀ F : Ultrafilter (Pair 𝒞 good), Collides F.1 → ∀ᶠ ω in F.1, ∀ n : ℕ, ∃ ν, ‖ν‖ ≤ r ∧ ∀ a ∈ s, ω.Fits R ε a (1 + re ν) (2 ^ n) := by
  obtain ⟨δ₁, p₁, C, h₁⟩ := H.exists_matched ch
  obtain ⟨δ₂, p₂, h₂⟩ := H.tendsto_of_fits
  refine ⟨_, lt_min p₁ p₂, fun ε p l s ruler plain => ?_⟩
  choose! η q add using fun a m => H.gap_add_le (plain a m) p
  filter_upwards [h₁, h₂, s.eventually_all.2 add] with R h₁ h₂ add r r0 F c
  let S (ω : Pair 𝒞 good) (n : ℕ) := ∃ ν, ‖ν‖ ≤ r ∧ ∀ a ∈ s, ω.Fits R ε a (1 + re ν) (2 ^ n)
  have start n : ∀ᶠ ω in F.1, S ω n := (s.eventually_all.2 fun a _ => c.gap_le a R (2 ^ n) p).mono fun ω h =>
    ⟨0, by simpa using r0.le, fun a m u b => by simpa using h a m u b⟩
  by_contra bad
  obtain ⟨n, last⟩ := (skolem (P := fun ω n => S ω n ∧ ¬ S ω (n + 1))).1 <| ((Ultrafilter.eventually_not.2 bad).and (start 0)).mono fun ω ⟨a, b⟩ => by
    by_contra! h; exact a fun n => n.rec b h
  have wide : Tendsto (fun ω => (2 : ℝ) ^ n ω) F.1 atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp <| tendsto_atTop.2 fun k => by
    filter_upwards [start k, last] with ω ⟨ν, a, b⟩ h
    exact le_of_not_gt fun l => h.2 ⟨ν, a, fun a m => (b a m).mono le_rfl (pow_le_pow_right₀ one_le_two l)⟩
  obtain ⟨ν, fit⟩ := skolem.1 (last.mono fun _ => And.left)
  have t := h₂ c (fit.mono fun _ => And.left) fun ρ => (fit.and (wide.eventually_ge_atTop ρ)).mono fun _ h => (h.1.2 _ ruler).mono (le_min_iff.1 l).2 h.2
  obtain ⟨z, m⟩ := H.exists_linear c (fun ω => by positivity) <| h₁ (μ := fun ω => 1 + re (ν ω)) c
    (by simpa using ((continuous_re.tendsto 0).comp t).const_add 1) wide (fit.mono fun _ h => (h.2 _ ruler).mono (le_min_iff.1 l).1 le_rfl)
  have next a (k : a ∈ s) : ∀ᶠ ω in F.1, ω.Fits R ε a (1 + re (ν ω + (2 ^ n ω : ℝ)⁻¹ • z)) (2 ^ (n ω + 1)) := by
    by_contra bad
    simp only [← Ultrafilter.eventually_not, Pair.Fits, not_forall, exists_prop, pow_succ', map_add, ← add_assoc] at bad
    obtain ⟨u, bad⟩ := skolem.1 bad
    obtain ⟨ω, bad, add, c⟩ := (bad.and <| (add a k c (m u (bad.mono fun _ => And.left))).and (c.gap_le a R 0 (q a k))).exists
    exact bad.2 (by simpa only [zero_add] using add 0 0 (c 0 (by simp)))
  obtain ⟨ω, a, b⟩ := (last.and <| ((t.add (wide.inv_tendsto_atTop.smul_const z)).norm.eventually_le_const (u := r) (by simpa)).and (s.eventually_all.2 next)).exists
  exact a.2 ⟨_, b⟩

theorem matching (ch : 𝒞.Charts (Fin 2)) : 𝒞.Matching good := fun s plain ε p => by
  classical
  obtain ⟨δ, q, h⟩ := H.eventually_fits ch
  filter_upwards [h _ (lt_min p q) (min_le_right ..) (insert 𝒞.ruler s) (by simp) (Finset.forall_mem_insert .. |>.2 ⟨plain_ruler, plain⟩)] with R h O o
  obtain ⟨r, r0, sub⟩ := exists_re_mem (V := (1 + ·) ⁻¹' O) ((continuous_const_add 1).tendsto' 0 1 (add_zero _) o)
  by_contra! bad
  choose P y y' g g' near bad using fun i : Finset 𝒞.A × ℕ => bad i.1 (1 / (i.2 + 1)) (by positivity)
  let ω i : Pair 𝒞 good := ⟨P i, y i, y' i, g i, g' i⟩
  specialize h r r0 (.map ω (.of atTop)) fun a ε p => by
    obtain ⟨n, l⟩ := exists_nat_one_div_lt p
    exact Ultrafilter.of_le atTop <| (eventually_ge_atTop ({a}, n)).mono fun i h => (near i a (h.1 (by simp))).trans ((Nat.one_div_le_one_div h.2).trans l.le)
  obtain ⟨i, h⟩ := (eventually_map.1 h).exists
  let S (n : ℕ) := {ν | ‖ν‖ ≤ r ∧ ∀ a ∈ insert 𝒞.ruler s, (ω i).Fits R (min ε δ) a (1 + re ν) (2 ^ n)}
  have c n : IsClosed (S n) := by
    refine (isClosed_le continuous_norm continuous_const).and ?_
    simp only [Pair.Fits, Pair.gap, re_reRight, Set.ofPred_forall]
    iterate 4 refine isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) continuous_const
  obtain ⟨ν, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h => ⟨h.1, fun a m => (h.2 a m).mono le_rfl (pow_le_pow_right₀ one_le_two n.le_succ)⟩) h
    ((isCompact_closedBall 0 r).of_isClosed_subset (c 0) fun _ h => mem_closedBall_zero_iff.2 h.1) c
  rw [Set.mem_iInter] at m
  obtain ⟨a, k, bad⟩ := bad i _ (sub ν (m 0).1)
  refine bad fun u => ?_
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖u‖ one_lt_two
  rw [← re_reRight]; exact ((m n).2 a (by simp [k]) u l.le).trans (min_le_left ..)

end Laws
end Matching

variable (h : 𝒞.IsAlgebraic) (ch : 𝒞.Charts (Fin 2)) (W : 𝒞.Windows good) (T : 𝒞.Translation good)
include h ch W T

theorem Coords.matching : 𝒞.Matching good := Matching.Laws.matching ⟨h, W, T⟩ ch

theorem Coords.commutes : 𝒞.Commutes good := Matching.Laws.commutes ⟨h, W, T⟩ ch

end SteinbergRankThree.Separation
