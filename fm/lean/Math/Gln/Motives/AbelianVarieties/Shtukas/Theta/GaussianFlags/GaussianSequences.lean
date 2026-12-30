import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.GaussianTail
import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.StepsOneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Average.Tame
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

theorem ct_clip_eq_of_lt_of_le (y : GaussianFoundations.Flag L) {a b t : ℝ} (h : a < t) (k : t ≤ b) : ct (clip y a b) t = ct y t := by
  simp only [ct, clip_apply_eq_ite, h.not_ge, k, ↓reduceIte]

theorem dist_le_of_cap {y z : GaussianFoundations.Flag L} {b ε u : ℝ} (hb : 0 < b) (hε : 0 < ε) (hu : 0 < u) (p : y ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * u))) (GaussianFoundations.Flag.const (b * u)))
    (q : z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * u))) (GaussianFoundations.Flag.const (b * u))) (h : dist₁ y z ≤ ε ^ 2 / (2 * b) * u) : dist y z ≤ ε * u := by
  have n : 0 ≤ b * u := by positivity
  have := (Average.dist_sq_le_d1 (FiniteCoverTheory.Flags.InCap.le_shift p q) (FiniteCoverTheory.Flags.InCap.le_shift q p)).trans (mul_le_mul_of_nonneg_left h (by linarith))
  exact le_of_sq_le_sq (this.trans (le_of_eq (by field_simp; ring))) (by positivity)

end

theorem exists_grid {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : ∃ (m : ℕ) (a δ : ℝ), 0 < a ∧ 0 < δ ∧ -b + m * a = b ∧
    ∀ {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {u : ℝ} (y : GaussianFoundations.Flag L) {z : GaussianFoundations.Flag L}, GaussianFoundations.rk (⊤ : L) = 1 → 0 < u → (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * u))) (GaussianFoundations.Flag.const (b * u))) →
      (∀ j ∈ Finset.Ioc 0 m, dist (ct z ((-b + j * a) * u)) (ct y ((-b + j * a) * u)) ≤ δ) →
      dist₁ z (clip y (-(b * u)) (b * u)) ≤ ε * u := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * b / ε)
  have p : (0 : ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨a, ha, e⟩ : ∃ a > 0, m * a = 2 * b := ⟨2 * b / m, by positivity, by field_simp⟩
  have small : 4 * a ≤ ε := le_of_mul_le_mul_left (by linarith [(div_lt_iff₀ hε).1 hm]) p
  refine ⟨m, a, ε / (8 * b), ha, by positivity, by linarith, fun {L} _ _ _ u y z one hu hz h => ?_⟩
  have top : -(b * u) + m * (a * u) = b * u := by linear_combination u * e
  have hy := clip_mem_Icc_const y (a := -(b * u)) (b := b * u) (neg_le_self (by positivity))
  have k (j : ℕ) (p : 0 < j) (q : j ≤ m) :
      dist (ct z (-(b * u) + j * (a * u))) (ct (clip y (-(b * u)) (b * u)) (-(b * u) + j * (a * u))) ≤ ε / (8 * b) := by
    rw [ct_clip_eq_of_lt_of_le _ (lt_add_of_pos_right _ (by positivity)) (le_trans (by gcongr) top.le),
      show -(b * u) + j * (a * u) = (-b + j * a) * u by ring]
    exact h j (Finset.mem_Ioc.2 ⟨p, q⟩)
  have x := gap_le_grid one (by positivity) (by positivity) (FiniteCoverTheory.Flags.InCap.mono hz le_rfl top.ge) (FiniteCoverTheory.Flags.InCap.mono hy le_rfl top.ge) k
  have x' := gap_le_grid one (by positivity) (by positivity) (FiniteCoverTheory.Flags.InCap.mono hy le_rfl top.ge) (FiniteCoverTheory.Flags.InCap.mono hz le_rfl top.ge)
    fun j p q => (dist_comm _ _).trans_le (k j p q)
  have : a * u * (m * (ε / (8 * b))) = ε / 4 * u := by field_simp; linarith
  rw [d1_eq]
  nlinarith

variable {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)} {σ : ℝ}

structure Gaussian (y : ∀ i, GaussianFoundations.Flag (L i)) (σ : ℝ) : Prop where
  one (i) : GaussianFoundations.rk (⊤ : L i) = 1
  pos : 0 < σ
  tame : I.Tame y
  tendsto (θ) : Tendsto (fun i => GaussianFoundations.rk (ct (y i) (θ * √(I.U i)))) I.𝒰 (𝓝 (tail σ θ))

def Close (y z : ∀ i, GaussianFoundations.Flag (L i)) : Prop := ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)

def Opp (y z : ∀ i, GaussianFoundations.Flag (L i)) : Prop := ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖y i + z i‖ ≤ ε * √(I.U i)

theorem opp_iff : Opp y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖y i + z i‖ ^ 2 ≤ ε * I.U i := by
  refine ⟨fun h ε p => (h √ε (by positivity)).mono fun i k => ?_, fun h ε p => (h (ε ^ 2) (by positivity)).mono fun i k => ?_⟩
  · exact (pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) k 2).trans_eq (by rw [mul_pow, I.sq_sqrt, Real.sq_sqrt p.le])
  · exact le_of_sq_le_sq (by rwa [mul_pow, I.sq_sqrt]) (by positivity)

namespace Gaussian
variable (h : Gaussian y σ)
include h

theorem near (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ a δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ i in I.𝒰, ∀ z t,
    dist (y i) z ≤ δ * √(I.U i) → θ * √(I.U i) ≤ t → t ≤ (θ + a) * √(I.U i) → dist (ct z t) (ct (y i) (θ * √(I.U i))) ≤ ε := by
  have c := continuous_tail h.pos
  have t : Tendsto (fun a => tail σ (θ - a) - tail σ (θ + 2 * a)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨a, ha, lt⟩ := (t.eventually_lt_const (half_pos hε)).exists_gt
  refine ⟨a, min (a * ε / 4) (a / 2), by positivity, min_lt_of_right_lt (half_lt_self ha), ?_⟩
  filter_upwards [((h.tendsto _).sub (h.tendsto _)).eventually_lt_const lt] with i k z t d l r
  have hu := I.sqrt_pos i
  generalize √(I.U i) = u at *
  have au := mul_pos ha hu
  have g (y z : GaussianFoundations.Flag (L i)) (s t) (e : t - s = a * u) (d : dist y z ≤ min (a * ε / 4) (a / 2) * u) : GaussianFoundations.exc (ct y t) (ct z s) ≤ ε / 4 := by
    have := (mul_gap_le y z (s := s) (t := t) (by linarith)).trans ((gap_le_dist (h.one i) y z).trans
      (d.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)))
    rw [e] at this
    exact le_of_mul_le_mul_left (by linarith) au
  have p := (FiniteCoverTheory.Flags.excess_mono_left (ct_le_ct_of_le z l) _).trans (g z (y i) ((θ - a) * u) (θ * u) (by ring) (by rwa [dist_comm]))
  have q := (FiniteCoverTheory.Flags.excess_anti_right _ (ct_le_ct_of_le z r)).trans (g (y i) z ((θ + a) * u) ((θ + 2 * a) * u) (by ring) d)
  rw [GaussianFoundations.dist_eq_excess_add_excess]
  linarith [GaussianFoundations.excess_triangle₄ (ct z t) (ct (y i) ((θ - a) * u)) (ct (y i) (θ * u)),
    GaussianFoundations.excess_triangle₄ (ct (y i) (θ * u)) (ct (y i) ((θ + 2 * a) * u)) (ct z t),
    GaussianFoundations.excess_of_ge₂ (ct_le_ct_of_le (y i) (s := (θ - a) * u) (t := θ * u) (by linarith)),
    GaussianFoundations.excess_of_ge₂ (ct_le_ct_of_le (y i) (s := θ * u) (t := (θ + 2 * a) * u) (by linarith))]

theorem steps (k : Close y z) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, dist (ct (z i) (θ * √(I.U i))) (ct (y i) (θ * √(I.U i))) ≤ ε := by
  obtain ⟨a, δ, p, q, e⟩ := h.near θ hε
  filter_upwards [e, k δ p] with i e k
  exact e _ _ k le_rfl (by gcongr; linarith)

theorem congr (k : Close y z) : Gaussian z σ := by
  refine ⟨h.one, h.pos, I.tame_of_approx fun ε p => ⟨y, h.tame, by simpa only [dist_comm] using k ε p⟩, fun θ =>
    (h.tendsto θ).congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)⟩
  filter_upwards [h.steps k θ p] with i k
  rw [dist_comm] at k
  simpa [Real.dist_eq] using (abs_len_le _ _).trans k

theorem close (t : I.Tame z)
    (k : ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (ct (z i) (θ * √(I.U i))) (ct (y i) (θ * √(I.U i))) ≤ ε) : Close y z := by
  intro ε hε
  have e : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, p, q⟩ := ((eventually_gt_atTop 0).and ((Average.tame_large h.tame e).and (Average.tame_large t e))).exists
  obtain ⟨m, a, δ, ha, hδ, top, g⟩ := exists_grid hb (ε := (ε / 3) ^ 2 / (2 * b)) (by positivity)
  filter_upwards [p, q, (eventually_all_finset (Finset.Ioc 0 m)).2 fun j _ => k (-b + j * a) δ hδ] with i p q k
  have hu := I.sqrt_pos i
  have cz := Average.inCap_clip' (z i) hb (I.U i)
  have := dist_le_of_cap hb e hu cz (Average.inCap_clip' (y i) hb (I.U i)) <| g (y i) (h.one i) hu cz fun j hj => by
    obtain ⟨l, r⟩ := Finset.mem_Ioc.1 hj
    rw [ct_clip_eq_of_lt_of_le _ (by rw [← neg_mul]; gcongr; exact lt_add_of_pos_right _ (by positivity))
      (mul_le_mul_of_nonneg_right (le_trans (by gcongr) top.le) hu.le)]
    exact k j hj
  rw [dist_comm] at this q
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three p this q).trans_eq (by ring))

theorem of_opp (t : I.Tame z) (k : Opp z y) : Gaussian z σ := by
  refine ⟨h.one, h.pos, t, fun θ => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have c := continuous_tail h.pos
  have e : 0 < ε / 3 := by positivity
  have t : Tendsto (fun a => tail σ (θ - a) - tail σ (θ + a)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨a, ha, lt⟩ := (t.eventually_lt_const e).exists_gt
  filter_upwards [Metric.tendsto_nhds.1 (h.tendsto (-(θ - a))) _ e, Metric.tendsto_nhds.1 (h.tendsto (-(θ + a))) _ e,
    opp_iff.1 k (ε / 3 * a ^ 2) (by positivity)] with i p q k
  have hu := I.sqrt_pos i
  obtain ⟨l, r⟩ := rk_ct_add_rk_ct_chebyshev (h.one i) (z i) (y i) (θ * √(I.U i)) (mul_pos ha hu)
  have s : ‖z i + y i‖ ^ 2 / (a * √(I.U i)) ^ 2 ≤ ε / 3 := by
    rwa [div_le_iff₀ (by positivity), mul_pow, I.sq_sqrt, ← mul_assoc]
  rw [← sub_mul, ← neg_mul] at l
  rw [← add_mul, ← neg_mul] at r
  rw [tail_neg h.pos] at p q
  rw [Real.dist_eq, abs_lt] at p q ⊢
  have := antitone_tail σ (sub_le_self θ ha.le)
  have := antitone_tail σ (le_add_of_nonneg_right (a := θ) ha.le)
  constructor <;> linarith

theorem opp (h' : Gaussian z σ)
    (k : ∀ θ, ∀ ε > 0, ∀ᶠ i in I.𝒰, GaussianFoundations.rk (ct (y i) (θ * √(I.U i)) ⊓ ct (z i) (-θ * √(I.U i))) ≤ ε) : Opp y z := by
  intro ε hε
  have e : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, p, q⟩ := ((eventually_gt_atTop 0).and ((Average.tame_large h.tame e).and (Average.tame_large h'.tame e))).exists
  obtain ⟨a, rfl⟩ : ∃ a, ε = 15 * a := ⟨ε / 15, by ring⟩
  have ha : 0 < a := by linarith
  obtain ⟨S, sub, dense⟩ : ∃ S : Finset ℝ, (∀ t ∈ S, -b < t ∧ t < b) ∧ ∀ s, -b ≤ s → s + a < b → ∃ t ∈ S, s < t ∧ t ≤ s + a := by
    refine ⟨{t ∈ (Finset.Icc ⌈-b / a⌉ ⌊b / a⌋).image fun j : ℤ => j * a | -b < t ∧ t < b},
      fun t k => (Finset.mem_filter.1 k).2, fun s l r => ?_⟩
    obtain ⟨j, ⟨u, v⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc ha 0 s
    rw [zero_add, zsmul_eq_mul] at u v
    exact ⟨j * a, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨Int.ceil_le.2 ((div_le_iff₀ ha).2 (by linarith)),
      Int.le_floor.2 ((le_div_iff₀ ha).2 (by linarith))⟩), by linarith, by linarith⟩, u, v⟩
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (a := a ^ 2) (by positivity) (S.card * (4 * (2 * (b + a)) ^ 2))
  have ev := (eventually_all_finset S).2 fun θ _ => (k θ δ hδ).and <|
    ((h.tendsto θ).add (h'.tendsto (-θ))).eventually_const_lt (u := 1 - δ) (by rw [tail_neg h.pos]; linarith)
  filter_upwards [p, q, ev] with i p q ev
  have hu := I.sqrt_pos i
  have cy := Average.inCap_clip' (y i) hb (I.U i)
  have cz := Average.inCap_clip' (z i) hb (I.U i)
  generalize √(I.U i) = u at *
  have key := norm_add_sq_le_of_rk_ct_inf (h.one i) (S := S.image (· * u)) (ε := 4 * δ) (mul_pos ha hu) cy cz (fun s l r => by
    obtain ⟨s, rfl⟩ : ∃ t, s = t * u := ⟨s / u, by field_simp⟩
    obtain ⟨t, m, x, y⟩ := dense s (by nlinarith) (by nlinarith)
    exact ⟨t * u, Finset.mem_image_of_mem _ m, by gcongr, by nlinarith⟩) <| Finset.forall_mem_image.2 fun t m => by
    obtain ⟨l, r⟩ := sub t m
    rw [ct_clip_eq_of_lt_of_le _ (by nlinarith) (by nlinarith), ct_clip_eq_of_lt_of_le _ (by nlinarith) (by nlinarith), ← neg_mul]
    linarith [(ev t m).1, (ev t m).2]
  rw [Finset.card_image_of_injective _ (mul_left_injective₀ hu.ne')] at key
  have s := le_of_sq_le_sq (b := 5 * a * u) (key.trans <| by
    nlinarith [mul_le_mul_of_nonneg_right small.le (sq_nonneg u), sq_nonneg (a * u)]) (by positivity)
  have d := (dist_coneAdd_le₂ _ _ _ _).trans (add_le_add p q)
  rw [norm_eq_dist] at s ⊢
  exact (dist_triangle _ _ 0).trans ((add_le_add d s).trans_eq (by ring))

end Gaussian
end ShtukaTheory.Theta.GaussianFlags
