import Gln.GaussianModel.AllRanks.ShtukaLowerBound.HeightIndependence
import Gln.GaussianModel.AllRanks.CountingFunctions.TailBound

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H H' : Count.Sizes k} {𝒰 : Ultrafilter I} {d : ℕ} {W : I → Sys Ω} {v v' η : ℝ}

set_option maxHeartbeats 800000 in
theorem exists_hull_le (𝓢 : Stable φ H 𝒰 d) (𝓢' : Stable φ H' 𝒰 d) (le : H ⊆ H') (w : Systems k 𝒰 W) (v0 : 0 < v) (v1 : 0 < v') (e : ∀ Λ ≥ 0, 𝓢.hull W Λ = min v Λ)
    (e' : ∀ Λ ≥ 0, 𝓢'.hull W Λ = min v' Λ) (p : 0 < η) (one : η ≤ 1) : ∃ δ > 0, ∀ N, H.Within 𝒰 N 1 δ →
      (∀ s > 0, ∀ᶠ a in atBot, H'.Within 𝒰 (φ.dyadic (N * W) a) 1 s) → 𝓢'.hull (N * W) (2 * v') ≤ (1 + 4 * η) * v' := by
  obtain ⟨ε, q, rfl⟩ : ∃ ε > 0, η = 20 * ε := ⟨η / 20, by positivity, by ring⟩
  refine (𝓢.small (Λ := 2 / ε ^ 4 * v) (ε := ε ^ 3 * v) w (by positivity) (by positivity)).imp fun δ => .imp_right fun small N tiny soft => not_lt.1 fun big => ?_
  replace small := (small N tiny).trans (add_le_add ((e _ (by positivity)).trans_le (min_le_left ..)) le_rfl)
  have low := (𝓢.hull_le_mul_left w tiny.systems v0.le).trans' ((e v v0.le).trans (min_self v)).ge
  have x := tiny.systems.mul w
  generalize N * W = X at small soft big low x
  obtain ⟨M, t, t0, m, lo, lo', hi⟩ : ∃ M t, 0 < t ∧ Systems k 𝒰 M ∧ (∀ Λ ≥ 0, 𝓢.hull M Λ = min (t * v) Λ) ∧ t * v' ≤ 𝓢'.hull (X * M) (t * v') ∧
      𝓢'.hull (X * M) (t * (2 * v')) ≤ t * (v' + ε ^ 5 * v') := by
    obtain ⟨a, l⟩ := ((𝓢'.tendsto_hull_mul soft w (Λ := 2 * v') (by positivity)).eventually_le_const
      (lt_add_of_le_of_pos ((e' _ (by positivity)).trans_le (min_le_left ..)) (by positivity : 0 < ε ^ 5 * v'))).exists
    refine ⟨φ.dyadic W (-a), (2 ^ (-a)) ^ d, by positivity, w.dyadic .., fun _ => 𝓢.hull_dyadic_min w e _,
      le_trans (by rw [𝓢'.hull_dyadic_min w e' _ (by positivity), min_self]) (𝓢'.hull_le_mul_left (w.dyadic ..) x (by positivity)), ?_⟩
    have := 𝓢'.hull_dyadic ((x.dyadic φ a).mul w) (-a) (Λ := 2 * v') (by positivity)
    rw [φ.dyadic_mul, φ.dyadic_dyadic, neg_add_cancel, φ.dyadic_zero] at this
    rw [this]; gcongr
  obtain ⟨P, κ, r, r'⟩ := 𝓢'.exists_reads₂ x (x.mul m)
  obtain ⟨Y, h⟩ : ∃ Y : I → Sys Ω, ∀ᶠ n in 𝒰, ((Y n).IsSub k ((P * X) n) ∧ 20 * ε * ((P * X) n).rank ≤ (Y n).rank) ∧
      (1 + 20 * ε) * v' * κ n ≤ (Y n).hull k ((1 + 20 * ε) * v' * κ n) := by
    refine Eventually.choice (r := fun n (Y : Sys Ω) => (Y.IsSub k ((P * X) n) ∧ 20 * ε * ((P * X) n).rank ≤ Y.rank) ∧ (1 + 20 * ε) * v' * κ n ≤ Y.hull k ((1 + 20 * ε) * v' * κ n)) ?_
    filter_upwards [r.systems, eventually_le_hull r.systems r.pos (by positivity) (big.trans_eq (r.eq (by positivity)).symm)] with n o l
    have z := mul_pos v1 (r.pos n); have := r.pos n
    obtain ⟨Y, σ, sub, i, rank, -, full, up⟩ := exists_minimiser (Λ := (1 + 20 * ε) * v' * κ n) o (by positivity)
    replace up := l.trans ((up _ (by positivity)).trans (add_le_add (Sys.hull_le o.source (by positivity)) le_rfl))
    have s : 20 * ε ≤ σ := le_of_mul_le_mul_left (by nlinarith [mul_nonneg (mul_pos z q).le i.1, mul_pos z q]) z
    exact ⟨Y, ⟨sub, rank ▸ mul_le_mul_of_nonneg_right s o.pos.le⟩, (full (p.trans_le s)).2⟩
  obtain ⟨part, full⟩ := eventually_and.1 h
  have y := IsPart.systems ⟨_, p, part⟩ r.systems
  have ε1 : ε ≤ 1 := by linarith
  have few : 𝓢.hull Y (2 / ε ^ 4 * v) < (1 + ε ^ 2) * v := by
    have := 𝓢.hull_sub_le r.systems p part v0.le (le_mul_of_one_le_left v0.le ((one_le_div (by positivity)).2 ((pow_le_one₀ (n := 4) q.le ε1).trans one_le_two)))
    rw [𝓢.hull_negligible (r.negligible.subset le) x (by positivity), 𝓢.hull_negligible (r.negligible.subset le) x v0.le] at this
    exact lt_of_mul_lt_mul_left (by nlinarith [𝓢.hull_le y v0.le, show 0 < ε ^ 3 * v by positivity]) p.le
  have ym := y.mul m
  have flat : hullIn k 𝒰 (Y * M) κ (t * (2 * v')) - hullIn k 𝒰 (Y * M) κ (t * v') < ε ^ 4 * (t * v') := by
    have := hullIn_sub_le (K := Y * M) (Λ := t * v') (Λ' := t * (2 * v')) (r.systems.mul m) r.pos p ((part.and m).mono fun n ⟨h, o⟩ => by
      simp only [Pi.mul_apply _ M, mul_comm _ (M n), Sys.rank_mul (M n)]
      exact ⟨h.1.mul_left o.source, by linarith [mul_le_mul_of_nonneg_left h.2 o.pos.le]⟩) (by positivity) (by nlinarith)
    rw [mul_assoc P, r'.eq (by positivity), r'.eq (by positivity)] at this
    exact lt_of_mul_lt_mul_left (by linarith [show 0 < t * ε ^ 5 * v' by positivity]) p.le
  obtain ⟨S, μ, s, s'⟩ := 𝓢.exists_reads₂ y m
  have tv := mul_pos t0 v0
  have read {Λ c : ℝ} (z : 0 ≤ Λ) (l : c < min (t * v) Λ) := eventually_le_hull s'.systems s.pos z (l.trans_eq ((s'.eq z).trans (lo Λ z)).symm)
  refine (eventually_const (f := (𝒰 : Filter I))).1 ?_
  filter_upwards [y, m, s.negligible.systems, full, eventually_hull_le s.systems s.pos (by positivity) ((s.eq (by positivity)).trans_lt few),
    ((tendsto_hullIn ym r.pos (by positivity)).sub (tendsto_hullIn ym r.pos (by positivity))).eventually_le_const flat,
    read (Λ := t * v / (1 + 20 * ε)) (c := (1 - ε ^ 2) * (t * v / (1 + 20 * ε))) (by positivity)
      (by rw [min_eq_right (div_le_self tv.le (by linarith))]; exact mul_lt_of_lt_one_left (by positivity) (by nlinarith)),
    read (Λ := 2 * (t * v) / (1 + 20 * ε)) (c := (1 + 19.5 * ε) * (t * v) / (1 + 20 * ε)) (by positivity)
      (lt_min (by rw [div_lt_iff₀ (by positivity)]; nlinarith) (by gcongr; linarith))] with n y m o full few flat lo last
  have κ0 := r.pos n; have μ0 := s.pos n
  obtain ⟨ρ, ρ0, eq⟩ : ∃ ρ > 0, μ n = ρ * ((1 + 20 * ε) * v' * κ n) / v := ⟨v * μ n / ((1 + 20 * ε) * v' * κ n), by positivity, by field_simp⟩
  simp only [Pi.mul_apply, eq] at few flat lo last
  rw [← sub_div, div_le_iff₀ κ0, show t * (2 * v') * κ n = 2 * (t * v' * κ n) by ring] at flat
  have := (controls (u := (1 + 20 * ε) * v' * κ n) (v := t * v' * κ n) 𝓢.rich y o m q (by linarith) ρ0 (by positivity) (by positivity)
    ((mul_le_of_le_one_left (by positivity) (by nlinarith)).trans full) (by convert few using 1 <;> [congr 1; skip] <;> field_simp)
    (by convert lo using 1 <;> [skip; congr 1] <;> field_simp) (by linarith)).hull_le (Λ := 2 * (t * v' * κ n)) y o q.le ρ0.le m (by positivity)
  replace last : ρ * ((1 + 19.5 * ε) * (t * v' * κ n)) ≤ (S n * M n).hull k (ρ * (2 * (t * v' * κ n))) := by convert last using 1 <;> [skip; congr 1] <;> field_simp
  have z : 0 < t * v' * κ n := by positivity
  linarith [le_of_mul_le_mul_left (last.trans this) ρ0, Sys.hull_le (y.mul m).source z.le, mul_le_mul_of_nonneg_right (pow_le_of_le_one q.le ε1 four_ne_zero) z.le, mul_pos q z]

end FormsAsCovers.Blur.True
