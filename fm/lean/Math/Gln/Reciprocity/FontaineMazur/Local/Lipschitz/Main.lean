import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Doubling
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Curves
import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Equidistributed
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor

noncomputable section

open NumberField
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

open Cover Principle

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G)

theorem gauge_len_eq_zero_iff {N : Level Ω} {M : ℝ≥0} {x : Pt K} :
    (T.gauge N M).len x = 0 ↔ x.u = 0 ∧ T.gal x.sheet ∈ N ∧ (M = 0 ∨ T.rep x.sheet = 1) := by
  have := T.lieDist_nonneg x.sheet 1
  have ne : (1 + M : ℝ) ≠ 0 := by positivity
  rw [gauge_len, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [ne, lieDist_eq_zero]
  tauto

theorem exists_lipschitz_one {N : Level Ω} {M : ℝ≥0} {A : ℝ} {D : Pt K → ℝ} (one : 1 ≤ A) (nonneg : ∀ x, 0 ≤ D x)
    (le : ∀ x, D x ≤ 1) (lip : (T.gauge N M).Lipschitz A D) :
    ∃ M' : ℝ≥0, 1 + M' = A * (1 + M) ∧ (T.gauge N M').Lipschitz 1 D := by
  obtain ⟨M', eq⟩ : ∃ M' : ℝ≥0, 1 + M' = A * (1 + M) :=
    ⟨⟨A * (1 + M) - 1, by nlinarith [M.coe_nonneg]⟩, add_sub_cancel ..⟩
  refine ⟨M', eq, fun x y => ?_⟩
  have h := lip x y
  have lie := T.lieDist_nonneg (x⁻¹ * y).sheet 1
  simp only [Gauge.dist, gauge_len, one_mul] at h ⊢
  split_ifs at h ⊢
  · rw [eq]
    linarith [mul_le_mul_of_nonneg_right (by linarith : A * M ≤ M') lie]
  · exact le_add_of_nonneg_of_le (by positivity) (abs_sub_le_of_nonneg_of_le (nonneg x) (le x) (nonneg y) (le y))

theorem exists_curves_zero : ∃ c : ℝ, 2 ≤ c ∧ ∀ N : Level Ω, ∃ C : T.Curves G (T.gauge N 0),
    HasMeasures T.toSites (T.gauge N 0) C.curve ∧ C.bad = Primes.ramified N.Fixed ∧
    ∀ B, c + logRootDiscr N.Fixed ≤ B → (∀ p ∈ Primes.ramified N.Fixed, (p : ℝ) ≤ B) → C.BoundedBy B := by
  obtain ⟨c, two, doubling⟩ := T.exists_doubling
  refine ⟨c + 4, by linarith, fun N => ?_⟩
  obtain ⟨V, Q, cover⟩ := T.galoisCover N
  have disc := logRootDiscr_nonneg N.Fixed
  have f : Lipschitz.Descends (T.gauge N 0) (N.res.comp T.gal) :=
    ⟨cover.continuous, cover.surjective, fun x => T.gauge_len_eq_zero_iff.trans (by simp [Pt.ext_iff])⟩
  have m : Lipschitz.Modest (Lipschitz.down (N.res.comp T.gal) (T.gauge N 0).len) Q (logRootDiscr N.Fixed + 6) := by
    refine ⟨Lipschitz.abs_u_le_down, Kernel.exists_tame cover.hasCurve, fun {D t} ht hD le lip => ?_⟩
    have := cover.hasCurve.conductorLE (x := 1) (M := 1) hD (one_le_pow₀ (n := 2) ht) (le 1) fun v => by
      have := (le_abs_self _).trans (f.lip_iff.1 lip 1 ⟨v, 1⟩)
      have e : project (N.res.comp T.gal) ⟨v, 1⟩ = ⟨v, 1⟩ := Pt.ext rfl (map_one (N.res.comp T.gal))
      simpa [Gauge.dist, e] using this
    simp only [Real.log_pow, show (1 : Pt Gal(N.Fixed/ℚ)).freq = 1 by simp, Nat.cast_ofNat] at this
    nlinarith [Real.log_le_self (zero_le_one.trans ht)]
  obtain ⟨C, measures, bad, conductor⟩ := Lipschitz.exists_curves cover f m fun h =>
    tendsto_frobeniusSum_galois _ h.continuous h.hasCompactSupport
  exact ⟨C, measures, bad, fun B le primes => ⟨by linarith, by rwa [bad],
    Lipschitz.doubling_mono (doubling _ _) (by linarith), conductor B (by linarith)⟩⟩

theorem exists_curves : ∃ c : ℝ, 2 ≤ c ∧ ∀ (N : Level Ω) (M : ℝ≥0), M = 0 ∨ T.LogConductor →
    ∃ C : T.Curves G (T.gauge N M), HasMeasures T.toSites (T.gauge N M) C.curve ∧
      C.bad ⊆ T.bad ∪ Primes.ramified N.Fixed ∧ ∀ B, c * (1 + logRootDiscr N.Fixed + Real.log (1 + M)) ≤ B →
        (∀ p ∈ Primes.ramified N.Fixed, (p : ℝ) ≤ B) → C.BoundedBy B := by
  have disc (N : Level Ω) := logRootDiscr_nonneg N.Fixed
  have log (M : ℝ≥0) : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by simp)
  obtain ⟨a, two, finite⟩ := T.exists_curves_zero
  obtain ⟨b, -, doubling⟩ := T.exists_doubling
  have hγ : T.LogConductor → T.LogConductor := id
  choose! γ hγ using hγ
  obtain ⟨c, ac, bc, γc, badc⟩ := ((Filter.eventually_ge_atTop a).and ((Filter.eventually_ge_atTop b).and
    ((Filter.eventually_ge_atTop (3 * |γ|)).and
      (T.bad.eventually_all.2 fun p _ => Filter.eventually_ge_atTop (p : ℝ))))).exists
  refine ⟨c, two.trans ac, fun N M either => ?_⟩
  obtain rfl | ne := eq_or_ne M 0
  · obtain ⟨C, measures, bad, bound⟩ := finite N
    exact ⟨C, measures, by simp [bad], fun B le => bound B (by nlinarith [disc N, log 0])⟩
  obtain ⟨K', _, _, law, π, V, Q, cover, sub, ker⟩ := T.jointCover N
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + logRootDiscr N.Fixed + Real.log (1 + M) := ⟨_, rfl⟩
  have one : 1 ≤ s := by linarith [disc N, log M]
  have f : Lipschitz.Descends (T.gauge N M) π :=
    ⟨cover.continuous, cover.surjective, fun x => T.gauge_len_eq_zero_iff.trans (by simp [Pt.ext_iff, ker, ne])⟩
  have m : Lipschitz.Modest (Lipschitz.down π (T.gauge N M).len) Q (c * s) := by
    refine ⟨Lipschitz.abs_u_le_down, Kernel.exists_tame cover.hasCurve, fun {D t} ht hD le lip => ?_⟩
    obtain ⟨M', eq, lip'⟩ := T.exists_lipschitz_one (D := D ∘ project π) (one_le_pow₀ ht) (fun _ => hD.nonneg _)
      (fun _ => le _) (f.lip_iff.1 lip)
    refine le_trans (neg_le_neg ?_) (hγ (either.resolve_left ne) N cover ker M' hD le lip')
    calc _ ≤ |γ| * (3 * (s * t)) := mul_le_mul (le_abs_self γ) (by
            rw [eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
            nlinarith [Real.log_le_self (zero_le_one.trans ht)]) (by linarith [disc N, log M']) (abs_nonneg γ)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right γc (by positivity : 0 ≤ s * t)]
  obtain ⟨C, measures, bad, conductor⟩ := Lipschitz.exists_curves cover f m (Lipschitz.tendsto_frobeniusSum cover.hasCurve)
  rw [← bad] at sub
  refine ⟨C, measures, sub, fun B le primes => ?_⟩
  rw [← hs] at le
  have cB : c ≤ B := by nlinarith
  exact ⟨by linarith, fun p hp => (Finset.mem_union.1 (sub hp)).elim (fun h => (badc p h).trans cB) (primes p),
    Lipschitz.doubling_mono (doubling _ _) (by linarith), conductor B le⟩

end FontaineMazurTheory.Local.Tower
