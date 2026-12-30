import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Set Real
open FormsAsCovers.Tube (points start stop atomic_smul)
open FormsAsCovers.Graph.Horoball (ball lat move int mem_points mem_lat)
open FormsAsCovers.Graph FormsAsCovers.Boundary.Good
open scoped Matrix RealInnerProductSpace

variable {n : ℕ} {c : Chain n} {w w' x y t t' V : ℝ} {g : GL (Fin n) ℝ} {τ : ℝ → ℝ}

def Tidy (c : Chain n) (w x : ℝ) : Prop := ∀ t < x, t ∈ c.times 1 ∧ ∀ u ∈ points c t, ‖u‖ ≤ w → u = 0

def integralCovectors (c : Chain n) (t : ℝ) : Set (Euc (Fin n)) := {l | ∀ u ∈ points c t, ∃ m : ℤ, m = ⟪l, u⟫}

def Thick (c : Chain n) (w t : ℝ) : Prop := ∀ l ∈ integralCovectors c t, ‖l‖ ≤ w → l = 0

theorem Tidy.mono (h : Tidy c w x) (a : w' ≤ w) (b : y ≤ x) : Tidy c w' y :=
  fun t l => (h t (l.trans_le b)).imp_right fun k u m s => k u m (s.trans a)

theorem integralCovectors_anti : Antitone (integralCovectors c) := fun _ _ l _ h u m => h u (FormsAsCovers.Tube.points_mono c l m)

theorem Thick.mono (h : Thick c w t) (a : w' ≤ w) (b : t ≤ t') : Thick c w' t' := fun l m s => h l (integralCovectors_anti b m) (s.trans a)

theorem thick_of_basis {u : Fin n → Euc (Fin n)} (m : ∀ i, u i ∈ points c t) (short : ∀ i, w * ‖u i‖ < 1) (span : ∀ l, (∀ i, ⟪l, u i⟫ = 0) → l = 0) :
    Thick c w t := fun l h s => span l fun i => by
  obtain ⟨k, e⟩ := h _ (m i)
  have : |(k : ℝ)| < 1 := e ▸ (abs_real_inner_le_norm ..).trans_lt ((mul_le_mul_of_nonneg_right s (norm_nonneg _)).trans_lt (short i))
  rw [← e, Int.abs_lt_one_iff.1 (mod_cast this : |k| < 1), Int.cast_zero]

theorem duration_le (o : Obeys c τ) {h : GL (Fin n) 𝔸} (s : Stays (h⁻¹ • c)) : duration (h⁻¹ • c) ≤ τ (position h) := by
  obtain ⟨i, l⟩ := (o h s).le
  unfold window at l
  linarith [s.age_nonneg (Pi.single i 1), s.mirror.age_nonneg (Pi.single i 1)]

theorem Thick.full (h : Thick c w t) (pos : 0 < w) : Chain.realSpan (c.group 1 t) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro l m
  by_contra ne
  have := h ((w / ‖l‖) • l) (fun u ⟨x, a, b, _⟩ => ⟨0, by
    rw [inner_smul_left, Submodule.inner_left_of_mem_orthogonal (K := Chain.realSpan _) (Submodule.subset_span (show u ∈ real '' (c.group 1 t) from ⟨x, a, b⟩)) m]; simp⟩) (by simp [norm_smul, ne, abs_of_pos pos])
  simp [ne, pos.ne'] at this

theorem sub_le_mul (z : c.z = 0) (o : Obeys c τ) (pos : 0 < w) (a : Thick c ((n + 1) * w) t) (b : Tidy c ((n + 1) * w) x) {m : ℕ}
    (big : (w ^ n)⁻¹ < 2 ^ m * w ^ n) (v : 0 ≤ V) (le : ∀ σ, |σ| ≤ -log (w ^ n) → τ σ ≤ V) : x - t ≤ m * V := by
  by_contra! lt
  have : 0 ≤ m * V := by positivity
  obtain ⟨ε, e, gap⟩ : ∃ ε > 0, x - t = m * V + 4 * ε := ⟨(x - t - m * V) / 4, by linarith, by ring⟩
  have mono := ((c.beginsSharp z).timed 1).mono
  obtain ⟨r, R, rfl⟩ := c.exists_time (b t (by linarith)).1
  obtain ⟨s, S, es⟩ := c.exists_time (b (c.time 1 r + ε) (by linarith)).1
  obtain ⟨s', S', es'⟩ := c.exists_time (b (x - ε) (by linarith)).1
  have rs : r < s := (mono.lt_iff_lt R S).1 (by linarith)
  have inner : c.Inner s := ⟨S, r, rs, (c.full_of_sharp (.sym 1) z R).2 (R.group_time 1 ▸ a.full (by positivity))⟩
  have lasts : Lasts c (w ^ n) V := ⟨z, inner.mirror.2.2 z, v, fun {g} st mem => (duration_le o st).trans <| le _ <| by
    have p : 0 < w ^ n := by positivity
    rw [position, Horoball.absDet_join, abs_neg, abs_le, neg_neg, ← log_inv]
    exact ⟨log_le_log p mem.1, log_le_log (p.trans_le mem.1) mem.2⟩⟩
  have := lasts.time_sub pos big S' inner.mirror.1.1 (fun u => es' ▸ (b _ (by linarith)).2 u) (fun l k => a l fun u k' =>
    (Horoball.exists_dot (by linarith : r + -s < 0) ((mem_points R).1 k') ((mem_points inner.mirror.1.1).1 k)).imp fun _ h => h.trans (Entry.inner_eq_dot l u).symm)
    ((mono.le_iff_le S S').1 (by linarith))
  linarith

theorem sub_le (z : c.z = 0) (o : Obeys c τ) {Q : ℝ} (one : 1 ≤ Q) (a : Thick c Q⁻¹ t) (b : Tidy c Q⁻¹ x) (v : 0 ≤ V)
    (le : ∀ σ, exp |σ| ≤ ((n + 1) * Q) ^ n → τ σ ≤ V) : x - t ≤ 2 * ((n + 1) * Q) ^ (2 * n) * V := by
  have e : (n + 1) * ((n + 1) * Q)⁻¹ = Q⁻¹ := by field_simp
  have l : 1 ≤ ((n + 1) * Q) ^ (2 * n) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) one)
  refine (sub_le_mul z o (w := ((n + 1) * Q)⁻¹) (m := ⌈((n + 1) * Q) ^ (2 * n)⌉₊) (by positivity) (e.symm ▸ a) (e.symm ▸ b) ?_ v fun σ h => le σ ?_).trans ?_
  · rw [inv_pow, inv_inv, lt_mul_inv_iff₀ (by positivity), ← pow_add, ← two_mul]
    exact (Nat.le_ceil _).trans_lt (mod_cast Nat.lt_two_pow_self)
  · rwa [inv_pow, log_inv, neg_neg, le_log_iff_exp_le (by positivity)] at h
  · gcongr; exact Nat.ceil_le_two_mul (by linarith)

end GaussianTensorProducts.Hodge
