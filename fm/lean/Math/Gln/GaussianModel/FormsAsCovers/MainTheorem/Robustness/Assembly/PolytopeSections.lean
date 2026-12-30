import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Summit.Model.Over OpField
open Grand.Variety QuaternionForms Summit.Free
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {A A' W U Z : P → ℝ} {δ θ : ℝ}

theorem exists_common {a b : Y.Fn} (h : Y.IsCleared δ W (A + W) {a}) (k : Y.IsCleared δ W (A' + W) {b}) (f : Y.Fn) :
    ∃ σ ∈ Y.secs (W + (A + W)), ∃ q ∈ Y.secs (W + (A' + W)), ‖a‖ - 3 * δ ≤ ‖σ‖ ∧ ‖f * σ - q‖ ≤ ‖b - f * a‖ + 2 * δ := by
  have step {A a} (h : Y.IsCleared δ W A {a}) (u v : Y.Fn) : ∃ σ ∈ Y.secs W, Commute u σ ∧ Commute v σ ∧ 1 - δ ≤ ‖σ‖ ∧ ∃ q ∈ Y.secs A, ‖σ * a - q‖ ≤ δ := by
    obtain ⟨T, c, lies⟩ := exists_lies_all (Set.toFinite {u, v}).countable
    obtain ⟨σ, m, off, y, large, small, k⟩ := h.fresh (Set.countable_singleton _) c
    obtain ⟨q, i, _, ⟨x, rfl⟩, e⟩ := Submodule.mem_sup.1 (k a rfl)
    exact ⟨σ, m, Diagonal.commute_of_lies (lies u (by simp)) off, Diagonal.commute_of_lies (lies v (by simp)) off, large, q, i, by rw [← e, add_sub_cancel_left]; exact (rank_mul_le_left ..).trans small⟩
  obtain ⟨σ, mσ, cσ, -, rσ, p, mp, np⟩ := step h f f
  obtain ⟨τ, mτ, cτ, comm, rτ, q, mq, nq⟩ := step k f σ
  refine ⟨_, mul_mem_sections_add mτ mp, _, mul_mem_sections_add mσ mq, ?_, ?_⟩
  · have l (a b : Y.Fn) : ‖a‖ + ‖b‖ ≤ 1 + ‖a * b‖ := by simpa [add_comm] using rank_frobenius a 1 b
    linarith [l σ a, l τ p, norm_sub_norm_le (σ * a) p]
  rw [show f * (τ * p) - σ * q = σ * (τ * b - q) - f * (τ * (σ * a - p)) - σ * (τ * (b - f * a)) by
    simp only [mul_sub, cτ.left_comm, cσ.left_comm, comm.left_comm]; abel]
  linarith [norm_sub_le (σ * (τ * b - q) - f * (τ * (σ * a - p))) (σ * (τ * (b - f * a))), norm_sub_le (σ * (τ * b - q)) (f * (τ * (σ * a - p))), rank_mul_le_right σ (τ * b - q),
    (rank_mul_le_right f _).trans (rank_mul_le_right τ (σ * a - p)), (rank_mul_le_right σ _).trans (rank_mul_le_right τ (b - f * a))]

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ}
  {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π} {Q : ℕ → P₀ → ℝ}

theorem eventually_fraction {far} (B : half.AveragingModelData c.M.X Q far) (cU : IsConvex U) (cZ : IsConvex Z) (deep : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • Z - E))
    (above : ∀ m, ∀ a > (1 : ℝ), half.Below (π (Q m) ⊔ U) (a • U)) (p : Middle.Ratio c) (le : p.src ≤ p.tgt) {f : ℕ → c.M.X.F}
    (near : ‖p.num - .mk late f * p.den‖ ≤ 1 - ‖p.den‖) (rank : 1 - θ < ‖p.den‖) (narrow : (p.e : ℝ) ∈ Set.Ico 0 θ) : ∀ᶠ i in late, ∃ x ≥ (0 : ℝ),
    ∃ σ ∈ X.self.all.sec (θ • U + x • Z), ∃ q ∈ X.self.all.sec ((p.tgt - p.src : ℝ) • U + (θ • U + x • Z)),
      1 - θ ≤ ‖X.self.fn σ‖ ∧ ‖B.fn (f i) * X.self.fn σ - X.self.fn q‖ ≤ θ := by
  obtain ⟨⟨y, den⟩, z, num⟩ := And.intro (UltraPower.mk_surjective late p.den) (UltraPower.mk_surjective late p.num)
  obtain ⟨C, C0, wide⟩ := B.narrow
  obtain ⟨D, hD⟩ : ∃ D : ℝ, (p.tgt - p.src : ℝ) = D := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ mod_cast sub_nonneg.2 le
  have e0 := narrow.1
  obtain ⟨δ, δ0, small, tiny⟩ := ((((by fun_prop : Continuous fun δ : ℝ => 1 - θ + 4 * δ).tendsto 0).eventually_le_const (u := ‖p.den‖) (by simpa)).and
    (((by fun_prop : Continuous fun δ : ℝ => (p.e + D + 2 * δ * C) * (1 + δ) - D).tendsto 0).eventually_le_const (u := θ) (by simpa using narrow.2))).exists_gt
  have terms {a s} (m : UltraPower.mk late s ∈ (Blur.ModuleRanks.sections c.R).sec a) (z) := B.holds.terms (fun i => Set.finite_singleton (s i)) (c.M.X.tower.terms_of_mem m) z δ0
  conv_lhs at near => rw [← den, ← num, ← map_mul, ← map_sub]
  filter_upwards [terms (den ▸ p.mem.1) (mod_cast e0), terms (num ▸ p.mem.2) (add_nonneg (sub_nonneg.2 le) (mod_cast e0)),
    (UltraPower.tendsto_rank late _).eventually_le_const (near.trans_lt (lt_add_of_pos_right _ δ0)),
    (den ▸ UltraPower.tendsto_rank late y).eventually_const_le (sub_lt_self ‖p.den‖ δ0)] with i a b near big
  rw [Set.image_singleton] at a b
  obtain ⟨j, a, b⟩ := (a.2.and b.2).exists
  obtain ⟨_, ⟨σ, mσ, rfl⟩, _, ⟨q, mq, rfl⟩, large, close⟩ := exists_common a b (B.fn (f i))
  obtain ⟨k, wide⟩ := wide j
  obtain ⟨E, m, first⟩ := wide (2 * δ) (by positivity)
  obtain ⟨E', m', second⟩ := above (max j k) (1 + δ) (by linarith) (p.e + D + 2 * δ * C) (by positivity)
  obtain ⟨x, x0, third⟩ := deep _ (half.cone.add_mem m m')
  obtain ⟨t, unit, broad⟩ := (((first.add second).add third).add (.of_convex (Divisors.smul_mem (sub_nonneg.2 tiny) cU))) X.self
  have cv := Divisors.add_mem (Divisors.smul_mem (e0.trans narrow.2.le) cU) (Divisors.smul_mem x0 cZ)
  have top {l} (h : l ≤ max j k) (v) : π (Q l) v ≤ max (π (Q (max j k)) v) (U v) := le_max_of_le_left (B.holds.mono h v)
  refine ⟨x, x0, _, broad.mem cv (fun v => ?_) mσ, _, broad.mem (Divisors.add_mem (Divisors.smul_mem (hD ▸ D0) cU) cv) (fun v => ?_) mq, ?_, ?_⟩
  iterate 2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Function.comp, smul_eq_mul, Rat.cast_add, Rat.cast_sub, hD]
    linarith [mul_le_mul_of_nonneg_left (top le_sup_left v) e0, mul_le_mul_of_nonneg_left (top le_sup_left v) D0,
      mul_le_mul_of_nonneg_left (top le_sup_right v) (mul_pos δ0 C0).le, mul_le_mul_of_nonneg_left (le_max_right (π (Q (max j k)) v) (U v)) D0]
  · have := rank_frobenius (X.self.fn σ) 1 (X.self.fn t)
    rw [mul_one, one_mul, isUnit_iff_rank.1 (unit.map X.self.fn), OpField.norm_one, ← map_mul] at this
    rw [show ‖B.fn _‖ = _ from norm_hom B.fn.toRingHom _] at large
    linarith [show _ ≤ ‖X.self.fn σ‖ from large]
  rw [map_mul, map_mul, ← mul_assoc, ← sub_mul]
  rw [← map_mul, ← map_sub, show ‖B.fn _‖ = _ from norm_hom B.fn.toRingHom _] at close
  exact (rank_mul_le_left ..).trans (close.trans (by linarith [show ‖z i - f i * y i‖ ≤ _ from near]))

theorem eventually_term {I : Type} {l : Filter I} [l.IsCountablyGenerated] {Good : ℕ → I → Prop}
    (h : ∀ (term : ℕ → ℕ) (s : Level → I), (∀ᶠ q : Level in levels, term q.1.1 = q.1.1) → (∀ i, Tendsto (s ⟨i, ·⟩) late l) → ∃ q, Good (term q.1.1) (s q)) :
    ∀ᶠ i in late, ∀ᶠ x in l, Good i x := by
  by_contra bad
  obtain ⟨term, same, all⟩ : ∃ term : ℕ → ℕ, (∀ᶠ i in late, term i = i) ∧ ∀ i, ¬∀ᶠ x in l, Good (term i) x := by
    classical
    rw [← Ultrafilter.eventually_not] at bad
    obtain ⟨j, k⟩ := bad.exists
    exact ⟨fun i => if ∀ᶠ x in l, Good i x then j else i, bad.mono fun _ => (ite_eq_right ·), fun i => by dsimp only; split <;> assumption⟩
  choose s lim k using fun i => frequently_iff_seq_forall.1 (not_eventually.1 (all i))
  exact (h term (fun q => s q.1.1 q.2) (runs.term.eventually same) fun i => (lim i.1).mono_left Nat.hyperfilter_le_atTop).elim fun _ => k _ _

theorem tendsto_levels {I : Type} {l : Filter I} {s : Level → I} (h : ∀ i, Tendsto (s ⟨i, ·⟩) late l) : Tendsto s levels l := fun A m =>
  (eventually_levels (p := (s · ∈ A))).2 (.of_forall (h · m))

end FormsAsCovers.Summit.Robustness.Whole
