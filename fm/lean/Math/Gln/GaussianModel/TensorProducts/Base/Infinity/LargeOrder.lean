import Gln.GaussianModel.TensorProducts.Base.BandConvexity

noncomputable section
namespace GaussianTensorProducts.Base.Infinity
open Grand Grand.Limit Real Finset
open FormsAsCovers.Graph.GraphBandOrders (profile decays_profile)

variable {I P ι : Type} {n : I → ℕ} [Factors I n P] {R t : ι → ℝ} {M : ℝ} {ψ τ : ℝ → ℝ} {H : P → ℝ} {p : P}

theorem profile_pos (σ) : 0 < profile 1 σ := FormsAsCovers.Graph.GraphBandOrders.profile_pos one_le_two σ

theorem Tracks.flow (h : Tracks M ψ H) {t} (o : IsOrder (det (flow t p)) fun σ => τ (σ + t)) :
    ∃ u, HasSum (fun σ => τ σ * ψ (σ - t)) u ∧ |H (flow t p) - u| ≤ M * (z (flow t p) + z' (flow t p)) :=
  (h.eq o).imp fun _ => .imp_left fun a => (Equiv.addRight t).hasSum_iff.1 (by simpa [Function.comp_def])

variable (P) in
theorem exists_riemann : ∃ M, ∃ u ∈ units P, Tracks M (profile 1) u := let ⟨_, C, _, h⟩ := exists_profile P; ⟨C, by simpa using h 0⟩

variable (P) in
def margin : ℝ := (exists_riemann P).choose

variable (P) in
def riemann : P → ℝ := (exists_riemann P).choose_spec.choose

theorem riemann_unit : riemann P ∈ units P := (exists_riemann P).choose_spec.choose_spec.1

theorem riemann_tracks : Tracks (margin P) (profile 1) (riemann P) := (exists_riemann P).choose_spec.choose_spec.2

def lower (p : P) : ℝ := riemann P p - margin P * (z p + z' p)

variable (P) in
theorem exists_tail (A : ℝ) (b : Bounded R fun i => exp |t i|) : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, 0 ≤ δ i ∧ ∀ (p : P) σ,
    log (big (R i)) ≤ |σ - t i| + A → tau p σ * profile 1 (σ - t i) ≤ δ i * majorant p * exp (-|σ - t i|) := by
  obtain ⟨C, C0, size⟩ := exists_tau_le P
  obtain ⟨k, le⟩ := exists_nat_ge C
  obtain ⟨δ, small, pos, h⟩ := exists_negligible (R := R) (Q := fun i a => ∀ σ, log (big (R i)) ≤ |σ| + A → exp (k * |σ|) * profile 1 σ ≤ a * exp (-|σ|))
    (fun i a b l h σ m => (h σ m).trans (by gcongr)) fun K => by
      obtain ⟨M, d⟩ := decays_profile 1 (K + k + 1)
      have := d.nonneg
      refine ⟨M * exp (K * A), fun i σ m => ?_⟩
      grw [le_abs_self (profile 1 σ), d.abs_le, ← exp_log (big_pos (R i)), ← exp_nat_mul, m]
      simp only [mul_left_comm _ M, mul_div_assoc, mul_assoc, ← exp_sub, ← exp_add]; push_cast; ring_nf; rfl
  refine ⟨fun i => C * exp |t i| ^ k * δ i, by bounded, fun i => ⟨by have := pos i; positivity, fun p σ m => ?_⟩⟩
  have := majorant_pos p; have := profile_pos (σ - t i)
  calc _ ≤ C * exp (k * (|t i| + |σ - t i|)) * majorant p * profile 1 (σ - t i) := by grw [size]; gcongr; linarith [abs_sub_abs_le_abs_sub σ (t i)]
    _ = C * exp |t i| ^ k * majorant p * (exp (k * |σ - t i|) * profile 1 (σ - t i)) := by rw [mul_add, exp_add, exp_nat_mul]; ring
    _ ≤ _ := by grw [h i _ m]; linarith

theorem exists_total_le : ∃ C ≥ 0, ∀ {c τ} {ψ g : ℝ → ℝ} {t u v Z : ℝ}, IsOrder c τ → HasSum (fun σ => τ σ * ψ σ) u → HasSum g v → 0 ≤ g → 0 ≤ Z →
    (∀ σ, τ σ ≠ 0 → τ σ * ψ σ ≤ g σ + Z * exp (-|σ - t|)) → u ≤ v + Z * C :=
  exists_sum_le.imp fun C => .imp_right fun h c τ ψ g t u v Z o a b nn z le => hasSum_le_of_sum_le a fun s => by
    grw [← sum_filter_of_ne (p := (τ · ≠ 0)) fun _ _ => left_ne_zero_of_mul, sum_le_sum fun σ m => le σ (mem_filter.1 m).2, sum_add_distrib, ← mul_sum,
      h c τ o t _ (by simp), sum_le_hasSum _ (fun σ _ => nn σ) b]

variable (P) in
theorem exists_outweighs (A : ℝ) : ∃ C ≥ 1, ∀ {ι : Type} {R a b : ι → ℝ}, Bounded R (fun i => exp |b i|) → (∀ i, C ≤ |a i - b i|) →
    ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, 0 ≤ δ i ∧ ∀ (p : P) (τ : ℝ → ℝ) σ Z, (∀ t, IsOrder (det (flow t p)) fun σ => τ (σ + t)) → |σ - a i| ≤ A → 0 ≤ Z →
      (∀ q : ℕ, q.Prime → q ≤ exp |a i - b i| * big (R i) → zp q p ≤ Z) → C * (z (flow (a i) p) + z' (flow (a i) p) + Z) < τ σ →
        τ σ ≤ C * (lower (flow (a i) p) - lower (flow (b i) p) + δ i * majorant p) := by
  obtain ⟨B, B0, total⟩ := exists_total_le
  obtain ⟨M, dec⟩ := decays_profile 1 1
  obtain ⟨c, c0, low⟩ := (isCompact_Icc (a := -A) (b := A)).exists_forall_le' dec.continuous.continuousOn fun σ _ => profile_pos σ
  have M0 := dec.nonneg
  have up (σ) : profile 1 σ ≤ M * exp (-|σ|) := by simpa using le_of_abs_le (dec.abs_le σ)
  have lim := (tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_atTop_add_const_right _ (-A) Filter.tendsto_id)).const_mul M
  have large (x) := (Filter.tendsto_id.atTop_mul_const c0).eventually_ge_atTop x
  obtain ⟨C, C1, far, x₁, x₂, x₃⟩ := ((Filter.eventually_ge_atTop 1).and <| (lim.eventually_le_const (u := c / 2) (by simpa)).and <|
    (large 4).and <| (large (8 * margin P)).and (large (4 * (M * B)))).exists
  dsimp at far x₁ x₂ x₃
  refine ⟨C, C1, fun {ι R a b} bb gap => ?_⟩
  obtain ⟨δ, small, tail⟩ := exists_tail P A bb
  refine ⟨fun i => δ i * B, by bounded, fun i => ⟨mul_nonneg (tail i).1 B0, fun p τ σ Z all near Z0 primes deep => ?_⟩⟩
  have o : IsOrder (det p) τ := by simpa [flow_zero] using all 0
  have y := legs_nonneg (flow (a i) p)
  have τ0 := o.nonneg σ; have h0 := majorant_pos p; have δ0 := (tail i).1
  obtain ⟨u, su, eu⟩ := riemann_tracks.flow (all (a i))
  obtain ⟨v, sv, ev⟩ := riemann_tracks.flow (all (b i))
  have own : τ σ * c ≤ u := (mul_le_mul_of_nonneg_left (low _ (abs_le.1 near)) τ0).trans (le_hasSum su σ fun s _ => mul_nonneg (o.nonneg s) (profile_pos _).le)
  have other := total (t := b i) (Z := Z * M + δ i * majorant p) o sv (hasSum_ite_eq σ (τ σ * (c / 2))) (fun _ => by dsimp; positivity) (by positivity) fun s ne => by
    split_ifs with e
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      grw [e, up, ← far]; gcongr; linarith [gap i, abs_sub_le (a i) σ (b i), abs_sub_comm σ (a i)]
    have lt : Z < τ σ := by nlinarith
    obtain rfl := o.of_two (Z0.trans_lt lt).ne' ne e
    obtain ⟨q, pr, pos, step⟩ := exists_prime_of_tau (Z0.trans_lt lt).ne' ne e
    rw [zero_add, add_mul]
    obtain l | l := le_total (log (big (R i))) (|s - b i| + A)
    · exact le_add_of_nonneg_of_le (by positivity) ((tail i).2 p s l)
    have le := primes q pr <| by
      rw [← exp_log (big_pos _), ← exp_add]
      exact le_exp_of_log_le (by linarith [abs_sub_le s (b i) σ, abs_sub_le σ (a i) (b i), abs_sub_comm σ (b i)])
    exact le_add_of_le_of_nonneg (mul_assoc Z .. ▸ mul_le_mul ((tau_le_of_branch pr pos (le.trans_lt lt) e).trans le) (up _) (profile_pos _).le Z0) (by positivity)
  have : c / 4 * τ σ ≤ lower (flow (a i) p) - lower (flow (b i) p) + δ i * B * majorant p := by
    unfold lower
    linarith [abs_le.1 eu, abs_le.1 ev, mul_le_mul_of_nonneg_right x₂ y, mul_le_mul_of_nonneg_right x₃ Z0, mul_lt_mul_of_pos_left deep c0]
  grw [← this]; nlinarith

end GaussianTensorProducts.Base.Infinity
