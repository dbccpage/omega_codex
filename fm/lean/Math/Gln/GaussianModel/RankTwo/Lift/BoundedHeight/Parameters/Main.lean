import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.LocalConstruction
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.ErrorMonotonicity

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights MeasureTheory Set Real

theorem BoundedHeightData.exists_numbers (B P K N R d : ℕ) : ∃ C e : ℕ, ∀ᶠ Θ : ℝ in atTop, ∃ H θ b Z Λ Ξ r : ℝ, θ ^ e = Z ∧
    (99 ≤ Θ ∧ Θ ≤ H ∧ H ≤ θ ∧ θ ≤ b ∧ b ≤ Z ∧ Z ≤ Λ ∧ Λ ≤ Ξ ∧ Ξ ≤ r ∧ r ≤ r ^ 8) ∧ 99 * Θ ^ B ≤ H ∧ (∀ k ≤ B + d, 2 * H ^ k ≤ θ) ∧ (∀ k ≤ P + 2, θ ^ k ≤ b) ∧
    (9 * b ^ 2) ^ 20 * θ ≤ Z ∧ (∀ k ≤ 2 * K + 4, Z ^ k ≤ Λ) ∧ (∀ k ≤ K + 2, Λ ^ k ≤ Ξ) ∧ (∀ k ≤ N + d + P + 1, Ξ ^ k ≤ r) ∧
    (∀ k ≤ R + 1, (r ^ 8) ^ k ≤ Θ ^ C) ∧ r ≤ exp Θ := by
  obtain ⟨e, he⟩ : ∃ e, e = ((P + 2) * 2 + 1) * 20 + 1 := ⟨_, rfl⟩
  let n := (B + 1) * (B + d + 1) * e * (2 * K + 4) * (K + 2) * (N + d + P + 1)
  refine ⟨n * 8 * (R + 1), e, ?_⟩
  filter_upwards [eventually_ge_atTop 99, (tendsto_exp_div_pow_atTop n).eventually_ge_atTop 1] with Θ l x
  have next (x : ℝ) (n : ℕ) (l : 1 ≤ x) (p : n ≠ 0) : ∃ y, x ^ n = y ∧ x ≤ y ∧ ∀ k ≤ n, x ^ k ≤ y := ⟨_, rfl, le_self_pow₀ l p, fun _ => pow_le_pow_right₀ l⟩
  obtain ⟨H, e₁, l₁, -⟩ := next Θ (B + 1) (by linarith) (by omega)
  obtain ⟨θ, e₂, l₂, k₂⟩ := next H (B + d + 1) (by linarith) (by omega)
  obtain ⟨b, e₃, l₃, k₃⟩ := next θ (P + 2) (by linarith) (by omega)
  obtain ⟨Z, e₄, l₄, k₄⟩ := next θ e (by linarith) (by omega)
  obtain ⟨Λ, e₅, l₅, k₅⟩ := next Z (2 * K + 4) (by linarith) (by omega)
  obtain ⟨Ξ, e₆, l₆, k₆⟩ := next Λ (K + 2) (by linarith) (by omega)
  obtain ⟨r, e₇, l₇, k₇⟩ := next Ξ (N + d + P + 1) (by linarith) (by omega)
  obtain ⟨_, _, o⟩ : 0 < H ∧ 0 < θ ∧ 1 ≤ r := ⟨by linarith, by linarith, by linarith⟩
  have q : Θ ^ n = r := by simp only [n, pow_mul, e₁, e₂, e₄, e₅, e₆, e₇]
  refine ⟨H, θ, b, Z, Λ, Ξ, r, e₄, ⟨l, l₁, l₂, l₃, e₃ ▸ k₄ _ (by omega), l₅, l₆, l₇, le_self_pow₀ o (by omega)⟩, by rw [← e₁, pow_succ']; gcongr,
    fun k l => le_trans (by rw [pow_succ']; gcongr; linarith) (k₂ (k + 1) (by omega)), k₃, ?_, k₅, k₆, k₇, fun k l => ?_, q ▸ (one_le_div (by positivity)).1 x⟩
  · rw [← e₄, he, pow_succ θ, pow_mul, pow_succ' θ, pow_mul, e₃]; gcongr; linarith
  · rw [pow_mul, pow_mul, q]; exact pow_le_pow_right₀ (one_le_pow₀ o) l

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem IsBoundedDegreeFamily.le_mass {H η ℓ r m n O u U V 𝒦 ε t} (h : IsBoundedDegreeFamily 𝓛 H η ℓ r m n O u U 𝒦) (a : MeasurableSet U) (b : MeasurableSet V)
    (near : volume.real (symmDiff U V) ≤ ε) (lo : t ≤ volume.real V - ε) (hi : t ≤ 1 - ε - volume.real V) (i) : t ≤ (𝒦.page i).mass := by
  have := abs_le.1 ((abs_measureReal_sub_le_measureReal_symmDiff a.nullMeasurableSet b.nullMeasurableSet).trans near)
  have e : 𝒦.w.prob {z | 𝒦.side z = true} = volume.real U := by
    simp only [h.side, h.w]
    exact (𝓛.Q.law (measurable_const.indicator a) (by fun_prop)).trans (integral_indicator_one a)
  have := 𝒦.w.prob_not (𝒦.side · = true)
  cases i <;> simp_all only [Kit.Data.page, ← Weight.prob_univ (𝒦.w.restrict _), Weight.prob_restrict, inter_univ, Bool.not_eq_true, Weight.IsMean.mass_eq] <;> linarith

theorem hasTwisted (recipes : HasUniformConstruction 𝓛) (twisted : TwistedBlocks) (kits : HasBoundedDegreeFamilies 𝓛) (frames : 𝓛.HasFrames) (pages : 𝓛.HasSeparatingSections) {C₂}
    (sections : 𝓛.Sections C₂) : HasTwisted 𝓛 := by
  obtain ⟨R, recipes⟩ := id recipes; obtain ⟨B, twisted⟩ := id twisted; obtain ⟨K, kits⟩ := id kits
  obtain ⟨N, frames⟩ := likely_shapes frames; obtain ⟨C₁, light⟩ := exists_light 𝓛
  refine ⟨B, fun d V ε G mV ε0 mass seeded => ?_⟩
  obtain ⟨P, pages⟩ := pages mV ε0 seeded
  obtain ⟨C, e, numbers⟩ := BoundedHeightData.exists_numbers B P (K + 2 * datum.d) N R d
  use C
  filter_upwards [numbers, eventually_forall_ge_atTop.2 (pages e), eventually_ge_atTop C₁, eventually_ge_atTop C₂,
    eventually_ge_atTop (99 * exp (max |𝓛.lo| |𝓛.hi|)), tendsto_inv_atTop_zero.eventually_le_const (sub_pos.2 mass.1),
    tendsto_inv_atTop_zero.eventually_le_const (sub_pos.2 mass.2)] with Θ numbers pages c₁ c₂ c₃ lo hi
  obtain ⟨H, θ, b, Z, Λ, Ξ, r, eZ, ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩, kH, kθ, kb, kZ, kΛ, kΞ, kr, kC, top⟩ := numbers
  obtain ⟨_, _, _, _, _, _, _⟩ : 0 < H ∧ 0 < θ ∧ 0 < b ∧ 0 < Z ∧ 0 < Λ ∧ 0 < Ξ ∧ 0 < r := by and_intros <;> linarith
  obtain ⟨ν, eΘ, ordered, large, twisted⟩ := twisted Θ (by linarith)
  obtain ⟨m, hm, kits⟩ := kits H (by linarith) Z⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩ Λ⁻¹ ⟨by positivity, by
    rw [div_eq_mul_inv, ← mul_inv, inv_pow]; gcongr; exact le_trans (by rw [pow_mul, sq]; gcongr; linarith) (kΛ (2 * K) (by omega))⟩
  rw [inv_inv] at hm kits
  have m0 : (0 : ℝ) < m := by linarith [hm.1]
  have m1 := hm.2.trans (kΞ K (by omega))
  obtain ⟨δ, δ0, frames⟩ := frames Ξ⁻¹ ⟨by positivity, by rw [one_div]; gcongr; linarith⟩ _ ⟨by positivity, le_rfl⟩ r (by simpa using kr N (by omega))
  have size : θ ^ (P * (e + 1)) ≤ r := le_trans (by
    rw [pow_mul', pow_succ, eZ]; gcongr; exact le_trans (b := Z ^ 2) (by rw [sq]; gcongr; linarith) ((kΛ 2 (by omega)).trans l₆)) (kr P (by omega))
  obtain ⟨σ, τ, 𝒰, hσ, hτ, near, pages⟩ := pages θ (by linarith) r ⟨size, top.trans (by gcongr; linarith)⟩ δ δ0
  have shape (i) : (bif i then σ else τ).HasShape (θ ^ P) (θ ^ (P * (e + 1))) r δ := by cases i <;> assumption
  have frames := frames b (by rw [inv_inv]; linarith) (Λ⁻¹ ^ 2 / m) (by field_simp; exact le_trans (by rw [pow_add]; gcongr; exact hm.2) (kΞ (2 + K) (by omega)))
    (·.elim 1 fun i => (bif i then σ else τ).sys) (Option.forall.2 ⟨.one δ0 (by positivity), fun i => .of_shape (shape i) (kb P (by omega))⟩)
  have small {k} (l : k ≤ B + d) : 2 * θ⁻¹ * H ^ k ≤ 1 := by field_simp; exact kθ k l
  have M : r ^ 8 ≤ Θ ^ C := by simpa using kC 1 (by omega)
  have w : Θ * Λ * H ^ 2 ≤ r ^ 8 := le_trans (b := r * r * r ^ 2) (by gcongr <;> linarith) (le_trans (b := r ^ 4) (by linarith) (by gcongr <;> linarith))
  obtain ⟨Λ', eΛ⟩ : ∃ x, (Λ ^ 2) ^ (datum.d + 1) = x := ⟨_, rfl⟩
  have ⟨_, lΛ⟩ : 0 < Λ' ∧ Λ' ≤ Ξ := eΛ ▸ ⟨by positivity, pow_mul Λ .. ▸ kΞ _ (by omega)⟩
  have vol : 3 * Θ / Λ' ≤ third (Λ⁻¹ / H ^ 2) := by
    have h : 9 * Θ * H ^ 2 ≤ Λ := le_trans (b := Z * Z * Z ^ 2) (by gcongr <;> linarith) (by linarith [kΛ 4 (by omega)])
    grw [le_self_pow₀ (by linarith : 1 ≤ 3 * Θ) datum.d.add_one_ne_zero]
    rw [← eΛ, ← div_pow, third]; gcongr ?_ ^ _; field_simp; linarith
  refine ⟨ν, H, Z⁻¹, Λ⁻¹, r, Λ⁻¹ / H ^ 2, m, _, ⟨eΘ, ordered, by linarith, by field_simp; linarith [kθ d (by omega)], ⟨by positivity, by gcongr⟩,
    by field_simp; rfl, ?_, ⟨by simpa using hm.1, by linarith⟩, le_trans (by gcongr) (kr d (by omega)), by linarith⟩, pages.of_le (by gcongr; linarith), ?_⟩
  · field_simp
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ Θ by linarith) (show 0 ≤ Λ * H ^ 2 by positivity)]
  filter_upwards [frames, kits r ⟨(kΞ K (by omega)).trans l₇, top.trans (by gcongr; linarith)⟩ 𝒰 fun U m => (near U m).1, eventually_small 1] with z frames kits z1 y y0
  filter_upwards [frames y y0, kits y y0, eventually_gt_atTop 0] with n frames kits n0
  filter_upwards [frames, kits, (eventually_all_finite (finite_Iio 10)).2 fun g l => (tendsto_apply_iteratedFilter l).eventually ((𝓛.eventually_isUpperBaseAt_legs ∅).and 𝓛.eventually_hasSize)]
    with O frames kits bases v mem
  have L : r ≤ r ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  let c : Choices 𝓛 := {
    H, θ, b, r, m, n, O, η := 2 * θ⁻¹, ζ := Z⁻¹, M := r ^ 8, ℓ := Λ⁻¹, w := Λ⁻¹ / H ^ 2, ξ := Ξ⁻¹, L := r ^ 2, σ i := bif i then σ else τ
    exp_le m := le_trans (by gcongr; exact abs_le_of_legBox m) (c₃.trans l₁)
    le_b := le_trans (by gcongr) (kb 2 (by omega))
    le_θ := l₂
    ζ_pos := by positivity
    ζ_le := by rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ ‹_› ‹_›]; linarith
    η_le := by simpa using small (Nat.zero_le _)
    le_M := by field_simp; linarith
    le_M' := by
      have : r ^ 2 ≤ r ^ 4 := by gcongr <;> linarith
      calc _ ≤ 18 * (r ^ 2 * r ^ 2 + r ^ 4 + r ^ 4) * (9 * r ^ 2) := by gcongr _ * (_ * ?_ ^ 2 + ?_ + ?_) * (_ * ?_ ^ 2) <;> linarith
        _ = 54 * 9 * r ^ 6 := by ring
        _ ≤ r * r * r ^ 6 := by gcongr <;> linarith
        _ = _ := by ring
    sections := ⟨C₂, by linarith, sections⟩
    ξ_pos := by positivity
    ξ_le := by field_simp; exact le_trans (b := Z * Z * Z) (by gcongr <;> linarith) (by linarith [kΛ 3 (by omega)])
    ℓ_pos := by positivity
    ℓ_le := by field_simp; linarith
    w_le := by field_simp; rfl
    m_pos := mod_cast m0
    n_pos := n0
    L_pos := by positivity
    bases g l := ⟨(bases g l).1.degrees.mono fun _ => z1.2, fun i => ((bases g l).2 i).mono (by linarith [z1.2])⟩
    blocks := light r (by linarith) _ (by rw [sq]; gcongr; linarith)
    size k i := ((shape k).size i).mono (size.trans L) }
  have some : ∃ u, c.Sharps u := (frames.exists (inv_lt_one_of_one_lt₀ (by linarith))).imp fun _ => And.right
  refine ⟨c.localBoundedHeightData mem some, ⟨c.isAt mem some, small (by omega), show _ ≤ r ^ 8 by grw [← vol]; field_simp; linarith, M⟩, fun T t => ?_⟩
  obtain ⟨F, Γ, Q, apart, valid, fits, bot, made, likely⟩ := recipes (c.localBoundedHeightData mem some) ν ordered (show _ ≤ H by linarith) T t
  refine ⟨F, Γ, Q, apart, valid, { fits with scalar := { fits.scalar with
    costs := fits.scalar.costs.mono (mul_le_mul_of_nonneg_left (kC R (by omega)) (sub_pos.2 fits.scalar.rk_lt).le) } }, bot, made, ?_⟩
  refine ((frames.and (kits.and likely)).mem.of_le ?_).mono fun u ⟨i, sharp, kits, recipe⟩ close ⟨U, mU, sep⟩ => ?_
  · have k : 99 * Λ' ≤ r ^ 8 := le_trans (b := r * r) (by gcongr <;> linarith) (by rw [← sq]; gcongr <;> linarith)
    grw [show (c.localBoundedHeightData mem some).M = r ^ 8 from rfl, ← vol, ← k, ← lΛ, show Λ⁻¹ ^ 2 * Λ⁻¹ ^ (2 * datum.d) = Λ'⁻¹ by rw [← eΛ]; ring]
    field_simp; linarith
  obtain ⟨𝒦, kit⟩ := kits U mU
  have good : (c.localBoundedHeightData mem some).Good u 𝒦 := ⟨U, kit, i, close, sharp, by simpa [c, eZ] using sep⟩
  obtain ⟨⟨late, gen, tot⟩, ρ, e₁, e₂, e₃⟩ := recipe 𝒦 good
  have mass := kit.le_mass (near U mU).1 mV (near U mU).2 lo hi
  refine ⟨U, 𝒦, (near U mU).1, (near U mU).2, good, kit, mass, late, gen, tot, ?_⟩
  have le : 𝒦.η ≤ 2 * θ⁻¹ := by rw [kit.η_eq]; field_simp; linarith
  rw [← e₁, ← e₂, ← e₃]
  exact (twisted _ _ (𝒦.withError le) (le_trans (by linarith) kit.H_eq.ge) (show 2 * θ⁻¹ * 𝒦.H ^ B ≤ 1 from kit.H_eq.symm ▸ small (by omega)) mass ρ).of_withError

end RankTwoForms.Lift
