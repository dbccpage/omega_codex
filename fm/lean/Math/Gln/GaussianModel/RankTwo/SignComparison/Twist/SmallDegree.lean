import Gln.GaussianModel.RankTwo.SignComparison.Twist.RatioCount
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights Heights.Complete ValuedField Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

theorem below_far {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢) [Counted 𝓢] {r C C' n n' : ℝ} (φ) (r1 : 1 ≤ r)
    (c : C + 1 ≤ C') (lo : n < n') (hi : n' ≤ n + 1) : 𝓕.Below (.far r C n φ) (.far r C' n' φ) := by
  obtain ⟨h, p, rfl⟩ := exists_pos_add_of_lt' lo
  obtain ⟨D, q, rfl⟩ := exists_pos_add_of_lt' (show C < C' by linarith)
  have l : h ≤ D * r := by nlinarith
  have v : Kind.Valid ⟨h * r ^ 2, D * r, (D * r - h : ℝ), D * r⟩ := ⟨by positivity, by positivity, fun _ => sub_nonneg.2 l, by positivity⟩
  refine .inr ⟨_, v, lt_of_lt_of_le ?_ (𝓕.le_vol v), by ext <;> simp <;> ring⟩
  have : h ≤ h * r ^ 2 := le_mul_of_one_le_right p.le (one_le_pow₀ r1)
  simp only [SimpleFunc.const_apply, integral_const, probReal_univ, one_smul, Component.density]
  rw [posPart_of_nonneg (by linarith), posPart_of_nonneg (by linarith)]; nlinarith

theorem count_le {r c z M : ℝ} (r0 : 0 < r) (big : 2 ≤ M * c * r) (inv : 1 / r ≤ c ^ 2) (c4 : c ^ 2 ≤ 1 / 4) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    letI m := 5 * M * c * r - (1 - 2 * c ^ 2) + 1 / r
    (1 - z) ^ 2 - (5 + 500 * M ^ 2) * c ^ 2 ≤ (5 * M * c * r - z - m) * (1 - 2 * c ^ 2 - z) - 10 * m * (5 * M * c * r - z + 1) / r ^ 2 := by
  have inv0 : 0 ≤ 1 / r := by positivity
  have cost : 10 * (5 * M * c * r - (1 - 2 * c ^ 2) + 1 / r) * (5 * M * c * r - z + 1) / r ^ 2 ≤ 500 * M ^ 2 * c ^ 2 := calc
    _ ≤ 10 * (5 * M * c * r) * (10 * M * c * r) / r ^ 2 := by gcongr 10 * ?_ * ?_ / _ <;> linarith
    _ = _ := by field_simp; ring
  linarith [mul_nonneg z0 inv0, mul_nonneg z0 (sq_nonneg c), mul_nonneg (sq_nonneg c) inv0, sq_nonneg (c ^ 2)]

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : _} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {good : F.IsGood R f} {𝓕 : Frames F.surface} [Counted F.surface]
  {l : ℝ → ℝ → Filter (Samp F.K (F.sample R f).P × ℝ)} (h : RatioCountHypotheses good 𝓕 l)
include h

theorem RatioCountHypotheses.solves {σ σ' : Kind} {T Γ B} {A : Ω.Sub Unit} {s : Leg} {η d : ℝ} (v : σ.Valid) (below : 𝓕.Below σ σ') (t : T.Countable) (n : On T Γ) (a : On T A)
    (o : ∀ z, On T (B z)) (values : ((F.sample R f).leg s).Values F.surface.g (fnOver S (legEmb S f s) A) B)
    (often : ∀ U ⊇ T, U.Countable → ∀ θ > 0, ∀ Λ > 0, ∀ ε > 0, Often 𝓕 σ U Γ B η d θ Λ ε) : Solves 𝓕 σ' T Γ B η d := by
  have generic := h.fits.gauss.twist (Symmetry.act S (.ofLegs 1 s))
  obtain zero | pos := le_or_gt (F.surface.g.share B Γ) 0
  · exact solves_of_zero v below t n often zero
  obtain ⟨U, new, u, infinite⟩ := Set.Infinite.exists_subset_countable_infinite (s := Tᶜ) fun c =>
    Set.not_countable_univ (Set.union_compl_self T ▸ t.union c.countable)
  obtain ⟨B', values', valid, alg⟩ := Scale.exists_space h.fits (s := s) (fnOver_mem S _ A) t u (infinite.mono fun _ m => ⟨m, new m⟩) n
    ((Fun.map _).on (S.toFun.on a)) (pos.trans_eq (generic.share_eq values _))
  exact solves_of_pad v below t n often o valid (h.pad alg) rfl ((generic.values_iff (values'.of_le ExactFrameFilter.ae_right)).1 values).le

theorem RatioCountHypotheses.hasTwists (steps : ∀ φ, IsType φ → ∃ M > 0, HasSteps φ M) : HasTwists good 𝓕 := fun φ type => by
  obtain ⟨M, M0, bound⟩ := steps φ type
  refine ⟨5 + 500 * M ^ 2, ?_⟩
  filter_upwards [eventually_small (5 * M) one_pos, eventually_small 2 one_pos] with c ⟨c0, c1⟩ ⟨_, c2⟩ 𝒦 slow
  have c4 : c ^ 2 ≤ 1 / 4 := by nlinarith
  filter_upwards [(𝒦.tendsto_r.const_mul_atTop (mul_pos M0 c0)).eventually_ge_atTop 2, (𝒦.tendsto_r.const_mul_atTop (pow_pos c0 2)).eventually_ge_atTop 1,
    𝒦.tendsto_r.eventually_ge_atTop 5] with k big inv r5 ξ eq
  have r1 := 𝒦.one_le k
  have below := below_far 𝓕 (C := 5 * M * c) (C' := 𝒦.C k) (n := 1 - 2 * c ^ 2) (n' := 𝒦.n k) (𝒦.level k) r1 (by linarith only [𝒦.le_C k, c1])
    (by linarith only [slow k, pow_pos c0 2]) (by linarith only [(𝒦.n_mem k).2, c4])
  have level := 𝒦.near k
  rw [Congruence.Kinds.kind]
  generalize 𝒦.r k = r at *
  have r0 : 0 < r := by positivity
  rw [← div_le_iff₀ r0] at inv
  have inv0 : 0 < 1 / r := by positivity
  replace level (Λ) : |r * 𝒦.level k Λ + c * r * φ Λ| ≤ 1 / r := calc
    _ = r * |𝒦.level k Λ - -c * φ Λ| := by rw [← abs_of_pos r0, ← abs_mul, abs_of_pos r0]; ring_nf
    _ ≤ _ := by grw [level]; exact le_of_eq (by field_simp)
  have v : (Kind.far r (5 * M * c) (1 - 2 * c ^ 2) (𝒦.level k)).Valid := ⟨mul_pos (by linarith) (pow_pos r0 2), by rw [Kind.far_b]; positivity, fun Λ => by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (bound.le Λ)).1 (mul_pos c0 r0).le
    simp only [Kind.far_m, SimpleFunc.map_apply, SimpleFunc.coe_zero, Pi.zero_apply]; linarith [(abs_le.1 (level Λ)).2], by rw [Kind.far_k]; positivity⟩
  have a : (Kind.far r (5 * M * c) (1 - 2 * c ^ 2) (𝒦.level k)).a / exp ξ.1 = 1 - 2 * c ^ 2 := by rw [eq, Kind.far_a]; field_simp
  refine fun η near E e z ν K B o values => h.solves v below K.countable (e.emb.on K.on_Γ) K.on_A o values fun U i u θ θ0 Λ Λ0 ε ε0 => ?_
  have z1 : z ≤ 1 / 10 := K.small 0
  have z0 : 0 ≤ z := ge_of_tendsto' (tendsto_pi_nhds.1 K.approaches.tendsto.fst_nhds 0) fun _ => (Surf.nef_cls _).fst_nonneg 0
  refine h.often (m := 5 * M * c * r - (1 - 2 * c ^ 2) + 1 / r) near e K (eq ▸ one_le_pow₀ r1) v rfl bound (mul_pos c0 r0) (by linarith only [big, inv0, sq_nonneg c])
    (fun Λ => by simp only [Kind.far_m, SimpleFunc.map_apply]; linarith only [(abs_le.1 (level Λ)).1]) (by grw [a, eq, ← r5]; linarith only [z1, c4])
    (by rw [Kind.far_b]; linarith only [big, z1]) ?_ values o i u θ0 Λ0 ε0
  generalize ⟪e.prim ν, η⟫ = x
  rw [a, exp_half, eq, sqrt_sq r0.le, Kind.far_b, ← mul_assoc 2, mul_div_cancel_right₀ _ r0.ne']
  linarith only [count_le r0 big inv c4 z0 (by linarith only [z1])]

end RankTwoForms.Same.Twist
