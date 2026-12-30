import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic
import Gln.GaussianModel.RankTwo.Square.Kernels.Main
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {P : SubField L} {A : Posn → L.Sub ι}
  {U Z : L.Sub ι} {φ : Posn → ℝ} {a b c c' r ε H H₁ H₂ : ℝ}

theorem Factor.boundedAtBothEndsCost_kernel_shift (F : Q.Factor) (f : Q.Tame φ) : BoundedAtBothEndsCost Θ.field 0 (comass φ + Q.E φ / F.width) fun t => F.K (shift t φ) :=
  .of_ht fun t => ⟨F.K_mem _, F.bundle_K (f.shift t), (F.ht_K_le (f.shift t)).trans_eq (by rw [comass_shift, f.E_shift]; ring)⟩

structure Factor.Spans (F : Q.Factor) (φ : Posn → ℝ) (r ε : ℝ) (U : L.Sub ι) (A : Posn → L.Sub ι) : Prop where
  tame : Q.Tame φ
  pos : 0 < mass φ
  dvd : ∃ n : ℕ, n * mass φ = F.width
  off (t) : On F.sitesᶜ (A t)
  le_rk : r - ε ≤ rk U
  near : ∀ᶠ t in Posn.atBot, rk (A t) ≤ r + ε ∧ exc U (A t ⊔ (F.K (shift t φ)).pow ι) ≤ mass φ / F.width * ε ∧ Nat.card ι * ht (F.K (shift t φ)) ≤ mass φ / F.width * ε

namespace Factor.Spans
variable {F : Q.Factor} (s : F.Spans φ r ε U A)
include s

theorem fill (p : (Posn → ℝ) → Prop) (zero : p 0) (step : ∀ ψ, Q.Tame ψ → mass ψ + mass φ ≤ F.width → p ψ → ∃ t, p (shift t φ + ψ)) :
    ∃ ψ, Q.Tame ψ ∧ mass ψ = F.width ∧ p ψ := by
  suffices ∀ n : ℕ, n * mass φ ≤ F.width → ∃ ψ, Q.Tame ψ ∧ mass ψ = n * mass φ ∧ p ψ from let ⟨n, e⟩ := s.dvd; e ▸ this n e.le
  intro n l
  induction n with
  | zero => exact ⟨0, .zero, by simp, zero⟩
  | succ n k =>
    push_cast at l ⊢
    obtain ⟨ψ, f, m, h⟩ := k (by linarith [s.pos])
    obtain ⟨t, h⟩ := step ψ f (by linarith) h
    exact ⟨_, (s.tame.shift t).add f, by rw [mass_add (s.tame.shift t).profile f.profile, mass_shift]; linarith, h⟩

theorem corank_shift_eq (t) : 1 - rk (F.K (shift t φ)) = mass φ / F.width := by
  obtain ⟨_ | n, e⟩ := s.dvd
  · simp [F.width_pos.ne] at e
  rw [F.corank_kernel_eq_mass_div_width (s.tame.shift t).profile, mass_shift]
  rw [mass_shift, ← e]; exact le_mul_of_one_le_left s.pos.le (by simp)

theorem tilt_le (h : ∃ᶠ t in Posn.atBot, tilt ⊤ a b (A t) ≤ c) : tilt ⊤ a b U ≤ c + ε + (|a| + |b|) * (4 * ε) := by
  have := s.pos; have := F.width_pos
  obtain ⟨ψ, -, m, M, -, e, k, l⟩ := s.fill (fun ψ => ∃ M, (F.K ψ).pow ι ≤ M ∧ exc U M ≤ mass ψ / F.width * ε ∧
      rk M ≤ Nat.card ι - mass ψ / F.width * (Nat.card ι - r - ε) ∧ tilt ⊤ a b M ≤ mass ψ / F.width * (c + ε)) ⟨⊤, by simp [excess_eq_rank_sub_rank_inf₂]⟩ fun ψ f m ⟨M, i, e, k, l⟩ => by
    obtain ⟨t, h, ⟨h₁, h₂, h₃⟩, d⟩ := (h.and_eventually (s.near.and ((s.tame.profile.eventually_disjoint f.profile).filter_mono Posn.atBot_le_cocompact))).exists
    have p := s.tame.shift t
    have j := F.indep_K (s.off t) (shift t φ)
    have sum := mass_add p.profile f.profile
    rw [mass_shift] at sum
    refine ⟨t, (A t ⊔ (F.K (shift t φ)).pow ι) ⊓ M, ?_, ?_, ?_, ?_⟩
    · exact le_inf (le_sup_of_le_right (by grw [F.K_add_le_left p.profile f.profile])) (by grw [F.K_add_le_right p.profile f.profile, i])
    · grw [excess_inf_le₂, sum]; linear_combination e + h₂
    · have top : A t ⊔ (F.K (shift t φ)).pow ι ⊔ M = ⊤ := top_unique <| by
        grw [← i, ← le_sup_right (a := A t), ← pow_sup, ← F.K_inf p.profile f.profile (by rw [sup_eq_add d]; linarith), d]; simp
      have e := rk_sup_add_inf (A t ⊔ (F.K (shift t φ)).pow ι) M
      rw [top, rk_top, rk_sup_pow j] at e
      rw [sum]; linear_combination e + k + mass φ / F.width * h₁ + (rk (A t) - Nat.card ι) * s.corank_shift_eq t
    · grw [tilt_inf_le, tilt_sup_pow_le SubField.top_apply (F.bundle_K p) j, s.corank_shift_eq, sum, h]; linear_combination l + h₃
  rw [m, div_self F.width_ne_zero] at e k l
  grw [tilt_le_add ⊤ a b U M, show dist U M ≤ 4 * ε by linarith [dist_eq_two_mul_excess U M, s.le_rk]]
  linarith

theorem exists_tiltedHeight_le (l : Θ.field ≤ P) (p : P Z) (z : Bdl Z) (h : fee a b Z U + (1 + 3 * |a| + |b|) * ε < c) :
    ∃ Z, P Z ∧ Bdl Z ∧ ∀ᶠ t in Posn.atBot, fee a b (Z ⊔ (F.K (shift t φ)).pow ι) (A t ⊔ (F.K (shift t φ)).pow ι) ≤ mass φ / F.width * c := by
  have := s.pos; have := F.width_pos
  by_contra! high
  have bdl {ψ} (f : Q.Tame ψ) : Bdl (Z ⊓ (F.K ψ).pow ι) := Bdl.inf z (Bdl.pow (F.bundle_K f))
  obtain ⟨ψ, f, m, k⟩ := s.fill (fun ψ => fee a b (Z ⊓ (F.K ψ).pow ι) (U ⊓ (F.K ψ).pow ι) - |a| * rk (U ⊓ (F.K ψ).pow ι) +
      mass ψ / F.width * (c - (1 + |a| + |b|) * ε - |a| * (r + ε)) ≤ fee a b Z U - |a| * rk U) (by simp) fun ψ f _ k => by
    obtain ⟨t, h, ⟨h₁, h₂, h₃⟩, d⟩ := ((high _ (P.inf p (P.toClass.pow (l (F.K_mem ψ)))) (bdl f)).and_eventually
      (s.near.and ((s.tame.profile.eventually_disjoint f.profile).filter_mono Posn.atBot_le_cocompact))).exists
    have q := s.tame.shift t
    use t
    rw [mass_add q.profile f.profile, mass_shift, F.K_add q.profile f.profile d, inf_comm (F.K _), pow_inf, ← inf_assoc, ← inf_assoc]
    replace h₂ := (excess_mono₃ (inf_le_left (b := (F.K ψ).pow ι)) le_rfl).trans h₂
    have e₁ := perturbedHeight_sup_add_inf (bdl f) (Bdl.pow (F.bundle_K q)) a b (U ⊓ (F.K ψ).pow ι) ((F.K (shift t φ)).pow ι)
    have e₂ := exc_pow_eq_rk_mul_one_sub (F.indep_K (s.off t) (shift t φ))
    rw [s.corank_shift_eq, exc] at e₂
    rw [← ht_pow (F.bundle_K q)] at h₃
    generalize (F.K (shift t φ)).pow ι = K, U ⊓ (F.K ψ).pow ι = V, Z ⊓ (F.K ψ).pow ι = Y at e₁ e₂ h h₂ h₃ k ⊢
    have e₃ : exc (V ⊔ K) (A t ⊔ K) ≤ mass φ / F.width * ε := by grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right]; linarith
    have e₄ : fee a b K K = ht K := by simp [fee]
    linear_combination k + e₁ + e₄ + h₃ + h.le + perturbedHeight_le_add a b (Y ⊔ K) (A t ⊔ K) (V ⊔ K) + (|a| + |b|) * e₃ +
      |a| * (excess_swap₂ (V ⊔ K) (A t ⊔ K) + e₂ - rk_sup_add_inf V K + mass φ / F.width * h₁)
  have e : F.K ψ = ⊥ := by simpa using F.K_inf_T_eq_bot f.profile m.ge le_rfl
  grw [← tiltedHeight_nonneg₂ (bdl f), m, div_self F.width_ne_zero, e, pow_bot, inf_bot_eq, rk_bot, ← s.le_rk] at k
  linarith

end Factor.Spans

theorem IsFn.exists_spans (f : Q.IsFn P A) (l : Θ.field ≤ P) (e : 0 < ε) : ∃ (F : Q.Factor) (φ U : _), P U ∧ F.Spans φ (grk A) ε U A := by
  obtain ⟨w, h⟩ := Functions.sections l f ε e
  obtain ⟨S, c, o⟩ := f.sites
  obtain ⟨F, k, d⟩ := Q.exists_factor c w
  have off t := On.mono (o t) d.subset_compl_right
  obtain ⟨U, p, r, u⟩ := h F k off
  obtain ⟨δ, δ0, u⟩ := eventually_thin_iff.1 u
  obtain ⟨ℓ, ℓ0, k⟩ := exists_between (lt_min (volOf_pos δ0) one_pos)
  rw [lt_min_iff] at k
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (F.width / ℓ)).eventually_le_const δ0)).exists
  have w := F.width_pos
  have thin := thin_strip ℓ0 (by positivity) ((sideOf_le_iff δ0.le).2 k.1.le) small
  have tame := ((Kernels.strips (Q := Q)).choose_spec.2 0 ℓ (F.width / ℓ / n) ℓ0.le k.2.le (by positivity)).1
  refine ⟨F, _, U, p, tame, thin.pos, ⟨n, by rw [mass_strip ℓ0.le]; field_simp⟩, off, r, ?_⟩
  generalize strip 0 ℓ _ = φ at thin tame
  have m := thin.pos
  filter_upwards [Posn.atBot_le_cocompact (u _ thin), Posn.atBot_le_cocompact ((Functions.tendsto_rk f).eventually_le_const (lt_add_of_pos_right _ e)),
    ((tendsto_exp_atBot.comp Posn.tendsto_fst_atBot).const_mul (Nat.card ι * (comass φ + Q.E φ / F.width))).eventually_le_const (u := mass φ / F.width * ε) (by rw [mul_zero]; positivity)] with t a b (c : _ * exp t.1 ≤ _)
  refine ⟨b, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀' w, ← div_le_iff₀' m]; simpa [Factor.jets] using a
  · grw [F.ht_K_le (tame.shift t), comass_shift, tame.E_shift]; linear_combination c

theorem IsFn.exists_tiltedHeight_le [ExactField P] (f : Q.IsFn P A) (l : Θ.field ≤ P) (h : ∃ᶠ t in Posn.atBot, tilt ⊤ a b (A t) ≤ c) (k : c < c') :
    ∃ (F : Q.Factor) (φ Z μ : _), Q.Tame φ ∧ 0 < μ ∧ (∀ t, On F.sitesᶜ (A t)) ∧ (∀ t, 1 - rk (F.K (shift t φ)) = μ) ∧ P Z ∧ Bdl Z ∧
      ∀ᶠ t in Posn.atBot, fee a b (Z ⊔ (F.K (shift t φ)).pow ι) (A t ⊔ (F.K (shift t φ)).pow ι) ≤ μ * c' := by
  obtain ⟨ε, e, k⟩ := exists_pos_mul_lt (sub_pos.2 k) (3 + 7 * |a| + 5 * |b|)
  obtain ⟨F, φ, U, u, s⟩ := f.exists_spans l e
  obtain ⟨⟨Z, p, z⟩, low⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (tilt P a b U) e)
  obtain ⟨Z, h⟩ := s.exists_tiltedHeight_le (a := a) (b := b) (c := c') l p z (by linarith [s.tilt_le h, ExactField.tilt_eq u a b])
  exact ⟨F, φ, Z, _, s.tame, div_pos s.pos F.width_pos, s.off, s.corank_shift_eq, h⟩

theorem IsFn.exists_low (f : Q.IsFn P A) (e : 0 < ε) : ∃ C, ∀ᶠ t in Posn.atBot, Low ⊤ ε C (A t) := by
  obtain ⟨F, φ, U, -, s⟩ := f.toTop.exists_spans le_top (ε := ε / 6) (by positivity)
  obtain ⟨Z, z, d⟩ := Degrees.dense.exists_dist_lt U (ε := ε / 6) (by positivity)
  obtain ⟨b, p, k⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (12 * (ht Z + ε) / ε))).exists
  obtain ⟨Y, -, y, h⟩ := s.exists_tiltedHeight_le (a := b) (b := b) (c := 11 / 12 * (b * ε)) le_top SubField.top_apply z (by
    grw [perturbedHeight_same, dist_comm, d.le, abs_of_pos p]; linarith [(div_lt_iff₀ e).1 k])
  refine ⟨b * ε, h.mono fun t h => low_of_tilt p ?_ le_rfl⟩
  grw [← tilt_le SubField.top_apply (Bdl.sup y (Bdl.pow (F.bundle_K (s.tame.shift t)))), ← mul_tilt_le_sup (F.indep_K (s.off t) _), s.corank_shift_eq] at h
  linarith [le_of_mul_le_mul_left h (div_pos s.pos F.width_pos), mul_pos p e]

theorem IsFn.eventually_tilt_le (f : Q.IsFn P A) (h : ∃ᶠ t in Posn.atBot, tilt ⊤ a b (A t) ≤ c) (k : c < c') : ∀ᶠ t in Posn.atBot, tilt ⊤ a b (A t) ≤ c' := by
  obtain ⟨F, φ, Z, μ, q, m, o, e, -, z, h⟩ := f.toTop.exists_tiltedHeight_le le_top h k
  refine h.mono fun t h => le_of_mul_le_mul_left ?_ m
  grw [← h, ← e t, mul_tilt_le_sup (F.indep_K (o t) _), tilt_le SubField.top_apply (Bdl.sup z (Bdl.pow (F.bundle_K (q.shift t))))]

def limitTiltedHeight (a b : ℝ) (A : Posn → L.Sub ι) : ℝ := limUnder Posn.atBot fun t => tilt ⊤ a b (A t)

theorem IsFn.tendsto_tilt (f : Q.IsFn P A) (a b) : Tendsto (fun t => tilt ⊤ a b (A t)) Posn.atBot (𝓝 (limitTiltedHeight a b A)) :=
  tendsto_nhds_limUnder <| tendsto_of_no_upcrossings dense_univ
    (fun _ _ _ _ l ⟨h, k⟩ => k ((f.eventually_tilt_le (h.mono fun _ => le_of_lt) l).mono fun _ => not_lt_of_ge))
    (isBoundedUnder_of ⟨_, fun _ => tilt_le_card ..⟩) (isBoundedUnder_of ⟨0, fun _ => tilt_nonneg ..⟩)

theorem IsFn.cost_firstHeightBound_of_frequently (f : Q.IsFn P A) (h : ∀ η > 0, ∃ᶠ t in Posn.atBot, Low ⊤ η (H + η) (A t)) : HeightApproxAtBotCost ⊤ H A := .of_tilt fun b _ c k => by
  obtain ⟨η, e, k⟩ := exists_pos_mul_lt (sub_pos.2 k) (1 + |b|)
  simpa only [exp_zero, one_mul] using f.eventually_tilt_le ((h η e).mono fun _ h => h.tilt_le b) (by linarith)

variable [HasCopies L]

theorem IsFn₂.tendsto_tilt_atTop (f : Q.IsFn₂ A) (a b) :
    Tendsto (fun t : Posn => tilt ⊤ (exp t.1 * a) (exp t.1 * b) (A t) / exp t.1) Posn.atTop (𝓝 (limitTiltedHeight a b (mirror Θ A))) := by
  refine ((f.mirror.tendsto_tilt a b).comp Posn.tendsto_neg_atTop).congr fun t => ?_
  simpa [mirror, exp_neg, div_eq_inv_mul] using tilt_tr (f.mem t) (-t) (exp t.1 * a) (exp t.1 * b)

theorem IsFn₂.cost_secondHeightBound_of_frequently (f : Q.IsFn₂ A) (h : ∀ η > 0, ∃ᶠ t in Posn.atTop, Low ⊤ η ((H + η) * exp t.1) (A t)) : HeightApproxAtTopCost ⊤ H A := .of_tilt fun b _ c k => by
  obtain ⟨η, e, k⟩ := exists_pos_mul_lt (sub_pos.2 k) (1 + |b|)
  have t := f.tendsto_tilt_atTop b b
  have : _ ≤ H + η + |b| * η := le_of_tendsto_of_frequently t ((h η e).mono fun t h => by grw [div_le_iff₀ (exp_pos t.1), h.tilt_le, abs_mul, abs_exp]; linarith)
  exact (t.eventually_le_const (u := c) (by linarith)).mono fun t => (div_le_iff₀' (exp_pos t.1)).1

theorem IsFn₂.cost_heightBounds_of_frequently (f : Q.IsFn₂ A) (h : ∀ η > 0, ∃ᶠ t in Posn.atBot, Low ⊤ η (H₁ + η) (A t))
    (k : ∀ η > 0, ∃ᶠ t in Posn.atTop, Low ⊤ η ((H₂ + η) * exp t.1) (A t)) : BoundedAtBothEndsCost Θ.field H₁ H₂ A :=
  (BoundedAtBothEndsCost.mk (f.cost_firstHeightBound_of_frequently h) (f.cost_secondHeightBound_of_frequently k)).exact f.mem

end RankTwoForms.Square
