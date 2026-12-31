import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePoints
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Cutoff

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace FontaineMazurTheory.Local.Long

open Principle

open Weil in
theorem eventually_exists_cutoff (R : ℝ) : ∀ᶠ c : ℝ in atTop, ∀ P ≥ (1 : ℝ), ∃ N, IsTest N ∧ 0 ≤ N ∧
    (∀ u, |u| ≤ R → 1 ≤ N u) ∧ (∀ u, N u ≤ c) ∧ (∀ u, |deriv N u| ≤ c) ∧ (∀ u, N u ≠ 0 → exp |u| ≤ c * P) ∧
    Q N ≤ P⁻¹ ∧ wt N ≤ c ∧ ∀ u, |Weil.pairing N u| ≤ c * (1 + exp u) := by
  obtain ⟨k, hk, one⟩ := exists_one_le_bell R
  obtain ⟨b, ⟨smooth, null, nonneg⟩, one⟩ : ∃ b, IsNullDivisor b ∧ ∀ u, |u| ≤ R → 1 ≤ b u :=
    ⟨_, isNullDivisor_bell.smul hk.le, one⟩
  obtain ⟨C₁, h₁, derivs⟩ := smooth.exists_cutoff_le_bell 1
  obtain ⟨C₂, sup⟩ := isNullDivisor_bell.smooth.regular.exists_abs_le
  obtain ⟨C₃, h₃, form⟩ := null.exists_Q_cutoff_le smooth
  obtain ⟨C₄, h₄, zero⟩ := null.exists_abs_zeroTerm_cutoff_le smooth
  obtain ⟨C₅, h₅, tail⟩ := smooth.regular.exists_deg_cutoff
  filter_upwards [eventually_ge_atTop (C₁ * C₂), eventually_ge_atTop (exp (|R| + C₃ + 2)),
    eventually_ge_atTop (deg b + C₅ + C₄), eventually_ge_atTop (wt b + C₅ + C₄)] with c c₁ c₂ c₃ c₄ P hP
  have := log_nonneg hP
  obtain ⟨n, low, high⟩ : ∃ n : ℕ, |R| + C₃ + log P ≤ n ∧ n < |R| + C₃ + log P + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have le j (hj : j ≤ 1) u : |iteratedDeriv j (cutoff n b) u| ≤ c := by grw [derivs n j hj u, le_of_abs_le (sup u), c₁]
  have small : C₅ * exp (-n / 2) ≤ C₅ := mul_le_of_le_one_right h₅.le (exp_le_one_iff.2 (by linarith))
  have hd : deg (cutoff n b) ≤ c - C₄ := by linarith [(abs_le.1 (tail n).1).1]
  have hw : wt (cutoff n b) ≤ c - C₄ := by linarith [(abs_le.1 (tail n).2).1]
  have pos := cutoff_nonneg nonneg n
  refine ⟨_, smooth.isTest_cutoff n, pos, fun u hu => (one u hu).trans (cutoff_of_abs_le (by linarith [le_abs_self R])).ge,
    fun u => le_of_abs_le (by simpa using le 0 zero_le_one u), fun u => by simpa using le 1 le_rfl u, fun u ne => ?_, ?_,
    by linarith, fun u => ?_⟩
  · have : |u| ≤ |R| + C₃ + 2 + log P := by linarith [not_le.1 (mt cutoff_of_le_abs ne)]
    grw [this, exp_add, c₂, exp_log (by positivity)]
  · grw [form, ← exp_log (x := P) (by positivity), ← exp_neg, (by linarith [add_one_le_exp C₃] : C₃ ≤ exp C₃), ← exp_add]
    exact exp_le_exp.2 (by linarith [abs_nonneg R])
  · have half : exp (u / 2 - n) ≤ 1 + exp u := by
      obtain h | h := le_total u 0
      · exact le_add_of_le_of_nonneg (exp_le_one_iff.2 (by linarith)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le zero_le_one (exp_le_exp.2 (by linarith))
    have := deg_nonneg pos
    have := wt_nonneg pos
    grw [(smooth.isTest_cutoff n).pairing_eq, abs_sub, abs_of_nonneg (by positivity), zero, half, hd, hw]
    linarith

section

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ} {M M' τ A : ℝ}

theorem hasSections_mono {S : ℝ → (Pt K → ℝ) → G.Sub} {η ω r B D δ e e'} (h : HasSections g S η ω r B D δ e) (le : e ≤ e') :
    HasSections g S η ω r B D δ e' :=
  h.imp fun _ h => h.mono fun _ h θ hθ => (h θ hθ).imp fun _ h c => (h c).imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem boundedBy_mono {𝒞 : T.Curves G g} (h : 𝒞.BoundedBy M) (le : M ≤ M') : 𝒞.BoundedBy M' :=
  ⟨h.two_le.trans le, fun p hp => (h.bad_le p hp).trans le, fun r h₀ h₁ => (h.doubling r h₀ h₁).trans (by gcongr),
    fun hD one lip x => le_trans (by gcongr) (h.conductor hD one lip x)⟩

theorem hasOrder_mono {z : Marking G g} (h : z.HasOrder τ A) (le : τ ≤ M) (le' : A ≤ M) : z.HasOrder M M :=
  ⟨h.nonneg.trans le, h.nonneg.trans le, fun i x => (h.le i x).trans le, fun i => (h.lipschitz i).mono le'⟩

theorem eventually_hasSize {z : Marking G g} (h : z.HasOrder τ A) (heights : ∀ i, ∃ H, HtLE (z.value i) H) :
    ∀ᶠ M in atTop, z.HasSize M := by
  choose H le using heights
  filter_upwards [eventually_ge_atTop τ, eventually_ge_atTop A, eventually_ge_atTop z.span,
    tendsto_inv_atTop_zero.eventually_le_const z.room_pos,
    eventually_all.2 fun i => eventually_ge_atTop (H i / exp z.high)] with M h₁ h₂ h₃ h₄ h₅
  exact ⟨hasOrder_mono h h₁ h₂, h₃, h₄, fun i => (le i).mono ((div_le_iff₀ (exp_pos _)).1 (h₅ i))⟩

end

theorem exists_hasSections_strip (R : ℝ) : ∃ c ≥ (1 : ℝ), ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}
    {G : Ground Λ} {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M γ τ A ω r ρ σ P l t e : ℝ}
    {D : Pt K → ℝ} {B : Set (Pt K)} {𝒱 : Set T.Place},
    𝒞.BoundedBy M → z.HasSize M → M ^ C * exp z.high ≤ exp l → M⁻¹ ≤ ω →
    z.HasOrder τ A → 𝒞.form.ConductorLE γ → 1 ≤ γ → 0 < r → r ≤ ρ → ρ ≤ 1 / 4 →
    20 * (1 + τ + A) * z.span * ρ + 4 * γ * r / ρ ≤ ω → (∀ x ∈ B, l - R ≤ x.u) →
    IsLip g σ D → 0 < σ → (∀ x, D x ≤ σ) → (∀ x, D x ≠ 0 → |x.u - l| ≤ R) →
    γ ≤ P → c * P ≤ M → c * σ ≤ M → c * P * σ ≤ ω →
    MeasurableSet 𝒱 → volume 𝒱 ≤ .ofReal M → 0 ≤ t → c * t * volume.real 𝒱 ≤ ω →
    σ ^ 2 / P + c * P ^ 2 * σ ^ 3 / ω + M⁻¹ ≤ e →
    HasSections g 𝒞.curve (z.eta T) ω r B D ((exp l * t) • T.depth 𝒱) (exp l * e) := by
  obtain ⟨C, main⟩ := exists_hasSections
  obtain ⟨k, k₁, kR, cut⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (2 * exp R)).and (eventually_exists_cutoff R))).exists
  obtain ⟨c, c₁, c₂, c₃⟩ := ((eventually_ge_atTop k).and ((eventually_ge_atTop (28 * k ^ 2)).and
    (eventually_ge_atTop (196 * k ^ 5)))).exists
  refine ⟨c, k₁.trans c₁, C, fun {K _ _ Λ G g T 𝒞 z M γ τ A ω r ρ σ P l t e D B 𝒱} bounded size far hω order conductor hγ hr rρ hρ
    source hB hD hσ sup supp γP PM σM drift meas vol ht depth error => ?_⟩
  have hP := hγ.trans γP
  have hM := bounded.two_le
  have ω₀ : 0 < ω := lt_of_lt_of_le (by positivity) hω
  have kP : k * P ≤ M := by grw [c₁, PM]
  obtain ⟨N₀, test, nonneg, one, le, der, range, form, wt, pairing⟩ := cut P hP
  have test' := (test.translate l).smul σ
  have nonneg' : 0 ≤ σ • translate l N₀ := fun u => mul_nonneg hσ.le (nonneg (u - l))
  have dD : g.IsDivisor D := ⟨hD.nonneg, hD.hasCompactSupport, _, hD.lipschitz⟩
  have below : D ≤ Cover.base (σ • translate l N₀) := fun x => by
    by_cases e : D x = 0
    exacts [e.trans_le (nonneg' x.u), (sup x).trans (le_mul_of_one_le_right hσ.le (one _ (supp x e)))]
  have ratio u (ne : (σ • translate l N₀) u ≠ 0) : exp l ≤ exp u * (k * P) ∧ exp u ≤ exp l * (k * P) := by
    constructor <;> grw [← range (u - l) (right_ne_zero_of_mul ne), ← exp_add] <;>
      exact exp_le_exp.2 (by linarith [le_abs_self (u - l), neg_le_abs (u - l)])
  have above (x : Pt K) (h : l - R ≤ x.u) : 2 * exp l ≤ x.freq * k := by
    grw [← kR, Pt.freq, ← h, exp_sub]; field_simp; rfl
  refine hasSections_mono (main (a := 7 * k ^ 2 * P * σ) bounded size far hω order conductor (by positivity) hr rρ hρ source
    (fun x hx => ?_) test' (fun u => ?_) (fun u ne => ⟨?_, ?_⟩) dD below (by positivity) ?_ (fun x ne => ?_) meas vol
    (by positivity) fun x ne => ?_) ?_
  · grw [div_le_iff₀ (by positivity), ← kP, ← hP]; linarith [above x (hB x hx), exp_pos l]
  · change σ * N₀ (u - l) ≤ M
    grw [le, c₁]; linarith
  · grw [div_le_iff₀ (by positivity), ← kP]; exact (ratio u ne).1
  · grw [← kP]; exact (ratio u ne).2
  · grw [← drift, ← c₂]; linarith
  ·
    have lip : g.Lipschitz k (Cover.base (translate l N₀)) := fun x y => by
      have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := N₀) (C := k) (x := y.u - l) (y := x.u - l)
        (fun u _ => test.contDiff.differentiable (by simp) u) (fun u _ => der u) trivial trivial
      grw [← g.abs_u_sub_le x y, abs_sub_comm y.u]
      simpa [Cover.base] using this
    have rest := (Gauge.isDivisor_base (g := g) test' nonneg').sub dD below
    have h₁ := conductor.le dD sup hD.lipschitz x
    have h₂ := conductor.le (A := σ * k + σ) rest (fun y => by
      change σ * N₀ (y.u - l) - D y ≤ _
      grw [le]; linarith [show 0 ≤ D y from hD.nonneg y]) ((lip.smul hσ.le).sub hD.lipschitz) x
    have sum := 𝒞.form.map_add rest dD x
    rw [sub_add_cancel] at sum
    have hl : exp l ≤ x.freq * (k * P) := (ratio _ ne).1
    have hN : |𝒞.form (Cover.base (σ • translate l N₀)) x| ≤ 2 * (k ^ 2 * P * σ * x.freq) := by
      grw [𝒞.form.map_base' test' nonneg', Weil.pairing_smul, Weil.pairing_translate, abs_mul, abs_mul, abs_of_pos hσ, abs_exp,
        pairing, exp_sub, ← Pt.freq]
      field_simp
      linarith [le_mul_of_one_le_right x.frequency_pos₂.le (one_le_mul_of_one_le_of_one_le k₁ hP)]
    have e₁ : 1 * 1 * γ * σ * x.freq ≤ k * k * P * σ * x.freq := by gcongr
    have e₂ : 1 * k * γ * σ * x.freq ≤ k * k * P * σ * x.freq := by gcongr
    have := abs_le.1 hN
    have hD : |𝒞.form D x| ≤ 4 * (k ^ 2 * P * σ * x.freq) := abs_le.2 ⟨by linarith, by linarith⟩
    grw [hD, hN, Weil.wt_smul, Weil.wt_translate, wt, hl]
    linarith
  · grw [← mul_assoc, above x (by linarith [(abs_le.1 (supp x ne)).1]), ← depth, c₁]; linarith
  · grw [Weil.Q_smul, Weil.Q_translate, Weil.wt_smul, Weil.wt_translate, form, wt, ← error, ← c₃]
    exact le_of_eq (by ring)

end FontaineMazurTheory.Local.Long
