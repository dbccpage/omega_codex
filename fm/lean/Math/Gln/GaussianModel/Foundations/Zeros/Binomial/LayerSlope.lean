import Gln.GaussianModel.Foundations.Zeros.Binomial.NarrowProfiles
import Gln.GaussianModel.Foundations.Zeros.Binomial.Tower
import Gln.GaussianModel.Foundations.Zeros.Square
import Gln.GaussianModel.Foundations.CurveSquare.Energy

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open Filter Topology Set Real
open Rules (Square Factor Fits)
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S : Spectrum Z} {κ : MeasureTheory.Measure Z} {A B D P P' Ψ : Z → ℝ}
  {a b c d p s t t' ε k M : ℝ}

local notation "μ" => Rules.mass
local notation "ν" => Rules.comass

theorem box_mul (z : C.box c a b = 0) (p : 0 < t) : C.box (t * c) (t * a) (t * b) = 0 := by
  have e (x) : max (t * x) 0 = t * max x 0 := by rw [mul_max_of_nonneg _ _ p.le, mul_zero]
  rw [C.isEven.clamp, e, e, e, C.isEven.smul p (by simp) (by simp) (by simp), ← C.isEven.clamp, z, mul_zero]

variable (C) in
theorem box_thin (l : a < c) (p : 0 < c) : ∀ᶠ η in 𝓝[>] 0, C.box c a (2 * η) = 0 := by
  obtain ⟨b, q, z⟩ := C.box_eq_zero ((div_lt_one p).2 l)
  filter_upwards [eventually_small (f := (2 * ·)) (g := fun _ => c * b) (by simp [p, q])] with η h
  exact C.box_le (by simp) (by rw [mul_div_cancel₀ _ p.ne']) h.le (box_mul z p)

variable (C) in
theorem box_thick (a b : ℝ) : ∃ p : ℕ, 0 < p ∧ C.box p a b = 0 := by
  obtain ⟨β, q, z⟩ := C.box_eq_zero one_half_lt_one
  have t {x : ℝ} (p : 0 < x) := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop
  obtain ⟨p, n, x, y⟩ := ((eventually_gt_atTop 0).and ((t one_half_pos a).and (t q b))).exists
  exact ⟨p, n, C.box_le (by simp) x y (box_mul z (by positivity))⟩

theorem Band.fits (h : Band B s a b) (k : Band D t c d) (z : C.box p s t' = 0) (e : exp (d - a) * t ≤ t')
    (l : ∀ σ, a - d ≤ Z.pos σ → Z.pos σ ≤ b - c → p ≤ P σ) : Fits C.box P B D := fun σ ϑ => by
  by_cases x : B (σ * ϑ) = 0; · simp [x]
  by_cases y : D ϑ = 0; · simp [y]
  replace x := h.mem x; replace y := k.mem y; rw [Z.pos_mul] at x
  refine C.box_le (l σ (by linarith) (by linarith)) (h.2 _) (le_trans ?_ e) z
  rw [Flow.exp, ← exp_neg]; exact mul_le_mul (exp_le_exp.2 (by linarith)) (k.2 _) (k.1 _) (exp_pos _).le

theorem Band.fits_adj (h : Band B s a b) (k : Band D t c d) (z : C.box p s t' = 0) (e : exp (-a) * t ≤ t')
    (l : ∀ σ, a + c ≤ Z.pos σ → Z.pos σ ≤ b + d → p ≤ P σ) : Fits C.box P B (Z.adj D) := fun σ ϑ => by
  by_cases x : B (σ * ϑ) = 0; · simp [x]
  by_cases y : D ϑ⁻¹ = 0; · simp [Flow.adj, y]
  replace x := h.mem x; replace y := k.mem y; rw [Z.pos_mul] at x; rw [Z.pos_inv] at y
  refine C.box_le (l σ (by linarith) (by linarith)) (h.2 _) (le_trans ?_ e) z
  simp only [Flow.adj, Flow.exp, ← exp_neg, ← mul_assoc, ← exp_add]
  exact mul_le_mul (exp_le_exp.2 (by linarith)) (k.2 _) (k.1 _) (exp_pos _).le

variable [C.Wide] [C.Subadditive]

theorem h1_layer [C.Flat] [C.Spreads] (F : Factor C) (a : C.Fin A) (b : C.Fin B) (d : C.Fin D) (p' : C.Fin P') (p : C.Fin P) (ψ : C.Fin Ψ)
    (z : B ⊓ P = 0) (f₁ : Fits C.box P' B B) (f₂ : Fits C.box P P' (Z.adj D)) (le : A + D ≤ Ψ) (eq : ∀ σ, B σ ≠ 0 → Ψ σ = A σ)
    (wide : μ Ψ + μ B < F.width) (pos : 0 < μ B) (even : C.cross 0 B P ≤ μ B * k) (l : s ≤ k) (m : ν Ψ ≤ M) :
    F.width * h1 (F.K (A + B)) (F.K A) (-s) ≤ (k + M) * μ B - C.cross A B D + C.E Ψ := by
  have ab := (Square.Subadditive.out a b).1; have ad := (Square.Subadditive.out a d).1; have abd := (Square.Subadditive.out ab d).1
  have w := F.width_pos
  obtain ⟨dis, sup, inf, top⟩ : B ⊓ D = 0 ∧ (A + B) ⊔ (A + D) = A + B + D ∧ Ψ ⊓ (A + B) = A ∧ Ψ ⊔ (A + B) = Ψ + B := by
    simp only [funext_iff, ← forall_and]; intro σ
    have : A σ + D σ ≤ Ψ σ := le σ; have := eq σ; have := b.profile.1 σ; have := d.profile.1 σ
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.zero_apply]; grind
  have m₁ := Rules.mass_add a.profile b.profile; have m₂ := Rules.mass_add a.profile d.profile; have m₃ := Rules.mass_add ab.profile d.profile
  have := Rules.mass_mono ad.profile ψ.profile le; have := Rules.mass_nonneg d.profile
  have span : F.K Ψ ⊔ F.K (A + B) = F.K A := by
    rw [← F.K_inf ψ.profile ab.profile (by rw [top, Rules.mass_add ψ.profile b.profile]; exact wide.le), inf]
  have sub := F.K_anti ad.profile ψ.profile le
  have H {A} (f : C.Fin A) (m : μ A < F.width) := F.ht_K_T f m le_rfl
  simp only [F.T_width, inf_top_eq] at H
  have cross : C.cross A B D = F.width * ht (F.K (A + B)) + F.width * ht (F.K (A + D)) - F.width * ht (F.K (A + B + D)) - F.width * ht (F.K A) := by
    rw [H a (by linarith), H ab (by linarith), H ad (by linarith), H abd (by linarith), m₃, m₁, m₂, Square.cross,
      Rules.comass_add ab.profile d.profile, Rules.comass_add a.profile b.profile, Rules.comass_add a.profile d.profile]; ring
  have rank : μ B = F.width * rk (F.K A) - F.width * rk (F.K (A + B)) := by
    rw [F.rk_K a.profile, F.rk_K ab.profile, max_eq_left, max_eq_left] <;> linarith
  rw [← le_div_iff₀' w]
  refine h1_le ⟨F.bundle_kernel_of_finite ab, F.bundle_kernel_of_finite a, span ▸ le_sup_right⟩ fun Y y l₁ l₂ => (le_div_iff₀' w).2 ?_
  have r₁ := sub_nonneg.2 (rk_mono l₁); have r₂ := sub_nonneg.2 (rk_mono l₂)
  have spread := Square.Spreads.out F a b d b p' p dis z f₁ f₂ (by linarith) y l₁ l₂
  grw [even, mul_left_comm, mul_le_mul_iff_right₀ pos] at spread
  have da := F.K_anti a.profile ad.profile (le_add_of_nonneg_right d.1.1)
  have q : IsSubbundlePair (Y ⊓ F.K (A + D)) (F.K (A + D)) := ⟨Bdl.inf y (F.bundle_kernel_of_finite ad), F.bundle_kernel_of_finite ad, inf_le_right⟩
  have comb := (le_h1 q q.1 le_rfl q.3 M).trans (h1_le_of_sup (isSubbundlePair_bot (F.bundle_kernel_of_finite ψ)) q bot_le
    (by rw [← sup_inf_assoc_of_le _ sub, inf_eq_right]; grw [← l₁, span, da]) M)
  have r : rk (F.K (A + D)) - rk (Y ⊓ F.K (A + D)) ≤ rk (F.K A) - rk (F.K (A + B)) := by
    linarith [rk_sup_add_inf Y (F.K (A + D)), rk_mono (sup_le l₂ da)]
  have := (Rules.comass_nonneg ψ.profile).trans m
  rw [cross, rank]
  linear_combination F.width * (spread + comb + M * r + mul_le_mul_of_nonneg_right l r₂) + h1_K_le F ψ m

variable [C.Cancels] [C.Composes] [Riemann] (g : S.Gives C.energy)
include g

theorem gentle_scaledBumpProfile (χ : ContDiffBump (0 : ℝ)) (h : χ.rOut ≤ 1) (p : 0 < t) :
    ∀ᶠ M in atTop, ∀ᶠ r in 𝓝[>] 0, Gentle C (scaledBumpProfile Z χ t r) M ∧ Gentle C (Z.adj (scaledBumpProfile Z χ t r)) M := by
  obtain ⟨M₁, -, c₁⟩ := (shape_bump χ h p).combs g 0
  obtain ⟨M₂, -, c₂⟩ := (shape_bump χ h p).combs g (-1)
  filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂] with M l₁ l₂
  filter_upwards [c₁, c₂] with r c₁ c₂
  have k {A A' M₁ M₂} (l₁ : M₁ ≤ M) (l₂ : M₂ ≤ M) (e : Z.adj (plain Z A) = plain Z A')
      (c₁ : ∀ ε > 0, ∃ Ψ, IsComb C.energy A Ψ r M₁ ∧ C.E (plain Z Ψ) ≤ ε) (c₂ : ∀ ε > 0, ∃ Ψ, IsComb C.energy A' Ψ r M₂ ∧ C.E (plain Z Ψ) ≤ ε) :
      Gentle C (plain Z A) M := .gentle_of_opposite_combs fun ε p => by
    obtain ⟨Ψ, a, e₁⟩ := c₁ ε p; obtain ⟨Ψ', b, e₂⟩ := c₂ ε p
    have f : C.Fin _ := b.tame.1
    refine ⟨plain Z Ψ, Z.adj (plain Z Ψ'), ?_, ?_⟩
    · replace e : plain Z A = Z.adj (plain Z A') := by rw [← e, Rules.adj_adj]
      refine le_antisymm (fun σ => ?_) (le_inf (fun _ => a.le _) (e ▸ Rules.adj_mono fun _ => b.le _))
      rcases le_total 0 (Z.pos σ) with l | l
      · exact min_le_of_left_le (a.near _ (by linarith)).le
      · exact min_le_of_right_le (by rw [e]; simp [Flow.adj, plain, b.near (-Z.pos σ) (by linarith)])
    · simp only [List.forall_mem_cons, Rules.mass_adj, Rules.comass_adj, Square.E_adj f.1]
      exact ⟨⟨a.tame.1, a.mass.trans l₁, a.comass.trans l₁, e₁⟩, ⟨f.adj, b.comass.trans l₂, b.mass.trans l₂, e₂⟩, by simp⟩
  simp only [zero_mul, exp_zero, one_mul] at c₁
  have e : Z.adj (scaledBumpProfile Z χ t r) = plain Z fun ξ => exp (-1 * ξ) * (t * χ (ξ / r)) := by
    ext σ; simp [Flow.adj, scaledBumpProfile, plain, Flow.exp, exp_neg, neg_div, χ.neg]
  exact ⟨k l₁ l₂ e c₁ c₂, e ▸ k l₂ l₁ (by rw [← e, Rules.adj_adj]; rfl) c₂ c₁⟩

theorem layer_slope [C.Flat] [C.Spreads] (cr : C.energy.Crosses κ) (full : Full κ) {t₀ : ℝ} (n : 0 ≤ t₀) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ t ∈ Ioc 0 t₀, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ F : Factor C, w ≤ F.width → ∀ ρ ∈ Ioc 0 (1 / 4), ∀ Θ s,
      Band Θ s (-ρ * r) (ρ * r) → (∀ t ≥ 0, C.Fin (Θ ⊓ fun _ => t)) →
      F.width * h1 (F.K (Θ ⊓ fun _ => t + η)) (F.K (Θ ⊓ fun _ => t)) (-(t * log r⁻¹)) ≤ 10 * ε * log r⁻¹ * (2 * ρ * r * η) := by
  obtain ⟨β, hβ, z⟩ := C.box_eq_zero (a := t₀ / (t₀ + ε / 2)) (by rw [div_lt_one] <;> linarith)
  filter_upwards [box_thin C (half_lt_self (mul_pos hε hβ)) (by positivity), Ioc_mem_nhdsGT (half_pos (mul_pos hε hβ)), Ioo_mem_nhdsGT one_pos]
    with η thin ⟨hη, l⟩ ⟨_, one⟩ t ⟨p, lt⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by simp, by norm_num⟩
  let χ' : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 5, by simp, by norm_num⟩
  obtain ⟨M, -, combs⟩ := (shape_bump χ le_rfl p).combs g 0
  filter_upwards [eventually_ge_atTop (M + 1)] with w wide
  filter_upwards [combs, Ioc_mem_nhdsGT (a := 1 / 100) (b := 0) (by simp), len_le cr full (lt_add_of_pos_right (t + ε) hε),
    le_len cr full p.le (sub_lt_self t hε), tendsto_log_inv.eventually_ge_atTop 2, (tendsto_log_inv.const_mul_atTop hε).eventually_ge_atTop M,
    eventually_small (f := fun r => exp (2 * r) * t) (g := fun _ => (t + ε) * (t₀ / (t₀ + ε / 2))) (by simp; field_simp; nlinarith)]
    with r combs ⟨q, small⟩ upper lower two large near F wF ρ ⟨ρ₀, ρ₁⟩ Θ s band fin
  let ω : ContDiffBump (0 : ℝ) := ⟨ρ, 2 * ρ, ρ₀, by linarith⟩
  have := log_two_gt_d9; have ρr := mul_le_mul_of_nonneg_right ρ₁ q.le
  have tA := tame_narrowProfile χ g (by simp [χ]) p.le q (by linarith); have bA := band_narrowProfile (Z := Z) χ p.le q
  have tB := tame_narrowProfile ω g (by simp only [ω]; linarith) hη.le q (by linarith)
  have bB : Band (scaledBumpProfile Z ω η r) η (-1 / 2 * r) (1 / 2 * r) := (band_narrowProfile ω hη.le q).mono (by simp only [ω]; linarith) (by simp only [ω]; linarith)
  have tP' := tame_narrowProfile χ' g (by norm_num [χ']) (mul_pos hε hβ).le (mul_pos two_pos q) (by linarith)
  have bP' := band_narrowProfile (Z := Z) χ' (mul_pos hε hβ).le (mul_pos two_pos q)
  obtain ⟨m₀, m₁⟩ : μ (scaledBumpProfile Z ω η r) ∈ Icc (η * (r * (2 * ρ))) (η * (r * (2 * (2 * ρ)))) := mass_narrowProfile_mem_Icc ω hη.le q
  replace m₀ := lt_of_lt_of_le (a := 0) (by positivity) m₀
  obtain ⟨Ψ, comb, energy : C.E _ ≤ _⟩ := combs (ε * log r⁻¹ * μ (scaledBumpProfile Z ω η r)) (by positivity)
  simp only [zero_mul, exp_zero, one_mul] at comb
  replace wide : μ (plain Z Ψ) + μ (scaledBumpProfile Z ω η r) < F.width := by
    have : μ _ ≤ M := comb.mass
    linarith [mul_le_mul_of_nonneg_left (show ρ * r ≤ 1 / 4 by linarith) hη.le]
  obtain ⟨D, tD, bD, eD⟩ := exists_plateau g (a := -log r⁻¹) (b := -3 / 5) p.le (by linarith) (by norm_num)
  obtain ⟨P, tP, bP, eP⟩ := exists_plateau g (t := t + ε) (a := -log r⁻¹ - 1) (b := -2 / 5) (by positivity) (by linarith) (by norm_num)
  replace tD := tD.inf comb.tame
  replace bD := bD.of_le tD.nonneg inf_le_left fun σ => min_le_of_left_le (bD.2 σ)
  have long : μ (scaledBumpProfile Z ω η r) * _ ≤ C.cross .. := lower tA tB tD (bB.disjoint bD (by linarith)) bB fun n n₂ nL σ h => by
    have := log_le_log two_pos (show (2 : ℝ) ≤ n from mod_cast n₂)
    rw [abs_le] at h
    refine le_min (eD σ (by linarith) (by linarith)) (le_trans (ge_of_eq ?_) (comb.tooth (n - 1) ((log_le_iff_le_exp q).1 (by linarith [log_inv r]))))
    simpa [scaledBumpProfile, plain, Nat.cast_sub (show 1 ≤ n by omega)] using narrowProfile_eq_of_mem_inner χ (t := t) (σ := σ * Z.real (log n)) q (by simp [χ]; linarith) (by simp [χ]; linarith)
  have k := h1_layer F (s := t * log r⁻¹) tA.1 tB.1 tD.1 tP'.1 tP.1 comb.tame.1 (bB.inf_eq bP (by linarith))
    (bB.fits bB (C.box_le le_rfl l le_rfl thin) (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith))
      fun σ _ _ => (narrowProfile_eq_of_mem_inner χ' (by positivity) (by simp only [χ']; linarith) (by simp only [χ']; linarith)).ge)
    (bP'.fits_adj bD (p := t + ε) (C.box_le (by simp) (by gcongr; linarith) near.le ((C.isEven.symm ..).trans (box_mul z (by positivity))))
      (by gcongr; simp only [χ']; linarith) fun σ x y => eP σ (by simp only [χ'] at x; linarith) (by simp only [χ'] at y; linarith))
    (fun σ => by
      rcases eq_zero_or_of_disjoint (bA.disjoint bD (by simp only [χ]; linarith)) σ with e | e <;> rw [Pi.add_apply, e]
      · exact (zero_add _).trans_le (min_le_right ..)
      · exact (add_zero _).trans_le (comb.le _))
    (fun σ n => comb.near _ (by linarith [bB.mem n])) wide m₀
    (upper tB tP (bB.mono (by linarith) (by linarith)) (bP.mono (by linarith) (by linarith))) (by gcongr; linarith) (comb.comass.trans large)
  have ab := (tA.add tB).1; have x := fin t p.le; have y := fin (t + η) (by positivity)
  obtain ⟨le, inf⟩ : (Θ ⊓ fun _ => t + η) ≤ scaledBumpProfile Z χ t r + scaledBumpProfile Z ω η r ∧ scaledBumpProfile Z χ t r ⊓ (Θ ⊓ fun _ => t + η) = Θ ⊓ fun _ => t := by
    simp only [funext_iff, Pi.le_def, ← forall_and, Pi.inf_apply, Pi.add_apply]; intro σ
    by_cases z : Θ σ = 0
    · have := bA.1 σ; have := bB.1 σ; rw [z, min_eq_left (by positivity), min_eq_left p.le]; exact ⟨by positivity, min_eq_right ‹_›⟩
    have := band.mem z
    rw [narrowProfile_eq_of_mem_inner χ q (by simp only [χ]; linarith) (by simp only [χ]; linarith), narrowProfile_eq_of_mem_inner ω q (by simp only [ω]; linarith) (by simp only [ω]; linarith),
      min_left_comm, min_eq_left (le_add_of_nonneg_right hη.le)]
    simp
  have a : C.Fin _ := tA.1; replace ab : C.Fin _ := ab
  have := F.width_pos
  grw [h1_le_of_sup ⟨F.bundle_kernel_of_finite ab, F.bundle_kernel_of_finite a, F.K_anti a.profile ab.profile (le_add_of_nonneg_right bB.1)⟩
    ⟨F.bundle_kernel_of_finite y, F.bundle_kernel_of_finite x, F.K_anti x.profile y.profile (inf ▸ inf_le_right)⟩ (F.K_anti y.profile ab.profile le), k]
  · linear_combination long + energy + 5 * ε * log r⁻¹ * m₁
  · rw [← F.K_inf a.profile y.profile, inf]
    grw [Rules.mass_mono (a.profile.sup y.profile) ab.profile (sup_le (le_add_of_nonneg_right bB.1) le),
      Rules.mass_add a.profile (Square.Fin.profile tB.1), Rules.mass_mono a.profile (Square.Fin.profile comb.tame.1) fun _ => comb.le _]
    exact wide.le

end GaussianFoundations.Zeros.Binom
