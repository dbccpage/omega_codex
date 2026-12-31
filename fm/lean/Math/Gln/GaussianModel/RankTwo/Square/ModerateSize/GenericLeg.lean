import Gln.GaussianModel.RankTwo.Square.ModerateSize.ModeratePrimes

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

attribute [local irreducible] drift taylor

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {h ℓ : ℝ}

theorem excess_strips_le (F : Q.Factor) (l : 0 ≤ ℓ) (one : ℓ ≤ 1) (p : 0 ≤ h) (s t : Posn) :
    exc (F.K (strip s ℓ h)) (F.K (strip t ℓ h)) ≤ 2 * boxDim * ‖s - t‖ * h / F.width := by
  obtain far | near := le_or_gt 4⁻¹ ‖s - t‖
  · have a (u) := profile_strip (ξ := u) (ℓ := ℓ) p
    grw [le_div_iff₀' F.width_pos, F.width_mul_exc_kernel_le (a _) (a _), mass_mono (by profile) ((a s).add (a t)) (sup_le (le_add_of_nonneg_right (a t).1) (le_add_of_nonneg_left (a s).1)),
      mass_add (a s) (a t), mass_strip l, mass_strip l, ← far, ← two_le_boxDim]
    nlinarith
  have z := sideOf_nonneg ℓ
  have k (u) (d : ‖u - t‖ ≤ ‖s - t‖) : strip u ℓ h ≤ strip (t.1 - ‖s - t‖, t.2) (volOf (sideOf ℓ + 2 * ‖s - t‖)) h := by
    have ⟨a, b⟩ : |u.1 - t.1| ≤ _ ∧ ‖u.2 - t.2‖ ≤ _ := max_le_iff.1 d
    have e := sideOf_volOf (a := sideOf ℓ + 2 * ‖s - t‖) (by positivity)
    apply strip_le_strip p le_rfl; apply boxAt_subset <;> dsimp only <;> linarith [abs_le.1 a, dist_eq_norm u.2 t.2]
  grw [le_div_iff₀' F.width_pos, F.width_mul_exc_kernel_le (by profile) (by profile), mass_mono (by profile) (by profile) (sup_le (k s le_rfl) (k t (by simp))), mass_strip l,
    mass_strip (volOf_nonneg (by positivity)), volOf_add_le z (by positivity), volOf_sideOf l]
  linarith

variable (Q) [Q.Crossings] [Q.FarImages]

theorem rk_sub_le_jets_strip : ∃ C D : ℕ, ∀ {ι : Type} [Finite ι] (F : Q.Factor) {U : L.Sub ι} {t : Posn} {ℓ h H G : ℝ}, Bdl U → Nat.card ι + 2 ≤ H → 2 ≤ F.width →
    ℓ ∈ Ioc 0 (H ^ C)⁻¹ → h ∈ Ioc 0 1 → ht U + F.width + h⁻¹ + ℓ⁻¹ + H ≤ G → G ^ D ≤ exp t.1 → rk U - 4 / H ≤ F.jets (strip t ℓ h) U ⊥ := by
  obtain ⟨C, far⟩ := Q.save_far
  obtain ⟨c, pc, place⟩ := Q.exists_place
  obtain ⟨D, hD⟩ := exists_pow fun G => c * ((5 * (2 * boxDim * G ^ 2 * G)) ^ boxDim * ((G + G * G + exp 1) ^ C * G) + 1) * exp 1
  refine ⟨C + 2, D, fun {ι _} F U t ℓ h H G u n w ⟨l, short⟩ ⟨p, thin⟩ g late => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) n
  have card : Nat.card ι ≤ H := by linarith
  have mono (k) (l : k ≤ C + 2) : ℓ ≤ (H ^ k)⁻¹ := short.trans (by gcongr; linarith)
  have l1 : ℓ ≤ 1 := by simpa using mono 0
  have ⟨g1, g2, g3⟩ : F.width ≤ G ∧ ℓ⁻¹ ≤ G ∧ H ≤ G := by and_intros <;> linarith [ht_nonneg u, inv_pos.2 p, inv_pos.2 l]
  have pG : 0 < G := by linarith
  obtain ⟨θ, e⟩ : ∃ θ, ℓ * (θ + h) = F.width := ⟨F.width / ℓ - h, by field⟩
  have big : 1 ≤ ℓ * θ := by nlinarith
  have pθ : 0 < θ := by nlinarith
  have gθ : θ ≤ G * G := le_trans (b := ℓ⁻¹ * F.width) (by rw [← e, inv_mul_cancel_left₀ l.ne']; linarith) (by gcongr)
  obtain ⟨s, hs, mem, net⟩ := Posn.exists_net (δ := (2 * boxDim * H ^ 2 * ℓ⁻¹)⁻¹) le_rfl (by positivity)
    (inv_le_one_of_one_le₀ (by grw [l1, ← two]; linarith [two_le_boxDim]))
  have key (ξ) (m : ξ ∈ s) := far ι F U ξ ℓ θ h H (G + G * G + exp 1) u n ⟨l, pθ, p, mono C (by omega), by grw [← mono C (by omega)]; linarith, e.le⟩
    (by linarith [exp_le_exp.2 (mem ξ m)])
  obtain ⟨x, m, k⟩ := place ((5 * (2 * boxDim * G ^ 2 * G)) ^ boxDim * ((G + G * G + exp 1) ^ C * G) + 1) (t.1 - 1) _ ((Save.all key).mono
    (le_add_of_le_of_nonneg (by grw [hs, mul_one, div_inv_eq_mul]; gcongr) zero_le_one) fun _ _ => id) (le_add_of_nonneg_left (by positivity))
    (by rw [exp_sub, le_div_iff₀ (exp_pos 1)]; exact (hD G (by linarith)).trans late)
  obtain ⟨ξ, i, near⟩ := net (t - x.1.frob) (by rw [Prod.fst_sub, RayPrime.frob_fst, abs_of_nonneg] <;> linarith [m.1, m.2])
  have a := (k ξ i).trans (F.far_le_jets (by profile) ..)
  have b : rk U - H⁻¹ ≤ F.jets (strip ξ ℓ θ) U ⊥ := by
    have r := F.rk_K (φ := strip ξ ℓ θ) (by profile) (by rw [mass_strip l.le]; nlinarith)
    rw [mass_strip l.le] at r
    have : rk (F.K (strip ξ ℓ θ)) ≤ ℓ := by nlinarith
    have : rk ((F.K (strip ξ ℓ θ)).pow ι) ≤ H⁻¹ := by grw [rk_pow, this, card, mono 2 (by omega)]; field_simp; rfl
    grw [Factor.jets, mass_strip l.le, ← show ℓ * θ ≤ F.width by nlinarith, mul_div_cancel_left₀ _ (by positivity), bot_sup_eq]
    · linarith [rk_le_rk_add_excess U ((F.K (strip ξ ℓ θ)).pow ι)]
    all_goals simp
  have d : F.jets (strip (ξ + x.1.frob) ℓ h) U ⊥ ≤ F.jets (strip t ℓ h) U ⊥ + H⁻¹ := by
    simp only [Factor.jets, mass_strip l.le, bot_sup_eq]
    grw [excess_triangle₄ _ ((F.K (strip t ℓ h)).pow ι), excess_pow, excess_strips_le F l.le l1 p.le, sub_add_eq_sub_sub_swap, ← dist_eq_norm, near, card]
    field_simp; rfl
  linarith [div_eq_mul_inv 2 H, div_eq_mul_inv 4 H]

variable [Q.Taylor] [Q.Kernels] [Q.Interpolation]

theorem genericExcess_le_mean : ∃ C : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} (f : Mat ι κ) {H : ℝ} {t : Posn} {ℓ : ℝ}, Q.IsFn ⊤ A → BoundedAtBothEndsCost ⊤ H H A →
    Continuous A → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ℓ ∧ sideOf ℓ ≤ 2⁻¹ → H ^ C ≤ exp t.1 → genericExcess A (fun _ => ker f) - 8 / H ≤ mean t ℓ fun σ => Q.drift H⁻¹ A σ + exc (A σ) (ker f) := by
  obtain ⟨C₁, sections⟩ := exists_factor_sections Q
  obtain ⟨C, D, fills⟩ := rk_sub_le_jets_strip Q
  refine (exists_pow fun H => (H ^ C₁ + H + (H ^ C + 1) ^ (datum.d + 1) * H + H) ^ D).imp fun E hE ι κ _ _ A f H t ℓ a c k card l late => ?_
  have two : 2 ≤ H := le_trans (by simp) card
  have e : 0 < H⁻¹ := by positivity
  have pℓ := e.trans_le l.1
  obtain ⟨F, U, w, hU, u⟩ := sections a c card
  have o : On F.sitesᶜ (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have N : Neutral (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have r : genericExcess A (fun _ => ker f) ≤ exc U (ker f) + 3 * H⁻¹ := by
    have := le_of_tendsto (a.tendsto_rk.sub (a.tendsto_excess₂ (isFn_const (ker f)))).neg (b := 2 * H⁻¹ - rk (U ⊓ ker f)) <|
      ((u.follows.inf u.off (F.follows_const _ le_rfl) fun _ => o).eventually_rk_le (fun t => Class.inf _ (u.off t) o) e).mono fun t h => by rw [excess_eq_rank_sub_rank_inf₂]; linarith
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [u.rank]
  obtain ⟨n, z, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ H ^ C ≤ n ∧ n ≤ H ^ C + 1 := ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have d := continuous_drift a e k
  have l1 : ℓ ≤ 1 := by linarith [le_sideOf ℓ]
  have one : sideOf (piece ℓ n) ≤ 2⁻¹ := by grw [piece_le pℓ.le z, div_le_self pℓ.le (Nat.one_le_cast.2 z), l.2]
  rw [← avg_mean ⟨pℓ, l.2⟩ z (by fun_prop)]
  refine (avg_const z).ge.trans (avg_mono fun σ m => ?_)
  have i := fills F (t := σ) (ℓ := piece ℓ n) (Bdl.sup u.bdl N.1) card (by linarith) ⟨by positivity, by grw [piece_le pℓ.le z, l1, ← lo, one_div]⟩ ⟨e, inv_le_one_of_one_le₀ (by linarith)⟩
    (by grw [ht_sup_le u.bdl N.1, N.2, add_zero, hU, inv_inv, inv_div, hi, ← l.1, div_inv_eq_mul]) ((hE H two).trans (late.trans (exp_le_exp.2 m.1)))
  grw [F.jets_sup, F.jets_off_le (by profile) o (Class.bot _), sup_bot_eq, jets_le_mean a k u.off o u.follows ⟨by positivity, one⟩ e, excess_bot₂] at i
  rw [exc] at r; linarith [div_eq_mul_inv 8 H, div_eq_mul_inv 4 H]

instance moderate : Q.Moderate where
  generic := by
    obtain ⟨C, k⟩ := genericExcess_le_mean Q
    obtain ⟨D, hD⟩ := exists_pow fun H => (8 * H) ^ C
    refine ⟨D + 4, fun ι _ A B H ε ℓ t a b ca cb ka kb e card l l1 short late => ?_⟩
    have one : 1 ≤ H := ((one_le_inv₀ l).2 (by linarith [le_sideOf ℓ])).trans short
    have n : Nat.card ι + 2 ≤ H / ε := by rw [le_div_iff₀' e]; linarith
    have two : 2 ≤ H / ε := le_trans (by simp) n
    have big : H ≤ H / ε := le_div_self (by linarith) e (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)])
    have i := k (.fst + .snd) (H := 8 * (H / ε)) (t := t) (a.prod b) ((ca.prod cb).mono (by linarith) (by linarith)) (by fun_prop)
      (by rw [Nat.card_sum]; push_cast; linarith) ⟨inv_le_of_inv_le₀ l (by linarith), l1⟩ (by grw [hD _ two, ← late]; gcongr <;> linarith)
    have p : 0 < H⁻¹ := by positivity
    have q : 0 < (8 * (H / ε))⁻¹ := by positivity
    have da := continuous_drift a p ka; have db := continuous_drift b p kb; have d := continuous_drift (a.prod b) q (by fun_prop)
    have pair := tendsto_nhds_unique ((a.tendsto_excess₂ b).congr fun _ => exc_eq_exc_prod_ker_sub_rk ..) (((a.prod b).tendsto_excess₂ (isFn_const _)).sub b.tendsto_rk)
    have j := mean_mono (f := fun σ => |exc (A σ) (B σ) - genericExcess A B| + (Q.drift (8 * (H / ε))⁻¹ (fun t => (A t).prod (B t)) σ + exc ((A σ).prod (B σ)) (ker (.fst + .snd))))
      (g := fun σ => genericExcess A B + grk B + (D + 4 : ℕ) * (Q.drift H⁻¹ A σ + Q.drift H⁻¹ B σ)) l t fun σ _ => by
        have := drift_nonneg a p σ; have := drift_nonneg b p σ
        have : 0 ≤ D * (Q.drift H⁻¹ A σ + Q.drift H⁻¹ B σ) := by positivity
        rw [← le_sub_iff_add_le, abs_le, exc_eq_exc_prod_ker_sub_rk (A σ)]; push_cast
        constructor <;> linarith [drift_mono (k := H⁻¹) (a.prod b) q (by gcongr; linarith) σ, drift_prod a p b σ, abs_le.1 (abs_grk_sub_rk_le_drift b p σ),
          excess_le_drift_add_genericExcess (a.prod b) p σ (ker (.fst + .snd))]
    rw [mean_add (by fun_prop) (by fun_prop), mean_add continuous_const (by fun_prop), mean_const l, mean_mul] at j
    have : 8 / (8 * (H / ε)) ≤ ε := by field_simp; exact one
    rw [integral_eq_mean l, integral_eq_mean l, mul_left_comm, ← mul_add]; gcongr; linarith
  reduced := by
    obtain ⟨C, k⟩ := save_mean Q
    refine ⟨3, fun ι _ ε e => ?_⟩
    obtain ⟨c, pc, w⟩ := Q.exists_window e
    refine (exists_pow fun H => c * (H + Nat.card ι + ε⁻¹) ^ C).imp fun N hN A B H ξ ℓ θ t a b ca cb ka kb l l1 p g late => ?_
    have := inv_pos.2 e; have := inv_pos.2 p; have := (one_le_inv₀ l).2 (by linarith [le_sideOf ℓ]); have := one_le_exp (abs_nonneg ξ.1)
    have := Nat.cast_nonneg (α := ℝ) (Nat.card ι)
    have two : 2 ≤ H := by linarith
    refine w _ t _ ((k (H := H + Nat.card ι + ε⁻¹) (ξ := ξ) a b (ca.mono (by linarith) (by linarith)) (cb.mono (by linarith) (by linarith)) ka kb (by linarith)
      ⟨inv_le_of_inv_le₀ p (by linarith), by linarith⟩ ⟨inv_le_of_inv_le₀ l (by linarith), l1⟩ (by linarith)).mono le_rfl fun x _ h => ?_)
      (one_le_pow₀ (by linarith)) ((hN H two).trans late)
    have p : 0 < H⁻¹ := by positivity
    have q : 0 < (H + Nat.card ι + ε⁻¹)⁻¹ := by positivity
    have := continuous_drift a p ka; have := continuous_drift b p kb; have := continuous_drift a q ka; have := continuous_drift b q kb
    grw [integral_eq_mean l, integral_eq_mean l, mul_left_comm, ← mul_add, abs_mul, abs_of_pos l, h]; push_cast; gcongr ℓ * (?_ + 3 * ?_)
    · exact inv_le_of_inv_le₀ e (by linarith)
    · exact mean_mono l ξ fun σ _ => add_le_add (drift_mono a q (by gcongr; linarith) _) (drift_mono b q (by gcongr; linarith) _)

end RankTwoForms.Square.Moderate
