import Gln.GaussianModel.RankTwo.GenericSurface.Degree.RankTransfer
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.BezoutBound
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.PolynomialGluing
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.LatticeEquidistribution
import Gln.GaussianModel.RankTwo.Planes.Degree.LineValues

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Lattices Filter Topology Real Finset MeasureTheory
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι] {Y : Rules W} (f : Family Y ι) {ε θ Λ M : ℝ}

namespace Family

theorem agrees (o : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ (B) (w : Leg) (θ : ℝ) (Z), 0 < θ → θ ≤ δ * w → (∀ z ∈ Z, f.Good δ ⟨B * upper ((z : ℤ) : Adele), r * w, w, 0⟩) →
    Agrees W (f.along B r w) Z θ ε := by
  obtain ⟨η, H, η0⟩ := ((f.transfer o).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT η0, eventually_all.2 fun a => congruent_directions W (f.x a) η0] with δ d c
  filter_upwards [eventually_all.2 c] with r c B w θ Z θ0 thin g
  obtain ⟨R, c⟩ := (eventually_all.2 c).exists
  obtain ⟨D, H⟩ := exists_deep (Z.eventually_all.2 fun (z : ℤ) _ => H (B * upper (z : Adele)) r)
  obtain ⟨C, h⟩ := exists_depthDiv W Z θ0 R
  refine ⟨⌈C⌉₊, (h.and (eventually_log (D * w + θ * C) θ0)).mono fun ζ ⟨⟨V, dis, h⟩, big⟩ => ⟨V, dis, fun z => ?_⟩⟩
  obtain ⟨m, deep, div, D, dvd, E⟩ := h z
  exact ⟨m, div, by grw [← Nat.le_ceil, deep], (H ⟨w, V z, m⟩ (by dsimp; linarith) z z.2 _ _ _ ((g z z.2).mono d.2)
    fun a => by simpa [E] using c a B w θ (.upper z.1) (.upper (ζ : ℤ)) _ thin (joins_depths W (D := D) (by simpa using dvd))).2⟩

def tilt (Λ : ℝ) (B : G) (l : Leg × Leg) (ζ : ℕ) : ℝ := tiltHt (Λ * (l.1 * log ζ)) (f.val (onLine B l ζ)) / (l.1 * log ζ)

variable (Y ι) in
theorem price_exists_uniform_bezout_bound (l : 0 ≤ Λ) (m : 0 < M) (o : 0 < ε) (d : ℝ) : ∃ Λ' > 0, ∀ f : Family Y ι, ∀ᶠ δ in 𝓝[>] 0, ∀ B, ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ w n Z, 0 < n → n ≤ δ →
    #Z * n ≤ M * r → f.Shows δ B r w (Λ * r) n (r * (d + Λ * f.corank + ε)) Z → ∀ᶠ ζ in atTop, d ≤ f.tilt Λ' B (r * w, w) ζ := by
  obtain ⟨η, small, η0, η1⟩ := ((show ∀ᶠ η in 𝓝[>] 0, η * (2 * Nat.card ι + 13 * M ^ 2 + η * (3 * Λ + 4 * M + d + (Λ + 2 * η) * Nat.card ι)) ≤ ε
    from eventually_small).and (Ioc_mem_nhdsGT one_pos)).exists
  have sq := pow_pos η0 2
  refine ⟨(|d| + 1) / η ^ 2, by positivity, fun f => ?_⟩
  obtain ⟨ξ, H, (ξ0 : 0 < ξ)⟩ := ((f.agrees sq).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (div_pos ξ0 three_pos), Ioc_mem_nhdsGT η0] with δ ⟨_, a⟩ ⟨_, a'⟩ B
  filter_upwards [H, tendsto_comap.eventually_ge_atTop 1, eventually_farLegs.1 (f.eventually_good B sq)] with r H r1 good w n Z n0 thin mass g
  have w0 := w.pos
  filter_upwards [good w, eventually_gt_atTop 1, bezout (v := w * (Λ * r)) (M := M * (r * w)) (x := η * (r * w)) (fun _ => f.clear _) (by positivity) (mul_pos w0 n0) sq
    (fun θ p k => H B w θ Z p (by nlinarith) (g.mono (by linarith)).1) (pow_le_one₀ η0.le η1) (by positivity) (by nlinarith) (by positivity)] with ζ good one h
  have pos : 0 < log ζ := log_pos (mod_cast one)
  obtain ⟨A, b, on, e⟩ := exists_tiltHt' (Λ := (|d| + 1) / η ^ 2 * (r * w * log ζ)) (by positivity) (f.val (onLine B (r * w, w) ζ))
  by_contra! lt
  rw [tilt, Leg.coe_mul, ← e, div_lt_iff₀ (by positivity)] at lt
  have near : dist A (f.val (onLine B (r * w, w) ζ)) ≤ η ^ 2 := le_of_mul_le_mul_left
    ((le_of_add_le_of_nonneg_right lt.le (ht_nonneg b)).trans (by field_simp; linarith [le_abs_self d])) (by positivity)
  replace h := g.2.trans (h A ⟨b, on _ (f.clear _).on⟩ (by rwa [dist_comm, Int.cast_natCast]))
  have x : ht A / log ζ < d * (r * w) := (div_lt_iff₀ pos).2 (by linarith [lt_of_add_lt_of_nonneg_left lt (by positivity)])
  have y : Nat.card ι - rk A ≤ f.corank + 3 * η ^ 2 := by linarith [le_of_abs_le good.corank, neg_le_of_abs_le ((abs_rk_sub_le ..).trans near)]
  have := sub_nonneg.2 (rk_le_card A)
  grw [show n ≤ η * r by nlinarith, show M * (r * w) * η ^ 2 * (4 + 13 * (M * (r * w)) / (η * (r * w))) = M * (r * w) * η * (4 * η + 13 * M) by field] at h
  exact lt_irrefl (0 : ℝ) (by linear_combination h + (1 + η ^ 2) * x + (r : ℝ) * (w : ℝ) * (small + Λ * y + (2 * η + η ^ 2 * (Λ + 2 * η)) * rk_nonneg A))

theorem exists_shows {k : ℕ} {δ} (l : 0 < Λ) (k0 : 0 < k) (small : 5 * Λ * Nat.card ι / k < ε) (o : 0 < δ) (tiny : δ * (2 + 4 * k * Λ + 2 * Λ) ≤ ε) (B) :
    ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ w, ∀ d, (∃ᶠ ζ in atTop, d ≤ f.tilt Λ B (r * w, w) ζ) → ∀ᶠ a : ℕ in atTop, ∃ Z, #Z ≤ k * a ∧
      ∀ w, f.Shows δ B r w ((1 + δ) * (Λ * r)) (18 * (Λ * r / a)) (r * (d + Λ * f.corank - 2 * ε)) Z := by
  obtain ⟨η, H, η0, le⟩ := ((f.scale o).and (Ioc_mem_nhdsGT o)).exists
  filter_upwards [tendsto_comap.eventually_ge_atTop 1, eventually_farLegs.1 (f.eventually_good B η0)] with r r1 good w d often
  have w0 := w.pos
  filter_upwards [eventually_ge_atTop k, (tendsto_const_div_atTop_nhds_zero_nat (Λ * r)).eventually_le_const η0] with a big thin
  have a0 := k0.trans_le big
  obtain ⟨Z, mass, g, h⟩ := exists_directions (A := f.along B r w) (P := fun z => f.Good η ⟨B * upper (z : Adele), r * w, w, 0⟩) (n := w * (Λ * r / a)) (v := w * (Λ * r))
    (ε := r * w * ε) (fun _ => f.clear _) (by simpa only [Int.cast_natCast, onLine] using good w) (by positivity) k0 big (by field) (by linear_combination (r : ℝ) * (w : ℝ) * small)
  replace mass : (#Z : ℝ) ≤ k * a := by field_simp at mass; linarith
  obtain ⟨ζ, x, y, z⟩ := (often.and_eventually (h.and (good w))).exists
  refine ⟨Z, mod_cast mass, fun u => ?_⟩
  refine (H (ρ := r * (d + Λ * f.corank - ε - 2 * Λ * δ)) (v := Λ * r) (w := w) (w' := u) r1 (by positivity) (by positivity) thin ⟨g, ?_⟩).rec fun g h => ⟨g, le_trans ?_ h⟩
  · rw [tilt, Leg.coe_mul, mul_comm _ (log _), ← div_div, le_div_iff₀ (by positivity), show Λ * (log ζ * (r * w)) = w * (Λ * r) * log ζ by ring] at x
    rw [show f.along B r w ζ = f.val (onLine B (r * w, w) ζ) by rw [along, Int.cast_natCast, onLine]] at y
    linear_combination x + y + (w : ℝ) * Λ * (r : ℝ) * (neg_le_of_abs_le z.corank + 2 * le)
  · grw [mass]; gcongr (u : ℝ) * ?_; field_simp; linear_combination (r : ℝ) * tiny + 2 * δ * r1

variable (Y ι) in
theorem mean_le {φ : Lattices.Lat → ℝ} (c : Continuous φ) (int : Integrable φ) (l : 0 < Λ) (o : 0 < ε) : ∃ Λ' > 0, ∀ (f : Family Y ι) (β : Lattices.Lat → G), (∀ x, β x = x) →
    (∀ S : Finset Lattices.Lat, ∃ᶠ l in farLegs, ∀ x ∈ S, ∃ᶠ ζ in atTop, φ x ≤ f.tilt Λ (β x) l ζ) →
    ∀ B, ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, (∫ x, φ x) - (12 + Nat.card ι) * ε ≤ f.tilt Λ' B l ζ := by
  obtain ⟨k, small, k0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (5 * Λ * Nat.card ι)).eventually_lt_const o).and (eventually_gt_atTop 0)).exists
  obtain ⟨Λ', pos, H⟩ := price_exists_uniform_bezout_bound ι Y (Λ := Λ + ε) (M := 54 * k * Λ) (by positivity) (by positivity) o ((∫ x, φ x) - (12 + Nat.card ι) * ε)
  refine ⟨Λ', pos, fun f β basis often B => ?_⟩
  obtain ⟨ξ, H, ξ1, (ξ0 : 0 < ξ)⟩ := ((H f).and <| (show ∀ᶠ ξ in 𝓝[>] 0, ξ * (1 + 18 * k * Λ) ≤ ε from eventually_small).and self_mem_nhdsWithin).exists
  set ρ := (∫ x, φ x) - (12 + Nat.card ι) * ε + (Λ + ε) * f.corank + ε with E
  obtain ⟨δ, bubble, tiny, close, (δ0 : 0 < δ)⟩ := ((f.bubble ξ0).and <| (show ∀ᶠ δ in 𝓝[>] 0, δ * (2 + 4 * k * Λ + 2 * Λ) ≤ ε from eventually_small).and <|
    (show ∀ᶠ δ in 𝓝[>] 0, (exp δ - 1) * |ρ| ≤ ε from eventually_small).and self_mem_nhdsWithin).exists
  have i := int.fun_add (integrable_const (Λ * f.corank - 3 * ε))
  obtain ⟨S, ψ, cover, mean⟩ := exists_lattices (φ := fun x => max (φ x + (Λ * f.corank - 3 * ε)) 0) (by fun_prop) (by simp) i.pos_part o δ0
  obtain ⟨r, ⟨w, often⟩, shows, bubble, r1⟩ := ((show ∃ᶠ r in atTop.comap Leg.toReal, ∃ w, ∀ x ∈ S, ∃ᶠ ζ in atTop, φ x ≤ f.tilt Λ (β x) (r * w, w) ζ from
    fun h => often S (eventually_farLegs.2 (h.mono fun _ h w k => h ⟨w, k⟩))).and_eventually <|
    (S.eventually_all.2 fun x _ => f.exists_shows l k0 small δ0 tiny (β x)).and <| bubble.and (tendsto_comap.eventually_ge_atTop 1)).exists
  obtain ⟨a, shows, thin, a0⟩ := ((S.eventually_all.2 fun x i => shows x i w _ (often x i)).and <|
    ((tendsto_const_div_atTop_nhds_zero_nat (Λ * r)).eventually_le_const (u := δ / 18 ⊓ ξ / 54) (by positivity)).and (eventually_gt_atTop 0)).exists
  choose! Z card shows using shows
  have n0 : 0 < Λ * r / a := by positivity
  have e : a * (Λ * r / a) = Λ * r := by field
  generalize Λ * r / a = n at *
  rw [le_inf_iff] at thin
  obtain ⟨U, units⟩ := exists_unit_class
  replace bubble := eventually_beside (U.eventually_all.2 fun j _ => (S.eventually_all.2 fun x _ =>
    bubble (β x) B ((1 + δ) * (Λ * r)) (18 * n) (Z x) (by positivity) (by positivity) (by linarith) j).and (mean B j)) (half_pos δ0)
  refine eventually_farLegs.2 ?_
  have far : Tendsto (· / (.exp (δ / 2, 0) * r)) (atTop.comap Leg.toReal) (atTop.comap Leg.toReal) :=
    tendsto_comap_iff.2 (by simpa only [Function.comp_def, Leg.coe_div] using tendsto_comap.atTop_div_const (Leg.pos _))
  filter_upwards [H B, far.eventually bubble] with R H ⟨p, bubble, u, near⟩ w
  have p0 := prime_pos p
  obtain ⟨j, m, v, sq⟩ := units u
  obtain ⟨bubble, mean⟩ := bubble j m
  obtain ⟨s, leg, small, t0, t1⟩ : ∃ s : Leg, R = .unit v ^ 2 * (s * (.unit j * p.leg * r)) ∧ ‖s‖ ≤ δ ∧ 0 ≤ s.log.1 ∧ s.log.1 ≤ δ := by
    refine ⟨.exp (δ / 2, 0) * _, ?_, (norm_mul_le_of_le' (by simp [Leg.norm_eq, abs_of_pos δ0, (half_pos δ0).le]) near).trans_eq (add_halves δ), ?_⟩
    · rw [sq]; ext : 1; simp only [Leg.log_mul, Leg.log_div]; abel
    have := abs_le.1 ((norm_fst_le _).trans near)
    exact ⟨neg_le_iff_add_nonneg'.1 this.1, (add_le_add le_rfl this.2).trans_eq (add_halves δ)⟩
  have norm : (R : ℝ) = exp s.log.1 * p * r := by simp only [leg, Leg.coe_mul, Leg.coe_pow, Leg.coe_unit, p.coe_leg]; ring
  generalize s.log.1 = t at t0 t1 norm
  rw [norm] at H
  have one := one_le_exp t0
  have θ0 : 0 < w * (18 * n) := by positivity
  have key (b : Fin p) : ∃ T : Finset ℤ, #T ≤ k * a ∧ (∀ z ∈ T, f.Good ξ ⟨B * upper ((b + p * z : ℤ) : Adele), R * w, w, 0⟩) ∧
      w * r * ψ (B * upper (b : Adele) * hop (.unit j * p.leg) : G) ≤ (residues f.frame (modulus_power (p := p) θ0)).rank (w * ((1 + δ) * (Λ * r))) (w * (3 * (18 * n))) T
        fun z => red _ (f.along B R w (b + p * z)) := by
    obtain z | z := le_or_gt (ψ (B * upper (b : Adele) * hop (.unit j * p.leg) : G)) 0
    · exact ⟨∅, by simp, by simp, (mul_nonpos_of_nonneg_of_nonpos (by positivity) z).trans (exc_nonneg ..)⟩
    obtain ⟨x, i, le, u, m, h⟩ := cover _ z
    obtain ⟨T, c, g, rank⟩ := bubble x i w s R v _ b u small leg m (by rwa [basis, Int.cast_natCast]) (shows x i w)
    refine ⟨T, c.trans (card x i), g, le_trans ?_ rank⟩
    grw [(le_max_iff.1 le).resolve_right z.not_ge, card x i]
    push_cast; linear_combination (w : ℝ) * ((r : ℝ) * ξ1 + ξ * r1 + 18 * ξ * k * e)
  choose T card good rank using key
  refine H w (3 * (18 * n)) _ (by positivity) (by linarith) ?_ ⟨?_, le_trans ?_ ((sum_le_sum fun b _ => rank b).trans
    (sum_rank_le (A := f.along B R w) (fun _ => f.clear _) (by positivity) θ0 ?_ T))⟩
  · grw [card_biUnion_le_card_mul _ _ _ fun b _ => card_image_le.trans (card b), ← one, card_fin]
    push_cast; linear_combination 54 * k * (p : ℝ) * e
  · simp only [mem_biUnion, mem_image]; rintro _ ⟨b, -, z, i, rfl⟩; exact good b z i
  · grw [← mul_sum, ← mean, ← integral_mono i i.pos_part fun _ => le_max_left .., integral_add int (integrable_const _)]
    have : (exp t - 1) * ρ ≤ ε := by grw [← close, ← t1]; exact mul_le_mul_of_nonneg_left (le_abs_self ρ) (sub_nonneg.2 one)
    obtain ⟨ζ, g⟩ := (f.eventually_good 1 one_pos).exists.choose_spec.exists
    have c := (neg_le_of_abs_le g.corank).trans (sub_le_sub_right (sub_le_self _ (rk_nonneg _)) _)
    simp only [integral_const, probReal_univ, one_smul]
    linear_combination (w : ℝ) * (r : ℝ) * (p : ℝ) * (this + E + ε * c)
  · grw [← one]; linear_combination (p : ℝ) * (w : ℝ) * ((r : ℝ) * tiny + 18 * thin.1 + δ * r1 + (by positivity : 0 < (r : ℝ) * δ * (1 + 4 * k * Λ + Λ)))

end Family
end RankTwoForms.Degree
