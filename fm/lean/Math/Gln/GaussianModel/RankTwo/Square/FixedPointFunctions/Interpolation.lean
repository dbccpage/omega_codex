import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Entries
import Gln.GaussianModel.RankTwo.Square.Interpolation.ZeroCount
import Gln.GaussianModel.RankTwo.Square.FunctionField.PolynomialRank

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology Set Real
variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.OneOrbit]
  {A : Posn → L.Sub Unit} {ε : ℝ}

theorem Orbit.count (e : 0 < ε) : ∃ c > 0, ∃ G ∈ (cofinite : Filter RayPrime), ∃ δ > 0, ∀ (F : Q.Factor) (t : Posn) (ℓ h : ℝ) (U X : L.Sub Unit),
    ℓ ∈ Ioc 0 δ → h ∈ Ioc 0 (δ * ℓ * F.width) → Θ.field U → Bdl U → Θ.field X → Bdl X → On F.sitesᶜ X →
    ∀ {α : Type} (S : Finset α) (p : α → RayPrime) (θ : α → ℝ) (ψ : α → Posn → ℝ) (B : α → L.Sub Unit), InjOn p S →
    (∀ j ∈ S, p j ∈ G ∧ 0 < θ j ∧ Profile (ψ j) ∧ Θ.field (B j) ∧ On F.sitesᶜ (B j) ∧ U ≤ B j ⊔ (F.K (ψ j)).pow Unit ∧
      Thicker (p j).frob (θ j) (ψ j) (strip t ℓ h) ∧ ∀ s : Posn, distAt ((c * (exp s.1 * θ j) * log (p j)) • Θ.primes.div (p j)) (Θ.tr s (B j)) (Θ.tr s X) ≤ ε) →
    (F.jets (strip t ℓ h) U X - 4 * ε) * ∑ j ∈ S, θ j * log (p j) ≤ ht X + F.width * exp t.1 * (F.jets (strip t ℓ h) U X + ε) + F.width * ht U / (ℓ * h) := by
  obtain ⟨c, o, G, large, mean⟩ := Orbit.exists_scale Q
  obtain ⟨δ, d, count⟩ := Interpolation.count Q e
  refine ⟨c, o, _, inter_mem large (Crossings.integral_unit (Q := Q)), δ, d, fun F t ℓ h U X l k u bu x bx off α S p θ ψ B inj H => ?_⟩
  choose g pos prof m on le thick con using H
  obtain ⟨s, mean⟩ := mean S p B (fun _ => X) θ ε fun j i => ⟨(g j i).1, pos j i, m j i, x, con j i⟩
  specialize count Unit F F.width (t + s) ℓ h (Θ.tr s U) (Θ.tr s X) ⟨F.width_pos, le_rfl⟩ l k (Θ.bundle_transport s u bu) (by simp) (Θ.bundle_transport s x bx) (Θ.on_tr s x off)
    S p (exp s.1 * θ ·) (fun j => shift s (ψ j)) (fun j => Θ.tr s (B j)) 0 inj fun j i => by
    refine ⟨(mul_pos (exp_pos s.1) (pos j i)).le, (prof j i).shift s, Θ.on_tr s (m j i) (on j i), ?_, ?_⟩
    · refine ((MeasureTheory.measurePreserving_sub_right _ s).quasiMeasurePreserving.ae (thick j i)).mono fun σ => ?_
      rw [sub_add_eq_add_sub, Prod.fst_sub, Prod.fst_sub, min_sub_sub_right, neg_sub, sub_eq_add_neg s.1, exp_add, ← mul_assoc, mul_comm (θ j), ← shift_strip]; exact id
    · rw [← F.tr_K (prof j i), ← (Θ.tr s).map_pow (F.K_mem _), ← (Θ.tr s).map_sup (m j i) (Θ.field.pow (F.K_mem _)),
        (Θ.tr s).exc_apply_apply u (Θ.field.sup (m j i) (Θ.field.pow (F.K_mem _))), excess_eq_zero₂.2 (le j i), mul_zero]
  rw [Finset.sum_congr rfl fun j i => congrArg (exp s.1 * θ j * ·) (g j i).2] at count
  grw [mean, ← shift_strip, F.jets_tr (profile_strip k.1.le) s u x, Θ.ht_tr s u bu, Θ.ht_tr s x bx] at count
  simp only [mul_assoc (exp s.1), ← Finset.mul_sum, Prod.fst_add, exp_add, Nat.card_unique, Nat.cast_one] at count
  exact le_of_mul_le_mul_left (by linear_combination count) (exp_pos s.1)

theorem IsEntry.exists_marked (a : IsEntry Θ A) (e : 0 < ε) (one : ε ≤ 1) : ∃ (F : Q.Factor) (U : _), (∀ t, On F.sitesᶜ (A t)) ∧ Θ.field U ∧ 1 / 2 - ε ≤ rk U ∧
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ t in Posn.atTop, F.jets (strip t ℓ h) U (A t) ≤ ε := by
  obtain ⟨η, η0, eq⟩ : ∃ η > 0, ε ^ 2 = 11 * η := ⟨ε ^ 2 / 11, by positivity, by ring⟩
  obtain ⟨c, c0, G, large, δ, δ0, count⟩ := Orbit.count Q η0
  obtain ⟨d, con, (d0 : 0 < d)⟩ := ((a.congruent _ (half_pos η0)).and self_mem_nhdsWithin).exists
  obtain ⟨T, con⟩ := Posn.eventually_atTop.1 (con.filter_mono Posn.atTop_le_cocompact)
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuous_iff_le.1 a.uniformContinuous _ (half_pos η0)
  obtain ⟨ℓ, ℓ0, rfl⟩ : ∃ ℓ > 0, sideOf ℓ = r := ⟨_, volOf_pos r0, sideOf_volOf r0.le⟩
  obtain ⟨H, low⟩ := a.low
  obtain ⟨S, countable, on⟩ := a.sites
  obtain ⟨F, wide, apart⟩ := Q.exists_factor countable (H / η)
  have off t : On F.sitesᶜ (A t) := On.mono (on t) apart.subset_compl_right
  have w := F.width_pos
  obtain ⟨n, h, h0, thin, total⟩ : ∃ (n : ℕ), ∃ h > 0, c * h * exp (sideOf ℓ) ≤ d ∧ h * (n * ℓ) = (1 + 2 * ε) * F.width := by
    obtain ⟨n, p, l⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat ((1 + 2 * ε) * F.width / ℓ)).const_mul c).mul_const
      (exp (sideOf ℓ))).eventually_le_const (u := d) (by simpa))).exists
    exact ⟨n, _, by positivity, l, by field⟩
  let U := F.marked (.range n) (fun j => strip ((T, 0) + rowAt ℓ j) ℓ h) (fun j => A ((T, 0) + rowAt ℓ j)) F.width
  have m : Θ.field U := F.marked_mem le_rfl fun _ _ => a.mem _
  have b : Bdl U := Bdl.inf (Bdl.pow (F.bundle_T _)) (Bdl.finsetInf fun _ _ => Bdl.sup (a.bdl _) (Bdl.pow (F.bundle_K (Q.tame_strip h0.le))))
  refine ⟨F, U, off, m, le_of_mul_le_mul_left (le_trans ?_ (F.le_rk_marked (fun _ _ => profile_strip h0.le) (fun _ _ => off _) w.le le_rfl)) w, ?_⟩
  · simp [mass_strip ℓ0.le, a.rk_eq]; linarith
  have small {f : ℝ → ℝ} {b} (c : Continuous f) (l : b < f 0) : ∀ᶠ x in 𝓝[>] 0, b < f x := ((c.tendsto 0).eventually_const_lt l).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT δ0, Ioc_mem_nhdsGT ℓ0, small (b := (1 + ε) * F.width) (f := fun x => h * (n * roomOf ℓ x)) (by fun_prop) (by rw [roomOf_zero ℓ0.le]; nlinarith)]
    with ℓ' short ⟨ℓ1, ℓ2⟩ big
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ * ℓ' * F.width by positivity), Ioo_mem_nhdsGT h0,
    small (b := (1 + ε) * F.width) (f := fun x => (h - x) * (n * roomOf ℓ ℓ')) (by fun_prop) (by linarith)] with h' flat ⟨h1, h2⟩ big
  filter_upwards [low, ((tendsto_finsetSum (.range n) fun j _ => tendsto_crossingPrimes ((T, 0) + rowAt ℓ j) ℓ2).const_mul
      (h - h')).eventually_const_le (u := (1 + ε) * F.width) (by rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul]),
    (Finset.range n).eventually_all.2 fun j _ =>
      eventually_crossingPrimes ((con ((T, 0) + rowAt ℓ j) (le_add_of_nonneg_right (mul_nonneg j.cast_nonneg r0.le))).and large) ((T, 0) + rowAt ℓ j) ℓ ℓ',
    Posn.tendsto_fst_atTop.eventually ((tendsto_exp_atTop.const_mul_atTop (mul_pos w η0)).eventually_ge_atTop (F.width * ht U / (ℓ' * h')))] with t low big con high
  specialize count F t ℓ' h' U (A t) short flat m b (a.mem t) (a.bdl t) (off t) ((Finset.range n).sigma fun j => crossingPrimes ((T, 0) + rowAt ℓ j) ℓ ℓ' t)
    (·.2) (fun x => (h - h') * exp (t.1 - log x.2)) (fun x => strip ((T, 0) + rowAt ℓ x.1) ℓ h) (fun x => A ((T, 0) + rowAt ℓ x.1)) ?_ ?_
  · rintro ⟨i, p⟩ x ⟨j, _⟩ y (rfl : p = _)
    rw [show i = j from crossingPrimes_inj (Finset.mem_sigma.1 x).2 (Finset.mem_sigma.1 y).2]
  · rintro ⟨j, p⟩ x
    simp only [Finset.mem_sigma] at x ⊢
    obtain ⟨i, x⟩ := x
    obtain ⟨con, g⟩ := con j i p x
    have lp := log_prime_pos p; have := sub_pos.2 h2
    refine ⟨g, by positivity, profile_strip h0.le, a.mem _, off _, F.marked_le i, Interpolation.enlargedScale_crossingPrimes x h2.le, fun s => ?_⟩
    have o : 0 < c * (exp s.1 * ((h - h') * exp (t.1 - log p))) * log p := by positivity
    have v := PosDiv.smul ⟨Θ.primes.div_nonneg p, by simp [Θ.primes.divisorDegree_div]⟩ o
    refine (distAt_triangle v ..).trans ((add_le_add ((distAt_smul_mono _ _ (Θ.primes.div_nonneg p) o ?_).trans (con s))
      ((distAt_le_dist v ..).trans (((Θ.tr s).dist_eq (a.mem _) (a.mem _)).trans_le (near ?_)))).trans_eq (add_halves η))
    · grw [← thin, sub_le_self h h1.le, (crossingPrimes_lt x).2.le, exp_add]; exact le_of_eq (by ring)
    · exact (crossingPrimes_norm x).le.trans' (by rw [dist_eq_norm', sub_sub, add_comm p.frob])
  simp only [Finset.sum_sigma, exp_sub, exp_log (prime_pos _), mul_assoc (h - h'), mul_comm_div, ← Finset.mul_sum, mul_left_comm _ (exp t.1)] at count
  by_contra! lt
  have : 0 ≤ F.jets (strip t ℓ' h') U (A t) - 4 * η := by nlinarith only [lt, eq, e, one]
  grw [← big, low, high, (div_le_iff₀ η0).1 wide] at count
  have : (F.jets (strip t ℓ' h') U (A t) - 4 * η) * (1 + ε) ≤ F.jets (strip t ℓ' h') U (A t) + 3 * η :=
    le_of_mul_le_mul_left (by linarith only [count]) (mul_pos w (exp_pos t.1))
  nlinarith only [this, lt, eq, e, one, η0]

theorem IsEntry.isFn [Q.Taylor] (a : IsEntry Θ A) : Q.IsFn Θ.field A := by
  refine ⟨a.sites, fun η e => ?_⟩
  obtain ⟨ε, e, one, small⟩ := ((eventually_le_nhds one_pos).and (eventually_le_nhds (show 0 < η / 14 by positivity))).exists_gt
  obtain ⟨F, U, off, m, big, top⟩ := a.exists_marked Q e one
  obtain ⟨ℓ, top, (l : 0 < ℓ)⟩ := (top.and self_mem_nhdsWithin).exists
  have w := F.width_pos
  obtain ⟨h, top, k, thin⟩ := (top.and (Ioc_mem_nhdsGT (show 0 < ε * F.width / ℓ by positivity))).exists
  have p : Profile (strip 0 ℓ (h / 2)) := by profile
  have pos : 0 < mass (strip 0 ℓ (h / 2)) := by rw [mass_strip l.le]; positivity
  replace thin : mass (strip 0 ℓ (h / 2)) < ε * F.width := by rw [mass_strip l.le] at pos ⊢; linarith [(le_div_iff₀ l).1 thin]
  have le := thin.le.trans (mul_le_of_le_one_left w.le one)
  refine ⟨F, _, U, m, p, pos, le, off, ?_⟩
  filter_upwards [a.jets_le off m e l (half_pos k) (by rwa [mul_div_cancel₀ _ two_ne_zero]), F.fills_of_mass (ε := ε) p pos U (by simpa)] with t j fill
  rw [F.jets_swap U (A t), F.jets_off_bot (p.shift t) (by rwa [mass_shift]) (by rwa [mass_shift]) (off t), a.rk_eq]
  rw [shift_strip, zero_add] at fill ⊢
  linarith

end RankTwoForms.Square
