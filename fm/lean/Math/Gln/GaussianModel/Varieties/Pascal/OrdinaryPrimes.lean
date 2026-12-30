import Gln.GaussianModel.Varieties.Pascal.LargePlaceTypeLimit
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.FrobeniusClasses
import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.FermatBinomial
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology MeasureTheory RankTwoForms.Planes NumberField Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar GalQ)

variable {τ : Scale} {L : Lin} {n j : ℕ} {O : Subring Qbar} {a b c : Qbar} {θ t : ℝ}

def Raises (O : Subring Qbar) (p j : ℕ) (a b : Qbar) : Prop := b ∈ O ∧ ∃ c ∈ O, b ^ p ^ j = a + p * c

theorem Raises.mem {p} : Raises O p j a b → a ∈ O | ⟨m, _, n, e⟩ => eq_sub_of_add_eq e.symm ▸ sub_mem (pow_mem m _) (mul_mem (natCast_mem ..) n)

theorem Raises.trans {p k} : Raises O p j a b → Raises O p k b c → Raises O p (k + j) a c := by
  rintro ⟨m, x, hx, e⟩ ⟨m', y, hy, e'⟩
  obtain ⟨z, h⟩ := sub_dvd_pow_sub_pow (⟨b, m⟩ + p * ⟨y, hy⟩ : O) ⟨b, m⟩ (p ^ j)
  refine ⟨m', _, add_mem hx (mul_mem hy z.2), ?_⟩
  replace h := congrArg Subtype.val h; push_cast at h
  rw [pow_add, pow_mul, e']; linear_combination h + e

def localRing (𝔭 : Ideles.Place (layer n)) : Subring Qbar := (𝔭.valuation (layer n)).integer.map (algebraMap _ _)

theorem eventually_raises (x : layer n) : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 F, IsFrob p 𝔭 F → Raises (localRing 𝔭) p 1 (F x) x := by
  rw [Motives.eventually_primes_iff (Q := fun p => ∀ 𝔭 F, IsFrob p 𝔭 F → Raises (localRing 𝔭) p 1 (F x) x)]
  filter_upwards [eventually_fermat x, eventually_squarefree (layer n)] with p h free prime 𝔭 F frob
  replace h := h prime 𝔭 F frob
  have ne : (p : layer n) ≠ 0 := mod_cast prime.ne_zero
  have : .exp (-1) ≤ 𝔭.valuation (layer n) p := by
    rw [← map_natCast (algebraMap (𝓞 (layer n)) _), 𝔭.valuation_of_algebraMap]
    refine le_of_not_gt fun l => 𝔭.irreducible.not_isUnit (free prime _ (sq 𝔭.asIdeal ▸ (𝔭.intValuation_le_pow_iff_dvd _ 2).1 ?_))
    exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 l
  refine ⟨⟨x, h.left, rfl⟩, _, ⟨(x ^ p - F x) / p, (map_div₀ ..).trans_le (div_le_one_of_le₀ (h.sub.trans this) zero_le), rfl⟩, ?_⟩
  simp [mul_div_cancel₀, prime.ne_zero]

open Polynomial in
theorem dist_step_coarser [Ranked L] {R} [PolyClosed R] {Q Q' : Width τ} [Q.Linear] [Q'.Linear] {𝒜 : RankTwoForms.Planes.Acts Q R L} {ℬ : RankTwoForms.Planes.Acts Q' R L} {p : ℕ}
    (c : 𝒜.Coarser ℬ (p ^ j)) (prime : p.Prime) (r : Raises O p j a b) (int : ∀ x ∈ O, Powers R x) (z : 0 ≤ t) (l : t ≤ 1) (z' : 0 ≤ θ)
    (k : ℬ.Kills fun i => p ^ Q.len θ i) : dist (step 𝒜 (a, t)) (step ℬ (b, t)) ≤ 2 * θ := by
  have ⟨mb, x, mx, e⟩ := r
  obtain ⟨g, e⟩ := exists_expand (A := O) (a := ⟨a, r.mem⟩) (b := ⟨b, mb⟩) prime j ⟨⟨x, mx⟩, Subtype.ext (sub_eq_of_eq_add' e)⟩
  replace e : expand _ (p ^ j) (X - C a) + C (p : Qbar) * g.map O.subtype = (X - C b) ^ p ^ j := by simpa using congrArg (Polynomial.map O.subtype) e
  have G : g.map O.subtype ∈ powerRing R := mem_powerRing fun _ => int _ (by simp)
  have pa := int _ r.mem; have pb := int _ mb
  obtain ⟨u, w, -, s, h⟩ := exists_add_pow (R := R) (a := expand _ (p ^ j) (X - C a))
    (by simpa using sub_mem (pow_mem X_mem_powerRing (p ^ j)) pa.mem) (MulMemClass.mul_mem (Powers.nat p).mem G) (Q.short_len t) (Q.short_len θ)
  have q : IsMonic R Q _ _ := .root pa z
  have q' := IsMonic.pow pb (c.ratio (Q.ratio_len z))
  have q'' := IsMonic.pow pb (c.ratio (Q.ratio_add (Q.ratio_len z) (Q.ratio_len z')))
  simp only [step, Option.elim]
  rw [𝒜.kernel_eq pa z, ℬ.kernel_eq pb z, c.multiples_eq q zero_le_one, Acts.multiples.eq_1 ℬ _ 1 (Q'.root _ _), ← ℬ.rem_pow pb (c.ratio (Q.ratio_len z))]
  exact ℬ.dist_multiples_le (c.isMonic q) q' q'' z' l (by simp) (ℬ.rem_rem_of_kills k (c.isMonic q) q'' (s.mul (G (Q.short_len θ)))
    (.of_forall fun i => ⟨u i, by rw [pow_mul, ← e, ← h, Width.root, map_pow, map_pow, mul_pow]; ring⟩))
    (ℬ.rem_rem q' q'' (.of_forall fun i => pow_dvd_pow _ (Nat.mul_le_mul_left _ (by simp))))

variable [World L] (W : AllFields τ L) {p : Nat.Primes} {V : L.Div}

structure Part (p : Nat.Primes) (V : L.Div) (O : Subring Qbar) : Prop extends PosDiv V where
  le : V ≤ W.splitting.div p
  integral {x} : Adm x → (∀ᶠ i in τ.𝒰, x i ∈ O) → W.Integral V x

theorem exists_part_eq (𝔭 : Ideles.Place (layer n)) : ∃ k : ℕ, W.splitting.part n 𝔭 = (k : ℝ) • (W.wide (algebraMap (layer n) Qbar)).div (some 𝔭) := ⟨_, rfl⟩

theorem le_divisorDegree_part (𝔭 : Ideles.Place (layer n)) : (Module.finrank ℚ (layer n) : ℝ)⁻¹ ≤ ddeg (W.splitting.part n 𝔭) := by
  obtain ⟨k, e⟩ := exists_part_eq W 𝔭
  have pos := W.splitting.divisorDegree_part_pos n 𝔭
  rw [e, map_smul, Maass.Wide.divisorDegree_div, W.unit_wide] at pos ⊢
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast_iff_ne_zero.2 (by rintro rfl; simp at pos))

theorem part_localRing {𝔭 : Ideles.Place (layer n)} (m : (p.1 : 𝓞 _) ∈ 𝔭.asIdeal) : Part W p (W.splitting.part n 𝔭) (localRing 𝔭) := by
  obtain ⟨T, mem⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at mem
  refine ⟨⟨W.splitting.part_nonneg n 𝔭, W.splitting.divisorDegree_part_pos ..⟩,
    W.splitting.sum_part T mem ▸ Finset.single_le_sum (fun 𝔮 _ => W.splitting.part_nonneg n 𝔮) ((mem _).2 m), fun adm h => ?_⟩
  obtain ⟨y, h⟩ := h.choice; obtain ⟨k, e⟩ := exists_part_eq W 𝔭
  refine (W.integral_of_abs (algebraMap _ _) (y := y) (S := {𝔭}) (d := fun _ => k) (adm.congr (h.mono fun _ h => h.2.symm)) (W.splitting.part_nonneg n 𝔭)
    (by rw [e, Finset.sum_singleton]) ?_).congr (h.mono fun _ => And.right)
  simp only [Finset.mem_singleton, forall_eq]
  exact fun c pos => h.mono fun i h => le_trans (b := 1) ((WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).2 h.1) (one_le_exp (by positivity))

variable {W}

theorem Part.distAt_le (h : Part W p V O) (o o' : Option Qbar) (r : Option.Rel (Raises O p j) o o') (pos : 0 < θ) (ξ t) :
    distAt ((θ * exp ξ * log p) • V) (line W ξ (o, t)) (line W (ξ + j * log p) (o', t)) ≤ 2 * θ := by
  have depth : 0 < θ * exp ξ * log p := mul_pos (by positivity) (log_pos (mod_cast p.2.one_lt))
  have le : (θ * exp ξ * log p) • V ≤ (θ * exp ξ * log p) • W.splitting.div p := fun z => mul_le_mul_of_nonneg_left (h.le z) depth.le
  have div := h.smul depth; have := fact_infty div.1 le
  have c := (levels W).coarser (exp_pos ξ) (pow_pos p.2.pos j)
  have int x (m : x ∈ O) : Powers (W.Integral ((θ * exp ξ * log p) • V)) x := fun _ s => (h.integral (.pow x s) (.of_forall fun _ => pow_mem m _)).of_le_smul div.1 le_rfl
  rw [line, line, ← step_clamp_eq_step _ o, ← step_clamp_eq_step _ o', show exp (ξ + j * log p) = (p.1 ^ j : ℕ) * exp ξ by rw [exp_add, exp_nat_mul, exp_log (prime_pos p), mul_comm, Nat.cast_pow]]
  obtain ⟨z, l⟩ := clamp_mem t
  obtain r | _ := r
  · refine le_of_eq_of_le ?_ (dist_step_coarser (c.mod _) p.2 r int z l pos.le
      (Frame.kills _ div (AllFields.vanishes_prime_pow p (Width.ratio_N _ (Width.ratio_len _ pos.le)) div.1 (by rwa [(levels W).scale_width (exp_pos ξ)]))))
    exact (distAt_eq div ..).trans (congrArg₂ _ (Frame.red_kernel _ (int _ r.mem) z l (by simp)) (Frame.red_kernel _ (int _ r.1) z l (by simp)))
  simp [step, c.polys_eq z, distAt_self div, pos.le]

theorem bundle_line (ξ m) : Bdl (line W ξ m) := by obtain ⟨_ | _, _⟩ := m; exacts [(Frame.neutral_polys _).1, Frame.bdl_frame_kernel _]

theorem ht_line_le (m) : ∀ᶠ C in atTop, ∀ ξ, ht (line W ξ m) ≤ C * exp ξ := by
  obtain ⟨_ | b, t⟩ := m
  · exact (eventually_ge_atTop 0).mono fun C z ξ => (Frame.neutral_polys _).2.trans_le (by positivity)
  refine (eventually_ge_atTop (clamp t * ddeg (taylorSize W b))).mono fun C l ξ => ?_
  grw [line, ← step_clamp_eq_step, ← l]
  exact (Frame.ht_kernel_le _ zero_le_one (clamp_mem t).1).trans_eq (by rw [(levels W).scale_width (exp_pos ξ)]; ring)

variable [Sheaves L] [Places L]

theorem Part.ae_val_eq (h : Part W p V O) (o o' : Option Qbar) (r : Option.Rel (Raises O p j) o o') (ξ t) :
    ∀ᵐ v, 0 < order V v → val v (line W ξ (o, t)) = val v (line W (ξ + j * log p) (o', t)) := by
  have pos : 0 < log p := log_pos (mod_cast p.2.one_lt)
  have le := le_of_tendsto_of_tendsto (tendsto_distAt h.nonneg (line W ξ (o, t)) (line W (ξ + j * log p) (o', t)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (f := fun θ => ddeg V * (2 * (θ / log p / exp ξ))) (by fun_prop) 0 0 (by simp))) <|
    eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => mul_le_mul_of_nonneg_left (by simpa [pos.ne'] using h.distAt_le (θ := θ / log p / exp ξ) o o' r (by positivity) ξ t) h.pos.le
  generalize line W ξ (o, t) = X, line W (ξ + j * log p) (o', t) = Y at le ⊢
  have z v : 0 ≤ order V v * dist (val v X) (val v Y) := mul_nonneg (order_nonneg ..) dist_nonneg
  filter_upwards [(integral_eq_zero_iff_of_nonneg z ((integrable_order V).mul_bdd (c := dist X Y) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun v => by simpa using (val v).dist_le X Y))).1 (le.antisymm (integral_nonneg z))] with v e pos
  simpa [pos.ne'] using e

theorem Part.ae_value (h : Part W p V O) : ∀ᵐ v, 0 < order V v →
    ∀ ⦃Q⦄ (F : Frame W Q) ⦃a⦄, Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ r s, a i r s ∈ O) → ∃ u, HasValue (val v) (F.act a) u := by
  filter_upwards [ae_tail_zero (Sheaf.ideal V), law_ideal h.nonneg] with v zero tail pos Q F a adm mem
  obtain ⟨E, le, size, -⟩ := Entries.exists_size (a := a) fun x m => h.integral (adm m) ((m.and mem).mono fun _ ⟨⟨_, _, e⟩, h⟩ => e ▸ h ..)
  have : image v (Sheaf.ideal V) = ⊥ := by simpa [Places.tail, tail, pos, share] using zero.symm
  refine exists_value (E := E ⊔ 0) ((F.mor_act size).mono (by simp) (by simp)) le_sup_right ?_
  have e := congrArg (image v ·) (Sheaf.ideal_inf (le_sup_right (a := E)) h.nonneg)
  rw [show (E ⊔ 0) ⊓ V = 0 from Subtype.ext (funext fun z => show min (max (E.1 z) 0) (V.1 z) = 0 by
    have : 0 ≤ V.1 z := h.nonneg z; have : V.1 z ≠ 0 → E.1 z ≤ 0 := le z; grind)] at e
  simpa [this] using e.symm

end GaussianVarieties.Pascal
