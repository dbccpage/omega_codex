import Gln.GaussianModel.RankTwo.Points.Levels.LevelContinuity
import Gln.GaussianModel.RankTwo.Points.Rows.SizesAtPlaces

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Polynomial NumberField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} {θ l : ℝ}

theorem dist_kernel_le [Ranked L] {Q Q' : Width τ} [Q.Linear] [Q'.Linear] {R} [PolyClosed R] {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {n} (c : 𝒜.Coarser ℬ n) (p : n.Prime)
    {y} (a : Powers R y) (f : Powers R ((y ^ n - y) / n)) (s : Shape) (z' : 0 ≤ θ) (k : ℬ.Kills fun i => n ^ Q.len θ i) :
    dist (𝒜.kernel Unit s.v y s.ε) (ℬ.kernel Unit s.v y s.ε) ≤ 2 * θ := by
  have z := s.nonneg
  have m := sub_mem X_mem_powerRing a.mem
  obtain ⟨g, G, e⟩ : ∃ g ∈ powerRing R, expand _ n (X - C y) + C (n : Qbar) * g = (X - C y) ^ n := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (R := powerRing R) p ⟨_, m⟩ ⟨_, a.mem⟩
    refine ⟨_, neg_mem (add_mem f.mem (mul_mem (mul_mem m a.mem) r.2)), ?_⟩
    have := congrArg C (mul_div_cancel₀ (y ^ n - y) (Nat.cast_ne_zero.2 p.ne_zero))
    replace e := congrArg Subtype.val e
    simp at e this ⊢; linear_combination e - this
  obtain ⟨u, w, -, b, h⟩ := exists_add_pow (R := R) (a := expand _ n (X - C y))
    (by simpa using sub_mem (pow_mem X_mem_powerRing n) a.mem) (MulMemClass.mul_mem (Powers.nat n).mem G) (Q.short_len s.ε) (Q.short_len θ)
  have q : IsMonic R Q _ _ := .root a z
  have q' := IsMonic.pow a (c.ratio (Q.ratio_len z))
  have q'' := IsMonic.pow a (c.ratio (Q.ratio_add (Q.ratio_len z) (Q.ratio_len z')))
  rw [𝒜.kernel_eq a z, ℬ.kernel_eq a z, c.multiples_eq q (z.trans s.le), Acts.multiples.eq_1 ℬ _ _ (Q'.root _ _), ← ℬ.rem_pow a (c.ratio (Q.ratio_len z))]
  exact ℬ.dist_multiples_le (c.isMonic q) q' q'' z' s.le s.le_card (ℬ.rem_rem_of_kills k (c.isMonic q) q'' (b.mul (G (Q.short_len θ)))
    (.of_forall fun i => ⟨u i, by rw [pow_mul, ← e, ← h, Width.root, map_pow, map_pow, mul_pow]; ring⟩))
    (ℬ.rem_rem q' q'' (.of_forall fun i => pow_dvd_pow _ (by nlinarith)))

theorem embH_algebraMap (a : FldInt) : datum.datumEmbedding (algebraMap _ (𝓞 ClassFld) a) = intEmb a := rfl

theorem fermat_above (p : RayPrime) (y : 𝓞 ClassFld) : y ^ p.1 - y ∈ p.above.asIdeal := by
  let _ := Ideal.Quotient.field p.above.asIdeal
  have e : Nat.card (_ ⧸ p.above.asIdeal) = p.1 := p.absNorm_above
  have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (e.trans_ne p.2.ne_zero))
  rw [← Ideal.Quotient.eq, map_pow, ← e, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem log_norm_int_nonneg (a : FldInt) : 0 ≤ Real.log ‖(a : Adele)‖ := by
  obtain rfl | n := eq_or_ne a 0; exacts [by simp, Real.log_nonneg (one_le_norm_toAdele n)]

variable [World L] {W : AllFields τ L} (Λ : Planes.Levels W)

theorem powers_depth {p y} (h : Powers (Rows.IntegralAtPrime W p) y) : Powers (W.Integral (power W p θ)) y := fun _ s =>
  (h s).mono_on (Z' := Function.support (power W p θ).1) (fun _ => by simp +contextual [power]) fun _ _ => le_rfl

theorem distAt_explicit_le (p : RayPrime) (pos : 0 < l) (o : 0 < θ) (s) (y : 𝓞 ClassFld) :
    distAt (power W p θ) (explicit Λ l s (datum.datumEmbedding y)) (explicit Λ (p * l) s (datum.datumEmbedding y)) ≤ 2 * (θ / l) := by
  have v := (modulus_power (W := W) (p := p) o).1
  have z := (div_pos o pos).le; have := fact_infty (W := W) v.1 (power_le o.le)
  have a : Powers (W.Integral (power W p θ)) (datum.datumEmbedding y) := powers_depth (.of_isIntegral (y.2.map datum.datumEmbedding.toIntAlgHom))
  rw [distAt_eq v, explicit, explicit, Frame.red_kernel _ a s.nonneg s.le s.le_card, Frame.red_kernel _ a s.nonneg s.le s.le_card]
  refine dist_kernel_le ((Λ.coarser pos p.2.pos).mod _) p.2 a (powers_depth (.of_size fun w n => ?_)) s z (Frame.kills _ v
    (AllFields.vanishes_prime_pow p.rat (Width.ratio_N _ (Width.ratio_len _ z)) v.1 (by rw [Λ.scale_width pos, div_mul_cancel₀ _ pos.ne']; exact power_le o.le)))
  have e := Rows.adicAbv_above p p.1
  have h := abs_le_of_mem (𝔭 := p.above) (j := 1) (by simpa using fermat_above p y)
  rw [show (datum.datumEmbedding y ^ p.1 - datum.datumEmbedding y) / p.1 = datum.datumEmbedding ((y ^ p.1 - y : 𝓞 ClassFld) / p.1) by simp, W.size_eq,
    AllFields.divisor_apply (v := some p.above) (right_ne_zero_of_mul n)]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (Spot.abs_nonneg ..) ?_) ((W.wide _).div_nonneg _ w)
  rw [map_natCast] at e; rw [p.absNorm_above] at h
  rw [Spot.abs, map_div₀, e]
  exact div_le_one_of_le₀ (by simpa [Real.exp_neg, Real.exp_log (prime_pos p)] using h) (norm_nonneg _)

theorem ht_explicit_le (p : 0 < l) (s) (y : FldInt) : ht (explicit Λ l s (intEmb y)) ≤ (Real.log ‖(y : Adele)‖ + 1) * l := by
  have v := s.nonneg.trans s.le
  have z := log_norm_int_nonneg y
  have e : house (y : Fld) = ‖(y : Adele)‖ := eq_of_forall_ge_iff fun r => by
    rw [norm_toAdele, house, pi_norm_le_iff_of_nonempty, ArchOf.norm_le_iff]
    exact ⟨fun h v => h v.embedding, fun h φ => (norm_toArch_apply _ _).symm.trans_le (h (.mk φ))⟩
  have k : taylorSize W (intEmb y) ≤ Real.log ‖(y : Adele)‖ • W.infty + Real.log 2 • W.infty :=
    add_le_add_left (sup_le (e ▸ W.size_le_house datum.emb y.2) fun w => mul_nonneg z (W.infty_nonneg w)) _
  replace k : ddeg (taylorSize W (intEmb y)) ≤ Real.log ‖(y : Adele)‖ + Real.log 2 := by simpa using divisor_degree_mono k
  have := s.nonneg
  grw [explicit, Frame.ht_kernel_le _ v s.nonneg, Λ.scale_width p, k, s.le, s.le_one, s.le_one, Real.log_le_sub_one_of_pos two_pos]; linarith

end RankTwoForms.Points.Levels
