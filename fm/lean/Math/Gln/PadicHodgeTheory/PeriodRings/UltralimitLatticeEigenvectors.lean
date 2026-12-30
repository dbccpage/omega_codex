import Gln.PadicHodgeTheory.PeriodRings.TiltPeriodRing
import Gln.PadicHodgeTheory.PeriodRings.FrobeniusEigenbasis

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C] {d : ℕ}

local notation "B" => BB p R C
local notation "Mat" => Matrix (Fin d) (Fin d)
local notation "𝒰" => hyperfilter ℕ

theorem exists_norm_lt_lat (u : ℕ → DeRhamPeriodRingPlus₂ p R) (h k N : ℕ) : ∃ δ > 0, ∀ x : B, ‖x‖ < δ → ∀ l < h,
    ∃ b, u l * jB p R C (fr^[l] x) - p ^ k * iota p R b ∈ fil p R N := by
  suffices ∀ᶠ x : B in 𝓝 0, ∀ l ∈ Finset.range h,
      ∃ b, u l * jB p R C (fr^[l] x) - p ^ k * iota p R b ∈ fil p R N by
    simpa using Metric.eventually_nhds_iff.1 this
  refine (eventually_all_finset _).2 fun l _ => ?_
  obtain ⟨K, a, ha⟩ := exists_iota_approx (u l) N
  filter_upwards [Metric.ball_mem_nhds 0 (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (k + K + N))] with x hx
  obtain ⟨b, hb⟩ := (exists_toDeRham p R C).choose_spec.2 (fr^[l] x) (k + K + N) N
    ((norm_fr_iterate_le _ _).trans (mem_ball_zero_iff.1 hx).le)
  refine ⟨a * b, mem_fil_of_pow_mul (k := K + N) ?_⟩
  convert add_mem (Ideal.mul_mem_right (p ^ N * jB p R C (fr^[l] x)) _ ha)
    (Ideal.mul_mem_left _ (iota p R a) hb) using 1
  rw [map_mul, jB]
  ring

variable {F S : Type} [Field F] [CommRing S] [Algebra S F] [CharP S p]
  [PerfectRing S p] {v : Valuation F ℝ≥0} {hv : v.Integers S} {f : (ℕ → PreTilt R p) →+* S}

local notation "B'" => GaussNormCompletionRing p hv (rad p R C)
local notation "v₀" => Exists.choose (exists_tiltValuation p R C)
local notation "hv₀" => And.left (Exists.choose_spec (exists_tiltValuation p R C))
local notation "ι'" => ιB p hv (rad p R C)

theorem exists_mu : ∃ (μ ξ : Ainf p R) (ν : ℕ → Ainf p R), kerTheta p R = Ideal.span {ξ} ∧
    Associated (jB p R C (tB p R C)) (iota p R ξ) ∧ Associated (tB p R C) (ιb p R C μ) ∧
    tB p R C ≠ 0 ∧ (∀ n, fr^[n] (tB p R C) = p ^ n * tB p R C) ∧
    ∀ n, (∏ i ∈ Finset.range (n + 1), (frobeniusEquiv p _).symm^[i] ξ) * ν n = μ := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have H := (exists_cyclotomicPeriod_associated p R C).choose_spec
  rw [← tB] at H
  obtain ⟨ε, ξ, -, -, hT, hfil, ht, hξ, hμ, hu⟩ := H
  refine ⟨_, ξ, fun n => (frobeniusEquiv p _).symm^[n] (teichmuller p ε - 1), hξ,
    Ideal.span_singleton_eq_span_singleton.1 (by rw [← hfil, fil_eq_span C hξ, pow_one]), hu,
    fun h => hT.ne_zero C (by rw [h, map_zero]), fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, show fr _ = (p : B) * tB p R C by simpa [Eig] using ht,
        iterate_map_mul, ih, iterate_fr_p, pow_succ', mul_assoc]
  · induction n with
    | zero => simpa using hμ.symm
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, ← iterate_map_mul, ← hμ, Function.iterate_succ_apply,
        (RingEquiv.symm_apply_eq _).2 (?_ : _ = frobeniusEquiv p _ (teichmuller p ε - 1)), ih]
      simp [frobenius_eq_map_frobenius, frobenius_def]

theorem exists_constB
    (hf : ∀ x, Tendsto (fun n => v₀ (algebraMap _ _ (x n))) 𝒰 (𝓝 (v (algebraMap _ _ (f x))))) :
    ∃ g : B →+* B', (∀ a, g (ιb p R C a) = ι' (gW f fun _ => a)) ∧ (∀ x, ‖g x‖ ≤ ‖x‖) ∧
      (∀ n x, g (fr^[n] x) = fr^[n] (g x)) ∧ ∀ a, g (ιb p R C a) = 0 → ιb p R C a = 0 := by
  obtain ⟨g, hg, hg'⟩ := exists_gaussCompletion_map (p := p) (hv := hv₀) (ρ := rad p R C) hv
    (f.comp (Pi.constRingHom ℕ _)) fun x =>
      (tendsto_nhds_unique tendsto_const_nhds (hf fun _ => x)).ge
  replace hg (a) : g (ιb p R C a) = ι' (gW f fun _ => a) :=
    (hg a).trans (congrArg _ (WittVector.ext fun i => (coeff_wittUltralimitHom f _ i).symm))
  refine ⟨g, hg, hg', fun n x => Function.Semiconj.iterate_right (fun x => DFunLike.congr_fun
    (gaussCompletion_ringHom_ext (f := g.comp fr) (g := fr.comp g) ((continuous_of_le hg').comp continuous_fr)
      (continuous_fr.comp (continuous_of_le hg')) fun a => ?_) x) n x, fun a h0 => ?_⟩
  · simpa [fr_ιB, hg] using congrArg _ (gW_frobenius_iterate_comm f 1 fun _ => a)
  · by_contra h
    exact (eventually_norm_lt hf (ιB_mem_pairs (hv := hv₀) hv f fun _ => a) (ε := ‖ιb p R C a‖)
      (by rwa [← hg, h0, norm_zero, norm_pos_iff])).exists.elim fun _ => lt_irrefl _

theorem exists_eigen_lim
    (hf : ∀ x, Tendsto (fun n => v₀ (algebraMap _ _ (x n))) 𝒰 (𝓝 (v (algebraMap _ _ (f x)))))
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {r : S →+* k}
    (hr : Function.Surjective r) (hr' : ∀ s, r s = 0 ↔ v (algebraMap _ _ s) < 1)
    {ξ : Ainf p R} (hξ : kerTheta p R = Ideal.span {ξ}) {N : ℕ} {U Φ Φ' : ℕ → Mat (Ainf p R)}
    (hreg : IsRegular (gM f U))
    (hΦ : ∀ n, U n * Φ n = (frobeniusEquiv p _).symm^[n] ξ ^ N • (U n).map frobenius)
    (hΦ' : ∀ n, (U n).map frobenius * Φ' n = frobenius ξ ^ N • U n) :
    ∃ (h m : ℕ) (a : Fin d → ℕ) (Z : Mat B'), 0 < h ∧ IsUnit Z ∧
      (((gM f U).map frobenius^[m]).map ι' * Z).map fr^[h] =
        ((gM f U).map frobenius^[m]).map ι' * Z * diagonal fun j => (p : B') ^ a j := by
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1
    (hξ ▸ kerTheta_eq_span_sub hϖ ▸ Ideal.mem_span_singleton_self (teichmuller p ϖ - p))
  obtain ⟨s, hs⟩ := isUnit_wittUltralimitHom (hv := hv₀) (hv' := hv) hf (ξ := ξ)
    (s := fun n => (frobeniusEquiv p _).symm^[n] ξ) (fun h0 => by
      have := congrArg (sharp p R C <| constantCoeff ·) hb
      simp only [map_sub, map_mul, map_natCast, CharP.cast_eq_zero] at this
      simp [h0, hϖ, sharp_zero, (Fact.out : p.Prime).ne_zero] at this)
    fun n => (frobeniusEquiv p _).right_inv.iterate n ξ
  have e1 : gM f U * gM f Φ = s.1 ^ N • (gM f U).map frobenius := by
    rw [← map_mul, show U * Φ = _ from funext hΦ, gM_smul, hs, ← map_pow]
    exact congrArg _ (gM_frobenius f 1 U)
  have e2 : (gM f U).map frobenius * gM f Φ' = gW f (fun _ => frobenius ξ) ^ N • gM f U := by
    rw [← map_pow, ← gM_smul, ← show _ = (gM f U).map frobenius from gM_frobenius f 1 U, ← map_mul]
    exact congrArg _ (funext hΦ')
  refine exists_eigen hr hr' (Φ := s⁻¹.1 ^ N • gM f Φ)
    (by rw [Matrix.mul_smul, e1, smul_smul, ← mul_pow, s.inv_mul, one_pow, one_smul]) ?_
  have e3 : gM f Φ * gM f Φ' = (s.1 * gW f fun _ => frobenius ξ) ^ N • 1 := hreg.left (by
    simp only [← Matrix.mul_assoc, e1, Matrix.smul_mul, e2, smul_smul, mul_pow,
      Matrix.mul_smul, Matrix.mul_one])
  replace e3 := congrArg (WittVector.map r <| det ·) e3
  have h1 : WittVector.map r (gW f (Pi.constRingHom ℕ _ (frobenius (teichmuller p ϖ)))) = 0 := by
    ext i
    rw [map_coeff, coeff_wittUltralimitHom, zero_coeff, hr']
    refine (tendsto_nhds_unique tendsto_const_nhds
      (hf fun _ => (frobenius (teichmuller p ϖ)).coeff i)).ge.trans_lt ?_
    rw [(exists_tiltValuation p R C).choose_spec.2, coeff_frobenius_charP, map_pow, nnnorm_pow]
    refine pow_lt_one₀ zero_le ?_ (Fact.out : p.Prime).ne_zero
    cases i
    · exact hϖ ▸ IsC.norm_p (R := R)
    · simp [teichmuller_coeff_pos, sharp_zero]
  have h2 := congrArg (fun x => WittVector.map r (gW f (Pi.constRingHom ℕ _ (frobenius x)))) hb
  simp only [map_sub, map_mul, map_natCast, h1, zero_sub] at h2
  have h3 := left_ne_zero_of_mul (h2 ▸ neg_ne_zero.2 (p_nonzero p k))
  simp only [det_mul, det_smul, det_one, map_mul, map_pow, mul_one, mul_pow] at e3 ⊢
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (s⁻¹.isUnit.map _).ne_zero))
    (left_ne_zero_of_mul (e3.trans_ne ?_))
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (s.isUnit.map _).ne_zero))
    (pow_ne_zero _ (pow_ne_zero _ h3))

theorem exists_near_lattice
    (hf : ∀ x, Tendsto (fun n => v₀ (algebraMap _ _ (x n))) 𝒰 (𝓝 (v (algebraMap _ _ (f x)))))
    (hm : ∀ s : S, v (algebraMap _ _ s) < 1 → ∃ x, (∀ n, v₀ (algebraMap _ _ (x n)) < 1) ∧ f x = s)
    {h : ℕ} (hh : 0 < h) {a : Fin d → Fin d → ℤ} {V : ℕ → Mat (Ainf p R)} {Z E' : Mat B'}
    {M : Mat (DeRhamPeriodRingPlus₂ p R)} (hE : E' = (gM f V).map ι' * Z)
    (hV : ∀ l, ∀ᶠ n in 𝒰, ∃ X, ((V n).map frobenius^[l]).map (iota p R) = M * X)
    (h0 : ∀ i j, E' i j ∈ Bpp p hv _ ⊤) (he : ∀ i j, Eig h (a i j) (E' i j)) (k N : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ E : Mat (ℕ → B), (∀ i j, Near _ hv f ε (E i j) (E' i j)) ∧
      (∀ n i j, Eig h (a i j) (E i j n)) ∧ ∀ᶠ n in 𝒰, ∀ l < h,
        ∃ (X : Mat (DeRhamPeriodRingPlus₂ p R)) (b : Mat (Ainf p R)), ∀ i j,
          jB p R C (fr^[l] (E i j n)) - (M * X) i j - p ^ k * iota p R (b i j) ∈ fil p R N := by
  obtain ⟨c, hc⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  choose u hu using fun l : ℕ => (isUnit_of_not_mem_fil C
    (x := iota p R (teichmuller p (c ^ p ^ l))) (by
      simp [mem_fil_one (C := C), ← sharp_def, hc, (Fact.out : p.Prime).ne_zero])).exists_left_inv
  obtain ⟨δ, hδ, small⟩ := exists_norm_lt_lat (C := C) u h k N
  choose E hE1 hE2 using fun i j => exists_near_eig (hv := hv₀) hf hm hh (h0 i j) (he i j) (lt_min hε hδ)
  have hc' : ι' (gW f fun _ => teichmuller p c) ∈ Bpp p hv _ ⊤ := ιB_mem_Bpp fun n => by
    rw [coeff_wittUltralimitHom, ← tendsto_nhds_unique tendsto_const_nhds (hf _), (exists_tiltValuation p R C).choose_spec.2]
    cases n
    · exact hc ▸ IsC.norm_p (R := R)
    · simp [teichmuller_coeff_pos, sharp_zero]
  choose τ hτ hτ1 using fun i j => exists_pair_near (hv := hv₀) hm (mul_mem_Bpp (Z i j) hc') hδ
  have key (i j) := (((hE1 i j).mono (min_le_right _ _)).ιB_mul fun _ => teichmuller p c).add
    (near_sum hδ Finset.univ fun s => Near.ιB_mul (x := (τ s j).1) (-fun n => V n i s)
      ⟨τ s j, hτ s j, (hτ1 s j).1, by simp [hδ]⟩)
    |>.norm_lt hf (r := δ) (by
      simpa [hE, gM, mul_apply, Finset.mul_sum, mul_comm, mul_left_comm] using hδ) le_rfl
  refine ⟨E, fun i j => (hE1 i j).mono (min_le_left _ _), fun n i j => hE2 i j n, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i),
    (eventually_all_finset (Finset.range h)).2 fun l _ => hV l] with n hn hn' l hl
  obtain ⟨X, hX⟩ := hn' l (Finset.mem_range.2 hl)
  choose b hb using fun i j => small _ (hn i j) l hl
  refine ⟨X * of fun s j => u l * jB p R C (fr^[l] ((τ s j).1 n)), b, fun i j => ?_⟩
  refine (congrArg (· - p ^ k * iota p R (b i j) ∈ fil p R N) ?_).mp (hb i j)
  rw [← Matrix.mul_assoc, ← hX, Pi.add_apply, iterate_map_add, iterate_map_mul, fr_iterate_teich,
    map_add, map_mul, toDeRham_apply_Ainf, mul_add, ← mul_assoc, hu, one_mul, sub_eq_add_neg, mul_apply,
    ← RingHom.coe_pow, Finset.sum_apply, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Pi.neg_apply, map_mul, map_mul, map_neg, map_neg, map_neg, RingHom.coe_pow, iterate_fr_ιB,
    toDeRham_apply_Ainf, neg_mul, mul_neg, mul_left_comm]
  rfl

end PeriodRingTheory
