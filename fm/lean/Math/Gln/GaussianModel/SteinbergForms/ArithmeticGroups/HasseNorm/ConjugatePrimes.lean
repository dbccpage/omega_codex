import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.LocalNorms
import Gln.GaussianModel.Foundations.ArtinReciprocity.Main
import Mathlib.FieldTheory.Galois.Abelian

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal GaussianFoundations.Artin
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise IsMulCommutative
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [IsCyclic Gal(K/F)]
  [IsAbelianGalois ℚ K] {B : Type} [CommGroup B] {r : ℕ} {ψ : Ideal (𝓞 F) → B} (τ : Gal(F/ℚ)) {𝔞 : Ideal (𝓞 F)}

theorem away_smul (h : Away r 𝔞) : Away r (τ • 𝔞) := by rwa [Away, absNorm_smul]

theorem away_iff_place : Away r 𝔞 ↔ ∀ P : Ideal (𝓞 F), P.IsMaximal → (r : 𝓞 F) ∈ P → ¬𝔞 ≤ P := by
  refine ⟨fun h P m r l => (h.mono l).notMem m.ne_top r, fun h => away_iff_isCoprime.2 (isCoprime_iff_sup_eq.2 (by_contra fun n => ?_))⟩
  obtain ⟨P, m, l⟩ := exists_le_maximal _ n
  exact h P m (l (mem_sup_right (mem_span_singleton_self _))) (le_sup_left.trans l)

theorem ray_smul (h : Ray r ψ) (norm : ∀ 𝔞 : Ideal (𝓞 K), Away r 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) (w : Away r 𝔞) : ψ (τ • 𝔞) = ψ 𝔞 := by
  obtain ⟨s, art, k, frob⟩ := exists_ray_isFrob F K
  have pos := mul_pos h.one_lt.pos k.one_lt.pos
  have h' := h.mono (dvd_mul_right r s) pos
  have k' := k.mono (dvd_mul_left s r) pos
  have ker {𝔞} (w : Away (r * s) 𝔞) (e : art 𝔞 = 1) : ψ 𝔞 = 1 := by
    obtain ⟨q, p, _, a, c⟩ := (k'.prod h').exists_prime w 0
    obtain ⟨b, c⟩ := Prod.mk.inj c
    have := isMaximal_of_prime p
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← frob Q g ‹_› (a.dvd (dvd_mul_left ..)) k, b.trans e] at k
    rw [← relNorm_eq_under k] at a c
    rw [← c, norm _ ((away_relNorm.1 a).dvd (dvd_mul_right ..))]
  have t : Ray r fun 𝔞 => ψ (τ • 𝔞) := ⟨h.one_lt, fun a b => by rw [smul_mul', h.mul (away_smul τ a) (away_smul τ b)], fun {a} d _ =>
    span_smul τ a ▸ h.ray (by simpa only [map_natCast, map_sub, map_one] using! map_dvd (MulSemiringAction.toRingHom _ _ τ) d) fun φ => (not_real φ).elim⟩
  obtain ⟨q, p, l, -, c⟩ := (t.prod h).exists_prime w (r * s)
  rw [← (Prod.mk.inj c).1, ← (Prod.mk.inj c).2]
  have a : Away (r * s) q := Nat.coprime_of_lt_prime pos.ne' l p
  have e : art (τ • q) = art q := by
    have := isMaximal_of_prime p
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    let T := τ⁻¹.liftNormal K
    have u : (T⁻¹ • Q).under (𝓞 F) = τ • Q.under (𝓞 F) := Ideal.ext fun x => by
      rw [mem_comap, mem_inv_pointwise_smul_iff, mem_pointwise_smul_iff_inv_smul_mem, mem_comap]
      exact iff_of_eq (congrArg _ (RingOfIntegers.ext (τ⁻¹.liftNormal_commutes K x)))
    replace a := a.dvd (dvd_mul_left ..)
    rw [frob Q g ‹_› a k, ← u]
    refine frob _ g (IsPrime.isMaximal inferInstance ((smul_ne_zero_iff_ne _).2 (NeZero.ne Q))) (u ▸ away_smul τ a) (frob_iff.2 fun x => ?_)
    rw [u, absNorm_smul, mem_inv_pointwise_smul_iff, smul_sub, smul_pow',
      show T • g • x = g • T • x from RingOfIntegers.ext congr($(mul_comm T (g.restrictScalars ℚ)) x)]
    exact k _
  have b := a.pow (Nat.card Gal(K/F) - 1)
  have i : art q * art (q ^ (Nat.card Gal(K/F) - 1)) = 1 := by rw [k'.pow a, mul_pow_sub_one Nat.card_pos.ne', pow_card_eq_one']
  have := ker ((away_smul τ a).mul b) (by rw [k'.mul (away_smul τ a) b, e, i])
  rw [← ker (a.mul b) (by rw [k'.mul a b, i]), h'.mul (away_smul τ a) b, h'.mul a b] at this
  exact mul_right_cancel this

variable (K) in
theorem exists_modulus {N : ℕ} (z : N ≠ 0) : ∃ k, ∀ v : Place F, (N : 𝓞 F) ∈ v.asIdeal → ∀ b : F,
    ‖algebraMap F (v.adicCompletion F) b - 1‖ ≤ ‖((N ^ (k + 2) : ℕ) : v.adicCompletion F)‖ → IsNormAt K v b ∧ ord v b = 0 := by
  refine ((finite_over F z).eventually_all.2 fun v m => ?_).exists (f := Filter.atTop)
  obtain ⟨ε, p, h⟩ := exists_radius K v
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_nat_lt.2 m)).comp (Filter.tendsto_add_atTop_nat 2)).eventually_lt_const
    (lt_min p one_pos)] with k l b le
  rw [Nat.cast_pow, norm_pow] at le
  obtain ⟨x, y⟩ := lt_min_iff.1 (le.trans_lt l)
  exact ⟨h b x, (ord_eq_of_lt (b := 1) (by rwa [map_one, norm_one])).trans ord_one⟩

variable (K) in
theorem exists_quotient {v : Place F} (ne : τ • v ≠ v) {N : ℕ} (z : N ≠ 0) : ∃ b : F, ord v b = 1 ∧ ord (τ • v) b = -1 ∧
    ∀ u ≠ v, u ≠ τ • v → IsNormAt K u b ∧ ((N : 𝓞 F) ∈ u.asIdeal → ord u b = 0) := by
  classical
  obtain ⟨r, l, mv, d, un⟩ : ∃ r : ℕ, 1 < r ∧ (r : 𝓞 F) ∈ v.asIdeal ∧ N ∣ r ∧ ∀ v : Place F, (r : 𝓞 F) ∉ v.asIdeal → Unramified K v := by
    obtain ⟨s, s0, h⟩ := exists_unramified F K
    refine ⟨pnorm v * (N * s), (one_lt_pnorm v).trans_le (Nat.le_mul_of_pos_right _ (by positivity)), mem_of_dvd _ (dvd_mul_right ..).natCast (absNorm_mem _),
      (dvd_mul_right ..).mul_left _, fun u n => h u (mt (mem_of_dvd _ ((dvd_mul_left ..).mul_left _).natCast) n)⟩
  obtain ⟨k, near⟩ := exists_modulus (F := F) K l.ne_bot
  have L : 1 < r ^ (k + 2) := one_lt_pow₀ l (by simp)
  let H : AddSubgroup (Place F → ℤ) := .ofSub {f | ∃ c : F, c ≠ 0 ∧ (∀ u : Place F, (r : 𝓞 F) ∈ u.asIdeal → IsNormAt K u c ∧ ord u c = 0) ∧
    ∀ u, (deg K u : ℤ) ∣ f u - ord u c} ⟨0, 1, by simp [IsNorm.one]⟩ fun f ⟨a, a0, p, x⟩ g ⟨b, b0, q, y⟩ =>
      ⟨a / b, div_ne_zero a0 b0, fun u m => ⟨(p u m).1.div (q u m).1, by simp [ord_div a0 b0, (p u m).2, (q u m).2]⟩,
        fun u => (dvd_sub (x u) (y u)).trans (dvd_of_eq (by simp [ord_div a0 b0]; ring))⟩
  let ψ (𝔞 : Ideal (𝓞 F)) := Multiplicative.ofAdd (QuotientAddGroup.mk' H fun u => multiplicity u.asIdeal 𝔞)
  have ray : Ray (r ^ (k + 2)) ψ := by
    refine ⟨L, fun a b => by simp only [ψ, mult_mul (a.ne_bot L) (b.ne_bot L)]; rfl, fun {a} d _ => ?_⟩
    have a0 := (away_span d).ne_zero L
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨a, a0, fun u m => near u m _ ?_, fun u => by rw [ord_int (by simpa using a0)]; simp⟩
    obtain ⟨c, e⟩ := d
    have := congr(algebraMap F (u.adicCompletion F) (algebraMap _ F $e))
    simp only [map_sub, map_one, map_mul, map_natCast] at this
    rw [this, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le u c)
  obtain ⟨π, c⟩ := exists_int_congr (y := fun u : Place F => algebraMap F _ (if u = v then uniformiser v else 1 : 𝓞 F)) (fun _ => norm_int_le ..) L.ne_bot
  simp only [norm_sub_rev _ (algebraMap F _ π)] at c
  have o : ord v π = 1 := .trans (ord_eq_of_lt (by
    have := c v
    rw [ite_eq_left rfl, Nat.cast_pow, norm_pow] at this
    exact (this.trans_lt (pow_lt_self_of_lt_one₀ (by simpa using l.ne_bot) (norm_nat_lt.2 mv) (by simp))).trans_le
      (norm_uniformiser v ▸ norm_lt_one_iff.1 (norm_nat_lt.2 mv)))) ord_uniformiser
  have c' (u : Place F) (m : (r : 𝓞 F) ∈ (τ • u).asIdeal) (n : u ≠ v) := near _ m (τ π) <| by
    have a := norm_smul (v := u) (a := π - 1) τ
    have b := norm_smul (v := u) (a := (r ^ (k + 2) : ℕ)) τ
    simp only [map_sub, map_one, map_natCast] at a b
    simpa only [ite_eq_right n, map_one, a, b] using c u
  replace c (u : Place F) (m : (r : 𝓞 F) ∈ u.asIdeal) (n : u ≠ v) := near u m π (by simpa only [ite_eq_right n, map_one] using c u)
  have π0 : π ≠ 0 := by rintro rfl; simp at o
  obtain ⟨𝔞, e⟩ : v.asIdeal ∣ span {π} := dvd_of_multiplicity_pos (by have := ord_int (v := v) π0; omega)
  have a0 : 𝔞 ≠ ⊥ := by rintro rfl; simp [π0] at e
  have mult (u : Place F) : (multiplicity u.asIdeal 𝔞 : ℤ) = if u = v then 0 else ord u π := by
    have := ord_int (v := u) π0
    rw [e, mult_mul v.ne_bot a0, ← pow_one v.asIdeal] at this
    split_ifs with n
    · subst n; rw [multiplicity_pow_self_of_prime u.prime] at this; omega
    · rw [this, mult_ne n, zero_add]
  have w : Away r 𝔞 := away_iff_place.2 fun P p m le => by
    let u : Place F := ⟨P, p.isPrime, NeZero.ne P⟩
    refine ((FiniteMultiplicity.of_prime_left u.prime a0).not_pow_dvd_of_multiplicity_lt (m := 1) ?_) (by simpa using dvd_iff_le.2 le)
    have := mult u; have := c u m; grind
  have same : ψ (τ • 𝔞) = ψ 𝔞 := ray_smul (K := K) τ ray (fun I a => (QuotientAddGroup.eq_zero_iff (N := H) _).2
    ⟨1, by simp, by simp [IsNorm.one], fun u => by simpa using (mult_relNorm u (a.ne_bot L)).1.natCast⟩) (Nat.Coprime.pow_right _ w)
  obtain ⟨b, b0, p, q⟩ := (QuotientAddGroup.eq_iff_sub_mem (N := H)).1 same
  have z : (π : F) ≠ 0 := by simpa
  have z' := (map_ne_zero τ).2 z
  have val (u) : ord u (π / τ π * b) = ord u π - ord (τ⁻¹ • u) π + ord u b := by
    rw [ord_mul (div_ne_zero z z') b0, ord_div z z', ← ord_smul (v := τ⁻¹ • u) τ, smul_inv_smul]
  have mt := (nat_mem_smul (τ := τ)).2 mv
  refine ⟨π / τ π * b, ?_, ?_, fun u x y => ?_⟩
  · rw [val, o, (p v mv).2, (c _ (nat_mem_smul.2 mv) fun e => ne (inv_smul_eq_iff.1 e).symm).2]; rfl
  · rw [val, inv_smul_smul, o, (p _ mt).2, (c _ mt ne).2]; rfl
  obtain ⟨u, rfl⟩ := MulAction.surjective τ u
  beta_reduce at *
  have n : u ≠ v := ne_of_apply_ne (τ • ·) y
  by_cases m : (r : 𝓞 F) ∈ (τ • u).asIdeal
  · exact ⟨((c _ m x).1.div (c' u m n).1).mul (p _ m).1, fun _ => by rw [val, inv_smul_smul, (c _ m x).2, (p _ m).2, (c u (nat_mem_smul.1 m) n).2]; rfl⟩
  refine ⟨(un _ m).isNorm ((q (τ • u)).neg_right.trans (dvd_of_eq ?_)), fun k => (m (mem_of_dvd _ d.natCast k)).elim⟩
  rw [val, inv_smul_smul, Pi.sub_apply, mult_smul, mult, mult, ite_eq_right n, ite_eq_right x]; ring

end SteinbergForms.Hasse
