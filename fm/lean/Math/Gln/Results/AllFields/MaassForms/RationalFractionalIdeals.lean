import Gln.Results.AllFields.MaassForms.UpperHalfPlane

set_option autoImplicit false

open NumberField Filter Complex Function CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Classical MatrixGroups Topology ContDiff nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Half
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (InfiniteAdeleSpace)
open FlathDecomposition (RealPlace)
open FractionalIdeal (absNorm spanSingleton)
open GeneralLinearForms.MainStatements₂.Classical2 (nm)

variable {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f : ℍ → ℂ}

theorem norm_span (x : ℚ) : absNorm (spanSingleton (𝓞 ℚ)⁰ x) = |x| := by
  rw [FractionalIdeal.absNorm_span_singleton]
  simp

theorem mem_iff (J : FractionalIdeal (𝓞 ℚ)⁰ ℚ) (x : ℚ) : x ∈ J ↔ ∃ n : ℤ, x = n * absNorm J := by
  have := IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨y, rfl⟩ := (FractionalIdeal.isPrincipal_iff J).1 inferInstance
  have s (n : ℤ) : (n : 𝓞 ℚ) • y = n * y := by rw [Algebra.smul_def, map_intCast]
  rw [norm_span, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨n, rfl⟩ := int_surj z
    rcases abs_choice y with e | e
    · exact ⟨n, by rw [s, e]⟩
    · exact ⟨-n, by rw [s, e, Int.cast_neg, neg_mul_neg]⟩
  · rintro ⟨n, rfl⟩
    rcases abs_choice y with e | e
    · exact ⟨n, by rw [s, e]⟩
    · exact ⟨(-n : ℤ), by rw [s, e, Int.cast_neg, neg_mul_comm]⟩

theorem norm_inj {J J' : FractionalIdeal (𝓞 ℚ)⁰ ℚ} : J = J' ↔ absNorm J = absNorm J' :=
  ⟨congrArg _, fun h => FractionalIdeal.ext fun x => by rw [mem_iff, mem_iff, h]⟩

theorem norm_pos (𝔞 : Ideals ℚ) : 0 < absNorm 𝔞.val :=
  (FractionalIdeal.absNorm_nonneg _).lt_of_ne' (mt FractionalIdeal.absNorm_eq_zero_iff.1 𝔞.ne_zero)

theorem norm_nat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  have := FractionalIdeal.coeIdeal_absNorm (K := ℚ) (Ideal.span {(n : 𝓞 ℚ)})
  rw [FractionalIdeal.coeIdeal_span_singleton, norm_span, map_natCast, Nat.abs_cast] at this
  exact_mod_cast this.symm

theorem span_norm (𝔠 : Ideal (𝓞 ℚ)) : Ideal.span {((Ideal.absNorm 𝔠 : ℕ) : 𝓞 ℚ)} = 𝔠 :=
  FractionalIdeal.coeIdeal_injective (K := ℚ) (norm_inj.2 (by simp only [FractionalIdeal.coeIdeal_absNorm, norm_nat]))

theorem links_iff {𝔠 : Ideal (𝓞 ℚ)} {𝔞 𝔟 : Ideals ℚ} {g : GL (Fin 2) ℚ} {c : ℕ} {s t : ℚ} (hc : Ideal.absNorm 𝔠 = c) (hs : absNorm 𝔞.val = s) (ht : absNorm 𝔟.val = t) :
    Links (Ideal.span {(N : 𝓞 ℚ)}) 𝔠 𝔞 𝔟 g ↔ (∃ n : ℤ, g 0 0 = n * (c * (s / t))) ∧ (∃ n : ℤ, g 0 1 = n * (c * s)) ∧ (∃ n : ℤ, g 1 0 = n * (c * N * t⁻¹)) ∧
      (∃ n : ℤ, g 1 1 = n * c) ∧ (∃ n : ℤ, g 1 1 - 1 = n * N) ∧ |g.val.det| = c ^ 2 * (s / t) ∧ 0 < g.val.det := by
  simp only [Links, mem_iff, norm_inj, map_mul, map_pow, Units.val_div_eq_div_val, map_div₀, Units.val_inv_eq_inv_val, map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    norm_nat, norm_span, positive_iff, hc, hs, ht]

theorem law (h : Modular k χ f) (𝔠 𝔞 𝔟 g) (l : Links (Ideal.span {(N : 𝓞 ℚ)}) 𝔠 𝔞 𝔟 g) : onIdeals χ 𝔠 • slash (fun _ => k) (family f 𝔞) (arch g) = family f 𝔟 := by
  have s0 := norm_pos 𝔞
  have t0 := norm_pos 𝔟
  rw [links_iff rfl rfl rfl] at l
  rw [family_eq, family_eq, show onIdeals χ 𝔠 = χ (Ideal.absNorm 𝔠 : ℕ) from rfl]
  generalize Ideal.absNorm 𝔠 = c, absNorm 𝔞.val = s, absNorm 𝔟.val = t at *
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩, ⟨d, hd⟩, ⟨n, hn⟩, det, pos⟩ := l
  rw [abs_of_pos pos] at det
  have ne : (c : ℚ) ^ 2 * (s / t) ≠ 0 := det ▸ pos.ne'
  have c0 : (0 : ℚ) < c := (Nat.cast_nonneg c).lt_of_ne' fun z => ne (by rw [z]; ring)
  have one : a * d - b * (N * e) = 1 := by
    have : (a * d - b * (N * e) : ℚ) = 1 := mul_left_cancel₀ ne (by
      rw [Matrix.det_fin_two, ha, hb, he, hd] at det
      linear_combination det)
    exact_mod_cast this
  let γ : SL(2, ℤ) := ⟨!![a, b; N * e, d], (Matrix.det_fin_two_of ..).trans one⟩
  have inv : (c : ZMod N) * d = 1 := by
    have : (d * c - 1 : ℤ) = n * N := by exact_mod_cast hd ▸ hn
    have := congrArg (Int.cast : ℤ → ZMod N) this
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, sub_eq_zero, mul_comm] at this
    exact this
  funext p
  rw [Pi.smul_apply, slash_fam g γ (r := c * (s / t)) (e := 0) (s := c * s) s0 (by positivity) (by positivity) ha (by simpa [γ] using hb)
    (by simp only [he, γ]; simp; ring) (by simp only [hd, γ]; simp; ring), fam]
  split_ifs
  · have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
    have s1 : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
    rw [h γ (Gamma0_mem.2 (by simp [γ])), smul_eq_mul, ← mul_assoc, ← map_mul, show γ 1 1 = d from rfl, inv, map_one, one_mul]
    congr 2
    push_cast
    field_simp
    ring
  · exact smul_zero _

def mat (a b c d : ℚ) (h : a * d - b * c ≠ 0) : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of])
theorem mat_det (a b c d h) : (mat a b c d h).val.det = a * d - b * c := Matrix.det_fin_two_of ..
theorem det_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (Matrix.det_fin_two γ.1).symm.trans γ.2
theorem norm_one : absNorm (1 : Ideals ℚ).val = 1 := map_one _

theorem law_back {ψ : Ideal (𝓞 ℚ) →* ℂ} (l : ∀ 𝔠 g, Links (Ideal.span {(N : 𝓞 ℚ)}) 𝔠 1 1 g → ψ 𝔠 • slash (fun _ => k) (fam f 1) (arch g) = fam f 1)
    {γ : SL(2, ℤ)} (m : γ ∈ Gamma0 N) {c : ℕ} (pos : 0 < c) (inv : (c : ZMod N) * γ 1 1 = 1) (z : ℍ) : ψ (Ideal.span {(c : 𝓞 ℚ)}) * S k f γ z = f z := by
  have c0 : (0 : ℚ) < c := Nat.cast_pos.2 pos
  have one : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℚ) = 1 := by exact_mod_cast det_one γ
  have det : (γ 0 0 * c * (γ 1 1 * c) - γ 0 1 * c * (γ 1 0 * c) : ℚ) = c ^ 2 := by linear_combination (c : ℚ) ^ 2 * one
  have d0 := (pow_pos c0 2).trans_eq det.symm
  obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 m)
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 * c - 1) N).1 (by push_cast; rw [mul_comm, inv, sub_self])
  have he' : (γ 1 0 : ℚ) = N * e := by exact_mod_cast he
  have hn' : (γ 1 1 * c - 1 : ℚ) = N * n := by exact_mod_cast hn
  have := congrFun (l _ (mat _ _ _ _ d0.ne') ((links_iff (norm_nat c) norm_one norm_one).2
    ⟨⟨γ 0 0, show (γ 0 0 * c : ℚ) = _ by ring⟩, ⟨γ 0 1, show (γ 0 1 * c : ℚ) = _ by ring⟩, ⟨e, show (γ 1 0 * c : ℚ) = _ by rw [he']; ring⟩, ⟨γ 1 1, rfl⟩,
      ⟨n, hn'.trans (mul_comm _ _)⟩, by rw [mat_det, abs_of_pos d0, det]; ring, (mat_det ..).symm ▸ d0⟩)) (L.symm z)
  obtain ⟨u, v, -⟩ := fam_apply (f := f) one_pos (point_one z)
  have c1 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  rw [Pi.smul_apply, slash_fam _ γ (r := c) (e := 0) (s := c) one_pos c0 c0 rfl (show (γ 0 1 * c : ℚ) = _ by ring) (one_mul _)
    (show (1 * (γ 1 1 * c) : ℚ) = _ by ring), ite_eq_left u, v] at this
  simpa [c1] using this

theorem modular_back [NeZero N] (l : ∀ 𝔠 g, Links (Ideal.span {(N : 𝓞 ℚ)}) 𝔠 1 1 g → onIdeals χ 𝔠 • slash (fun _ => k) (fam f 1) (arch g) = fam f 1) :
    Modular k χ f := fun γ m z => by
  have inv : (((γ 0 0 : ZMod N).val + N : ℕ) : ZMod N) * γ 1 1 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) (det_one γ)
    push_cast at this
    rw [Gamma0_mem.1 m, mul_zero, sub_zero] at this
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, this]
  have := law_back l m (Nat.add_pos_right _ (NeZero.pos N)) inv z
  rw [show ∀ 𝔠, onIdeals χ 𝔠 = χ (Ideal.absNorm 𝔠 : ℕ) from fun _ => rfl, norm_nat] at this
  rw [← this, ← mul_assoc, ← map_mul, mul_comm _ (Nat.cast _), inv, map_one, one_mul]

theorem level [NeZero N] (h : Modular k χ f) (𝔞 : Ideals ℚ) : ∃ M ≠ 0, ∀ g ∈ Γ M, slash (fun _ => k) (family f 𝔞) (arch g) = family f 𝔞 := by
  have pos := norm_pos 𝔞
  obtain ⟨a, b, a0, b0, e⟩ : ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ absNorm 𝔞.val = a / b :=
    ⟨_, _, Int.natAbs_ne_zero.2 (Rat.num_pos.2 pos).ne', Rat.den_ne_zero _, by rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 pos), Rat.num_div_den]⟩
  refine ⟨N * a * b, mul_ne_zero (mul_ne_zero (NeZero.ne N) a0) b0, fun g m => ?_⟩
  have ent (i j) : ∃ n : ℤ, g i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j + N * a * b * n := by
    obtain ⟨x, hx⟩ := m.2 i j
    obtain ⟨n, rfl⟩ := int_surj x
    exact ⟨n, by simpa [sub_eq_iff_eq_add'] using hx⟩
  choose n hn using ent
  have a1 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a0
  have b1 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b0
  have := law h 1 𝔞 𝔞 g ((links_iff (map_one _) e e).2 ⟨⟨1 + N * a * b * n 0 0, ?_⟩, ⟨N * b * b * n 0 1, ?_⟩, ⟨a * a * n 1 0, ?_⟩, ⟨1 + N * a * b * n 1 1, ?_⟩,
    ⟨a * b * n 1 1, ?_⟩, by rw [m.1, div_self (div_ne_zero a1 b1)]; simp, m.1.symm ▸ one_pos⟩)
  · rwa [map_one, one_smul] at this
  · rw [hn, Matrix.one_apply_eq, div_self (div_ne_zero a1 b1)]
    push_cast
    ring
  · rw [hn, Matrix.one_apply_ne (by decide), zero_add]
    push_cast
    field_simp
  · rw [hn, Matrix.one_apply_ne (by decide), zero_add]
    push_cast
    field_simp
  · rw [hn, Matrix.one_apply_eq]
    push_cast
    ring
  · rw [hn, Matrix.one_apply_eq]
    push_cast
    ring

theorem exists_column {x y : ℚ} (h : ¬(x = 0 ∧ y = 0)) : ∃ (γ : SL(2, ℤ)) (r : ℚ), 0 < r ∧ x = γ 0 0 * r ∧ y = γ 1 0 * r := by
  have g0 : 0 < Int.gcd (x.num * y.den) (y.num * x.den) := Nat.pos_of_ne_zero fun z => h (by simpa [Int.gcd_eq_zero_iff] using z)
  obtain ⟨a, c, co, ha, hc⟩ := Int.exists_gcd_one g0
  obtain ⟨γ, e1, e2⟩ := (Int.isCoprime_iff_gcd_eq_one.2 co).exists_SL2_col 0
  generalize Int.gcd (x.num * y.den) (y.num * x.den) = g at g0 ha hc
  have x0 : (0 : ℚ) < x.den := Nat.cast_pos.2 x.den_pos
  have y0 : (0 : ℚ) < y.den := Nat.cast_pos.2 y.den_pos
  have ha' : (x.num * y.den : ℚ) = a * g := by exact_mod_cast ha
  have hc' : (y.num * x.den : ℚ) = c * g := by exact_mod_cast hc
  refine ⟨γ, g / (x.den * y.den), by positivity, ?_, ?_⟩
  · rw [e1, ← mul_div_assoc, ← ha', mul_div_mul_right _ _ y0.ne', Rat.num_div_den]
  · rw [e2, ← mul_div_assoc, ← hc', mul_comm (x.den : ℚ), mul_div_mul_right _ _ x0.ne', Rat.num_div_den]

theorem shift_eq {p : Pt ℚ} {r e s : ℚ} {w : ℍ} (h : (r * L p + e) / s = w) (x : InfiniteAdeleSpace ℚ) : ofComplex ((r * L (p + (x, 0)) + e) / s) = (ρ x * (r / s : ℚ)) +ᵥ w := by
  rw [← ofComplex_apply (_ +ᵥ w), coe_vadd, ← h, L_add]
  congr 1
  push_cast
  ring

theorem cusp [NeZero N] (h : IsMaassForm k χ μ f) {t : ℚ} (pos : 0 < t) (g : GL (Fin 2) ℚ) (det : g.val.det = 1) (p : Pt ℚ) :
    MeanZero fun x : Unit → InfiniteAdeleSpace ℚ => slash (fun _ => k) (fam f t) (arch g) (p + (x (), 0)) := by
  rw [Matrix.det_fin_two] at det
  obtain ⟨γ, r, r0, a, c⟩ := exists_column (x := g 0 0) (y := t * g 1 0) fun z => by
    rw [z.1, (mul_eq_zero.1 z.2).resolve_left pos.ne'] at det
    simp at det
  have one : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℚ) = 1 := by exact_mod_cast det_one γ
  obtain ⟨e, he⟩ : ∃ e : ℚ, e = γ 1 1 * g 0 1 - γ 0 1 * (t * g 1 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = γ 0 0 * (t * g 1 1) - γ 1 0 * g 0 1 := ⟨_, rfl⟩
  have s0 : 0 < s := pos_of_mul_pos_left (b := r) (pos.trans_eq (by rw [hs]; linear_combination -t * det + t * g 1 1 * a - g 0 1 * c)) r0.le
  simp only [slash_fam g γ (e := e) pos r0 s0 a (by rw [he, hs]; linear_combination -g 0 1 * one) c (by rw [he, hs]; linear_combination -(t * g 1 1) * one), add_upper]
  by_cases u : p ∈ upper
  · have w0 : 0 < ((r * L p + e) / s).im := im_aff _ r e s ▸ div_pos (mul_pos (Rat.cast_pos.2 r0) (mem_upper.1 u)) (Rat.cast_pos.2 s0)
    obtain ⟨w, hw⟩ : ∃ w : ℍ, (r * L p + e) / s = w := ⟨⟨_, w0⟩, rfl⟩
    have c := cont_S (k := k) (cont h.smooth) γ w
    have m : Mean fun x : ℝ => S k f γ (x +ᵥ w) := ⟨N, NeZero.ne N, (modular_iff.1 h.modular).periodic γ w, h.cuspidal γ w⟩
    simp only [ite_eq_left u, shift_eq hw]
    exact (meanZero_iff (c.comp (continuous_mul_const _))).2 (m.scale c (div_pos r0 s0).ne')
  · simp only [ite_eq_right u]
    exact ⟨1, one_ne_zero, fun _ _ => rfl, by simp⟩

theorem cusp_back (h : Modular k χ f) (c : Continuous f)
    (m : ∀ g : GL (Fin 2) ℚ, g.val.det = 1 → ∀ p, MeanZero fun x : Unit → InfiniteAdeleSpace ℚ => slash (fun _ => k) (fam f 1) (arch g) (p + (x (), 0))) (γ : SL(2, ℤ)) (z : ℍ) :
    ∫ x in (0 : ℝ)..N, S k f γ (x +ᵥ z) = 0 := by
  have one : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℚ) = 1 := by exact_mod_cast det_one γ
  have ne := one.trans_ne one_ne_zero
  have := m (mat _ _ _ _ ne) ((mat_det ..).trans one) (L.symm z)
  have hw : ((1 : ℚ) * L (L.symm z) + (0 : ℚ)) / (1 : ℚ) = z := by simp
  simp only [slash_fam (mat _ _ _ _ ne) γ (e := 0) one_pos one_pos one_pos (mul_one _).symm (show (γ 0 1 : ℚ) = _ by ring) (mul_comm _ _)
    (show (1 * γ 1 1 : ℚ) = _ by ring), add_upper, ite_eq_left (fam_apply (f := f) one_pos (point_one z)).1, shift_eq hw] at this
  simp only [div_one, Rat.cast_one, mul_one] at this
  exact ((meanZero_iff (cont_S c γ z)).1 this).period (cont_S c γ z) (h.periodic γ z)

end MainClauses.ArithmeticGeometry.Congruence.Half
