import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.RootAdjunctionMaps
section

namespace PhiModuleTheory.C
namespace PadicFiltrationLimits
open PadicHodge Ideal

variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C]

theorem norm_sub_le_max_of_ultrametric_ring {R : Type} [NormedCommRing R] [IsUltrametricDist R] (a b : R) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max a (-b)

theorem memPadicFiltration_zero (m : ℕ) : IsPowMultipleOfAmax p C m 0 := ⟨0, by simp⟩

theorem memPadicFiltration_add {m : ℕ} {x y : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m x) (h' : IsPowMultipleOfAmax p C m y) :
    IsPowMultipleOfAmax p C m (x + y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [map_add, mul_add]⟩

theorem memPadicFiltration_neg {m : ℕ} {x : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m x) : IsPowMultipleOfAmax p C m (-x) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [map_neg, mul_neg]⟩

theorem memPadicFiltration_sub {m : ℕ} {x y : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C m x) (h' : IsPowMultipleOfAmax p C m y) :
    IsPowMultipleOfAmax p C m (x - y) := by
  rw [sub_eq_add_neg]; exact memPadicFiltration_add h (memPadicFiltration_neg h')

theorem memPadicFiltration_mono {m n : ℕ} (h : n ≤ m) {x : BmaxPlusWithCoefficients p C} (hx : IsPowMultipleOfAmax p C m x) : IsPowMultipleOfAmax p C n x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(p : AmaxWithCoefficients p C) ^ d * a, by simp [pow_add, mul_assoc]⟩

theorem memPadicFiltration_mul {m c : ℕ} {u v : BmaxPlusWithCoefficients p C} (hu : IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * u))
    (hv : IsPowMultipleOfAmax p C (m + c) v) : IsPowMultipleOfAmax p C m (u * v) := by
  obtain ⟨w, hw⟩ := hu
  obtain ⟨z, rfl⟩ := hv
  refine ⟨w * z, ?_⟩
  rw [pow_zero, one_mul] at hw
  rw [map_mul, ← hw, pow_add]; ring

theorem exists_pow_mul_memPadicFiltration (y : BmaxPlusWithCoefficients p C) : ∃ c : ℕ, IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * y) := by
  obtain ⟨⟨z, ⟨_, c, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p C)) y
  refine ⟨c, z, ?_⟩
  simp only [map_pow, map_natCast] at h
  rw [pow_zero, one_mul, ← h, mul_comm]

theorem memPadicFiltration_pow_add_mul {c : ℕ} {y : BmaxPlusWithCoefficients p C} (h : IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * y)) (d : ℕ) :
    IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ (c + d) * y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(p : AmaxWithCoefficients p C) ^ d * w, ?_⟩
  rw [pow_zero, one_mul] at hw ⊢
  rw [map_mul, ← hw, map_pow, map_natCast]; ring

theorem padicFiltration_separated {y : BmaxPlusWithCoefficients p C} (h : ∀ m, IsPowMultipleOfAmax p C m y) : y = 0 := by
  obtain ⟨z, hz⟩ := h 0
  rw [pow_zero, one_mul] at hz
  have hz0 : z = 0 := by
    refine (isAdicComplete_MA_span_p (p := p) (A := C)).toIsHausdorff.haus' z fun m => ?_
    obtain ⟨w, hw⟩ := h m
    have e : z = (p : AmaxWithCoefficients p C) ^ m * w := amax_to_bmaxPlus_injective (by
      rw [← hz, hw, map_mul, map_pow, map_natCast])
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
    exact ⟨w, e⟩
  rw [hz, hz0, map_zero]

theorem memPadicFiltration_pow_mul {n : ℕ} {x : BmaxPlusWithCoefficients p C} (c : ℕ) (h : IsPowMultipleOfAmax p C n x) :
    IsPowMultipleOfAmax p C n ((p : BmaxPlusWithCoefficients p C) ^ c * x) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨(p : AmaxWithCoefficients p C) ^ c * z, ?_⟩
  rw [map_mul, map_pow, map_natCast]; ring

theorem gen_lim {R : Type} [CommRing R] (c : R) (hc : IsPrecomplete (span {c}) R) (f : ℕ → R)
    (h : ∀ n, c ^ n ∣ f (n + 1) - f n) : ∃ L, ∀ n, c ^ n ∣ L - f n := by
  have hle : ∀ m n, m ≤ n → c ^ m ∣ f n - f m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have := dvd_add ih ((pow_dvd_pow c hn).trans (h n))
      simpa using this
  obtain ⟨L, hL⟩ := hc.prec (f := f) (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
    simpa using (dvd_neg.2 (hle m n hmn)))
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at this
  simpa using dvd_neg.2 this

theorem padicFiltration_complete (y : ℕ → BmaxPlusWithCoefficients p C) (h : ∀ k, IsPowMultipleOfAmax p C k (y (k + 1) - y k)) :
    ∃ L, ∀ k, IsPowMultipleOfAmax p C k (L - y k) := by
  have h0 : ∀ k, IsPowMultipleOfAmax p C 0 (y k - y 0) := by
    intro k
    induction k with
    | zero => simpa using memPadicFiltration_zero 0
    | succ k ih =>
      have := memPadicFiltration_add ih (memPadicFiltration_mono (Nat.zero_le k) (h k))
      simpa using this
  have h1 : ∀ k, ∃ z : AmaxWithCoefficients p C, y k - y 0 = mB p C z := fun k => by
    obtain ⟨z, hz⟩ := h0 k
    exact ⟨z, by rw [hz, pow_zero, one_mul]⟩
  choose z hz using h1
  obtain ⟨L, hL⟩ := gen_lim (p : AmaxWithCoefficients p C) (isAdicComplete_MA_span_p (p := p) (A := C)).toIsPrecomplete z (fun k => by
    obtain ⟨w, hw⟩ := h k
    refine ⟨w, amax_to_bmaxPlus_injective ?_⟩
    rw [map_sub, ← hz, ← hz, map_mul, map_pow, map_natCast, ← hw]; ring)
  refine ⟨y 0 + mB p C L, fun k => ?_⟩
  obtain ⟨w, hw⟩ := hL k
  refine ⟨w, ?_⟩
  have e : y 0 + mB p C L - y k = mB p C (L - z k) := by
    rw [map_sub, ← hz]; ring
  rw [e, hw, map_mul, map_pow, map_natCast]

end PadicFiltrationLimits
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace KappaDigitEstimate
open PadicHodge

variable {p : ℕ} [Fact p.Prime]

theorem digits (a : Ainf p) : ∃ x : ℕ → Fl p, ∀ n, ∃ b,
    a = ∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b := by
  refine ⟨fun i => ((frobeniusEquiv (Fl p) p).symm ^ i) (a.coeff i), fun n => ?_⟩
  cases n with
  | zero => exact ⟨a, by simp⟩
  | succ n =>
    obtain ⟨b, hb⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff a n
    refine ⟨b, ?_⟩
    rw [← hb]
    have e : Finset.Iic n = Finset.range (n + 1) := by ext; simp
    rw [e]; ring

variable {F : Type} [NontriviallyNormedField F]

def fx (al : Fl p →+* F) (x : ℕ → Fl p) (n : ℕ) : ℤ →₀ F :=
  Finsupp.onFinset ((Finset.range n).image (fun k : ℕ => (k : ℤ)))
    (fun i => if 0 ≤ i ∧ i < n then al (x i.toNat) else 0) (by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_range]
      by_cases h : 0 ≤ i ∧ i < n
      · exact ⟨i.toNat, by omega, by omega⟩
      · simp [h] at hi)

theorem tiltDigits_apply (al : Fl p →+* F) (x : ℕ → Fl p) {n k : ℕ} (h : k < n) :
    fx al x n (k : ℤ) = al (x k) := by
  simp [fx, h]

theorem dsum_fx_eq_sum_range (A : AnnulusRings p F) (al : Fl p →+* F) (x : ℕ → Fl p) (n : ℕ) :
    teichmullerDigitSum A.tm A.π (fx al x n) = ∑ k ∈ Finset.range n, A.tm (al (x k)) * (A.π : A.B) ^ k := by
  have hs : (fx al x n).support ⊆ (Finset.range n).image (fun k : ℕ => (k : ℤ)) :=
    Finsupp.support_onFinset_subset
  rw [teichmullerDigitSum, Finsupp.sum_of_support_subset _ hs _ (by intro i _; simp),
    Finset.sum_image (by intro a _ b _ h; simpa using h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [tiltDigits_apply al x (Finset.mem_range.1 hk), zpow_natCast, Units.val_pow_eq_pow_val]

theorem norm_uniformizer_pow_eq_radius_pow (A : AnnulusRings p F) (n : ℕ) : ‖A.a1 (A.π : A.B) ^ n‖ = (A.ρ ^ p) ^ n := by
  have := A.term1 1 (n : ℤ)
  simpa [Units.val_pow_eq_pow_val] using this

variable {al : Fl p →+* F} {A : AnnulusRings p F} {j : Ainf p →+* A.B}

theorem pi_eq (hb : IsBase al A j) : (A.π : A.B) = p := by
  have := A.hp
  rw [hb.e, pow_one] at this
  exact this.symm

theorem nj (hb : IsBase al A j) (a : Ainf p) : ‖A.a1 (j a)‖ ≤ 1 :=
  ((le_max_left _ _).trans_eq (A.nm _).symm).trans (hb.le a)

theorem rpos (A : AnnulusRings p F) : 0 < A.ρ ^ p := pow_pos A.ρ0 p
theorem rlt (A : AnnulusRings p F) : A.ρ ^ p < 1 :=
  pow_lt_one₀ A.ρ0.le A.ρ1 (Fact.out : p.Prime).ne_zero

theorem rle (hb : IsBase al A j) : A.ρ ^ p ≤ ‖(p : ℂ_[p])‖ := by
  have h3 := hb.ρ
  have h0 := A.ρ0
  have h1 := A.ρ1
  set s := ‖(p : ℂ_[p])‖ with hs
  have s0 : 0 ≤ s := norm_nonneg _
  have s1 : s ≤ 1 := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) < s ^ 2 := one_lt_pow₀ hc (by norm_num)
    have : A.ρ ^ 3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
    linarith
  have h2 : A.ρ ^ 2 ≤ s := by
    have : (A.ρ ^ 2) ^ 3 ≤ s ^ 3 := by
      have e : (A.ρ ^ 2) ^ 3 = s ^ 3 * s := by
        calc (A.ρ ^ 2) ^ 3 = (A.ρ ^ 3) ^ 2 := by ring
          _ = s ^ 3 * s := by rw [h3]; ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) s1
    exact (pow_le_pow_iff_left₀ (by positivity) s0 (by norm_num)).1 this
  exact (pow_le_pow_of_le_one h0.le h1.le (Fact.out : p.Prime).two_le).trans h2

theorem restriction_eq_teichmullerDigitSum_add (hb : IsBase al A j) {a b : Ainf p} {x : ℕ → Fl p} {n : ℕ}
    (h : a = ∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b) :
    A.a1 (j a) = A.a1 (teichmullerDigitSum A.tm A.π (fx al x n)) + A.a1 (A.π : A.B) ^ n * A.a1 (j b) := by
  rw [h, dsum_fx_eq_sum_range]
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, hb.tm, pi_eq hb]

theorem digit_mul_pow_le_norm (hb : IsBase al A j) (ht : IsTilt al) {a : Ainf p} {x : ℕ → Fl p}
    (hx : ∀ n, ∃ b,
      a = ∑ k ∈ Finset.range n, PadicHodge.tm (x k) * (p : Ainf p) ^ k + (p : Ainf p) ^ n * b) (i : ℕ) :
    nF (x i) * (A.ρ ^ p) ^ i ≤ ‖A.a1 (j a)‖ := by
  by_contra hlt
  push Not at hlt
  have t0 : 0 < nF (x i) * (A.ρ ^ p) ^ i := (norm_nonneg _).trans_lt hlt
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one t0 (rlt A)
  have hn : (A.ρ ^ p) ^ (max n0 (i + 1)) < nF (x i) * (A.ρ ^ p) ^ i :=
    (pow_le_pow_of_le_one (rpos A).le (rlt A).le (le_max_left _ _)).trans_lt hn0
  obtain ⟨b, hb'⟩ := hx (max n0 (i + 1))
  have o := A.orth1 (fx al x (max n0 (i + 1))) (i : ℤ)
  rw [tiltDigits_apply al x (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)), ht.1, zpow_natCast] at o
  have e := restriction_eq_teichmullerDigitSum_add hb hb'
  rw [eq_sub_of_add_eq e.symm] at o
  have hs : ‖A.a1 (A.π : A.B) ^ (max n0 (i + 1)) * A.a1 (j b)‖ ≤ (A.ρ ^ p) ^ (max n0 (i + 1)) := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_uniformizer_pow_eq_radius_pow]
    exact mul_le_of_le_one_right (pow_pos (rpos A) _).le (nj hb b)
  have := PadicFiltrationLimits.norm_sub_le_max_of_ultrametric_ring (A.a1 (j a))
    (A.a1 (A.π : A.B) ^ (max n0 (i + 1)) * A.a1 (j b))
  rcases le_max_iff.1 (o.trans this) with h | h
  · exact absurd h (not_le.2 hlt)
  · exact absurd (h.trans hs) (not_le.2 hn)

theorem tiltNorm_pFlat_pow (d : ℕ) : nF (pb p ^ d) = ‖(p : ℂ_[p])‖ ^ d := by
  induction d with
  | zero => simp [nF]
  | succ d ih =>
    rw [pow_succ, (fl1 (p := p)).mul, ih, pow_succ]
    congr 1
    simp [nF, (fl1 (p := p)).pb]

theorem key (C : Type) [CommRing C] [Algebra ℤ_[p] C] (hb : IsBase al A j) (ht : IsTilt al)
    {a : Ainf p} {N : ℕ} (h : ‖A.a1 (j a)‖ ≤ (A.ρ ^ p) ^ N) : IsPowMultipleOfAmax p C N (rB p C (iR p C a)) := by
  obtain ⟨x, hx⟩ := digits a
  obtain ⟨b, hb'⟩ := hx N
  obtain ⟨u, hu⟩ := iM_dvd (A := C) (tm_pb_mem_J0 (p := p))
  have step : ∀ k ∈ Finset.range N,
      (p : AmaxWithCoefficients p C) ^ N ∣ aM p C (iR p C (PadicHodge.tm (x k) * (p : Ainf p) ^ k)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'.le
    have h1 : nF (x k) * (A.ρ ^ p) ^ k ≤ (A.ρ ^ p) ^ d * (A.ρ ^ p) ^ k := by
      rw [← pow_add, add_comm d k]; exact (digit_mul_pow_le_norm hb ht hx k).trans h
    have h2 : nF (x k) ≤ (A.ρ ^ p) ^ d := le_of_mul_le_mul_right h1 (pow_pos (rpos A) _)
    have h3 := tiltNorm_pFlat_pow (p := p) d
    have h4 : (pb p) ^ d ∣ x k := (fl1 (p := p)).dvd _ _ |>.2 (by
      rw [h3]; exact h2.trans (pow_le_pow_left₀ (rpos A).le (rle hb) d))
    obtain ⟨y, hy⟩ := h4
    refine ⟨u ^ d * aM p C (iR p C (PadicHodge.tm y)), ?_⟩
    have e : PadicHodge.tm (pb p ^ d * y) = PadicHodge.tm (pb p) ^ d * PadicHodge.tm y := by
      show WittVector.teichmuller p (pb p ^ d * y) =
        WittVector.teichmuller p (pb p) ^ d * WittVector.teichmuller p y
      rw [map_mul, map_pow]
    rw [hy, e]
    simp only [map_mul, map_pow, map_natCast, hu]
    ring
  have e : aM p C (iR p C a) = ∑ k ∈ Finset.range N, aM p C (iR p C (PadicHodge.tm (x k) * (p : Ainf p) ^ k))
      + (p : AmaxWithCoefficients p C) ^ N * aM p C (iR p C b) := by
    conv_lhs => rw [hb']
    simp only [map_add, map_sum, map_mul, map_pow, map_natCast]
  obtain ⟨z, hz⟩ : (p : AmaxWithCoefficients p C) ^ N ∣ aM p C (iR p C a) := by
    rw [e]; exact dvd_add (Finset.dvd_sum step) (dvd_mul_right _ _)
  exact ⟨z, by simpa [rB] using congrArg (mB p C) hz⟩

end KappaDigitEstimate
end
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
noncomputable section
namespace KappaGraphExtension
open PadicHodge PadicFiltrationLimits

variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C]
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] {L : Type} [CommRing L]

def IsExtensionLimit (g : L →+* R) (k : L →+* BmaxPlusWithCoefficients p C) (r : ℝ) (f : R) (y : BmaxPlusWithCoefficients p C) : Prop :=
  ∀ m : ℕ, ∃ l, ‖f - g l‖ ≤ r ^ m ∧ IsPowMultipleOfAmax p C m (y - k l)

structure Hy (g : L →+* R) (k : L →+* BmaxPlusWithCoefficients p C) (r : ℝ) : Prop where
  h0 : 0 < r
  h1 : r < 1
  hK : ∀ l (m : ℕ), ‖g l‖ ≤ r ^ m → IsPowMultipleOfAmax p C m (k l)

variable {g : L →+* R} {k : L →+* BmaxPlusWithCoefficients p C} {r : ℝ}

theorem gr_of (h : Hy g k r) (l : L) : IsExtensionLimit g k r (g l) (k l) := fun m =>
  ⟨l, by simpa using (pow_pos h.h0 m).le, by simpa using memPadicFiltration_zero m⟩

theorem gr_add {f f' : R} {y y' : BmaxPlusWithCoefficients p C} (a : IsExtensionLimit g k r f y) (b : IsExtensionLimit g k r f' y') :
    IsExtensionLimit g k r (f + f') (y + y') := fun m => by
  obtain ⟨l, hl, sl⟩ := a m
  obtain ⟨l', hl', sl'⟩ := b m
  refine ⟨l + l', ?_, ?_⟩
  · have e : f + f' - g (l + l') = (f - g l) + (f' - g l') := by rw [map_add]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl hl')
  · have e : y + y' - k (l + l') = (y - k l) + (y' - k l') := by rw [map_add]; ring
    rw [e]
    exact memPadicFiltration_add sl sl'

theorem gr_neg {f : R} {y : BmaxPlusWithCoefficients p C} (a : IsExtensionLimit g k r f y) : IsExtensionLimit g k r (-f) (-y) := fun m => by
  obtain ⟨l, hl, sl⟩ := a m
  refine ⟨-l, ?_, ?_⟩
  · have e : -f - g (-l) = -(f - g l) := by rw [map_neg]; ring
    rwa [e, norm_neg]
  · have e : -y - k (-l) = -(y - k l) := by rw [map_neg]; ring
    rw [e]
    exact memPadicFiltration_neg sl

theorem memPadicFiltration_of_isExtensionLimit (h : Hy g k r) {f : R} {y : BmaxPlusWithCoefficients p C} (a : IsExtensionLimit g k r f y) {m : ℕ} (hf : ‖f‖ ≤ r ^ m) :
    IsPowMultipleOfAmax p C m y := by
  obtain ⟨l, hl, sl⟩ := a m
  have e : g l = f - (f - g l) := by ring
  have hn : ‖g l‖ ≤ r ^ m := by
    rw [e]
    exact (norm_sub_le_max_of_ultrametric_ring _ _).trans (max_le hf hl)
  have := memPadicFiltration_add sl (h.hK l m hn)
  simpa using this

theorem gr_uniq (h : Hy g k r) {f : R} {y y' : BmaxPlusWithCoefficients p C} (a : IsExtensionLimit g k r f y) (b : IsExtensionLimit g k r f y') :
    y = y' := by
  have c := gr_add a (gr_neg b)
  refine sub_eq_zero.1 (padicFiltration_separated fun m => ?_)
  rw [sub_eq_add_neg]
  exact memPadicFiltration_of_isExtensionLimit h c (by simpa using (pow_pos h.h0 m).le)

theorem gr_ex (h : Hy g k r) {f : R} (hf : f ∈ closure (g.range : Set R)) :
    ∃ y, IsExtensionLimit g k r f y := by
  have hm : ∀ m : ℕ, ∃ l, ‖f - g l‖ ≤ r ^ m := fun m => by
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hf (r ^ m) (pow_pos h.h0 m)
    obtain ⟨l, rfl⟩ := RingHom.mem_range.1 hx
    exact ⟨l, by rw [← dist_eq_norm]; exact hd.le⟩
  choose l hl using hm
  obtain ⟨Y, hY⟩ := padicFiltration_complete (fun m => k (l m)) (fun m => by
    show IsPowMultipleOfAmax p C m (k (l (m + 1)) - k (l m))
    rw [← map_sub]
    refine h.hK _ _ ?_
    rw [map_sub]
    have e : g (l (m + 1)) - g (l m) = (f - g (l m)) - (f - g (l (m + 1))) := by ring
    rw [e]
    exact (norm_sub_le_max_of_ultrametric_ring _ _).trans (max_le (hl m)
      ((hl (m + 1)).trans (pow_le_pow_of_le_one h.h0.le h.h1.le (Nat.le_succ m)))))
  exact ⟨Y, fun m => ⟨l m, hl m, hY m⟩⟩

theorem exists_norm_mul_pow_le_one (h : Hy g k r) (f : R) : ∃ c : ℕ, ‖f‖ * r ^ c ≤ 1 := by
  have hp : 0 < ‖f‖ + 1 := by positivity
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hp) h.h1
  refine ⟨c, ?_⟩
  have h2 : (‖f‖ + 1) * r ^ c ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc.le hp.le
    rwa [mul_inv_cancel₀ hp.ne'] at this
  have h3 : 0 ≤ r ^ c := (pow_pos h.h0 c).le
  nlinarith

theorem mul_pow_add_le_one (h : Hy g k r) {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : x * r ^ c ≤ 1) (d : ℕ) :
    x * r ^ (c + d) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hx) hc
  exact pow_le_pow_of_le_one h.h0.le h.h1.le (Nat.le_add_right c d)

theorem gr_mul (h : Hy g k r) {f f' : R} {y y' : BmaxPlusWithCoefficients p C} (a : IsExtensionLimit g k r f y) (b : IsExtensionLimit g k r f' y') :
    IsExtensionLimit g k r (f * f') (y * y') := by
  obtain ⟨c1, u1⟩ := exists_pow_mul_memPadicFiltration y
  obtain ⟨c2, u2⟩ := exists_pow_mul_memPadicFiltration y'
  obtain ⟨c3, u3⟩ := exists_norm_mul_pow_le_one h f
  obtain ⟨c4, u4⟩ := exists_norm_mul_pow_le_one h f'
  obtain ⟨c, v1, v2, v3, v4⟩ : ∃ c : ℕ, IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * y) ∧
      IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * y') ∧ ‖f‖ * r ^ c ≤ 1 ∧ ‖f'‖ * r ^ c ≤ 1 := by
    refine ⟨c1 + c2 + c3 + c4, ?_, ?_, ?_, ?_⟩
    · have := memPadicFiltration_pow_add_mul u1 (c2 + c3 + c4); rwa [← add_assoc, ← add_assoc] at this
    · have := memPadicFiltration_pow_add_mul u2 (c1 + c3 + c4)
      rwa [show c2 + (c1 + c3 + c4) = c1 + c2 + c3 + c4 by ring] at this
    · have := mul_pow_add_le_one h (norm_nonneg f) u3 (c1 + c2 + c4)
      rwa [show c3 + (c1 + c2 + c4) = c1 + c2 + c3 + c4 by ring] at this
    · have := mul_pow_add_le_one h (norm_nonneg f') u4 (c1 + c2 + c3)
      rwa [show c4 + (c1 + c2 + c3) = c1 + c2 + c3 + c4 by ring] at this
  intro m
  obtain ⟨l, hl, sl⟩ := a (m + c)
  obtain ⟨l', hl', sl'⟩ := b (m + c)
  have rm : 0 ≤ r ^ m := (pow_pos h.h0 m).le
  have rc : 0 ≤ r ^ c := (pow_pos h.h0 c).le
  have rle1 : r ^ m ≤ 1 := pow_le_one₀ h.h0.le h.h1.le
  have rcle1 : r ^ c ≤ 1 := pow_le_one₀ h.h0.le h.h1.le
  refine ⟨l * l', ?_, ?_⟩
  · have e : f * f' - g (l * l') = f * (f' - g l') + (f - g l) * g l' := by rw [map_mul]; ring
    have hg : ‖g l'‖ * r ^ c ≤ 1 := by
      have e2 : g l' = f' - (f' - g l') := by ring
      have : ‖g l'‖ ≤ max ‖f'‖ (r ^ (m + c)) := by
        rw [e2]
        exact (norm_sub_le_max_of_ultrametric_ring _ _).trans (max_le_max le_rfl hl')
      rcases le_max_iff.1 this with h3 | h3
      · exact (mul_le_mul_of_nonneg_right h3 rc).trans v4
      · refine (mul_le_mul_of_nonneg_right h3 rc).trans ?_
        rw [pow_add]
        exact mul_le_one₀ (mul_le_one₀ rle1 rc rcle1) rc rcle1
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      calc ‖f‖ * ‖f' - g l'‖ ≤ ‖f‖ * r ^ (m + c) := mul_le_mul_of_nonneg_left hl' (norm_nonneg _)
        _ = r ^ m * (‖f‖ * r ^ c) := by rw [pow_add]; ring
        _ ≤ r ^ m := mul_le_of_le_one_right rm v3
    · refine (norm_mul_le _ _).trans ?_
      calc ‖f - g l‖ * ‖g l'‖ ≤ r ^ (m + c) * ‖g l'‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
        _ = r ^ m * (‖g l'‖ * r ^ c) := by rw [pow_add]; ring
        _ ≤ r ^ m := mul_le_of_le_one_right rm hg
  · have e : y * y' - k (l * l') = y * (y' - k l') + k l' * (y - k l) := by rw [map_mul]; ring
    have w : IsPowMultipleOfAmax p C 0 ((p : BmaxPlusWithCoefficients p C) ^ c * k l') := by
      have e2 : (p : BmaxPlusWithCoefficients p C) ^ c * k l' = (p : BmaxPlusWithCoefficients p C) ^ c * y' - (p : BmaxPlusWithCoefficients p C) ^ c * (y' - k l') := by
        ring
      rw [e2]
      exact memPadicFiltration_sub v2 (memPadicFiltration_pow_mul c (memPadicFiltration_mono (Nat.zero_le _) sl'))
    rw [e]
    exact memPadicFiltration_add (memPadicFiltration_mul v1 sl') (memPadicFiltration_mul w sl)

abbrev Cl (g : L →+* R) : Subring R := g.range.topologicalClosure

theorem mem_cl (f : Cl g) : (f : R) ∈ closure (g.range : Set R) := f.2

theorem of_mem (l : L) : g l ∈ Cl g :=
  Subring.le_topologicalClosure _ (RingHom.mem_range.2 ⟨l, rfl⟩)

def kap (h : Hy g k r) : Cl g →+* BmaxPlusWithCoefficients p C where
  toFun f := (gr_ex h (mem_cl f)).choose
  map_one' := gr_uniq h (gr_ex h (mem_cl (1 : Cl g))).choose_spec (by
    have := gr_of h 1
    rwa [map_one, map_one] at this)
  map_zero' := gr_uniq h (gr_ex h (mem_cl (0 : Cl g))).choose_spec (by
    have := gr_of h 0
    rwa [map_zero, map_zero] at this)
  map_mul' f f' := gr_uniq h (gr_ex h (mem_cl (f * f'))).choose_spec
    (gr_mul h (gr_ex h (mem_cl f)).choose_spec (gr_ex h (mem_cl f')).choose_spec)
  map_add' f f' := gr_uniq h (gr_ex h (mem_cl (f + f'))).choose_spec
    (gr_add (gr_ex h (mem_cl f)).choose_spec (gr_ex h (mem_cl f')).choose_spec)

theorem kap_spec (h : Hy g k r) (f : Cl g) : IsExtensionLimit g k r (f : R) (kap h f) :=
  (gr_ex h (mem_cl f)).choose_spec

theorem kap_eq (h : Hy g k r) {f : Cl g} {l : L} (e : (f : R) = g l) : kap h f = k l := by
  have := kap_spec h f
  rw [e] at this
  exact gr_uniq h this (gr_of h l)

theorem memPadicFiltration_limitExtension (h : Hy g k r) (f : Cl g) {m : ℕ} (hf : ‖(f : R)‖ ≤ r ^ m) :
    IsPowMultipleOfAmax p C m (kap h f) := memPadicFiltration_of_isExtensionLimit h (kap_spec h f) hf

end KappaGraphExtension
end
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
noncomputable section
namespace KappaLocalization
open PadicHodge KappaDigitEstimate KappaGraphExtension

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]
  {al : Fl p →+* F} {A : AnnulusRings p F} {j : Ainf p →+* A.B}
  (C : Type) [CommRing C] [Algebra ℤ_[p] C]

variable (p) in
abbrev Lc : Type := Localization.Away (p : Ainf p)

theorem unit_g (hb : IsBase al A j) : IsUnit ((A.a1.comp j) (p : Ainf p)) := by
  have e : (A.a1.comp j) (p : Ainf p) = A.a1 (A.π : A.B) := by rw [pi_eq hb]; simp
  rw [e]
  exact A.π.isUnit.map A.a1

def gL (hb : IsBase al A j) : Lc p →+* A.B1 := IsLocalization.Away.lift (p : Ainf p) (unit_g hb)

theorem gL_alg (hb : IsBase al A j) (a : Ainf p) :
    gL hb (algebraMap _ _ a) = A.a1 (j a) := IsLocalization.Away.lift_eq _ _ a

theorem unit_p : IsUnit (p : BmaxPlusWithCoefficients p C) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p C) (p : AmaxWithCoefficients p C)
  simpa using this

theorem unit_k : IsUnit (((rB p C).comp (iR p C)) (p : Ainf p)) := by
  simpa using unit_p (p := p) C

def kL : Lc p →+* BmaxPlusWithCoefficients p C := IsLocalization.Away.lift (p : Ainf p) (unit_k C)

theorem localizationLift_algebraMap₂ (a : Ainf p) : kL C (algebraMap _ _ a) = rB p C (iR p C a) :=
  IsLocalization.Away.lift_eq _ _ a

theorem hy (hI : A.HasIndexTheory) (hb : IsBase al A j) (ht : IsTilt al) :
    Hy (gL hb) (kL (p := p) C) (A.ρ ^ p) where
  h0 := rpos A
  h1 := rlt A
  hK l m hl := by
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : Ainf p)) l
    simp only at h
    have e1 : gL hb l * A.a1 (A.π : A.B) ^ n = A.a1 (j a) := by
      have := congrArg (gL hb) h
      rw [map_mul, gL_alg, gL_alg] at this
      rw [← this]
      simp [pi_eq hb]
    have e2 : ‖A.a1 (j a)‖ ≤ (A.ρ ^ p) ^ (m + n) := by
      rw [← e1, hI.s1.mul, norm_uniformizer_pow_eq_radius_pow, pow_add]
      exact mul_le_mul_of_nonneg_right hl (pow_pos (rpos A) n).le
    obtain ⟨z, hz⟩ := key C hb ht e2
    have e3 : kL C l * (p : BmaxPlusWithCoefficients p C) ^ n = rB p C (iR p C a) := by
      have := congrArg (kL (p := p) C) h
      rw [map_mul, localizationLift_algebraMap₂, localizationLift_algebraMap₂] at this
      rw [← this]
      simp
    refine ⟨z, ?_⟩
    refine ((unit_p (p := p) C).pow n).mul_right_cancel ?_
    rw [e3, hz, pow_add]
    ring

theorem g_pi (hb : IsBase al A j) : A.a1 (A.π : A.B) = gL hb (p : Lc p) := by
  rw [map_natCast, pi_eq hb, map_natCast]

theorem g_inv (hb : IsBase al A j) : A.a1 ((A.π⁻¹ : A.Bˣ) : A.B) =
    gL hb (IsLocalization.Away.invSelf (p : Ainf p)) := by
  have h1 : A.a1 (A.π : A.B) * gL hb (IsLocalization.Away.invSelf (p : Ainf p)) = 1 := by
    rw [← map_one (gL hb), ← IsLocalization.Away.mul_invSelf (p : Ainf p), map_mul, gL_alg]
    simp [pi_eq hb]
  have h2 : A.a1 (A.π : A.B) * A.a1 ((A.π⁻¹ : A.Bˣ) : A.B) = 1 := by
    rw [← map_mul]; simp
  exact (A.π.isUnit.map A.a1).mul_left_cancel (h2.trans h1.symm)

theorem restriction_teichmuller_eq_lift (hb : IsBase al A j) (x : Fl p) : A.a1 (A.tm (al x)) =
    gL hb (algebraMap _ _ (PadicHodge.tm x)) := by
  rw [gL_alg, hb.tm]

def mkK (hI : A.HasIndexTheory) (hb : IsBase al A j) (ht : IsTilt al) : Kappa al A C (p : C) where
  P := Cl (gL hb)
  cl := Subring.isClosed_topologicalClosure _
  κ := kap (hy C hI hb ht)
  mπ := by rw [g_pi hb]; exact of_mem _
  mπ' := by rw [g_inv hb]; exact of_mem _
  mt x := by rw [restriction_teichmuller_eq_lift hb]; exact of_mem _
  κπ := by
    refine (kap_eq (hy C hI hb ht) (g_pi hb)).trans ?_
    simp
  κt x := (kap_eq (hy C hI hb ht) (restriction_teichmuller_eq_lift hb x)).trans (localizationLift_algebraMap₂ C _)
  cont m := ⟨(A.ρ ^ p) ^ m, pow_pos (rpos A) m, fun f hf => memPadicFiltration_limitExtension _ f hf.le⟩

end KappaLocalization

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tKap (h1 : T.AnnulusIndexTheory p F) : T.TKap p F :=
  fun _ A _ C _ _ ht hb _ => ⟨KappaLocalization.mkK C (h1 A) hb ht⟩

end
end PhiModuleTheory.C
end
section

open scoped BigOperators Polynomial

namespace PhiModuleTheory.C
noncomputable section
namespace KappaRootExtension
open PadicHodge PadicFiltrationLimits RootAdjunctionHom IotaRootExtension

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] {A A' : AnnulusRings p F} {m : ℕ}
  {al : Fl p →+* F} {D : Type} [CommRing D] [Algebra ℤ_[p] D] {w w' : D}

theorem smB_mul_rB {n : ℕ} {y : BmaxPlusWithCoefficients p D} (r : AinfWithCoefficients p D) (h : IsPowMultipleOfAmax p D n y) :
    IsPowMultipleOfAmax p D n (y * rB p D r) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z * aM p D r, ?_⟩
  simp only [map_mul, rB, RingHom.comp_apply]
  ring

theorem memPadicFiltration_sum {n : ℕ} {I : Type} (s : Finset I) (f : I → BmaxPlusWithCoefficients p D)
    (h : ∀ i ∈ s, IsPowMultipleOfAmax p D n (f i)) : IsPowMultipleOfAmax p D n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IsPowMultipleOfAmax p D n) (fun _ _ => memPadicFiltration_add) (memPadicFiltration_zero n) h

variable (E : RootExtensionData A A' m) (K : Kappa al A D w)

def b1 : K.P →+* A'.B1 := E.β1.comp K.P.subtype

def PolynomialEvalToAnnulusRing : K.P[X] →+* A'.B1 := Polynomial.eval₂RingHom (b1 E K) (A'.a1 A'.π)

def ExtendedCoefficientSubring : Subring A'.B1 := (PolynomialEvalToAnnulusRing E K).range

def bc : K.P →+* ExtendedCoefficientSubring E K := (PolynomialEvalToAnnulusRing E K).rangeRestrict.comp Polynomial.C

def tc : ExtendedCoefficientSubring E K := (PolynomialEvalToAnnulusRing E K).rangeRestrict Polynomial.X

def cc : K.P := ⟨_, K.mπ⟩

theorem coe_domainUniformizer : ((tc E K : ExtendedCoefficientSubring E K) : A'.B1) = A'.a1 A'.π := by
  show PolynomialEvalToAnnulusRing E K Polynomial.X = _
  simp [PolynomialEvalToAnnulusRing]

theorem coe_domainBaseChange (x : K.P) : ((bc E K x : ExtendedCoefficientSubring E K) : A'.B1) = E.β1 x := by
  show PolynomialEvalToAnnulusRing E K (Polynomial.C x) = _
  simp [PolynomialEvalToAnnulusRing, b1]

theorem ev_eq : Polynomial.eval₂RingHom (bc E K) (tc E K) = (PolynomialEvalToAnnulusRing E K).rangeRestrict := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl

theorem pi_pow : A'.a1 A'.π ^ m = E.β1 (A.a1 A.π) := by
  rw [← map_pow, ← E.π, E.a1]

theorem domainUniformizer_pow : tc E K ^ m = bc E K (cc K) := by
  apply Subtype.ext
  have e1 : ((tc E K ^ m : ExtendedCoefficientSubring E K) : A'.B1) = A'.a1 A'.π ^ m := by
    simp [coe_domainUniformizer]
  have e2 : ((bc E K (cc K) : ExtendedCoefficientSubring E K) : A'.B1) = E.β1 (A.a1 A.π) := coe_domainBaseChange E K _
  rw [e1, e2, pi_pow]

theorem coe_sum (b : Fin m → K.P) : ((∑ j, bc E K (b j) * tc E K ^ (j : ℕ) : ExtendedCoefficientSubring E K) : A'.B1) =
    ∑ j, E.β1 (b j) * A'.a1 A'.π ^ (j : ℕ) := by
  simp [coe_domainBaseChange, coe_domainUniformizer]

theorem inj_c (b : Fin m → K.P) (h : ∑ j, bc E K (b j) * tc E K ^ (j : ℕ) = 0) : b = 0 := by
  have h1 := congrArg (Subtype.val) h
  rw [coe_sum] at h1
  have h2 : (fun j => (b j : A.B1)) = 0 :=
    E.bij1.1 (h1.trans (by simp))
  funext j
  exact Subtype.ext (congrFun h2 j)

theorem mem_c {y : A'.B1} (h : y ∈ ExtendedCoefficientSubring E K) : ∃ b : Fin m → K.P,
    y = ∑ j, E.β1 (b j) * A'.a1 A'.π ^ (j : ℕ) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨q, b, rfl⟩ := red (cc K) E.hm f
  refine ⟨b, ?_⟩
  have e : PolynomialEvalToAnnulusRing E K (Polynomial.X ^ m - Polynomial.C (cc K)) = 0 := by
    simp only [PolynomialEvalToAnnulusRing, b1, cc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply, Subring.subtype_apply]
    exact sub_eq_zero.2 (pi_pow E)
  rw [map_add, map_mul, e, zero_mul, zero_add]
  exact ev_sum _ _ _

theorem c_mem (b : Fin m → K.P) : ∑ j, E.β1 (b j) * A'.a1 A'.π ^ (j : ℕ) ∈ ExtendedCoefficientSubring E K :=
  ⟨∑ j : Fin m, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ), ev_sum _ _ _⟩

theorem closed_c : IsClosed (ExtendedCoefficientSubring E K : Set A'.B1) := by
  refine closure_subset_iff_isClosed.1 fun x hx => ?_
  obtain ⟨b, hb⟩ := E.bij1.2 x
  have hb' : ∑ j, E.β1 (b j) * A'.a1 A'.π ^ (j : ℕ) = x := hb
  have hm : ∀ i, b i ∈ K.P := fun i => by
    have : b i ∈ closure (K.P : Set A.B1) := by
      refine Metric.mem_closure_iff.2 fun ε e0 => ?_
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (ε * (A'.ρ ^ p) ^ m)
        (mul_pos e0 (rp A' m))
      obtain ⟨c, rfl⟩ := mem_c E K hy
      refine ⟨c i, (c i).2, ?_⟩
      have h1 := co_one E (fun j => b j - (c j : A.B1)) i
      have h2 : ∑ j, E.β1 (b j - (c j : A.B1)) * A'.a1 A'.π ^ (j : ℕ) =
          x - ∑ j, E.β1 (c j) * A'.a1 A'.π ^ (j : ℕ) := by
        rw [← hb', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]; ring
      rw [h2] at h1
      rw [dist_eq_norm] at hd ⊢
      exact lt_of_mul_lt_mul_right (h1.trans_lt hd) (rp A' m).le
    rwa [K.cl.closure_eq] at this
  have := c_mem E K (fun i => ⟨b i, hm i⟩)
  rw [← hb']
  exact this

theorem inv_eq : A'.a1 ((A'.π⁻¹ : A'.Bˣ) : A'.B) =
    E.β1 (A.a1 ((A.π⁻¹ : A.Bˣ) : A.B)) * A'.a1 A'.π ^ (m - 1) := by
  have h1 : A'.a1 (A'.π : A'.B) * (E.β1 (A.a1 ((A.π⁻¹ : A.Bˣ) : A.B)) * A'.a1 A'.π ^ (m - 1)) = 1 := by
    have e : A'.a1 (A'.π : A'.B) * A'.a1 A'.π ^ (m - 1) = E.β1 (A.a1 A.π) := by
      rw [← pi_pow E, ← pow_succ', Nat.sub_add_cancel E.hm]
    rw [mul_left_comm, e, ← map_mul, ← map_mul]
    simp
  have h2 : A'.a1 (A'.π : A'.B) * A'.a1 ((A'.π⁻¹ : A'.Bˣ) : A'.B) = 1 := by
    rw [← map_mul]; simp
  exact (A'.π.isUnit.map A'.a1).mul_left_cancel (h2.trans h1.symm)

include E K in
theorem nonempty_kappa_rootExtension (hw : w' ^ m = w) : Nonempty (Kappa al A' D w') := by
  obtain ⟨h', hh⟩ := ext_hom (bc E K) (tc E K) (cc K) E.hm (domainUniformizer_pow E K) (by
      rw [ev_eq]; exact (PolynomialEvalToAnnulusRing E K).rangeRestrict_surjective) (inj_c E K) K.κ
    (rB p D (aR p D w')) (by rw [← map_pow, ← map_pow, hw]; exact K.κπ.symm)
  have hC : ∀ x, h' (bc E K x) = K.κ x := fun x => by simpa using hh (Polynomial.C x)
  have hX : h' (tc E K) = rB p D (aR p D w') := by simpa using hh Polynomial.X
  have hs : ∀ b : Fin m → K.P, h' (∑ j, bc E K (b j) * tc E K ^ (j : ℕ)) =
      ∑ j, K.κ (b j) * rB p D (aR p D w') ^ (j : ℕ) := fun b => by
    have := hh (∑ j : Fin m, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ))
    rwa [ev_sum, ev_sum] at this
  have mt : ∀ x, A'.a1 (A'.tm (al x)) = ((bc E K ⟨_, K.mt x⟩ : ExtendedCoefficientSubring E K) : A'.B1) := fun x => by
    rw [coe_domainBaseChange, ← E.tm, E.a1]
  have mtc : ∀ x, A'.a1 (A'.tm (al x)) ∈ ExtendedCoefficientSubring E K := fun x => by
    rw [mt]; exact Subtype.prop _
  have mπ : A'.a1 A'.π ∈ ExtendedCoefficientSubring E K := ⟨Polynomial.X, by simp [PolynomialEvalToAnnulusRing]⟩
  have mπ' : A'.a1 ((A'.π⁻¹ : A'.Bˣ) : A'.B) ∈ ExtendedCoefficientSubring E K := by
    refine ⟨Polynomial.C ⟨_, K.mπ'⟩ * Polynomial.X ^ (m - 1), ?_⟩
    rw [inv_eq E]
    simp [PolynomialEvalToAnnulusRing, b1]
  refine ⟨{ P := ExtendedCoefficientSubring E K, cl := closed_c E K, κ := h', mπ := mπ, mπ' := mπ', mt := mtc,
            κπ := ?_, κt := fun x => ?_, cont := fun n => ?_ }⟩
  · have e : (⟨_, mπ⟩ : ExtendedCoefficientSubring E K) = tc E K := Subtype.ext (coe_domainUniformizer E K).symm
    rw [e, hX]
  · have e : (⟨_, mtc x⟩ : ExtendedCoefficientSubring E K) = bc E K ⟨_, K.mt x⟩ := Subtype.ext (mt x)
    rw [e, hC, K.κt]
  · obtain ⟨ε, e0, he⟩ := K.cont n
    refine ⟨ε * (A'.ρ ^ p) ^ m, mul_pos e0 (rp A' m), fun f hf => ?_⟩
    obtain ⟨b, hb⟩ := mem_c E K f.2
    have e : f = ∑ j, bc E K (b j) * tc E K ^ (j : ℕ) := Subtype.ext (by rw [coe_sum, hb])
    rw [e, hs]
    refine memPadicFiltration_sum _ _ fun j _ => ?_
    rw [← map_pow]
    refine smB_mul_rB _ (he _ ?_)
    have h1 := co_one E (fun j => (b j : A.B1)) j
    rw [← hb] at h1
    exact lt_of_mul_lt_mul_right (h1.trans_lt hf) (rp A' m).le

end KappaRootExtension

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem coordinateExtension_holds : T.CoordinateExtension p F := fun _ _ _ _ E _ _ _ _ _ hw =>
  ⟨fun ⟨K⟩ => KappaRootExtension.nonempty_kappa_rootExtension E K hw, fun ι hι => IotaRootExtension.exists_isDeRhamEmbedding_extension E hw ι hι⟩

end
end PhiModuleTheory.C
end
