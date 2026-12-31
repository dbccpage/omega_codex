import Gln.Results.AllFields.DeRham.PeriodSheafDefs
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.RationalCover

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime]

namespace Kernel

theorem eq_zero_of_prime_pow_mul_eq_zero₂ (c : PerfectTestObject p) (j : ℕ) (y : c.A) (h : (p : c.A) ^ j * y = 0) : y = 0 := by
  induction j with
  | zero => rwa [pow_zero, one_mul] at h
  | succ j ih => exact ih ((Cover.valuative c).tf _ (by rw [← h]; ring))

theorem reduced (c : PerfectTestObject p) (a : c.A) (h : ∀ q : PrimeSpectrum c.A, (p : c.A) ∉ q.asIdeal → a ∈ q.asIdeal) : a = 0 := by
  obtain ⟨N, hN⟩ : IsNilpotent ((p : c.A) * a) := nilpotent_iff_mem_prime.2 fun J hJ => by
    by_cases hp : (p : c.A) ∈ J
    · exact J.mul_mem_right _ hp
    · exact J.mul_mem_left _ (h ⟨J, hJ⟩ hp)
  rw [mul_pow] at hN
  replace hN := eq_zero_of_prime_pow_mul_eq_zero₂ c N _ hN
  refine Zariski.eq_zero_of_dvd (basic c).tz.cpl fun m => ?_
  obtain ⟨e, he, h1, z, hz⟩ := (Cover.valuative c).td a ((p : c.A) ^ m) m dvd_rfl
  have h2 : (p : c.A) ^ (m * (N + 1)) * (1 - e) = 0 := by
    rw [← he.one_sub.pow_succ_eq N, pow_mul, ← mul_pow, mul_comm, hz, mul_pow, pow_succ a, hN, zero_mul, zero_mul]
  rwa [← sub_eq_zero.1 (eq_zero_of_prime_pow_mul_eq_zero₂ c _ _ h2), one_mul] at h1

variable {X : Scheme.{0}} {T T' : Set X} {c : PerfectTestObject p} {x : Spec (.of c.A) ⟶ X} {𝔞 𝔟 : Ideal c.A}

variable (T x 𝔞) in
def Zeros : Prop := ∀ q : PrimeSpectrum c.A, x q ∈ T ↔ 𝔞 ≤ q.asIdeal

variable (x) in
theorem exists_zeros (h : IsClosed T) : ∃ 𝔞, Zeros T x 𝔞 := by
  obtain ⟨𝔞, e⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := c.A) (x ⁻¹' T)).1 (h.preimage x.continuous)
  exact ⟨𝔞, fun q => Set.ext_iff.1 e q⟩

theorem Zeros.union (h : Zeros T x 𝔞) (h' : Zeros T' x 𝔟) : Zeros (T ∪ T') x (𝔞 * 𝔟) := fun q =>
  (or_congr (h q) (h' q)).trans q.isPrime.mul_le.symm

theorem Zeros.inter (h : Zeros T x 𝔞) (h' : Zeros T' x 𝔟) : Zeros (T ∩ T') x (𝔞 ⊔ 𝔟) := fun q =>
  (and_congr (h q) (h' q)).trans sup_le_iff.symm

theorem Zeros.in_iff (h : Zeros T x 𝔞) {d : PerfectTestObject p} (u : c ⟶ d) : GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom u.g) ≫ x) ↔ 𝔞 ≤ RingHom.ker u.g := by
  have e (q : PrimeSpectrum d.A) : (Spec.map (CommRingCat.ofHom u.g) ≫ x) q ∈ T ↔ 𝔞 ≤ q.asIdeal.comap u.g :=
    (iff_of_eq (congrArg (· ∈ T) (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom u.g)) x q))).trans (h (PrimeSpectrum.comap u.g q))
  exact ⟨fun k a ha => reduced d _ fun q hq => (e q).1 (k q hq) ha, fun k q _ => (e q).2 (k.trans (Ideal.ker_le_comap _))⟩

variable (c) in
def tm (k n : ℕ) : c.T →* AA c k n := (AA.mk c k n).toMonoidHom.comp (WittVector.teichmuller p)

variable {k n : ℕ}

theorem lift_one_sub_idempotent {ε : c.T} (h : IsIdempotentElem ε) : tm c k n (1 - ε) = 1 - tm c k n ε :=
  (congrArg (AA.mk c k n) (Pf.teichmuller_one_sub_idempotent c.toPf h)).trans ((map_sub _ _ _).trans (congrArg (· - tm c k n ε) (map_one _)))

theorem Zeros.vanishesOver_iff_exists_idempotent (h : Zeros T x 𝔞) (y : AA c k n) :
    VanishesOver T x y ↔ ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧ tm c k n ε * y = y := by
  constructor
  · intro hy
    obtain ⟨c', a, surj, hk, -, hε⟩ := exists_closed c 𝔞
    obtain ⟨w, rfl⟩ : ∃ w, AA.mk c k n w = y := Ideal.Quotient.mk_surjective y
    obtain ⟨ε, e1, e2, e3⟩ := ker_closed a 𝔞 surj hε k n w (Ideal.Quotient.eq_zero_iff_mem.1 (hy c' a ((h.in_iff a).2 hk)))
    have e4 : AA.mk c k n ((1 - WittVector.teichmuller p ε) * w) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 e3
    rw [map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero] at e4
    exact ⟨ε, e1, e2, e4.symm⟩
  · rintro ⟨ε, e1, ⟨j, e2⟩, e3⟩ d u hu
    have e4 := Zariski.map_complementIdempotents u ((h.in_iff u).1 hu) (f := 1 - ε) ⟨e1.one_sub, j, by rwa [(basic c).sh_one_sub ε e1, sub_sub_cancel]⟩
    rw [map_sub, map_one, sub_eq_self] at e4
    have e5 : AA.map u k n (tm c k n ε) = 0 := by
      refine (AA.map_mk u k n _).trans ?_
      rw [WittVector.map_teichmuller, e4, WittVector.teichmuller_zero, map_zero]
    rw [← e3, map_mul, e5, zero_mul]

theorem union (h : Zeros T x 𝔞) (h' : Zeros T' x 𝔟) {y : AA c k n} (d : VanishesOver T x y) (d' : VanishesOver T' x y) : VanishesOver (T ∪ T') x y := by
  obtain ⟨ε, e1, ⟨j, e2⟩, e3⟩ := (h.vanishesOver_iff_exists_idempotent y).1 d
  obtain ⟨η, f1, ⟨i, f2⟩, f3⟩ := (h'.vanishesOver_iff_exists_idempotent y).1 d'
  refine ((h.union h').vanishesOver_iff_exists_idempotent y).2 ⟨ε * η, e1.mul f1, ⟨j + i, ?_⟩, by rw [map_mul, mul_assoc, f3, e3]⟩
  rw [map_mul, pow_add, mul_mul_mul_comm]
  exact Ideal.mul_mem_mul e2 f2

theorem inter (h : Zeros T x 𝔞) (h' : Zeros T' x 𝔟) {y : AA c k n} (d : VanishesOver (T ∩ T') x y) :
    ∃ a b : AA c k n, VanishesOver T x a ∧ VanishesOver T' x b ∧ y = a + b := by
  obtain ⟨ε, e1, ⟨j, e2⟩, e3⟩ := ((h.inter h').vanishesOver_iff_exists_idempotent y).1 d
  obtain ⟨a, ha, b, hb, e4⟩ := Submodule.mem_sup.1 e2
  obtain ⟨e, he, ⟨z, hz⟩, w, hw⟩ := (Cover.valuative c).td a ((p : c.A) ^ (j + 1)) (j + 1) dvd_rfl
  obtain ⟨η, ⟨f1, rfl⟩, -⟩ := (basic c).idem e he
  refine ⟨tm c k n (1 - η) * y, tm c k n (η * ε) * y, (h.vanishesOver_iff_exists_idempotent _).2 ⟨1 - η, f1.one_sub, ⟨j + 1, ?_⟩, ?_⟩,
    (h'.vanishesOver_iff_exists_idempotent _).2 ⟨η * ε, f1.mul e1, ⟨j, ?_⟩, ?_⟩, ?_⟩
  · rw [(basic c).sh_one_sub η f1, mul_comm, hw]
    exact 𝔞.mul_mem_right _ ha
  · rw [← mul_assoc, ← map_mul, f1.one_sub.eq]
  · have s : c.sh ε * c.sh ε = c.sh ε := (e1.map c.sh).eq
    have e5 : (p : c.A) ^ j * c.sh (η * ε) * (1 + p * -z) = c.sh η * c.sh ε * b := by
      rw [map_mul]
      linear_combination (c.sh η * c.sh ε) * hz - (c.sh η * c.sh ε) * e4 - (c.sh ε * a) * he.eq - ((p : c.A) ^ j * c.sh η) * s
    rw [← 𝔟.mul_unit_mem_iff_mem ((Cover.valuative c).jac (-z)), e5]
    exact 𝔟.mul_mem_left _ hb
  · rw [← mul_assoc, ← map_mul, (f1.mul e1).eq]
  · rw [lift_one_sub_idempotent f1, map_mul, mul_assoc, e3]
    ring

end Kernel

open Kernel in
theorem kernel (p : ℕ) [Fact p.Prime] : St_Kernel p where
  reduced := reduced
  arrow hT c x := by
    obtain ⟨𝔞, h⟩ := exists_zeros x hT
    obtain ⟨c', a, surj, hk, hu, -⟩ := exists_closed c 𝔞
    refine ⟨c', a, (h.in_iff a).2 hk, fun k n y => ?_, fun d b hb => hu d b ((h.in_iff b).1 hb)⟩
    obtain ⟨w, rfl⟩ : ∃ w, AA.mk c' k n w = y := Ideal.Quotient.mk_surjective y
    obtain ⟨v, rfl⟩ := WittVector.map_surjective _ surj w
    exact ⟨_, AA.map_mk a k n v⟩
  empty c x k n y h := by
    obtain ⟨w, rfl⟩ : ∃ w, AA.mk c k n w = y := Ideal.Quotient.mk_surjective y
    have e : RingHom.ker c.θ = ⊤ := top_unique fun v _ => reduced c _ fun q hq => (h q hq).elim
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left ?_)
    rw [e, Ideal.top_pow]
    trivial
  union hT hT' _ x _ _ _ := union (exists_zeros x hT).choose_spec (exists_zeros x hT').choose_spec
  inter hT hT' _ x _ _ _ := inter (exists_zeros x hT).choose_spec (exists_zeros x hT').choose_spec

end MainClauses.ArithmeticGeometry.Mixed.Dr
