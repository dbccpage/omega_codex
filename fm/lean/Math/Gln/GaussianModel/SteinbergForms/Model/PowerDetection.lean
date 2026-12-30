import Gln.GaussianModel.SteinbergForms.Model.LevelPrimes
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.LocalGlobalCubes
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace SteinbergForms
open NumberField GaussianFoundations.Ideles Filter
open scoped nonZeroDivisors

namespace Powers
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {l : 𝓞 K}

theorem norm_le_iff {v : Place K} {x y : K} :
    ‖algebraMap K (v.adicCompletion K) x‖ ≤ ‖algebraMap K (v.adicCompletion K) y‖ ↔ v.valuation K x ≤ v.valuation K y := by
  rw [Valued.toNormedField.norm_le_iff, ← v.valuedAdicCompletion_eq_valuation', ← v.valuedAdicCompletion_eq_valuation']; rfl

theorem exists_ideal (z : p ≠ 0) {b : 𝓞 K} (b0 : b ≠ 0) (l0 : l ≠ 0)
    (h : ∀ v : Place K, l ∉ v.asIdeal → ∃ x : v.adicCompletion K, ‖x ^ p‖ = ‖algebraMap K (v.adicCompletion K) b‖) :
    ∃ I J : Ideal (𝓞 K), .span {b} = J ^ p * I ∧ I ∣ .span {l} ^ p := by
  obtain ⟨I, ⟨J, e⟩, max⟩ := (wellFounded_gt (α := Ideal (𝓞 K))).has_min {I | ∃ J : Ideal (𝓞 K), .span {b} = J ^ p * I} ⟨_, 1, by rw [one_pow, one_mul]⟩
  have I0 : I ≠ 0 := by rintro rfl; simp [b0] at e
  have J0 : J ≠ 0 := by rintro rfl; rw [zero_pow z] at e; simp [b0] at e
  refine ⟨I, J, e, (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le I0).2 fun P r => ?_⟩
  have fin {I : Ideal (𝓞 K)} (h : I ≠ 0) := FiniteMultiplicity.of_prime_left r h
  have lt : multiplicity P I < p := (fin I0).multiplicity_lt_iff_not_dvd.2 fun ⟨I', k⟩ => max I' ⟨J * P, by rw [e, k]; ring⟩
    (Ideal.dvdNotUnit_iff_lt.1 ⟨right_ne_zero_of_mul (k ▸ I0), P ^ p, by simpa [z] using r.not_isUnit, k.trans (mul_comm ..)⟩)
  rw [(fin I0).emultiplicity_eq_multiplicity]
  by_cases m : l ∈ P
  · exact le_emultiplicity_of_pow_dvd (pow_dvd_pow_of_dvd_of_le (Ideal.dvd_span_singleton.2 m) lt.le)
  let v : Place K := ⟨P, Ideal.isPrime_of_prime r, r.ne_zero⟩
  obtain ⟨x, q⟩ := h v m
  have q : Valued.v x ^ p = v.valuation K b := (map_pow ..).symm.trans <|
    ((Valued.toNormedField.norm_le_iff.1 q.le).antisymm (Valued.toNormedField.norm_le_iff.1 q.ge)).trans (v.valuedAdicCompletion_eq_valuation' _)
  rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity b0] at q
  have d : p ∣ multiplicity P (.span {b}) := Int.ofNat_dvd.1 (dvd_neg.1 ⟨(Valued.v x).log, by simpa using congrArg WithZero.log q.symm⟩)
  rw [e, multiplicity_mul r (fin (mul_ne_zero (pow_ne_zero _ J0) I0)), (fin J0).multiplicity_pow r, Nat.dvd_add_right (Dvd.intro _ rfl)] at d
  simp [Nat.eq_zero_of_dvd_of_lt d lt]

theorem exists_finite (z : p ≠ 0) (l0 : l ≠ 0) : ∃ s : Set K, s.Finite ∧ ∀ b : K, b ≠ 0 →
    (∀ v : Place K, l ∉ v.asIdeal → ∃ x : v.adicCompletion K, ‖x ^ p‖ = ‖algebraMap K (v.adicCompletion K) b‖) → ∃ c ≠ 0, c ^ p * b ∈ s := by
  choose R r using ClassGroup.mk0_surjective (R := 𝓞 K)
  let D := {I : Ideal (𝓞 K) // I ∣ .span {l} ^ p}
  have : Fintype D := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (pow_ne_zero _ (by simpa))
  let H := (powMonoidHom (α := (𝓞 K)ˣ) p).range
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ z
  let gen := Function.invFun fun b : 𝓞 K => Ideal.span {b}
  refine ⟨_, Set.finite_range fun t : ClassGroup (𝓞 K) × D × ((𝓞 K)ˣ ⧸ H) => ((gen ((R t.1).1 ^ p * t.2.1.1) * t.2.2.out.1 : 𝓞 K) : K), fun b b0 h => ?_⟩
  obtain ⟨a, d, d0, q⟩ : ∃ (a : 𝓞 K) (d : K), d ≠ 0 ∧ d ^ p * b = a := by
    obtain ⟨a, d, m, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    have : algebraMap _ K d ≠ 0 := by simpa using m
    exact ⟨d ^ p * a, algebraMap _ K d, this, by rw [pow_succ, mul_assoc, mul_div_cancel₀ _ this]; simp⟩
  have a0 : a ≠ 0 := by rintro rfl; simp [d0, b0] at q
  obtain ⟨I, J, e, dvd⟩ := exists_ideal z a0 l0 fun v m => let ⟨x, e⟩ := h v m
    ⟨algebraMap K _ d * x, by rw [← q, mul_pow, norm_mul, e, map_mul, norm_mul, map_pow]⟩
  have J0 : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero (by rintro rfl; rw [zero_pow z] at e; simp [a0] at e)
  obtain ⟨x, y, x0, y0, k⟩ := ClassGroup.mk0_eq_mk0_iff.1 (r (.mk0 ⟨J, J0⟩))
  generalize ClassGroup.mk0 ⟨J, J0⟩ = C at k
  have k : Ideal.span {y ^ p * a} = .span {x ^ p} * ((R C).1 ^ p * I) := by
    simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, e, ← mul_assoc, ← mul_pow, k]
  obtain ⟨c, s⟩ := Ideal.span_singleton_le_span_singleton.1 (k.trans_le Ideal.mul_le_left)
  rw [s, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_right_inj (pow_ne_zero _ x0)] at k
  obtain ⟨u, g⟩ : Associated (gen ((R C).1 ^ p * I)) c := Ideal.span_singleton_eq_span_singleton.1
    ((Function.invFun_eq (f := fun b : 𝓞 K => Ideal.span {b}) ⟨c, k⟩).trans k.symm)
  obtain ⟨⟨_, w, rfl⟩, o⟩ := QuotientGroup.mk_out_eq_mul H u
  have : (x : K) ≠ 0 := by simpa
  refine ⟨w.1 * y * d / x, by simp [x0, y0, d0], (C, ⟨I, dvd⟩, u), ?_⟩
  have s := congrArg (algebraMap _ K) s
  simp only [o, Units.val_mul, ← mul_assoc, g, powMonoidHom_apply, Units.val_pow_eq_pow_val, map_mul, map_pow, RingOfIntegers.coe_eq_algebraMap] at s q this ⊢
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ this)]
  linear_combination -(algebraMap _ K w.1) ^ p * (s + algebraMap _ K y ^ p * q)

end Powers

variable [Base]

theorem exists_detectsPowers : ∃ q, 1 < q ∧ q.Coprime ℓ ∧ DetectsPowers q := by
  classical
  have prime : ℓ.Prime := Fact.out
  choose s fin h using fun p : n.primeFactors => Powers.exists_finite (Nat.pos_of_mem_primeFactors p.2).ne' (l := (ℓ : 𝓞 F)) (by simpa using prime.ne_zero)
  have (p : n.primeFactors) (b : F) : ∃ q : ℕ, q.Coprime ℓ ∧
      ((∀ v : Place F, (q : 𝓞 F) ∈ v.asIdeal → ∃ x : v.adicCompletion F, x ^ p.1 = algebraMap F _ b) → ∃ c, c ^ p.1 = b) := by
    by_contra! h
    refine (SteinbergRankThree.exists_pow_of_local (Nat.prime_of_mem_primeFactors p.2) ?_).elim (h 1 (by simp)).2
    filter_upwards [(Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)}) (by simpa using prime.ne_zero)).eventually_cofinite_notMem] with v m
    have e (q : ℕ) : (q : 𝓞 F) ∈ v.asIdeal ↔ ringChar (𝓞 F ⧸ v.asIdeal) ∣ q := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    exact (h _ ((CharP.prime_ringChar _).coprime_iff_not_dvd.2 fun d => m (Ideal.dvd_span_singleton.2 ((e _).2 d)))).1 v ((e _).2 dvd_rfl)
  choose Q co test using this
  obtain ⟨q, c, d⟩ : ∃ q : ℕ, q.Coprime ℓ ∧ ∀ p, ∀ b ∈ s p, Q p b ∣ q := ⟨∏ p, ∏ b ∈ (fin p).toFinset, Q p b, .prod_left fun _ _ => .prod_left fun _ _ => co ..,
    fun p b m => (Finset.dvd_prod_of_mem _ ((fin p).mem_toFinset.2 m)).trans (Finset.dvd_prod_of_mem (fun p => ∏ b ∈ (fin p).toFinset, Q p b) (Finset.mem_univ p))⟩
  have pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact prime.ne_one (by simpa using c))
  refine ⟨q * (ℓ + 1), by nlinarith [prime.pos], c.mul_left (by simp), fun p m b a k => ?_⟩
  obtain rfl | b0 := eq_or_ne b 0
  · exact ⟨0, zero_pow (Nat.pos_of_mem_primeFactors m).ne'⟩
  obtain ⟨c, c0, mem⟩ := h ⟨p, m⟩ b b0 a
  obtain ⟨x, e⟩ := test ⟨p, m⟩ (c ^ p * b) fun v i =>
    let ⟨x, e⟩ := k v (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast ((d _ _ mem).mul_right _)) i)
    ⟨algebraMap F _ c * x, by rw [mul_pow, e, map_mul, map_pow]⟩
  exact ⟨x / c, by rw [div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ c0)]⟩

theorem detectsPowers : DetectsPowers addrLevel := by unfold addrLevel; exact exists_addrLevel.choose_spec.2.2 exists_detectsPowers

end SteinbergForms
