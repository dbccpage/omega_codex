import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.ForMathlib.Compatibility.MemLp

open NumberField
open scoped Pointwise

noncomputable section
namespace LocalLanglandsTheory
namespace WeilAux

section Galois
variable (k L : Type) [Field k] [Field L] [Algebra k L]

theorem coe_smul (σ : Gal(L/k)) (x : 𝓞 L) : ((σ • x : 𝓞 L) : L) = σ (x : L) := rfl

theorem smulComm : SMulCommClass Gal(L/k) (𝓞 k) (𝓞 L) := ⟨fun σ a x => by
  apply RingOfIntegers.ext
  rw [Algebra.smul_def, Algebra.smul_def]
  change σ (algebraMap k L a * x) = algebraMap k L a * σ x
  rw [map_mul, AlgEquiv.commutes]⟩

variable [IsGalois k L]

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 L) Gal(L/k) := ⟨fun x hx => by
  have h : (x : L) ∈ (⊥ : IntermediateField k L) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]
    intro σ
    exact congrArg (fun y : 𝓞 L => (y : L)) (hx σ)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 h
  have hi : IsIntegral ℤ a := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap k L).injective, ha]
    exact x.isIntegral_coe
  exact ⟨⟨a, hi⟩, RingOfIntegers.ext ha⟩⟩

theorem contSMul [TopologicalSpace (𝓞 L)] [DiscreteTopology (𝓞 L)] : ContinuousSMul Gal(L/k) (𝓞 L) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := k) (x : L) using 2
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg (fun y : 𝓞 L => (y : L)) h, fun h => RingOfIntegers.ext h⟩

theorem exists_smul (P Q : Ideal (𝓞 L)) [P.IsPrime] [Q.IsPrime] (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ σ : Gal(L/k), Q = σ • P := by
  let : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := smulComm k L
  have := invariant k L
  have := contSMul k L
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

theorem exists_frob (v : Ideal (𝓞 k)) [v.IsMaximal] [Finite (𝓞 k ⧸ v)] (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver v] :
    ∃ σ : Gal(L/k), ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 k ⧸ v) ∈ P := by
  let : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have := smulComm k L
  have := invariant k L
  have := contSMul k L
  let := Ideal.Quotient.field v
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 k ⧸ v)
  have : Algebra.IsIntegral (𝓞 k ⧸ v) (𝓞 L ⧸ P) := inferInstance
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/k)) v P
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 k ⧸ v) (𝓞 L ⧸ P))
  refine ⟨σ, fun x => ?_⟩
  have := congrArg (fun f => f (Ideal.Quotient.mk P x)) hσ
  rw [← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card]
  exact this
end Galois

open scoped Matrix.Norms.Operator in
theorem no_small (n : ℕ) : ∃ U ∈ nhds (1 : Mat n), ∀ A : Mat n, (∀ k : ℕ, A ^ 2 ^ k ∈ U) → A = 1 := by
  refine ⟨Metric.closedBall 1 (1 / 2), Metric.closedBall_mem_nhds _ (by norm_num), fun A hA => ?_⟩
  have step : ∀ B : Mat n, ‖B - 1‖ ≤ 1 / 2 → ‖B - 1‖ ≤ 2 / 3 * ‖B ^ 2 - 1‖ := by
    intro B hB
    have e : (2 : ℂ) • (B - 1) = (B ^ 2 - 1) - (B - 1) * (B - 1) := by
      rw [two_smul]; noncomm_ring
    have h1 := norm_sub_le (B ^ 2 - 1) ((B - 1) * (B - 1))
    have h2 := norm_mul_le (B - 1) (B - 1)
    rw [← e, norm_smul, Complex.norm_ofNat] at h1
    nlinarith [norm_nonneg (B - 1)]
  have hb : ∀ k, ‖A ^ 2 ^ k - 1‖ ≤ 1 / 2 := fun k => by simpa [dist_eq_norm] using hA k
  have main : ∀ k, ‖A - 1‖ ≤ (2 / 3) ^ k * ‖A ^ 2 ^ k - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [pow_succ, pow_succ 2, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (step _ (hb k)) (by positivity)
  have lim : Filter.Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k * (1 / 2)) Filter.atTop (nhds (0 * (1 / 2))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  have : ‖A - 1‖ ≤ 0 * (1 / 2) := ge_of_tendsto' lim fun k =>
    (main k).trans (mul_le_mul_of_nonneg_left (hb k) (by positivity))
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

variable {P : Ideal (𝓞 Qb)} {q : ℕ} {σ τ : GQ} {m n : ℤ}

theorem deg_iff : Deg P q σ n ↔ ∃ a b : ℕ, n = (a : ℤ) - b ∧
    ∀ x : 𝓞 Qb, Ideal.Quotient.mk P (σ • x) ^ q ^ b = Ideal.Quotient.mk P x ^ q ^ a := by
  simp only [Deg, ← map_pow, Ideal.Quotient.eq]

theorem deg_one : Deg P q 1 0 := ⟨0, 0, by simp, fun x => by simp⟩

theorem deg_mul (h : Deg P q σ m) (h' : Deg P q τ n) : Deg P q (σ * τ) (m + n) := by
  rw [deg_iff] at *
  obtain ⟨a, b, rfl, h⟩ := h
  obtain ⟨a', b', rfl, h'⟩ := h'
  refine ⟨a' + a, b + b', by push_cast; ring, fun x => ?_⟩
  rw [mul_smul, pow_add, pow_mul, h, ← pow_mul, mul_comm, pow_mul, h', pow_add, pow_mul]

theorem deg_inv (h : Deg P q σ m) : Deg P q σ⁻¹ (-m) := by
  rw [deg_iff] at *
  obtain ⟨a, b, rfl, h⟩ := h
  exact ⟨b, a, by ring, fun x => by rw [← h, smul_inv_smul]⟩

theorem deg_zpow (h : Deg P q σ 1) (m : ℤ) : Deg P q (σ ^ m) m := by
  induction m using Int.induction_on with
  | zero => simpa using deg_one
  | succ i ih => rw [zpow_add_one]; exact deg_mul ih h
  | pred i ih => rw [zpow_sub_one]; exact deg_mul ih (deg_inv h)

theorem deg_pow (h : Deg P q σ 0) (k : ℕ) : Deg P q (σ ^ k) 0 := by
  induction k with
  | zero => simpa using deg_one
  | succ i ih => rw [pow_succ]; simpa using deg_mul ih h

theorem deg_of_pow {f : ℕ} (h : Deg P (q ^ f) σ m) : Deg P q σ (f * m) := by
  obtain ⟨a, b, rfl, h⟩ := h
  exact ⟨f * a, f * b, by push_cast; ring, fun x => by rw [pow_mul, pow_mul]; exact h x⟩

theorem deg_conj (g : GQ) (h : Deg (P.comap (MulSemiringAction.toRingHom GQ (𝓞 Qb) g)) q σ m) : Deg P q (g * σ * g⁻¹) m := by
  obtain ⟨a, b, rfl, h⟩ := h
  refine ⟨a, b, rfl, fun x => ?_⟩
  have := h (g⁻¹ • x)
  simpa [Ideal.mem_comap, mul_smul, smul_sub, smul_pow'] using this

theorem galoisQ : IsGalois ℚ Qb := by
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  infer_instance

theorem galoisK (K : Type) [Field K] [NumberField K] [Algebra K Qb] : IsGalois K Qb := by
  have := galoisQ
  exact IsGalois.tower_top_of_isGalois ℚ K Qb

theorem int_mem_iff {R : Type} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤) {p : ℕ} (hp : p.Prime) (h : (p : R) ∈ P) (n : ℤ) :
    (n : R) ∈ P ↔ (p : ℤ) ∣ n := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  have : Ideal.span {(p : ℤ)} = P.comap (Int.castRingHom R) := by
    refine hm.eq_of_le (Ideal.comap_ne_top _ hP) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using h
  rw [← Ideal.mem_span_singleton, this, Ideal.mem_comap]
  simp

theorem exists_prime (P : Ideal (𝓞 Qb)) [P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 Qb) ∈ P := by
  have hm : (P.comap (algebraMap ℤ (𝓞 Qb))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have hne : P.comap (algebraMap ℤ (𝓞 Qb)) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (P.comap (algebraMap ℤ (𝓞 Qb)))).principal
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hne (by rw [hg]; simp)
  have hp : Prime g := (Ideal.span_singleton_prime hg0).1 (by have := hm.isPrime; rw [hg] at this; exact this)
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hp, ?_⟩
  have : (g.natAbs : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 Qb)) := by
    rw [hg]; exact Ideal.mem_span_singleton.2 (Int.dvd_natAbs.2 dvd_rfl)
  rw [Ideal.mem_comap, map_natCast] at this
  exact this

theorem conj_of_prime (P Q : Ideal (𝓞 Qb)) [hP : P.IsMaximal] [hQ : Q.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 Qb) ∈ P) (h' : (p : 𝓞 Qb) ∈ Q) :
    ∃ σ : GQ, Q = σ • P := by
  have := galoisQ
  refine exists_smul ℚ Qb P Q ?_
  ext a
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm n, Ideal.mem_comap, Ideal.mem_comap, map_intCast,
    int_mem_iff P hP.ne_top hp h, int_mem_iff Q hQ.ne_top hp h']

theorem absNorm_eq {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ f : ℕ, Ideal.absNorm v.asIdeal = p ^ f := by
  have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)
  rw [Ideal.absNorm_span_natCast] at this
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 this
  exact ⟨f, hf⟩

end WeilAux
end LocalLanglandsTheory
