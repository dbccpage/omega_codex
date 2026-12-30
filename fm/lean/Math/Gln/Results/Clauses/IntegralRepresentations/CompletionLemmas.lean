import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep.CompletionLemmas
open NumberField IsDedekindDomain Polynomial Filter
open scoped ComplexConjugate

def placeOf (p : Nat.Primes) : Place ℚ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

theorem asIdeal_placeOf (p : Nat.Primes) : (placeOf p).asIdeal = Ideal.span {(p.1 : 𝓞 ℚ)} := by
  show Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm (Ideal.span {(p.1 : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem liesOver_placeOf (p : Nat.Primes) : LiesOver (placeOf p) p.1 := by
  rw [LiesOver, asIdeal_placeOf]
  exact Ideal.mem_span_singleton_self _

theorem norm_placeOf (p : Nat.Primes) : norm (placeOf p) = p.1 := by
  rw [norm, asIdeal_placeOf, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem cardFactors_norm_placeOf (p : Nat.Primes) : ArithmeticFunction.cardFactors (norm (placeOf p)) = 1 := by
  rw [norm_placeOf, ArithmeticFunction.cardFactors_apply_prime p.2]

theorem tendsto_placeOf : Tendsto placeOf cofinite cofinite := (Equiv.injective _).tendsto_cofinite

theorem norm_place_pos {K : Type} [Field K] [NumberField K] (v : Place K) : 0 < norm v :=
  Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

def scaledRoots (P : ℕ → ℂ[X]) (w q : ℕ) : Multiset ℂ := (P q).roots.map fun z => z / (((q : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)

theorem rpow_half_eq (q w : ℕ) : (q : ℝ) ^ ((w : ℝ) / 2) = Real.sqrt q ^ w := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  ring

theorem prod_scaledRoots (P : ℕ → ℂ[X]) (w : ℕ) {q : ℕ} (hq : 0 < q) (hP : (P q).Monic) :
    ((scaledRoots P w q).map fun z => X - C ((Real.sqrt q : ℂ) ^ w * z)).prod = P q := by
  have h : (Real.sqrt q : ℂ) ^ w ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hq)).ne')
  simp only [scaledRoots, Multiset.map_map, Function.comp_def, rpow_half_eq, Complex.ofReal_pow, mul_div_cancel₀ _ h]
  exact ((IsAlgClosed.splits (P q)).eq_prod_roots_of_monic hP).symm

theorem coeff_mem_of_map {E : Subfield ℂ} {Q : E[X]} {P : ℂ[X]} (h : Q.map E.subtype = P) (i : ℕ) : P.coeff i ∈ E := by
  rw [← h, coeff_map]
  exact (Q.coeff i).2

open scoped Matrix.Norms.L2Operator in
theorem norm_root_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) : ∀ z ∈ U.1.charpoly.roots, ‖z‖ = 1 := fun _ hz =>
  spectrum.norm_eq_one_of_unitary U.2 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))

theorem exists_hom_of_index {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} (h : H.index = 1) :
    ∃ j : G →ₜ* H, ∀ g, (j g).1 = g :=
  ⟨⟨(MonoidHom.id G).codRestrict H fun g => Subgroup.index_eq_one.1 h ▸ Subgroup.mem_top g, continuous_id.subtype_mk _⟩, fun _ => rfl⟩

theorem apply_eq_of_conj {G A : Type*} [Group G] [TopologicalSpace G] {_ : Monoid A} {_ : TopologicalSpace A} {H : Subgroup G}
    (f : H →ₜ* A) (hA : ∀ a b : A, a * b = b * a) (h : H.index = 1) {u x : H} {g θ : G} {n : ℕ} (hx : x.1 = θ)
    (hu : u.1 = g⁻¹ * θ ^ n * g) (hn : n = 1) : f x = f u := by
  obtain ⟨j, hj⟩ := exists_hom_of_index h
  have e : u = (j g)⁻¹ * x * j g := Subtype.ext (by simp [hu, hj, hx, hn])
  rw [e, map_mul, hA, ← map_mul, mul_inv_cancel_left]

theorem normal_ideleClass {K : Type} [Field K] [NumberField K] (V : Subgroup (IdeleClassGroup (𝓞 K) K)) : V.Normal :=
  ⟨fun n hn g => (mul_inv_cancel_comm g n).symm ▸ hn⟩

theorem ideleClass_quotient_comm {K : Type} [Field K] [NumberField K] (V : Subgroup (IdeleClassGroup (𝓞 K) K))
    (a b : IdeleClassGroup (𝓞 K) K ⧸ V) : haveI := normal_ideleClass V; a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact congrArg QuotientGroup.mk (mul_comm a b)

theorem exists_finiteProduct (m : Multiset (Nat.Primes × ℂ × ℤ)) (hm : ∀ e ∈ m, ‖e.2.1‖ ≤ 1) : ∃ R : FiniteProduct,
    (∀ e ∈ R.num + R.den, ‖e.2‖ ≤ 1) ∧ ∀ s : ℂ, R.eval s = (m.map fun e => (1 - e.2.1 * (e.1 : ℂ) ^ (-s)) ^ e.2.2).prod := by
  refine ⟨⟨m.bind fun e => .replicate e.2.2.toNat (e.1, e.2.1), m.bind fun e => .replicate (-e.2.2).toNat (e.1, e.2.1)⟩, ?_, fun s => ?_⟩
  · simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.mem_replicate]
    rintro _ (⟨e, he, -, rfl⟩ | ⟨e, he, -, rfl⟩) <;> exact hm e he
  · have h (z : ℂ) (n : ℤ) : z ^ n.toNat / z ^ (-n).toNat = z ^ n := by
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
    simp only [FiniteProduct.eval, Multiset.map_bind, Multiset.prod_bind, Multiset.map_replicate, Multiset.prod_replicate,
      ← Multiset.prod_map_div, h]

theorem hasProd_factorOf (β : Nat.Primes → Multiset ℂ) (s L : ℂ)
    (h : HasProd (fun p : Nat.Primes => ((β p).map fun z => (1 - z * (p : ℂ) ^ (-s))⁻¹).prod) L) :
    HasProd (fun p : Nat.Primes => factorOf (β p) p s) L := by
  simpa only [factorOf, Multiset.prod_map_inv] using h

theorem norm_coeComplex (z : ℂ) : ‖Quaternion.coeComplex z‖ = ‖z‖ := by
  rw [← mul_self_inj (norm_nonneg _) (norm_nonneg _), ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  simp [sq]

theorem div_norm_ne_zero (u : ℂˣ) : u.1 / (‖u.1‖ : ℂ) ≠ 0 := by simp

def weilTrace (A B : Multiset ℝ) (C : Multiset (ℝ × ℕ)) (u : ℂ) : ℂ :=
  ((A + B).map fun β : ℝ => Complex.exp (β * Real.log (‖u‖ ^ 2) * .I)).sum +
    (C.map fun e => Complex.exp (e.1 * Real.log (‖u‖ ^ 2) * .I) * (2 * ((u / ‖u‖) ^ e.2).re)).sum

def IsWeilPair (f : ℂˣ → ℂ) (μ : Multiset ℂ) : Prop :=
  ∃ A B C, (∀ e ∈ C, 0 < e.2) ∧ μ = weilShifts A B C ∧ ∀ u : ℂˣ, f u = weilTrace A B C u

namespace IsWeilPair
variable {f g : ℂˣ → ℂ} {μ ν : Multiset ℂ}

theorem empty : IsWeilPair (fun _ => 0) 0 := ⟨0, 0, 0, by simp, by simp [weilShifts], by simp [weilTrace]⟩

theorem single_A (β : ℝ) (h : ∀ u : ℂˣ, f u = Complex.exp (β * Real.log (‖u.1‖ ^ 2) * .I)) : IsWeilPair f {-(β : ℂ) * .I} :=
  ⟨{β}, 0, 0, by simp, by simp [weilShifts], by simp [weilTrace, h]⟩

theorem single_B (β : ℝ) (h : ∀ u : ℂˣ, f u = Complex.exp (β * Real.log (‖u.1‖ ^ 2) * .I)) : IsWeilPair f {1 - (β : ℂ) * .I} :=
  ⟨0, {β}, 0, by simp, by simp [weilShifts], by simp [weilTrace, h]⟩

theorem single_C (β : ℝ) {n : ℕ} (hn : 0 < n)
    (h : ∀ u : ℂˣ, f u = Complex.exp (β * Real.log (‖u.1‖ ^ 2) * .I) * (2 * ((u.1 / ‖u.1‖) ^ n).re)) :
    IsWeilPair f {(n : ℂ) / 2 - β * .I, (n : ℂ) / 2 + 1 - β * .I} :=
  ⟨0, 0, {(β, n)}, by simpa using hn, by simp [weilShifts], by simp [weilTrace, h]⟩

theorem add (hf : IsWeilPair f μ) (hg : IsWeilPair g ν) : IsWeilPair (fun u => f u + g u) (μ + ν) := by
  obtain ⟨A, B, C, hC, rfl, hf⟩ := hf
  obtain ⟨A', B', C', hC', rfl, hg⟩ := hg
  refine ⟨A + A', B + B', C + C', fun e he => (Multiset.mem_add.1 he).elim (hC e) (hC' e), ?_, fun u => ?_⟩
  · simp only [weilShifts, Multiset.map_add, Multiset.add_bind]
    abel
  · simp only [hf, hg, weilTrace, Multiset.map_add, Multiset.sum_add]
    ring

theorem hasTypes (hf : IsWeilPair f μ) {N w : ℕ} (h : Fin N → ℕ) (hw : ∀ i, h i ≤ w)
    (hh : ∀ u : ℂˣ, (‖u.1‖ : ℂ) ^ w * f u = ∑ i, u.1 ^ h i * conj u.1 ^ (w - h i)) :
    ∃ A B C, μ = weilShifts A B C ∧ HasTypes A B C N w := by
  obtain ⟨A, B, C, hC, hμ, hf⟩ := hf
  refine ⟨A, B, C, hμ, hC, h, hw, fun u hu => ?_⟩
  have e := hh (Units.mk0 u hu)
  rwa [hf] at e

end IsWeilPair

end MainClauses.IntegralRep.CompletionLemmas
