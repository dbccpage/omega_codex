import Gln.Reciprocity.FontaineMazur.Traces.Purity.Lattice
import Gln.Reciprocity.FontaineMazur.Traces.Purity.Slope
import Gln.Reciprocity.FontaineMazur.Traces.Purity.WeilNumbers
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Main
import Gln.Reciprocity.FontaineMazur.Traces.Growth.Main
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor

noncomputable section

open Finset Filter Topology NumberField FontaineMazurTheory.Character

namespace FontaineMazurTheory.Traces.Purity

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  {E : IntermediateField ℚ (PadicAlgCl ℓ)} {t : Gal(Ω/ℚ) → PadicAlgCl ℓ} {bad : Finset ℕ} {κ : ℚ}

structure HasExponent (E : IntermediateField ℚ (PadicAlgCl ℓ)) (t : Gal(Ω/ℚ) → PadicAlgCl ℓ) (κ : ℚ) : Prop where
  nonneg : 0 ≤ κ
  bound : ∀ᶠ bad in atTop, ∀ {p φ}, IsGoodFrobenius bad p φ → (∀ j : ℕ, t (φ ^ j) ∈ E) ∧
    ∀ α ∈ eigenvalues t φ, IsIntegral ℤ α ∧ ∀ σ : PadicAlgCl ℓ →+* ℂ, ‖σ α‖ ≤ (p : ℝ) ^ (κ : ℝ)
  dense : 0 < κ → ∀ bad, Dense {φ | ∃ p, IsGoodFrobenius bad p φ ∧
    ∃ α ∈ eigenvalues t φ, ∃ σ : PadicAlgCl ℓ →+* ℂ, (p : ℝ) ^ (κ : ℝ) ≤ ‖σ α‖}

open Real in
theorem dense_goodFrobenius_of_few_primes_removed {s : Set ℕ} {C : ℕ}
    (few : ∀ᶠ y : ℝ in atTop, ({p ∈ s | p ≤ exp y}.ncard : ℝ) ≤ y ^ C) (bad : Finset ℕ) :
    Dense {φ : Gal(Ω/ℚ) | ∃ p ∉ s, IsGoodFrobenius bad p φ} := by
  refine fun g => mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨a, δ, density, mem⟩ := Primes.exists_hasDensity_conj_mem (fun _ => Primes.isFrobenius_frob Ω) hU
  obtain ⟨y, few, many, slow, far⟩ := (few.and <| (tendsto_exp_atTop.eventually
    (density.eventually_le_card one_half_lt_one one_half_lt_one)).and <|
    ((tendsto_id.atTop_mul_const one_half_pos).eventually (Deficiency.Spectrum.eventually_mul_pow_lt_exp (2 ^ C) C)).and <|
    (eventually_all_finset bad).2 fun p _ => tendsto_exp_atTop.eventually_gt_atTop (2 * p)).exists
  rw [id, ← mul_pow, show 2 * (y * (1 / 2)) = y by ring, exp_mul] at slow
  have lt := Nat.cast_lt.1 ((few.trans_lt slow).trans_le many)
  rw [← Set.ncard_coe_finset] at lt
  obtain ⟨p, hp, outside⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard lt
    ((Set.finite_Iic ⌊exp y⌋₊).subset fun p hp => Nat.le_floor hp.2)
  simp only [mem_coe, Primes.between, mem_filter, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (exp_nonneg y)] at hp
  obtain ⟨prime, τ, hτ⟩ := mem p hp.2
  exact ⟨_, hτ, p, fun h => outside ⟨h, hp.1.1.2⟩, prime, fun h => by linarith [far p h, hp.1.1.1],
    (Primes.isFrobenius_frob Ω prime).conj τ⟩

variable [FiniteDimensional ℚ E]

variable (E) in
theorem exists_padicPart : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : F →+* ℚ_[ℓ]),
    ∀ x, algebraMap _ (PadicAlgCl ℓ) x ∈ E ↔ x ∈ Set.range ι := by
  let F := E.toSubfield.comap (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  let f : F →+* E := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).restrict F E fun _ => id
  exact ⟨F, inferInstance, { to_finiteDimensional := .of_injective f.toRatAlgHom.toLinearMap f.injective },
    F.subtype, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩⟩

theorem IsLattice.exists_hasExponent_of_not_dvd (h : IsLattice (inertiaOutside Ω bad) t) (U : UPlus)
    (moderate : Moderate E fun p => t (Primes.frob Ω p)) {n : ℕ} (rank : t 1 = n) (prime : ¬ℓ ∣ n) :
    ∃ κ, HasExponent E t κ := by
  have ⟨r, ρ, continuous, le, eq⟩ := h
  obtain rfl : r = n := by simpa [eq] using rank
  obtain ⟨first, sub⟩ := bad.exists_nat_subset_range
  have unramified : Galois.UnramifiedFrom first ρ.ker := fun p prime large 𝔓 max mem =>
    (inertia_le_inertiaOutside (fun h => large.not_gt (mem_range.1 (sub h))) prime max mem).trans le
  let R := Galois.toRep U continuous unramified prime
  obtain ⟨F, _, _, ι, part⟩ := exists_padicPart E
  let j := (algebraMap _ (PadicAlgCl ℓ)).comp ι
  have trace (p i) : t (Primes.frob Ω p ^ i) = algebraMap ℚ_[ℓ] _ (R.trace p i) := eq _
  obtain ⟨G, same, -⟩ := Rep.IntegralTraces.exists_growth (R := R) (ι := ι) <| by
    refine Exists.imp (fun _ => And.imp_right fun small ε pos => (small ε pos).mono fun p small prime out => ?_) moderate
    have small : IsSmallInteger E _ _ := small prime out
    beta_reduce at small
    rw [← pow_one (Primes.frob Ω p), trace] at small
    obtain ⟨a, ha⟩ := exists_integer_eq j 
      (((part _).1 small.mem).imp fun _ => congrArg (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) small.isIntegral
    refine ⟨a, (algebraMap _ (PadicAlgCl ℓ)).injective ha.symm, (canonicalEmbedding.norm_le_iff _ _).2 fun e => ?_⟩
    obtain ⟨σ, rfl⟩ := exists_complexEmbedding j e
    exact (ha ▸ small).norm_le σ
  have good {p} {φ : Gal(Ω/ℚ)} (hφ : IsGoodFrobenius (bad ∪ range R.first) p φ) : R.Good p :=
    ⟨hφ.prime, not_lt.1 fun h => hφ.good (mem_union_right _ (mem_range.2 h))⟩
  have value {p φ} (hφ : IsGoodFrobenius (bad ∪ range R.first) p φ) (i : ℕ) :
      t (φ ^ i) = j ((G.companion p ^ i).trace : 𝓞 F) := by
    rw [RingHom.comp_apply, ← same, (G.companion_spec (good hφ)).2.2, ← trace]
    replace hφ := hφ.anti subset_union_left
    obtain ⟨γ, σ, mem, rfl⟩ := (isGoodFrobenius_frob Ω hφ.prime hφ.good).exists_eq hφ
    rw [← h.isTrace.conj γ trivial (Primes.frob Ω p ^ i), ← inv_mul_mul_pow]
    exact h.apply_eq (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ mem]; rfl)
  have roots {p φ} (hφ : IsGoodFrobenius (bad ∪ range R.first) p φ) (σ : PadicAlgCl ℓ →+* ℂ) :
      (eigenvalues t φ).map σ = univ.val.map fun i => G.eigenvalue p (σ.comp j, i) :=
    Linear.eq_of_powerSums fun i => by
      have := G.map_trace p i (σ.comp j)
      rw [RingHom.comp_apply, ← value hφ, h.isTrace.apply_pow trivial, map_multiset_sum] at this
      simpa only [Multiset.map_map, Function.comp, map_pow, sum_eq_multiset_sum] using this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ, G.κ = κ :=
    G.κ_nonneg.eq_or_lt.elim (fun h => ⟨0, by simp [← h]⟩) fun h => (G.rational_and_attained h).1
  refine ⟨κ, Rat.cast_nonneg.1 (hκ ▸ G.κ_nonneg), ?_, fun pos bad' => ?_⟩
  · filter_upwards [eventually_ge_atTop (bad ∪ range R.first)] with bad' le p φ hφ
    replace hφ := hφ.anti le
    refine ⟨fun i => value hφ i ▸ (part _).2 ⟨_, rfl⟩, fun α mem => ?_⟩
    have conjugate (σ : PadicAlgCl ℓ →+* ℂ) : IsIntegral ℤ (σ α) ∧ ‖σ α‖ ≤ (p : ℝ) ^ (κ : ℝ) := by
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (roots hφ σ ▸ Multiset.mem_map_of_mem σ mem)
      rw [← hi, ← hκ]
      exact ⟨G.isIntegral_eigenvalue _ _, (G.rootsLE_iff (good hφ)).1 (G.rootsLE (good hφ)) _⟩
    obtain ⟨σ⟩ := nonempty_complexEmbedding ℓ
    exact ⟨(isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 (conjugate σ).1, fun σ => (conjugate σ).2⟩
  obtain ⟨C, few⟩ := (G.rational_and_attained (hκ ▸ Rat.cast_pos.2 pos)).2
  refine (dense_goodFrobenius_of_few_primes_removed (s := {p | R.Good p ∧ ∀ a, ‖G.eigenvalue p a‖ < (p : ℝ) ^ G.κ}) (C := C)
    (few.mono fun y h => by convert h using 5; exact and_right_comm.trans and_assoc)
    (bad' ∪ (bad ∪ range R.first))).mono ?_
  refine fun φ ⟨p, out, hφ⟩ => ⟨p, hφ.anti subset_union_left, ?_⟩
  replace hφ := hφ.anti subset_union_right
  obtain ⟨⟨e, i⟩, large⟩ := not_forall.1 fun h => out ⟨good hφ, h⟩
  obtain ⟨σ, rfl⟩ := exists_complexEmbedding j e
  obtain ⟨α, mem, hα⟩ := Multiset.mem_map.1 (roots hφ σ ▸ Multiset.mem_map_of_mem _ (mem_univ_val i) :
    G.eigenvalue p (σ.comp j, i) ∈ (eigenvalues t φ).map σ)
  exact ⟨α, mem, σ, by rwa [hα, ← hκ, ← not_lt]⟩

theorem IsLattice.exists_hasExponent (h : IsLattice (inertiaOutside Ω bad) t) (U : UPlus)
    (moderate : Moderate E fun p => t (Primes.frob Ω p)) : ∃ κ, HasExponent E t κ := by
  obtain ⟨n, rank, -⟩ := h.isTrace.exists_rank
  by_cases dvd : ℓ ∣ n
  swap
  · exact h.exists_hasExponent_of_not_dvd U moderate rank dvd
  obtain ⟨κ, nonneg, bound, dense⟩ := h.add_one.exists_hasExponent_of_not_dvd (E := E) (n := n + 1) U
    (moderate.imp 2 0 <| .of_forall fun p _ B one small => ⟨add_mem small.1 (one_mem _), small.2.add isIntegral_one,
      fun σ => by grw [Pi.add_apply, map_add, norm_add_le, small.3]; simp; linarith⟩)
    (by simp [rank]) fun h => hℓ.out.not_dvd_one ((Nat.dvd_add_right dvd).1 h)
  have cons (g) : eigenvalues (t + 1) g = 1 ::ₘ eigenvalues t g :=
    eigenvalues_eq fun i => by simp [h.isTrace.apply_pow trivial, add_comm]
  simp only [cons, Multiset.mem_cons] at bound dense
  refine ⟨κ, nonneg, bound.mono fun _ h _ _ hφ => ⟨fun j => ?_, fun α mem => (h hφ).2 α (.inr mem)⟩,
    fun pos bad => (dense pos bad).mono ?_⟩
  · simpa using sub_mem ((h hφ).1 j) (one_mem _)
  · refine fun φ ⟨p, hφ, α, mem, σ, le⟩ => ⟨p, hφ, α, mem.resolve_left ?_, σ, le⟩
    rintro rfl
    exact le.not_gt (by simpa using Real.one_lt_rpow (mod_cast hφ.prime.one_lt) (Rat.cast_pos.2 pos))

variable {I : Type} [Fintype I] {α : I → Gal(Ω/ℚ) → PadicAlgCl ℓ} (sum : ∀ g j, t (g ^ j) = ∑ i, α i g ^ j)
include sum

theorem eigenvalues_eq_map (g) : eigenvalues t g = univ.val.map (α · g) :=
  eigenvalues_eq fun j => by rw [sum, Multiset.map_map]; rfl

theorem HasExponent.bound_family (h : HasExponent E t κ) : ∀ᶠ bad in atTop, ∀ {p φ}, IsGoodFrobenius bad p φ →
    (∀ j : ℕ, ∑ i, α i φ ^ j ∈ E) ∧ (∀ i, IsIntegral ℤ (α i φ)) ∧
      ∀ i (σ : PadicAlgCl ℓ →+* ℂ), ‖σ (α i φ)‖ ≤ (p : ℝ) ^ (κ : ℝ) :=
  h.bound.mono fun _ h _ _ hφ => by simpa [sum, eigenvalues_eq_map sum, forall_and] using h hφ

theorem HasExponent.exists_not_lt [Nonempty I] (h : HasExponent E t κ) (ne : ∀ i g, α i g ≠ 0) {s : I → _}
    (slope : ∀ i, IsEigenvalue (α i) (s i)) {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} (tate : IsTate χ) {X : Type}
    (x : X → _) : ∃ i, ¬s i ∘ x < (κ : ℝ) • logSize χ ∘ x := by
  classical
  by_contra! below
  obtain ⟨a, ha⟩ := exists_mul_den_eq h.nonneg
  obtain ⟨U, isOpen, nonempty, n, hn, root⟩ := exists_open_of_conjugation E Ω
  have inverse : IsEigenvalue (⇑χ)⁻¹ (-logSize χ) := by
    convert isEigenvalue_character (invMonoidHom.comp χ)
      (tate.isArithmetic.continuous.inv₀ fun g => ((Group.isUnit g).map χ).ne_zero) using 1
    · rfl
    · ext; simp [logSize]
  choose V hV dense avoid using fun S : {S : Finset I // S.Nonempty} =>
    ((IsEigenvalue.prod (fun i => ((slope i).pow κ.den).mul (inverse.pow a)) S).pow n).dense (x := x) <| by
      refine lt_of_eq_of_lt ?_ (nsmul_neg (sum_neg (fun i _ => nsmul_neg (sub_neg.2 (below i)) κ.den_ne_zero) S.2) hn)
      ext
      simp only [Function.comp, Pi.smul_apply, Finset.sum_apply]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      simp [← ha]; ring
  obtain ⟨bad, bound, ell⟩ := ((h.bound_family sum).and (eventually_ge_atTop {ℓ})).exists
  have attained : Dense {φ | ∃ p, IsGoodFrobenius bad p φ ∧
      ∃ (i : I) (σ : PadicAlgCl ℓ →+* ℂ), (p : ℝ) ^ (κ : ℝ) ≤ ‖σ (α i φ)‖} := by
    obtain rfl | pos := h.nonneg.eq_or_lt
    · refine (dense_goodFrobenius Ω bad).mono ?_
      exact fun φ ⟨p, hφ⟩ => ⟨p, hφ, Classical.arbitrary _, by
        simpa using exists_one_le_norm ((bound hφ).2.1 _) (ne _ _)⟩
    · simpa [eigenvalues_eq_map sum] using h.dense pos bad
  obtain ⟨φ, ⟨p, hφ, i, σ, large⟩, memU, memV⟩ := attained.exists_mem_open
    (isOpen.inter (isOpen_iInter_of_finite hV))
    ((dense_iInter_of_isOpen hV dense).inter_open_nonempty U isOpen nonempty)
  obtain ⟨mem, integral, le⟩ := bound hφ
  obtain ⟨S, hS⟩ : ∃ S : Finset I, ∀ i, i ∈ S ↔ HasModulus ((p : ℝ) ^ (κ : ℝ)) (α i φ) :=
    ⟨_, fun _ => mem_filter_univ _⟩
  have power : ((p : ℝ) ^ (κ : ℝ)) ^ κ.den = (p ^ a : ℕ) := by simp [← Real.rpow_mul_natCast p.cast_nonneg, ha]
  refine avoid ⟨S, i, (hS i).2 (hasModulus_of_le (integral i) (by have := hφ.prime.pos; positivity)
    κ.den_ne_zero power (le i) large)⟩ φ (Set.mem_iInter.1 memV _) (Eq.trans ?_ <|
    root φ memU (N := a * #S) hφ.prime hφ.isFrobenius _
      (pow_mem (prod_mem_of_sum_pow_mem (sum_pow_mem integral mem hS)) κ.den)
      ((IsIntegral.prod _ fun i _ => integral i).pow _) fun σ => ?_)
  · simp [tate.apply (hφ.anti ell), prod_mul_distrib, prod_pow, pow_mul, div_eq_mul_inv]
  · rw [map_pow, norm_pow, map_prod, norm_prod, prod_eq_pow_card fun i hi => (hS i).1 hi σ, pow_right_comm,
      power, pow_mul, Nat.cast_pow]

end FontaineMazurTheory.Traces.Purity
