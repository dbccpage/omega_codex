import Gln.Reciprocity.FontaineMazur.Traces.Purity.LargestExponent

noncomputable section

open Finset Filter Topology NumberField FontaineMazurTheory.Character
open scoped BigOperators ComplexConjugate

namespace FontaineMazurTheory.Traces.Purity

variable {I P : Type} [Fintype I] [Fintype P] [Nonempty P]

theorem exists_eq_of_attained {X : Type} {u : X → I → ℝ} {L : X → ℝ} {κ : ℕ → ℚ}
    (le : ∀ a S, ∑ i ∈ S, u a i ≤ κ #S * L a)
    (attained : ∀ m ≤ Fintype.card I, ∃ S, #S = m ∧ ∀ a, ∑ i ∈ S, u a i = κ m * L a) (i : I) :
    ∃ e : ℚ, ∀ a, u a i = e * L a := by
  classical
  choose! S card eq using attained
  obtain ⟨m, lt, out, mem⟩ : ∃ m < Fintype.card I, i ∉ S m ∧ i ∈ S (m + 1) := by
    by_contra! h
    have (m) (hm : m ≤ Fintype.card I) : i ∉ S m := by
      induction m with
      | zero => simp [card_eq_zero.1 (card 0 hm)]
      | succ m ih => exact h m hm (ih (by omega))
    exact this _ le_rfl (eq_univ_of_card _ (card _ le_rfl) ▸ mem_univ i)
  refine ⟨κ (m + 1) - κ m, fun a => ?_⟩
  have h₁ := le a (insert i (S m))
  have h₂ := le a ((S (m + 1)).erase i)
  rw [sum_insert out, card_insert_of_notMem out, card m lt.le, eq m lt.le] at h₁
  rw [sum_erase_eq_sub mem, card_erase_of_mem mem, card (m + 1) lt, eq (m + 1) lt, Nat.add_sub_cancel] at h₂
  push_cast; linarith

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ (PadicAlgCl ℓ)} [FiniteDimensional ℚ E] {t : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {bad : Finset ℕ}

theorem exists_block (irreducible : IsIrreducibleTrace ⊤ t) (continuous : Continuous t) :
    ∃ (r : ℕ) (α : Fin (r + 1) → Gal(Ω/ℚ) → PadicAlgCl ℓ), (∀ g j, t (g ^ j) = ∑ i, α i g ^ j) ∧
      (∀ i g, α i g ≠ 0) ∧ ∀ i, IsEigenvalue (α i) (𝔼 i, logSize (α i)) := by
  obtain ⟨_ | r, pos, σ, full, eq⟩ := irreducible.exists_rep
  · omega
  obtain rfl : t = fun g => ((σ.comp Subgroup.topEquiv.symm.toMonoidHom) g).trace :=
    funext fun g => eq ⟨g, trivial⟩
  exact ⟨r, exists_isEigenvalue ((congrArg _ (Subgroup.topEquiv.symm.surjective.range_comp σ)).trans full) continuous⟩

theorem expect_shift {n : ℕ} {r : Fin n → ℕ} {M : Type} [AddCommMonoid M] [Module ℚ≥0 M] (b : Fin n)
    (f : Fin (r b + 1) → M) (i) : 𝔼 π : ∀ b, Fin (r b + 1), f (i + π b) = 𝔼 i, f i := by
  rw [Fintype.expect_equiv (.piSplitAt b fun b => Fin (r b + 1)) (fun π => f (i + π b))
    (fun π => f (i + π.1)) fun _ => rfl, ← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]
  exact Fintype.expect_equiv (.addLeft i) _ _ fun _ => rfl

variable (E bad t) in
def IsPureOver (e : ℚ) : Prop := ∀ ⦃p φ⦄, IsGoodFrobenius bad p φ → (∀ j : ℕ, t (φ ^ j) ∈ E) ∧
  ∀ α ∈ eigenvalues t φ, IsIntegral ℤ α ∧ HasModulus ((p : ℝ) ^ (e : ℝ)) α

theorem IsPureOver.isArithmetic {w : ℕ} (pure : IsPureOver E t bad (w / 2)) {bad' : Finset ℕ} {t'}
    (h : IsLattice (inertiaOutside Ω bad') t') (summand : IsSummand ⊤ t t') (le : insert ℓ bad' ⊆ bad) :
    IsArithmetic bad ⊤ w t := by
  obtain ⟨ell, le⟩ := insert_subset_iff.1 le
  refine ⟨⟨ell, isOpen_univ, le_top, summand.left, summand.continuous h.continuous, fun σ mem g => ?_,
    fun {p φ} hφ j _ => ?_⟩, E, inferInstance, fun hφ => (pure hφ).1⟩
  · have : translates t' ≤ LinearMap.eqLocus (LinearMap.proj (g * σ) : _ →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) (.proj g) := by
      rw [translates, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change t' (a * (g * σ)) = t' (a * g)
      exact h.apply_eq (by rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ (inertiaOutside_anti le mem)])
    exact this summand.mem_translates
  · rw [summand.left.eigenvalues_of_pow trivial, Multiset.forall_mem_map_iff, pow_mul']
    intro α mem
    obtain ⟨integral, modulus⟩ := (pure hφ).2 α mem
    exact IsPure.pow ⟨integral, fun σ => by simp [modulus σ, ← Real.rpow_mul_natCast p.cast_nonneg]⟩ j

theorem exists_weight (trace : IsTrace ⊤ t) (continuous : Continuous t) (ne : t 1 ≠ 0) {e : ℚ}
    (pure : IsPureOver E t bad e) : ∃ w : ℕ, e * 2 = w := by
  obtain ⟨σ⟩ := nonempty_complexEmbedding ℓ
  obtain ⟨bad', integer⟩ := exists_bad_weight E σ
  obtain ⟨φ, ⟨p, hφ⟩, ne : t φ ≠ 0⟩ := (dense_goodFrobenius Ω (bad ∪ bad')).exists_mem_open
    (isOpen_ne.preimage continuous) ⟨1, ne⟩
  obtain ⟨mem, pure⟩ := pure (hφ.anti subset_union_left)
  have nonzero {α} (h : α ∈ eigenvalues t φ) : α ≠ 0 := ne_of_mem_of_not_mem h (trace.zero_notMem trivial)
  refine integer p (hφ.anti subset_union_right).good hφ.prime _ ?_ (t φ) (by simpa using mem 1) (t φ⁻¹)
    (trace.apply_inv_mem E.toSubfield mem) ne ?_
  · obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (s := eigenvalues t φ) fun zero =>
      ne (by rw [← trace.sum_eigenvalues trivial, zero]; rfl)
    obtain ⟨σ, one⟩ := exists_one_le_norm (pure α hα).1 (nonzero hα)
    rw [(pure α hα).2 σ, ← Real.rpow_zero p, Real.rpow_le_rpow_left_iff (mod_cast hφ.prime.one_lt)] at one
    linarith [Rat.cast_nonneg.1 one]
  · rw [← zpow_neg_one, trace.apply_zpow trivial, ← trace.sum_eigenvalues (g := φ) trivial]
    simp only [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun α hα => ?_)
    rw [Rat.cast_mul, Real.rpow_mul p.cast_nonneg, ← (pure α hα).2 σ]
    simp [← Complex.conj_mul', nonzero hα]

namespace IsLattice

variable (h : IsLattice (inertiaOutside Ω bad) t) (U : UPlus) (moderate : Moderate E fun p => t (Primes.frob Ω p))
include h U moderate

theorem exists_exterior {α : I → Gal(Ω/ℚ) → PadicAlgCl ℓ} (sum : ∀ g j, t (g ^ j) = ∑ i, α i g ^ j) (m : ℕ)
    (le : m ≤ Fintype.card I) : ∃ κ t', HasExponent E t' κ ∧
      ∀ g j, t' (g ^ j) = ∑ S : powersetCard m univ, (∏ i ∈ S.1, α i) g ^ j := by
  have value (g j) : (eigenvalues t (g ^ j)).esymm m = Deficiency.elem (α · g ^ j) m := by
    rw [h.isTrace.eigenvalues_of_pow trivial, eigenvalues_eq_map sum, Multiset.map_map, esymm_map_val]; rfl
  obtain ⟨κ, exponent⟩ := h.exists_hasExponent U moderate
  obtain ⟨bad', bound⟩ := (exponent.bound_family sum).exists
  refine ((h.esymm (m := m) (by simpa [eigenvalues_eq_map sum])).exists_hasExponent (E := E) U
    (moderate.imp (2 ^ Fintype.card I) (κ * m) ?_)).imp fun κ h => ⟨_, h, fun g j => ?_⟩
  · filter_upwards [Nat.cofinite_eq_atTop ▸ bad'.eventually_cofinite_notMem] with p good prime B one _
    obtain ⟨mem, integral, le⟩ := bound (isGoodFrobenius_frob Ω prime good)
    have := value (Primes.frob Ω p) 1
    simp only [pow_one] at this
    rw [this]
    refine ⟨Deficiency.elem_mem E.toSubalgebra (fun j _ => mem j) m, .sum _ fun _ _ => .prod _ fun i _ => integral i,
      fun σ => ?_⟩
    grw [← one, mul_one, Real.rpow_mul_natCast p.cast_nonneg, ← Deficiency.norm_elem_le (by positivity) (le · σ)]
    simp [Deficiency.elem]
  · rw [value, Deficiency.elem, ← sum_coe_sort]
    simp only [Finset.prod_apply, prod_pow]

theorem exists_exponents {α : I → Gal(Ω/ℚ) → PadicAlgCl ℓ} (sum : ∀ g j, t (g ^ j) = ∑ i, α i g ^ j)
    (ne : ∀ i g, α i g ≠ 0) (shift : P → I ↪ I)
    (slope : ∀ i, IsEigenvalue (α i) (𝔼 π, logSize (α (shift π i)))) :
    ∀ᶠ bad in atTop, ∀ i, ∃ e : ℚ, ∀ {p φ}, IsGoodFrobenius bad p φ →
      ∀ π, HasModulus ((p : ℝ) ^ (e : ℝ)) (α (shift π i) φ) := by
  choose! κ t' exponent sum' using h.exists_exterior U moderate sum
  obtain ⟨χ, tate⟩ := exists_isTate Ω ℓ
  filter_upwards [(Set.finite_Iic _).eventually_all.2 fun m hm => (exponent m hm).bound_family (sum' m hm),
    eventually_ge_atTop {ℓ}] with bad bound ell i
  let X := {a : Gal(Ω/ℚ) × (PadicAlgCl ℓ →+* ℂ) // ∃ p, IsGoodFrobenius bad p a.1}
  have size {p φ} (hφ : IsGoodFrobenius bad p φ) (σ) : logSize χ (φ, σ) = Real.log p := by
    simp [logSize, tate.apply (hφ.anti ell)]
  have nonzero (S : Finset I) (g) : (∏ i ∈ S, α i) g ≠ 0 := by simp [prod_eq_zero_iff, ne]
  have le (a : X) (π) (S : Finset I) : ∑ i ∈ S, logSize (α (shift π i)) a ≤ κ #S * logSize χ a := by
    obtain ⟨⟨φ, σ⟩, p, hφ⟩ := a
    rw [← Finset.sum_apply, ← sum_map S (shift π) fun i => logSize (α i),
      ← logSize_prod _ ne, size hφ, ← Real.log_rpow (mod_cast hφ.prime.pos)]
    exact Real.log_le_log (norm_pos_iff.2 ((map_ne_zero σ).2 (nonzero _ _)))
      ((bound #S (card_le_univ S) hφ).2.2 ⟨S.map (shift π), by simp⟩ σ)
  refine (exists_eq_of_attained (fun a : X × P => le a.1 a.2) (fun m hm => ?_) i).imp fun e eq p φ hφ π σ => ?_
  · have := (powersetCard_nonempty.2 hm).to_subtype
    obtain ⟨⟨S, card⟩, large⟩ := (exponent m hm).exists_not_lt (sum' m hm) (fun S => nonzero S)
      (fun S => .prod slope S.1) tate (Subtype.val : X → _)
    obtain rfl := mem_powersetCard_univ.1 card
    have mean (a : X) : (∑ i ∈ S, 𝔼 π, logSize (α (shift π i))) a = 𝔼 π, ∑ i ∈ S, logSize (α (shift π i)) a := by
      simp only [Finset.sum_apply, expect_apply, expect_sum_comm]
    exact ⟨S, rfl, fun a => (le _ _ _).eq_of_not_lt fun lt => large <| Pi.lt_def.2
      ⟨fun a => (mean a).trans_le (expect_le univ_nonempty fun π _ => le a π S),
        a.1, (mean _).trans_lt (expect_lt (fun π _ => le a.1 π S) ⟨_, mem_univ _, lt⟩)⟩⟩
  · rw [Real.rpow_def_of_pos (mod_cast hφ.prime.pos), mul_comm, ← size hφ σ, ← eq (⟨(φ, σ), p, hφ⟩, π)]
    exact (Real.exp_log (by simp [ne])).symm

theorem exists_exponents_of_blocks {n : ℕ} {r : Fin n → ℕ} {α : ∀ b, Fin (r b + 1) → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (sum : ∀ g j, t (g ^ j) = ∑ i : Σ b, Fin (r b + 1), α i.1 i.2 g ^ j) (ne : ∀ b i g, α b i g ≠ 0)
    (slope : ∀ b i, IsEigenvalue (α b i) (𝔼 i, logSize (α b i))) :
    ∀ᶠ bad in atTop, ∀ b, ∃ e : ℚ, ∀ ⦃p φ⦄, IsGoodFrobenius bad p φ →
      ∀ i, HasModulus ((p : ℝ) ^ (e : ℝ)) (α b i φ) := by
  obtain ⟨shift, moved⟩ : ∃ shift : (∀ b, Fin (r b + 1)) → (Σ b, Fin (r b + 1)) ↪ Σ b, Fin (r b + 1),
      ∀ π b i, α (shift π ⟨b, i⟩).1 (shift π ⟨b, i⟩).2 = α b (i + π b) :=
    ⟨fun π => (Equiv.sigmaCongrRight fun b => Equiv.addRight (π b)).toEmbedding, fun _ _ _ => rfl⟩
  refine (h.exists_exponents (α := fun i : Σ b, Fin (r b + 1) => α i.1 i.2) U moderate sum
    (fun i => ne i.1 i.2) shift fun ⟨b, i⟩ => ?_).mono fun bad h b => (h ⟨b, 0⟩).imp fun e h p φ hφ i => ?_
  · simp only [moved]
    rw [expect_shift b fun i => logSize (α b i)]
    exact slope b i
  · simpa [moved] using h hφ (Pi.single b i)

theorem exists_isPureOver {n : ℕ} {χ : Fin n → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (blocks : ∀ b, IsIrreducibleTrace ⊤ (χ b) ∧ IsSummand ⊤ (χ b) t) (total : t = ∑ b, χ b) :
    ∀ᶠ bad in atTop, ∃ e : Fin n → ℚ, ∀ x, IsPureOver E (∑ b with e b = x, χ b) bad x := by
  choose r α value ne slope using fun b => exists_block (blocks b).1 ((blocks b).2.continuous h.continuous)
  have part (B : Finset (Fin n)) (g) (j : ℕ) :
      (∑ b ∈ B, χ b) (g ^ j) = ∑ i ∈ B.sigma fun b => @univ (Fin (r b + 1)) _, α i.1 i.2 g ^ j := by
    simp only [Finset.sum_apply, value, sum_sigma]
  have sum (g) (j : ℕ) : t (g ^ j) = ∑ i : Σ b, Fin (r b + 1), α i.1 i.2 g ^ j := by
    rw [total, part, univ_sigma_univ]
  obtain ⟨κ, exponent⟩ := h.exists_hasExponent U moderate
  filter_upwards [h.exists_exponents_of_blocks U moderate sum ne slope,
    exponent.bound_family (α := fun i : Σ b, Fin (r b + 1) => α i.1 i.2) sum] with bad exponents bound
  choose e modulus using exponents
  refine ⟨e, fun x p φ hφ => ?_⟩
  obtain ⟨mem, integral, -⟩ := bound hφ
  obtain ⟨S, value, iff⟩ : ∃ S : Finset (Σ b, Fin (r b + 1)),
      (∀ j : ℕ, (∑ b with e b = x, χ b) (φ ^ j) = ∑ i ∈ S, α i.1 i.2 φ ^ j) ∧
      ∀ i, i ∈ S ↔ HasModulus ((p : ℝ) ^ (x : ℝ)) (α i.1 i.2 φ) := by
    have := nonempty_complexEmbedding ℓ
    refine ⟨_, part _ φ, fun i => ?_⟩
    simp [HasModulus, modulus i.1 hφ i.2 _,
      Real.rpow_right_inj (x := p) (mod_cast hφ.prime.pos) (mod_cast hφ.prime.ne_one)]
  refine ⟨fun j => by rw [value]; exact sum_pow_mem integral mem iff j, ?_⟩
  rw [eigenvalues_eq (Z := S.val.map fun i => α i.1 i.2 φ) fun j => by rw [Multiset.map_map, value]; rfl]
  exact Multiset.forall_mem_map_iff.2 fun i hi => ⟨integral i, (iff i).1 hi⟩

theorem exists_sum : ∃ (bad weights : Finset ℕ) (τ : ℕ → Gal(Ω/ℚ) → PadicAlgCl ℓ),
    (∀ w, IsArithmetic bad ⊤ w (τ w)) ∧ t = ∑ w ∈ weights, τ w ∧
      ∀ w {p φ}, IsGoodFrobenius bad p φ → ∀ j : ℕ, τ w (φ ^ j) ∈ E := by
  obtain ⟨n, χ, blocks, total⟩ := h.isTrace.exists_eq_sum
  obtain ⟨bad', ⟨e, pure⟩, le⟩ :=
    ((h.exists_isPureOver U moderate blocks total).and (eventually_ge_atTop (insert ℓ bad))).exists
  have trace (B : Finset (Fin n)) : IsTrace ⊤ (∑ b ∈ B, χ b) :=
    sum_induction _ _ (fun _ _ => .add) isTrace_zero fun b _ => (blocks b).1.isTrace
  have summand (B : Finset (Fin n)) : IsSummand ⊤ (∑ b ∈ B, χ b) t :=
    ⟨trace B, by rw [total, ← sum_sdiff_eq_sub (subset_univ _)]; exact trace _⟩
  choose r pos rank _ using fun b => (blocks b).1.exists_rank
  have weight (b : Fin n) : ∃ w : ℕ, e b * 2 = w := by
    refine exists_weight (trace {a | e a = e b}) ((summand _).continuous h.continuous) ?_ (pure (e b))
    simp only [Finset.sum_apply, rank, ← Nat.cast_sum, Nat.cast_ne_zero]
    exact (sum_pos (fun a _ => pos a) ⟨b, by simp⟩).ne'
  choose w hw using weight
  refine ⟨bad', univ.image w, fun w => ∑ b with e b = w / 2, χ b,
    fun w => (pure (w / 2)).isArithmetic h (summand _) le, ?_, fun w _ _ hφ => (pure (w / 2) hφ).1⟩
  simp only [eq_div_iff (two_ne_zero' ℚ), hw, Nat.cast_inj]
  rw [total, sum_fiberwise_of_maps_to fun b _ => mem_image_of_mem w (mem_univ b)]

end IsLattice

end FontaineMazurTheory.Traces.Purity
