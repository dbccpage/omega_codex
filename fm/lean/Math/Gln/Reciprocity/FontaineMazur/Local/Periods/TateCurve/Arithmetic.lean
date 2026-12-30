import Gln.Reciprocity.FontaineMazur.Character.Constituents
import Gln.Reciprocity.FontaineMazur.Character.Galois

noncomputable section

open NumberField Matrix FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Periods.Tate

theorem exists_square_classes (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    ∃ N > 0, ∀ (d : ℕ) (β : E), β ^ 2 = -d → ∃ d', d' ∣ N ∧ IsSquare (d * d') := by
  classical
  let signs (d : ℕ) (β : E) (σ : E →ₐ[ℚ] ℂ) : Prop := σ β = Complex.I * √d
  have or {d : ℕ} {β : E} (h : β ^ 2 = -d) (σ : E →ₐ[ℚ] ℂ) : σ β = Complex.I * √d ∨ σ β = -(Complex.I * √d) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, mul_pow, ← Complex.ofReal_pow]; simp
  have each s : ∃ d' > 0, ∀ (d : ℕ) (β : E), β ^ 2 = -d → signs d β = s → IsSquare (d * d') := by
    by_cases! h : ∃ (d : ℕ) (β : E), β ^ 2 = -d ∧ signs d β = s ∧ 0 < d
    swap; exact ⟨1, one_pos, fun d β hβ e => by simp [Nat.le_zero.1 (h d β hβ e)]⟩
    obtain ⟨d', β', hβ', rfl, pos⟩ := h
    refine ⟨d', pos, fun d β hβ e => ?_⟩
    have same (σ : E →ₐ[ℚ] ℂ) : σ (β * β') = Complex.I * √d * (Complex.I * √d') := by
      by_cases h : signs d β σ
      · rw [map_mul, show σ β = _ from h, show σ β' = _ from (congrFun e σ).mp h]
      · rw [map_mul, (or hβ σ).resolve_left h, (or hβ' σ).resolve_left (mt (congrFun e σ).mpr h), neg_mul_neg]
    have tr := trace_eq_sum_embeddings (K := ℚ) ℂ (x := β * β')
    simp only [same, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, eq_ratCast] at tr
    refine Rat.isSquare_natCast_iff.1 ⟨Algebra.trace ℚ E (β * β') / Module.finrank ℚ E, Rat.cast_injective (α := ℂ) ?_⟩
    push_cast
    rw [tr, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), ← sq]
    simp [mul_pow, ← Complex.ofReal_pow]
  choose D pos hD using each
  exact ⟨∏ s, D s, Finset.prod_pos fun s _ => pos s,
    fun d β h => ⟨_, Finset.dvd_prod_of_mem _ (Finset.mem_univ _), hD _ d β h rfl⟩⟩

theorem not_isSquare_neg {p d : ℕ} (h : 4 * d ∣ p + 1) : ¬IsSquare (-d : ZMod p) := by
  have three : p % 4 = 3 := by have := (dvd_mul_right 4 d).trans h; omega
  have odd : Odd p := Nat.odd_iff.2 (by omega)
  have e : p % (4 * d) + 1 = 4 * d := le_antisymm (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos h p.succ_pos)) <|
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd h]))
  have one : jacobiSym d p = 1 := by
    rw [jacobiSym.mod_right' d odd]
    generalize p % (4 * d) = r at e
    have := jacobiSym.mod_left' (a₁ := 4 * d) (a₂ := 1) (b := r) (by rw [show (4 * d : ℤ) = r + 1 by omega]; simp)
    rwa [jacobiSym.mul_left, jacobiSym.at_four (Nat.odd_iff.2 (by omega)), one_mul, jacobiSym.one_left] at this
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -d) (b := p)
    (by rw [jacobiSym.neg _ odd, one, ZMod.χ₄_nat_three_mod_four three, mul_one])

theorem exists_prime_no_root (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] (bad : Finset ℕ) :
    ∃ p ∉ bad, p.Prime ∧ ∀ a : ℤ, a ^ 2 ≤ 4 * p → ∀ α : E, α ^ 2 - a * α + p ≠ 0 := by
  obtain ⟨N, pos, hN⟩ := exists_square_classes E
  have : NeZero (4 * N) := ⟨by omega⟩
  obtain ⟨p, gt, hp, mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * N) isUnit_neg_one (bad.sup id)
  refine ⟨p, fun h => gt.not_ge (Finset.le_sup (f := id) h), hp, fun a le α root => ?_⟩
  obtain ⟨d, hd⟩ := Int.le.dest le
  obtain ⟨d', dvd, m, hm⟩ := hN d (2 * α - a) (by
    have := congrArg (Int.cast : ℤ → E) hd
    push_cast at this
    linear_combination 4 * root + this)
  replace dvd : 4 * d' ∣ p + 1 := (mul_dvd_mul_left 4 dvd).trans ((ZMod.natCast_eq_zero_iff ..).1 (by simp [mod]))
  have := Fact.mk hp
  have e : (4 * p - a ^ 2) * d' = m * m := by rw [← hd, add_sub_cancel_left]; exact_mod_cast hm
  have e' : -(a ^ 2 * d' : ZMod p) = m * m := by simpa using congrArg (Int.cast : ℤ → ZMod p) e
  have a0 : (a : ZMod p) = 0 := by_contra fun ne =>
    not_isSquare_neg dvd ⟨m / a, by field_simp; linear_combination e'⟩
  obtain ⟨m, rfl⟩ := (ZMod.natCast_eq_zero_iff m p).1 (by simpa [a0] using e')
  obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 a0
  have : p ∣ 4 * d' := Int.natCast_dvd_natCast.1 ⟨m * m + a ^ 2 * d',
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by push_cast at e ⊢; linear_combination e)⟩
  exact hp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).1 (this.trans dvd))

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω]

open Polynomial in
theorem isPure_of_root {a : ℤ} {p : ℕ} (le : a ^ 2 ≤ 4 * p) {α : PadicAlgCl ℓ} (h : α ^ 2 - a * α + p = 0) :
    IsPure p α := by
  refine ⟨⟨X ^ 2 - C a * X + C (p : ℤ), by monicity!, by rw [← aeval_def]; simpa using h⟩, fun σ => ?_⟩
  replace h := congrArg σ h
  replace le : (a : ℝ) ^ 2 ≤ 4 * p := mod_cast le
  simp [Complex.ext_iff, sq] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  have : 2 * (σ α).re - a = 0 := by
    refine (mul_eq_zero.1 (show (σ α).im * (2 * (σ α).re - a) = 0 by linarith [h.2])).elim (fun k => ?_) id
    rw [k] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [h.1]) (sq_nonneg _))
  linear_combination (σ α).re * this - h.1

theorem mul_self_eq {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A * A = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, det_fin_two] <;> ring

structure IsElliptic (bad : Finset ℕ) (ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) : Prop where
  ell_mem : ℓ ∈ bad
  continuous : Continuous ρ
  unramified : ∀ p ∉ bad, p.Prime → ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (p : 𝓞 Ω) ∈ 𝔓 → 𝔓.inertia Gal(Ω/ℚ) ≤ ρ.ker
  frobenius : ∀ {p φ}, IsGoodFrobenius bad p φ → ∃ a : ℤ, a ^ 2 ≤ 4 * p ∧ (ρ φ).trace = a ∧ (ρ φ).det = p

variable {bad : Finset ℕ} {ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)}

theorem IsElliptic.isArithmetic (h : IsElliptic bad ρ) : IsArithmetic bad ⊤ 1 fun g => (ρ g).trace := by
  have tr : IsTrace ⊤ fun g => (ρ g).trace := ⟨by simp, 2, ρ.comp (Subgroup.subtype ⊤), fun _ => rfl⟩
  refine ⟨⟨h.ell_mem, isOpen_univ, le_top, tr, h.continuous.matrix_trace, fun σ mem g => ?_, fun {p φ} hφ i _ α mem => ?_⟩,
    ⊥, inferInstance, fun {p φ} hφ i => ?_⟩
  · rw [map_mul, show ρ σ = 1 from inertiaOutside_le_of_isClosed (H := ρ.ker)
      (isClosed_eq h.continuous continuous_const) h.unramified mem, mul_one]
  · obtain ⟨a, le, t, d⟩ := h.frobenius hφ
    rw [tr.eigenvalues_of_pow trivial, eigenvalues_eq_roots (τ := fun g => (ρ g).trace) (ρ.comp (Subgroup.subtype ⊤))
      (fun _ => rfl) ⟨φ, trivial⟩] at mem
    obtain ⟨α, root, rfl⟩ := Multiset.mem_map.1 mem
    rw [mul_one]
    exact (isPure_of_root le (by simpa [charpoly_fin_two, t, d] using Polynomial.isRoot_of_mem_roots root)).pow i
  · obtain ⟨a, -, t, d⟩ := h.frobenius hφ
    rw [map_pow]
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simp [t]
    | more n h0 h1 =>
      rw [pow_add, sq, mul_self_eq, mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul, trace_smul, t, d, mul_one]
      exact sub_mem (mul_mem (intCast_mem ..) h1) (mul_mem (natCast_mem ..) h0)

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem IsElliptic.eq_zero (h : IsElliptic bad ρ) {v : Fin 2 → PadicAlgCl ℓ} {ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (hv : ∀ g, ρ g *ᵥ v = ψ g • v) : v = 0 := by
  by_contra ne
  have inj {a b : PadicAlgCl ℓ} (e : a • v = b • v) : a = b := smul_left_injective _ ne e
  have one : ψ 1 = 1 := inj (by simp [← hv])
  have mul g k : ψ (g * k) = ψ g * ψ k := inj (by rw [← hv, map_mul, ← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, mul_comm])
  have root g : ψ g * ψ g = (ρ g).trace * ψ g - (ρ g).det := inj <| by
    rw [← mul, ← hv, map_mul, mul_self_eq, sub_mulVec, smul_mulVec, smul_mulVec, hv, one_mulVec]; module
  have tr (χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ) : IsTrace ⊤ ⇑χ :=
    ⟨by simp, 1, (scalar (Fin 1)).toMonoidHom.comp (χ.comp (Subgroup.subtype ⊤)), by simp⟩
  have other : (fun g => (ρ g).trace) - ψ = fun g => (ρ g).det / ψ g := funext fun g =>
    eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one (b := ψ g⁻¹) (by rw [← mul, mul_inv_cancel, one]))
      (by rw [Pi.sub_apply]; linear_combination -root g)
  obtain ⟨E, _, mem⟩ := (h.isArithmetic.of_isSummand (τ' := ψ) ⟨tr ⟨⟨ψ, one⟩, mul⟩, other ▸
    tr ⟨⟨fun g => (ρ g).det / ψ g, by simp [one]⟩, fun g k => by simp [mul, mul_div_mul_comm]⟩⟩).rational
  obtain ⟨p, good, hp, none⟩ := exists_prime_no_root E bad
  obtain ⟨φ, hφ⟩ := Primes.exists_isFrobenius Ω hp
  obtain ⟨a, le, t, d⟩ := h.frobenius ⟨hp, good, hφ⟩
  exact none a le ⟨_, mem ⟨hp, good, hφ⟩ 1⟩ (Subtype.ext (by simp [sq, root, t, d]))

theorem IsElliptic.span_eq (h : IsElliptic bad ρ) : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤ := by
  have simple : Linear.IsSimple ((toLinAlgEquiv' (R := PadicAlgCl ℓ) (n := Fin 2)).toMonoidHom.comp ρ) := fun W hW => by
    by_contra! k
    obtain ⟨v, mem, ne⟩ := (Submodule.ne_bot_iff W).1 k.1
    have e : PadicAlgCl ℓ ∙ v = W := Submodule.eq_of_le_of_finrank_le (by simpa) <| by
      have := Submodule.finrank_lt k.2
      rw [Module.finrank_fin_fun] at this
      rw [finrank_span_singleton ne]; omega
    choose ψ hψ using fun g => Submodule.mem_span_singleton.1 (e.ge (hW g v mem))
    exact ne (h.eq_zero fun g => (hψ g).symm)
  rw [← Submodule.map_eq_top_iff (e := Matrix.toLin'), Submodule.map_span, ← Set.range_comp]
  exact simple.span_eq_top

end FontaineMazurTheory.Local.Periods.Tate
