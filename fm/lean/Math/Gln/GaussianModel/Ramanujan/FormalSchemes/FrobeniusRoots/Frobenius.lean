import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace RamanujanBound.Formal
open MvPowerSeries Finset
variable {k R : Type} [Field k] [Ring R] [Algebra k R] {p d : ℕ}

variable (k p R) in
structure Twist extends R ≃+* R where
  commutes (a : k) : toRingEquiv (algebraMap k R a) = algebraMap k R (a ^ p)
  periodic (r : R) : ∃ n > 0, toRingEquiv^[n] r = r

noncomputable def digits (β : Fin d → Fin p) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => β i

@[simp] theorem digits_apply (β : Fin d → Fin p) (i) : digits β i = β i := rfl

theorem digits_injective : Function.Injective (digits (p := p) (d := d)) := fun _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i)

theorem degree_digits (β : Fin d → Fin p) : (digits β).degree ≤ d * p := by
  simpa [Finsupp.degree_eq_sum] using sum_le_card_nsmul univ (fun i => (β i : ℕ)) p fun i _ => (β i).2.le

variable [hp : Fact p.Prime]

theorem exists_digits (p : ℕ) [hp : Fact p.Prime] (γ : Fin d →₀ ℕ) : ∃ (α : Fin d →₀ ℕ) (β : Fin d → Fin p), p • α + digits β = γ :=
  ⟨γ.mapRange (· / p) (by simp), fun i => ⟨γ i % p, Nat.mod_lt _ hp.out.pos⟩, by ext; simp [Nat.div_add_mod]⟩

theorem smul_injective_exponent : Function.Injective fun α : Fin d →₀ ℕ => p • α := fun _ _ e =>
  Finsupp.ext fun i => Nat.eq_of_mul_eq_mul_left hp.out.pos (DFunLike.congr_fun e i)

namespace Twist
variable (σ : Twist k R p)

private noncomputable def act (t : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d) R :=
  Function.extend (p • ·) (fun α : Fin d →₀ ℕ => σ.toRingEquiv (t.coeff α)) 0

private theorem act_smul (t : MvPowerSeries (Fin d) R) (α) : (σ.act t).coeff (p • α) = σ.toRingEquiv (t.coeff α) :=
  (smul_injective_exponent (p := p)).extend_apply (fun α : Fin d →₀ ℕ => σ.toRingEquiv (t.coeff α)) 0 α

private theorem act_ne (t : MvPowerSeries (Fin d) R) {γ} (h : ¬ ∃ α, p • α = γ) : (σ.act t).coeff γ = 0 :=
  Function.extend_apply' (fun α : Fin d →₀ ℕ => σ.toRingEquiv (t.coeff α)) (0 : (Fin d →₀ ℕ) → R) γ h

private theorem act_C (r : R) : σ.act (d := d) (C r) = C (σ.toRingEquiv r) := by
  ext γ
  by_cases h : ∃ α, p • α = γ
  · obtain ⟨α, rfl⟩ := h
    simp only [act_smul, coeff_C, smul_injective_exponent.eq_iff' (smul_zero p)]; split <;> simp
  · rw [σ.act_ne _ h, coeff_C, ite_eq_right fun e => h ⟨0, by simp [e]⟩]

noncomputable def series : MvPowerSeries (Fin d) R →+* MvPowerSeries (Fin d) R where
  toFun := σ.act
  map_one' := by simpa using σ.act_C (d := d) 1
  map_zero' := by simpa using σ.act_C (d := d) 0
  map_add' s t := by
    ext γ
    by_cases h : ∃ α, p • α = γ
    · obtain ⟨α, rfl⟩ := h; simp [act_smul]
    · simp [σ.act_ne _ h]
  map_mul' s t := by
    have ex {a b} (n : (σ.act s).coeff a * (σ.act t).coeff b ≠ 0) : (∃ α, p • α = a) ∧ ∃ β, p • β = b := by
      constructor <;> by_contra h <;> simp [σ.act_ne _ h] at n
    ext γ
    by_cases h : ∃ α, p • α = γ
    · obtain ⟨α, rfl⟩ := h
      rw [act_smul, coeff_mul, coeff_mul, map_sum]
      refine sum_of_injOn (Prod.map (p • ·) (p • ·)) (smul_injective_exponent.prodMap smul_injective_exponent).injOn
        (fun _ m => by simp_all [← smul_add]) (fun ⟨a, b⟩ m n => by_contra fun z => n ?_) (by simp [act_smul])
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := ex z
      exact ⟨(a, b), mem_antidiagonal.2 (smul_injective_exponent (p := p) (by simpa using m)), rfl⟩
    · rw [σ.act_ne _ h, coeff_mul, sum_eq_zero]
      refine fun ⟨a, b⟩ m => by_contra fun z => h ?_
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := ex z
      exact ⟨a + b, by simpa using m⟩

@[simp] theorem series_C (r : R) : σ.series (d := d) (C r) = C (σ.toRingEquiv r) := σ.act_C r

@[simp] theorem series_map [CharP k p] (φ : MvPowerSeries (Fin d) k) : σ.series (φ.map (algebraMap k R)) = φ.map (algebraMap k R) ^ p := by
  rw [← map_pow, ← map_frobenius_expand p hp.out.ne_zero]
  ext γ
  by_cases h : ∃ α, p • α = γ
  · obtain ⟨α, rfl⟩ := h
    exact (σ.act_smul ..).trans (by simp [σ.commutes, frobenius_def])
  · obtain ⟨α, β, rfl⟩ := exists_digits p γ
    obtain ⟨i, n⟩ : ∃ i, ¬ p ∣ (p • α + digits β) i := by
      contrapose! h
      exact ⟨α, Finsupp.ext fun i => by simpa using Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right ⟨_, rfl⟩).1 (h i)) (β i).2⟩
    exact (σ.act_ne _ h).trans (by simp [coeff_expand_of_not_dvd _ _ _ n])

@[simp] theorem coeff_series (t : MvPowerSeries (Fin d) R) (α) : (σ.series t).coeff (p • α) = σ.toRingEquiv (t.coeff α) := σ.act_smul ..
theorem coeff_series_eq_zero (t : MvPowerSeries (Fin d) R) {γ} (h : ¬ ∃ α, p • α = γ) : (σ.series t).coeff γ = 0 := σ.act_ne _ h

@[simp] theorem constantCoeff_series (t : MvPowerSeries (Fin d) R) : (σ.series t).constantCoeff = σ.toRingEquiv t.constantCoeff := by
  have := σ.coeff_series t 0
  rwa [smul_zero] at this

theorem le_order_series {N : ℕ} {t : MvPowerSeries (Fin d) R} (h : (N + 1 : ℕ) ≤ t.order) : (N + 2 : ℕ) ≤ (σ.series t).order :=
  nat_le_order fun γ l => by
    by_cases e : ∃ α, p • α = γ
    · obtain ⟨α, rfl⟩ := e
      rw [coeff_series, coeff_of_lt_order (lt_of_lt_of_le ?_ h), map_zero]
      rw [map_nsmul, smul_eq_mul] at l
      rw [Nat.cast_lt]; nlinarith [hp.out.two_le]
    · exact σ.coeff_series_eq_zero _ e

noncomputable def part (β : Fin d → Fin p) : MvPowerSeries (Fin d) R →+ MvPowerSeries (Fin d) R :=
  .mk' (fun t α => σ.symm (t.coeff (p • α + digits β))) fun _ _ => funext fun _ => map_add σ.symm ..

@[simp] theorem coeff_part (β : Fin d → Fin p) (t α) : (σ.part β t).coeff α = σ.symm (t.coeff (p • α + digits β)) := rfl

theorem part_C_mul (β : Fin d → Fin p) (r t) : σ.part β (C r * t) = C (σ.symm r) * σ.part β t := by ext; simp
theorem part_mul_C (β : Fin d → Fin p) (r t) : σ.part β (t * C r) = σ.part β t * C (σ.symm r) := by ext; simp

theorem le_order_part (β : Fin d → Fin p) {N : ℕ} {t : MvPowerSeries (Fin d) R} (h : (p * N + d * p : ℕ) ≤ t.order) : N ≤ (σ.part β t).order :=
  nat_le_order fun α l => by
    rw [coeff_part, coeff_of_lt_order (lt_of_lt_of_le ?_ h), map_zero]
    rw [Nat.cast_lt, map_add, map_nsmul, smul_eq_mul]; nlinarith [degree_digits β, hp.out.pos]

theorem part_sum (β : Fin d → Fin p) (u : (Fin d → Fin p) → MvPowerSeries (Fin d) R) :
    σ.part β (∑ γ, monomial (digits γ) 1 * σ.series (u γ)) = u β := by
  ext α
  rw [coeff_part, map_sum, sum_eq_single β (fun γ _ n => ?_) (by simp), add_comm, coeff_add_monomial_mul, one_mul]
  · exact σ.symm_apply_eq.2 (σ.act_smul ..)
  rw [coeff_monomial_mul, one_mul, ite_eq_right_iff]
  refine fun l => σ.act_ne _ fun ⟨δ, e⟩ => n (funext fun i => Fin.ext ?_)
  simpa [Nat.mod_eq_of_lt] using congrArg (· i % p) ((eq_tsub_iff_add_eq_of_le l).1 e)

theorem sum_part (t : MvPowerSeries (Fin d) R) : ∑ β, monomial (digits β) 1 * σ.series (σ.part β t) = t := by
  ext γ
  obtain ⟨α, β, rfl⟩ := exists_digits p γ
  exact σ.symm.injective (congrArg (coeff α) (σ.part_sum β (σ.part · t)))

end Twist

theorem exists_sum_pow [CharP k p] [IsAlgClosed k] [IsLocallyFinite k p] (φ : MvPowerSeries (Fin d) k) :
    ∃ u : (Fin d → Fin p) → MvPowerSeries (Fin d) k, ∑ β, monomial (digits β) 1 * u β ^ p = φ ∧ ∀ β, (u β).constantCoeff ^ p = φ.coeff (digits β) := by
  let σ : Twist k k p := ⟨frobeniusEquiv k p, fun _ => rfl, fun a => by simpa [iterate_frobenius] using IsLocallyFinite.out (p := p) a⟩
  have e (ψ : MvPowerSeries (Fin d) k) : σ.series ψ = ψ ^ p := by simpa using σ.series_map ψ
  exact ⟨(σ.part · φ), by simpa only [e] using σ.sum_part φ, fun β => by rw [← coeff_zero_eq_constantCoeff_apply, σ.coeff_part]; simp [σ]⟩

end RamanujanBound.Formal
