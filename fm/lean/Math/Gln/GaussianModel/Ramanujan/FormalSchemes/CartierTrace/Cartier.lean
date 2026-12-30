import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Multiderivations

namespace RamanujanBound.Formal.Trace
open Function MvPowerSeries
variable {k : Type} [Field k] {d p : ℕ}
local notation "S" => MvPowerSeries (Fin d) k

noncomputable abbrev ex (α : Fin d → ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α

theorem prod_X_pow (α : Fin d → ℕ) : ∏ i, (X i : S) ^ α i = monomial (ex α) 1 := by
  rw [monomial_one_eq, Finsupp.prod_fintype] <;> simp

variable [Fact p.Prime] [CharP k p]

scoped instance instCharPMvPowerSeriesFin : CharP S p := charP_of_injective_algebraMap (algebraMap k _).injective p

theorem coeff_pow_mul_mono (f : S) (α γ : Fin d → Fin p) (β : Fin d →₀ ℕ) :
    coeff (p • β + ex fun i => γ i) (f ^ p * mono X α) = if α = γ then coeff β f ^ p else 0 := by
  have hp := NeZero.ne p
  rw [mono, prod_X_pow, coeff_mul_monomial, ← map_frobenius_expand p hp, coeff_map, mul_one]
  by_cases e : α = γ
  · simp [e, frobenius_def]
  simp only [e, ite_false, ite_eq_right_iff]
  intro l
  obtain ⟨i, n⟩ := ne_iff.1 e
  rw [coeff_expand_of_not_dvd p hp f (i := i), map_zero]
  refine fun h => n (Fin.ext ?_)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt] using (Nat.modEq_iff_dvd' (l i)).2 h

theorem coeff_sum_mono (f : (Fin d → Fin p) → S) (γ : Fin d → Fin p) (β : Fin d →₀ ℕ) :
    coeff (p • β + ex fun i => γ i) (∑ α, f α ^ p * mono X α) = coeff β (f γ) ^ p := by
  simp [coeff_pow_mul_mono]

variable [PerfectRing k p]

noncomputable def part (f : S) (α : Fin d → Fin p) : S := fun β => (frobeniusEquiv k p).symm (coeff (p • β + ex fun i => α i) f)

theorem coeff_part (f : S) (α : Fin d → Fin p) (β : Fin d →₀ ℕ) : coeff β (part f α) ^ p = coeff (p • β + ex fun i => α i) f :=
  frobeniusEquiv_symm_pow_p ..

theorem part_sum (f : (Fin d → Fin p) → S) : part (∑ α, f α ^ p * mono X α) = f := by
  ext α β
  exact frobenius_inj k p ((coeff_part ..).trans (coeff_sum_mono ..))

theorem sum_part (f : S) : ∑ α : Fin d → Fin p, part f α ^ p * mono X α = f := by
  ext β
  obtain ⟨β, γ, rfl⟩ : ∃ (β' : Fin d →₀ ℕ) (γ : Fin d → Fin p), β = p • β' + ex fun i => γ i :=
    ⟨ex fun i => β i / p, fun i => ⟨β i % p, Nat.mod_lt _ (NeZero.pos p)⟩, by ext; simp [Nat.div_add_mod]⟩
  rw [coeff_sum_mono, coeff_part]

theorem isPBasis_X : IsPBasis p (X : Fin d → S) := bijective_iff_has_inverse.2 ⟨part, part_sum, sum_part⟩

theorem part_add (f g : S) : part (p := p) (f + g) = part f + part g := by
  rw [← part_sum (part f + part g)]
  simp [add_pow_char, add_mul, Finset.sum_add_distrib, sum_part]

theorem part_pow_mul (g f : S) : part (p := p) (g ^ p * f) = g • part f := by
  rw [← part_sum (g • part f)]
  simp [mul_pow, mul_assoc, ← Finset.mul_sum, sum_part]

def top : Fin d → Fin p := fun _ => Fin.rev 0

variable (p) in
noncomputable def cartier : S →+ S := .mk' (part · (top (p := p))) fun f g => congrFun (part_add f g) _

theorem cartier_pow_mul (g f : S) : cartier p (g ^ p * f) = g * cartier p f := congrFun (part_pow_mul g f) _

theorem cartier_top : cartier p (∏ i, (X i : S) ^ (p - 1)) = 1 := by
  have := congrFun (part_sum (p := p) fun α : Fin d → Fin p => if α = top then (1 : S) else 0) top
  simpa [NeZero.ne p, mono, top, cartier] using this

theorem coeff_cartier (f : S) (β : Fin d →₀ ℕ) : coeff β (cartier p f) ^ p = coeff (ex fun i => p * (β i + 1) - 1) f := by
  refine (coeff_part ..).trans ?_
  congr 2; ext i
  have := NeZero.pos p
  simp [top, mul_add]; omega

theorem cartier_eq_zero {f : S} (h : ∀ β : Fin d →₀ ℕ, (∀ i, (β i + 1 : k) = 0) → coeff β f = 0) : cartier p f = 0 := by
  ext β
  refine eq_zero_of_pow_eq_zero ((coeff_cartier ..).trans (h _ fun i => ?_))
  have : 1 ≤ p * (β i + 1) := Nat.mul_pos (NeZero.pos p) (by omega)
  simp [Nat.cast_sub this]

theorem iterate_pow_mul (j : ℕ) (g f : S) : (cartier p)^[j] (g ^ p ^ j * f) = g * (cartier p)^[j] f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply, pow_succ, pow_mul, cartier_pow_mul, ih, iterate_succ_apply]

theorem coeff_iterate (j : ℕ) (f : S) (β : Fin d →₀ ℕ) :
    coeff β ((cartier p)^[j] f) ^ p ^ j = coeff (ex fun i => p ^ j * (β i + 1) - 1) f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply, pow_succ, pow_mul, ih, coeff_cartier]
    congr 2; ext i
    have : 1 ≤ p ^ j * (β i + 1) := Nat.mul_pos (NeZero.pos _) (by omega)
    simp [Nat.sub_add_cancel this]; ring_nf

end RamanujanBound.Formal.Trace
