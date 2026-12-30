import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.Foundations.Motives.Conductors.EulerFactors

namespace Maass.Legs.Frobenius
open GaussianFoundations NumberField Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement Module
open GaussianFoundations.Ideles (Place pnorm)

variable {F : Type} [Field F] [NumberField F] {p j : ℕ} {𝔭 𝔮 𝔯 : Place F}

theorem mem_of_pow_eq {k : ℕ} (pos : 0 < k) (e : pnorm 𝔭 ^ k = p ^ j) : (p : 𝓞 F) ∈ 𝔭.asIdeal := 𝔭.2.mem_of_pow_mem j (by
  rw [← Nat.cast_pow, ← e, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ pos)

theorem mem_of_eq (e : pnorm 𝔭 = p ^ j) : (p : 𝓞 F) ∈ 𝔭.asIdeal := mem_of_pow_eq (j := j) one_pos (by simpa)

theorem eventually_above {Q : Place F → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) : ∀ᶠ p : ℕ in atTop, ∀ 𝔭, p ≤ pnorm 𝔭 → Q 𝔭 := by
  obtain ⟨n, b⟩ := ((eventually_cofinite.1 h).image pnorm).bddAbove
  exact (eventually_gt_atTop n).mono fun p l 𝔭 le => by_contra fun no => (le.trans (b ⟨𝔭, no, rfl⟩)).not_gt l

variable (two : finrank ℚ F = 2)
include two

theorem eventually_splits : ∀ᶠ p : ℕ in atTop, p.Prime → Splits F p ∨ ∃ 𝔭 : Place F, pnorm 𝔭 = p ^ 2 := by
  filter_upwards [eventually_gt_atTop (discr F).natAbs] with p l hp
  have N : (Ideal.span {(p : 𝓞 F)}).absNorm = p ^ 2 := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, two]
  obtain ⟨I, max, le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) fun e => by
    rw [e, Ideal.absNorm_top] at N; have := hp.two_le; nlinarith
  obtain ⟨J, e⟩ := Ideal.dvd_iff_le.2 le
  have nz : I * J ≠ 0 := by simp [← e, hp.ne_zero]
  rw [e, map_mul] at N
  obtain ⟨k, le, n⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ N)
  let 𝔭 : Place F := ⟨I, max.isPrime, left_ne_zero_of_mul nz⟩
  interval_cases k
  · exact absurd (Ideal.absNorm_eq_one_iff.1 n) max.ne_top
  swap; exact .inr ⟨𝔭, n⟩
  rw [pow_one] at n
  have n' : J.absNorm = p := mul_left_cancel₀ hp.ne_zero (by rw [← sq, ← N, n])
  refine .inl ⟨𝔭, ⟨J, Ideal.isPrime_of_irreducible_absNorm (n' ▸ hp), right_ne_zero_of_mul nz⟩, fun same => ?_, n, n'⟩
  obtain rfl : I = J := congrArg (·.asIdeal) same
  have := Fact.mk hp
  have := map_dvd Ideal.absNorm (pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) I 2 (by simp [hp.ne_zero]) (by simp [Ideal.map_span, e, sq]))
  rw [absNorm_differentIdeal F, pow_one, n] at this
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) this).not_gt l

variable (hp : p.Prime)
include hp

theorem eq_of_split (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p) (m : (p : 𝓞 F) ∈ 𝔯.asIdeal) : 𝔯 = 𝔭 ∨ 𝔯 = 𝔮 := by
  classical
  by_contra! no
  have := prod_absNorm_le hp.pos (T := {𝔯, 𝔭, 𝔮}) (by simp [m, mem_of_eq (j := 1) (a.trans (pow_one p).symm), mem_of_eq (j := 1) (b.trans (pow_one p).symm)])
  rw [Finset.prod_insert (by simpa), Finset.prod_pair ne, two] at this
  change pnorm 𝔯 * (pnorm 𝔭 * pnorm 𝔮) ≤ _ at this
  rw [a, b, ← sq] at this
  exact (lt_mul_of_one_lt_left (pow_pos hp.pos 2) (Ideles.one_lt_pnorm 𝔯)).not_ge this

theorem eq_of_inert (a : pnorm 𝔭 = p ^ 2) (m : (p : 𝓞 F) ∈ 𝔯.asIdeal) : 𝔯 = 𝔭 := by
  classical
  by_contra no
  have := prod_absNorm_le hp.pos (T := {𝔯, 𝔭}) (by simp [m, mem_of_eq a])
  rw [Finset.prod_pair no, two, ← a] at this
  exact (lt_mul_of_one_lt_left (Ideles.one_lt_pnorm 𝔭).pos (Ideles.one_lt_pnorm 𝔯)).not_ge this

theorem mangoldt_split (ψ : Hecke F) (pos : 0 < j) (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p) :
    ψ.mangoldt (p ^ j) = Real.log p * (ψ.χ 𝔭.asIdeal ^ j + ψ.χ 𝔮.asIdeal ^ j) := by
  classical
  lift j to ℕ+ using pos
  have : powers F (p ^ (j : ℕ)) = {(𝔭, j), (𝔮, j)} := by
    ext ⟨𝔯, k⟩
    have inj := (Nat.pow_right_injective hp.two_le).eq_iff (a := k) (b := j)
    have := fun e => eq_of_split two hp ne a b (mem_of_pow_eq (𝔭 := 𝔯) (j := j) k.pos e)
    simp only [mem_powers, size, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← PNat.coe_inj]
    unfold pnorm at *; grind
  rw [Motives.Conductors.mangoldt_eq, this, Finset.sum_pair (by simpa)]
  simp only [a, b, map_pow]; ring

theorem mangoldt_inert (ψ : Hecke F) (pos : 0 < j) (a : pnorm 𝔭 = p ^ 2) :
    ψ.mangoldt (p ^ j) = Real.log p * if Even j then 2 * ψ.χ 𝔭.asIdeal ^ (j / 2) else 0 := by
  have mem {x : Power F} : x ∈ powers F (p ^ j) ↔ x.1 = 𝔭 ∧ 2 * (x.2 : ℕ) = j := by
    have inj := (Nat.pow_right_injective hp.two_le).eq_iff (a := 2 * (x.2 : ℕ)) (b := j)
    have := fun e => eq_of_inert two hp a (mem_of_pow_eq (𝔭 := x.1) (j := j) x.2.pos e)
    simp only [mem_powers, size, ← inj, pow_mul, ← a]
    exact ⟨fun e => ⟨this e, this e ▸ e⟩, fun e => e.1 ▸ e.2⟩
  rw [Motives.Conductors.mangoldt_eq]
  split_ifs with even
  · obtain ⟨k, rfl⟩ := even.two_dvd
    lift k to ℕ+ using (by omega : 0 < k)
    rw [show powers F (p ^ (2 * (k : ℕ))) = {(𝔭, k)} from Finset.ext fun x => mem.trans (by simp [Prod.ext_iff])]
    simp only [Finset.sum_singleton, a, map_pow, Nat.cast_pow, Real.log_pow, Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
  · rw [mul_zero]; exact Finset.sum_eq_zero fun x m => (even ((mem.1 m).2 ▸ even_two_mul _)).elim

end Maass.Legs.Frobenius
