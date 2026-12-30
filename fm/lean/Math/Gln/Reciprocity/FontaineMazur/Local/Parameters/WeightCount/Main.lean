import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.WeilCharacters
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.Monodromy
import Gln.Reciprocity.FontaineMazur.Local.Parameters.EulerFactors

open scoped Classical ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {p : Nat.Primes}
  {P : Parameter 𝔔} {t : ℕ → (𝔔 p).group → ℂ}

open Count

omit [IsAlgClosed Ω] in
theorem Parameter.Dominates.primitive_le (h : P.Dominates p t) (bounded : P.IsBounded (1 / 2)) {t' : ℕ → (𝔔 p).group → ℂ}
    (eq : ∀ j φ, 0 < j → HasDegree j φ → P.trace p j φ = t' j φ) {ω : ℂ} (ne : ω ≠ 0) (one : ‖ω‖ = 1) :
    Count.primitive t ne ≤ Count.primitive t' ne := by
  obtain ⟨M, mean, le⟩ := h
  have left : Count.primitive t ne = M.count ω - M.count (ω / (p : ℕ)) := by
    rw [Count.primitive, Count.coeff_congr ne (v := Count.powers M - fun j => ((p : ℕ) : ℂ) ^ j * Count.powers M j)
      fun j pos => by rw [mean j pos, one_sub_mul]; rfl, map_sub, coeff_powers, coeff_mul_powers ne (Nat.cast_ne_zero.2 p.2.ne_zero)]
    simp
  have out : ω ∉ (P.roots p).map fun β => ((p : ℕ) : ℂ) / conj β := fun m => by
    obtain ⟨β, root, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_div, Complex.norm_natCast, Complex.norm_conj] at one
    exact ((bounded.norm_root root).trans_le (Real.rpow_le_self_of_one_le (mod_cast p.2.one_le) (by norm_num))).ne' (eq_of_div_eq_one one)
  have right : Count.primitive t' ne = (P.roots p).count ω := by
    rw [Count.primitive, Count.coeff_congr ne (v := Count.powers (P.roots p) - Count.powers ((P.roots p).map fun β => ((p : ℕ) : ℂ) / conj β)),
      map_sub, coeff_powers, coeff_powers, Multiset.count_eq_zero.2 out]
    · simp
    intro j pos
    rw [← PrimeAbove.integral_congr fun φ => eq j φ pos, bounded.mul_integral_trace p pos]
    simp [Count.powers, Parameter.powerSum]
  rw [left, right, sub_le_iff_le_add']
  exact_mod_cast le ω one

theorem IsTemperedCharacter.matches_of_dominates (h : IsTemperedCharacter t P.rank) (bounded : P.IsBounded (1 / 2))
    (twists : ∀ (i : ℕ) (H : Subgroup Gal(Ω/ℚ)), IsOpen (H : Set Gal(Ω/ℚ)) → ∃ R : Parameter 𝔔, R.IsBounded (1 / 2) ∧
      (∀ j φ, 0 < j → HasDegree j φ → R.trace p j φ = P.trace p j φ * special p i j * fixedCount H φ.val) ∧
      R.Dominates p fun j φ => t j φ * special p i j * fixedCount H φ.val) :
    (∀ a ∈ P.finite p, a.shift.re = 0) ∧ ∀ j φ, 0 < j → HasDegree j φ → P.trace p j φ = t j φ ∧
      ∀ E, HasEigenvalues t P.rank j φ E → ∀ k, P.traceOn p k j φ = (E - E.map (((p : ℕ) : ℂ) ^ (j * k) * ·)).sum := by
  have same {j φ} : 0 < j → HasDegree j φ → t j φ = P.trace p j φ :=
    eq_of_primitive_le h (Count.isWeilFunction p P) (fun j φ => ⟨_, Count.hasEigenvalues bounded j φ, flip_lines bounded j φ⟩)
      fun i H hH _ ne one =>
        have ⟨_, b, eq, dom⟩ := twists i H hH
        dom.primitive_le b eq ne one
  have unique {j φ E} (pos : 0 < j) (deg : HasDegree j φ) (k : HasEigenvalues t P.rank j φ E) : E = Count.lines P j φ .range :=
    eigenvalues_unique k (Count.hasEigenvalues bounded j φ) fun m m0 => same (Nat.mul_pos pos m0) (deg.pow m)
  have tempered : ∀ a ∈ P.finite p, a.shift.re = 0 := by
    obtain ⟨φ, deg⟩ := (𝔔 p).exists_degree 1
    obtain ⟨E, k, -, int⟩ := h.eigenvalues one_pos deg
    obtain rfl := unique one_pos deg k
    exact fun _ => re_shift_eq_zero bounded int
  exact ⟨tempered, fun j φ pos deg => ⟨(same pos deg).symm, fun E k => unique pos deg k ▸ Count.traceOn_eq tempered pos⟩⟩

end FontaineMazurTheory.Local.Parameters
