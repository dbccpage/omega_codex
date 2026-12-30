import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.GramDeterminantLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open Matrix Polynomial
open ShtukaTheory.Abelian (intMat HomologyBasisIndex)

theorem factorial_mul_le {m N p : ℕ} (hp : 2 ≤ p) (h : m ≤ N) :
    m.factorial * (N * p ^ (2 * m)) ^ m ≤ p ^ (N.factorial + (N + 2 * N) * N) := by
  have pw (k : ℕ) : k ≤ p ^ k := (Nat.lt_pow_self (by omega)).le
  have a : m.factorial ≤ p ^ N.factorial := (Nat.factorial_le h).trans (pw _)
  have b : N * p ^ (2 * m) ≤ p ^ (N + 2 * N) := by
    rw [pow_add]
    exact Nat.mul_le_mul (pw _) (Nat.pow_le_pow_right (by omega) (by omega))
  have c : (p ^ (N + 2 * N)) ^ m ≤ (p ^ (N + 2 * N)) ^ N := Nat.pow_le_pow_right (Nat.pow_pos (by omega)) h
  rw [pow_add p N.factorial, pow_mul p (N + 2 * N)]
  exact Nat.mul_le_mul a ((Nat.pow_le_pow_left b m).trans c)

section
variable {n : Type} [Fintype n] [DecidableEq n] {F : Matrix n n ℤ} {P Q : ℤ[X]}

theorem sep_minpoly (s : ComplexMultiplication.Sep P) (h : aeval F P = 0) (eq : Q.map (Int.castRingHom ℚ) = minpoly ℚ (intMat ℚ F)) : ComplexMultiplication.Sep Q := by
  have z : aeval (intMat ℚ F) (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [ComplexMultiplication.aeval_intMat, h]
    exact Matrix.map_zero _ Int.cast_zero
  have d := minpoly.dvd ℚ _ z
  rw [← eq] at d
  exact Separable.of_dvd s d

theorem det_gram_minpoly (mon : Q.Monic) (s : ComplexMultiplication.Sep Q) (eq : Q.map (Int.castRingHom ℚ) = minpoly ℚ (intMat ℚ F)) :
    (gram Q.natDegree F).det ≠ 0 := by
  have li := linearIndependent_pow (K := ℚ) (intMat ℚ F)
  have z := minpoly.aeval ℚ (intMat ℚ F)
  rw [← eq] at li z
  have := det_gram_ne_zero F (mon.map _) s.squarefree z li
  rwa [mon.natDegree_map] at this

theorem natAbs_smul (mon : Q.Monic) (eq : Q.map (Int.castRingHom ℚ) = minpoly ℚ (intMat ℚ F)) {t}
    (ht : t ∈ Algebra.adjoin ℚ {intMat ℚ F}) (tr : ∀ i : ℕ, ∃ z : ℤ, (intMat ℚ F ^ i * t).trace = z) :
    ∃ u : Matrix n n ℤ, (gram Q.natDegree F).det.natAbs • t = intMat ℚ u := by
  have z := minpoly.aeval ℚ (intMat ℚ F)
  rw [← eq] at z
  obtain ⟨u, hu⟩ := det_gram_smul F (mon.map _) z ht tr
  rw [mon.natDegree_map] at hu
  generalize (gram Q.natDegree F).det = d at hu
  have e : intMat ℚ (d.sign • u) = d.sign • intMat ℚ u := map_zsmul (Int.castRingHom ℚ).mapMatrix _ _
  exact ⟨d.sign • u, by rw [e, ← hu, smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul]⟩
end

theorem aGram : GramFormPowerBound := by
  intro g
  refine ⟨(2 * g).factorial + (2 * g + 2 * (2 * g)) * (2 * g), fun p P F hp o h => ?_⟩
  obtain ⟨Q, mon, eq, root, deg⟩ := exists_minpoly F
  have card : Fintype.card (HomologyBasisIndex g) = 2 * g := by simp [two_mul]
  have sep := sep_minpoly o.separable h eq
  have one : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have le := abs_det_gram_le F h (by omega : 1 ≤ p) (fun z hz => by
    have := o.weil z hz
    nlinarith [norm_nonneg z]) Q.natDegree
  rw [card] at deg le
  exact ⟨Q, _, ⟨sep, root, deg, Int.natAbs_pos.2 (det_gram_minpoly mon sep eq), fun t => natAbs_smul mon eq,
    fun q w ρ hw n fr a ha => inertia_fixes F mon sep root hw (fun d => n (Int.natCast_dvd.1 d)) fr ha⟩,
    le.trans (factorial_mul_le hp deg)⟩

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
