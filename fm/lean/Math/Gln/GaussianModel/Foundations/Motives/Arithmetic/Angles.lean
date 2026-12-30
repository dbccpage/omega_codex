import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Module Filter

namespace Arithmetic
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

theorem trace_pow_end {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : End K V) (j : ℕ) :
    (f ^ j).trace K V = (f.charpoly.roots.map (· ^ j)).sum := by
  classical
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f j)), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict j (maps z)).symm).trans ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

variable (K) in
theorem trace_pow {R : Type*} [CommRing R] [Algebra R K] (A : Matrix n n R) (k : ℕ) :
    algebraMap R K (A ^ k).trace = ((A.charpoly.aroots K).map (· ^ k)).sum := by
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  simpa [← Matrix.toLin'_pow, Matrix.charpoly_map] using trace_pow_end (A.map (algebraMap R K)).toLin' k

theorem exists_companion {χ : ℤ[X]} (m : χ.Monic) : ∃ A : Matrix (Fin χ.natDegree) (Fin χ.natDegree) ℤ, A.charpoly = χ := by
  let f := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' m)
  refine ⟨f (.root χ), eq_of_monic_of_dvd_of_natDegree_le m (Matrix.charpoly_monic _) ?_ (by simp)⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ← map_eq_zero_iff f (Algebra.leftMulMatrix_injective _), ← aeval_algHom_apply,
    Matrix.aeval_self_charpoly]

def powerSum (χ : ℤ[X]) (k : ℕ) : ℤ := if m : χ.Monic then ((exists_companion m).choose ^ k).trace else 0

variable (K) in
theorem cast_powerSum {χ : ℤ[X]} (m : χ.Monic) (k : ℕ) : (powerSum χ k : K) = ((χ.aroots K).map (· ^ k)).sum := by
  simpa [powerSum, m, (exists_companion m).choose_spec] using trace_pow K (exists_companion m).choose k

theorem trace_eq_powerSum {F : Type*} [Field F] {χ : ℤ[X]} (m : χ.Monic) {A : Matrix n n F} (e : A.charpoly = χ.map (Int.castRingHom _)) (k : ℕ) :
    (A ^ k).trace = powerSum χ k := (algebraMap F (AlgebraicClosure F)).injective <| by
  rw [trace_pow, map_intCast, cast_powerSum _ m, e, aroots, aroots, Polynomial.map_map]; congr 4

end Arithmetic

namespace System
open Arithmetic
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r) {p : ℕ} {σ : GalQ} {z : ℂ}

def intTrace (p k : ℕ) : ℤ := powerSum (S.χ p) k

theorem eventually_good : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := eventually_primes_iff.2 S.pure

theorem frequently_good : ∃ᶠ p in atTop, S.Good p := (Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).mp S.pure

namespace Good
variable {S} (h : S.Good p)
include h

theorem rpow_pos (a : ℝ) : 0 < (p : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.2 h.prime.pos) _

theorem map_inertia (m : σ ∈ inertia p) : S.ρ σ = 1 := Motives.map_inertia S.ρ (fun _ => h.unramified) m

theorem charpoly_eq (k : IsFrobMod p σ) : (S.ρ σ).charpoly = (S.χ p).map (Int.castRingHom _) := by
  obtain ⟨τ, k, m⟩ := k
  rw [← h.charpoly k, ← mul_inv_cancel_left τ σ, map_mul, h.map_inertia m, mul_one]

theorem monic : (S.χ p).Monic :=
  let ⟨_, k⟩ := exists_isFrobenius h.prime
  monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (h.charpoly k ▸ Matrix.charpoly_monic _)

theorem natDegree_eq : (S.χ p).natDegree = r := by
  obtain ⟨_, k⟩ := exists_isFrobenius h.prime
  rw [← h.monic.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← h.charpoly k]; simp

theorem card_aroots (K : Type*) [Field K] [IsAlgClosed K] : ((S.χ p).aroots K).card = r := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, h.monic.natDegree_map, h.natDegree_eq]

theorem card_angles : (S.angles p).card = r := (Multiset.card_map ..).trans (h.card_aroots ℂ)

theorem aroots_eq : (S.χ p).aroots ℂ = (S.angles p).map ((((p : ℝ) ^ S.β : ℝ) : ℂ) * ·) := by
  simp [angles, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h.rpow_pos S.β).ne')]

theorem norm_angle (a : z ∈ S.angles p) : ‖z‖ = 1 := by
  obtain ⟨z, m, rfl⟩ := Multiset.mem_map.1 a
  rw [norm_div, h.norm_root z m, Complex.norm_of_nonneg (h.rpow_pos _).le, div_self (h.rpow_pos _).ne']

theorem isAlgebraic_angle (a : z ∈ S.angles p) : IsAlgebraic ℚ z := by
  obtain ⟨z, m, rfl⟩ := Multiset.mem_map.1 a
  have i : IsIntegral ℚ z := .tower_top (R := ℤ) ⟨_, h.monic, (mem_aroots.1 m).2⟩
  refine (i.mul (IsIntegral.of_pow two_pos ?_).inv).isAlgebraic
  rw [← h.norm_root z m, ← Complex.mul_conj']
  exact i.mul (i.map (starRingEnd ℂ).toRatAlgHom)

theorem trace_pow (f : IsFrobMod p σ) (k : ℕ) : (S.ρ (σ ^ k)).trace = S.intTrace p k :=
  map_pow S.ρ σ k ▸ trace_eq_powerSum h.monic (h.charpoly_eq f) k

theorem trace_eq (k : ℕ) : S.trace p k = (S.intTrace p k / (p : ℝ) ^ (k * S.β) : ℝ) := by
  rw [mul_comm, Real.rpow_mul_natCast p.cast_nonneg]
  simp [trace, angles, intTrace, cast_powerSum ℂ h.monic, div_pow, Multiset.sum_map_div]

theorem intTrace_eq (k : ℕ) : (S.intTrace p k : ℂ) = ((p : ℝ) ^ (k * S.β) : ℝ) * S.trace p k := by
  rw [h.trace_eq, ← Complex.ofReal_mul, mul_div_cancel₀ _ (h.rpow_pos _).ne']; simp

theorem intTrace_zero : S.intTrace p 0 = r := Int.cast_injective (α := ℂ) (by simp [h.intTrace_eq, trace, h.card_angles])

theorem norm_trace_le (k : ℕ) : ‖S.trace p k‖ ≤ r := (norm_multiset_sum_le _).trans_eq <| by
  rw [Multiset.map_map, Multiset.map_congr rfl (g := fun _ => 1) fun z m => by simp [h.norm_angle m]]; simp [h.card_angles]

theorem abs_intTrace_le (k : ℕ) : |(S.intTrace p k : ℝ)| ≤ r * (p : ℝ) ^ (k * S.β) := by
  have := h.norm_trace_le k
  rwa [h.trace_eq, Complex.norm_real, norm_div, Real.norm_of_nonneg (h.rpow_pos _).le, div_le_iff₀ (h.rpow_pos _)] at this

theorem abs_coeff_zero : |((S.χ p).coeff 0 : ℝ)| = ((p : ℝ) ^ S.β) ^ r := by
  have := congrArg normHom ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (h.monic.map (algebraMap ℤ ℂ)))
  rw [map_mul, map_multiset_prod, Multiset.map_congr (f := normHom) rfl h.norm_root, Multiset.map_const', h.card_aroots] at this
  simpa using this

end Good

theorem beta_nonneg (l : 0 < r) : 0 ≤ S.β := not_lt.1 fun b => by
  obtain ⟨p, h⟩ := S.frequently_good.exists
  have u := pow_pos (h.rpow_pos S.β) r
  have v := pow_lt_one₀ (h.rpow_pos S.β).le (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast h.prime.one_lt) b) l.ne'
  rw [← h.abs_coeff_zero] at u v
  norm_cast at u v; omega

end System
end GaussianFoundations.Motives
