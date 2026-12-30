import Gln.Reciprocity.FontaineMazur.Character.Compact.HighestWeight
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic
import Gln.ForMathlib.Lie.MatrixGroups.Theorems
import Gln.ForMathlib.Operators.QuantumControl.ClosedGroup
import Gln.ForMathlib.Operators.QuantumControl.UnitaryGroups

noncomputable section

open Polynomial Matrix Filter Topology Science.QuantumControl
open scoped Matrix.Norms.L2Operator

namespace FontaineMazurTheory.Character.Compact

variable {K n : Type} [Group K] [Fintype n] [DecidableEq n] {U : K →* Matrix n n ℂ} {r : ℕ}

theorem mem_of_pow_mem {A : Subalgebra ℂ (Matrix n n ℂ)} {g : Matrix n n ℂ} (hg : g ∈ unitary _) {m : ℕ}
    (neat : Set.InjOn (· ^ m) (spectrum ℂ g)) (mem : g ^ m ∈ A) : g ∈ A := by
  have normal := isStarNormal_of_mem_unitary hg
  obtain ⟨q, hq⟩ := exists_polynomial (g.finite_spectrum.image (· ^ m)) (Function.invFunOn (· ^ m) (spectrum ℂ g))
  have eq : aeval g (q.comp (X ^ m)) = g := by
    rw [← cfc_polynomial _ g]
    exact (cfc_congr fun z hz => by simpa using (hq _ ⟨z, hz, rfl⟩).trans (neat.leftInvOn_invFunOn hz)).trans (cfc_id ℂ g)
  rw [← eq, aeval_comp, aeval_X_pow]
  exact Algebra.adjoin_singleton_le mem (aeval_mem_adjoin_singleton ℂ _)

theorem mem_spectrum_iff (hr : 0 < r) {k : K} {Z : Multiset ℂ} (h : ∀ i : ℕ, (U k ^ i).trace = r * (Z.map (· ^ i)).sum)
    {z : ℂ} : z ∈ spectrum ℂ (U k) ↔ z ∈ Z := by
  have : (U k).charpoly.roots = r • Z :=
    (eigenvalues_eq_roots (τ := fun k => (U k).trace) (U.comp (Subgroup.subtype ⊤)) (fun _ => rfl) ⟨k, trivial⟩).symm.trans
      (eigenvalues_eq fun i => by simp [h, Multiset.map_nsmul, Multiset.sum_nsmul])
  rw [mem_spectrum_iff_isRoot_charpoly, ← mem_roots (charpoly_monic _).ne_zero, this, Multiset.mem_nsmul_of_ne_zero hr.ne']

variable [TopologicalSpace K] (hU : Continuous U) (unit : ∀ k, U k ∈ unitary _) (hr : 0 < r)
  (dense : Dense {k | ∃ Z : Multiset ℂ, IsNeat Z ∧ ∀ i : ℕ, (U k ^ i).trace = r * (Z.map (· ^ i)).sum})
include hU unit hr dense

theorem exists_eigenvalues (k : K) : ∃ (N : ℕ) (z : Fin N → ℂ), ∀ q : ℂ[X], (aeval (U k) q).trace = r * ∑ j, q.eval (z j) := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card n / r = N := ⟨_, rfl⟩
  have closed : IsClosed {p : K × (Fin N → Metric.sphere (0 : ℂ) 1) | ∀ i : ℕ, (U p.1 ^ i).trace = r * ∑ j, (p.2 j : ℂ) ^ i} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨⟨k, z⟩, h, rfl⟩ := closure_minimal (by
    rintro k ⟨Z, -, h⟩
    obtain ⟨l, rfl⟩ : ∃ l : List ℂ, l = Z := Quot.exists_rep Z
    have card : Fintype.card n = r * l.length := by exact_mod_cast (by simpa using h 0 : (Fintype.card n : ℂ) = r * l.length)
    obtain rfl : l.length = N := by rw [← hN, card, Nat.mul_div_cancel_left _ hr]
    refine ⟨⟨k, fun j => ⟨l[j.1], spectrum.subset_circle_of_unitary (unit k) ((mem_spectrum_iff hr h).2 (by simp))⟩⟩, fun i => ?_, rfl⟩
    simp [h, ← Fin.sum_univ_fun_getElem]) (isClosedMap_fst_of_compactSpace _ closed) (dense k)
  refine ⟨N, fun j => z j, fun q => ?_⟩
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, mul_add]
  | monomial i c => simp [← Algebra.smul_def, h i, ← Finset.mul_sum, mul_left_comm]

variable [IsTopologicalGroup K] [CompactSpace K]

theorem exists_lieAlgebra : ∃ 𝔨 : Submodule ℝ (Matrix n n ℂ), (∀ Z ∈ 𝔨, (Complex.I • Z).IsHermitian) ∧
    (∀ Y ∈ 𝔨, ∀ Z ∈ 𝔨, Y * Z - Z * Y ∈ 𝔨) ∧ (∀ Z ∈ 𝔨, ∃ k, U k = NormedSpace.exp Z) ∧
    ∀ k, U k ∈ Algebra.adjoin ℂ (𝔨 : Set (Matrix n n ℂ)) := by
  let _ : LieRing (Matrix n n ℂ) := LieRing.ofAssociativeRing
  have closed : IsClosed (MonoidHom.mrange U : Set (Matrix n n ℂ)) := (isCompact_range hU).isClosed
  have inv : ∀ g ∈ MonoidHom.mrange U, Ring.inverse g ∈ MonoidHom.mrange U := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k⁻¹, (Ring.inverse_unit (U.toHomUnits k)).symm⟩
  obtain ⟨𝔨, eq⟩ := exists_lieSubalgebra closed inv
  refine ⟨𝔨.toSubmodule, fun Z hZ => ?_, fun Y hY Z hZ => 𝔨.lie_mem hY hZ, fun Z hZ => by simpa using eq.le hZ 1, ?_⟩
  · obtain ⟨H, hH, rfl⟩ := (mem_lieAlgebraOf_unitaryGroup (X := Z)).1 fun t => by
      obtain ⟨k, hk⟩ := eq.le hZ t
      exact hk ▸ unit k
    simpa [smul_smul] using hH
  set A := Algebra.adjoin ℂ (𝔨.toSubmodule : Set (Matrix n n ℂ))
  have hA : IsClosed (A : Set (Matrix n n ℂ)) := A.toSubmodule.closed_of_finiteDimensional
  have near := Science.MatrixGroups.eventually_mem_of_span (H := MonoidHom.mrange U ⊓ A.toSubmonoid) inf_le_left
    (fun x hx _ => closed.closure_subset hx) inv (S := lieAlgebraOf (MonoidHom.mrange U)) (fun Z hZ t =>
      ⟨hZ t, NormedSpace.exp_mem (R := ℂ) hA (Algebra.subset_adjoin (𝔨.smul_mem t (eq.ge hZ)))⟩) Submodule.subset_span
  refine dense.induction (fun k ⟨Z, neat, h⟩ => ?_) (hA.preimage hU)
  obtain ⟨m, pos, mem⟩ := ((mapClusterPt_one_atTop_pow k).frequently ((hU.tendsto' 1 1 U.map_one).eventually near)).forall_exists_of_atTop 1
  exact mem_of_pow_mem (unit k) (fun α hα β hβ => neat α ((mem_spectrum_iff hr h).1 hα) β ((mem_spectrum_iff hr h).1 hβ) m pos)
    (U.map_pow k m ▸ (mem ⟨_, rfl⟩).2)

theorem exists_minimal [Nonempty n] : ∃ (a : MonoidAlgebra ℂ K) (P : Matrix n n ℂ), MonoidAlgebra.lift ℂ _ K U a = P ∧
    P * P = P ∧ r ≤ P.trace.re ∧ ∀ k, ∃ c : ℂ, P * U k * P = c • P := by
  classical
  obtain ⟨𝔨, skew, bracket, exp, span⟩ := exists_lieAlgebra hU unit hr dense
  obtain ⟨D, x, t, P, hP, trace, ⟨a₀, zero⟩, mem, idem, compress⟩ := exists_highestWeight 𝔨 skew bracket
  have small (b : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s * (b - t) ∈ Set.Ioc (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds ((continuous_mul_const _).tendsto' 0 0 (zero_mul _) (Ioc_mem_nhds (by simp [Real.pi_pos]) Real.pi_pos))
  obtain ⟨s, hs, ne⟩ := ((eventually_all.2 fun a => small (x a)).and self_mem_nhdsWithin).exists
  let y a := Complex.exp (s * (Complex.I * (x a - t)))
  have hy a : y a = y a₀ ↔ x a = 0 := by
    refine ⟨fun h => ?_, fun h => by simp [y, h, zero]⟩
    have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using (hs a).1) (by simpa using (hs a).2)
      (by simpa using (hs a₀).1) (by simpa using (hs a₀).2) h
    rw [mul_right_inj' (by simpa using ne), mul_right_inj' Complex.I_ne_zero] at this
    simpa [zero] using this
  obtain ⟨k, hk⟩ := exp _ (𝔨.smul_mem s mem)
  replace hk : U k = D y := by
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    rw [hk, ← D.map_smul_of_tower]
    refine (NormedSpace.map_exp D D.toLinearMap.continuous_of_finiteDimensional _).symm.trans (congrArg D ?_)
    ext a; simp [y, Complex.exp_eq_exp_ℂ]
  obtain ⟨N, z, hz⟩ := exists_eigenvalues hU unit hr dense k
  obtain ⟨q, hq⟩ := exists_polynomial ((Set.finite_range y).union (Set.finite_range z)) fun w => if w = y a₀ then 1 else 0
  have eq : aeval (U k) q = P := by simp only [hk, aeval_diagonal, hP, hq _ (.inl ⟨_, rfl⟩), hy]
  refine ⟨aeval (MonoidAlgebra.of ℂ K k) q, P, by rw [← aeval_algHom_apply, MonoidAlgebra.lift_of, eq], idem, ?_,
    fun k => compress _ (span k)⟩
  have count := hz q
  simp only [eq, hP, trace, hq _ (.inr ⟨_, rfl⟩), Finset.sum_boole] at count ⊢
  norm_cast at count ⊢
  exact Nat.le_of_dvd (Finset.card_pos.2 ⟨a₀, by simp [zero]⟩) ⟨_, count⟩

end FontaineMazurTheory.Character.Compact
