import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Abelian.Reference.Ordinary
open Polynomial Filter

theorem exists_prime_dvd_eval {f : ℤ[X]} (hf : f.natDegree ≠ 0) (N : ℕ) :
    ∃ (p : ℕ) (n : ℤ), N ≤ p ∧ p.Prime ∧ (p : ℤ) ∣ f.eval n := by
  by_cases h : f.eval 0 = 0
  · obtain ⟨p, le, hp⟩ := Nat.exists_infinite_primes N
    exact ⟨p, 0, le, hp, by simp [h]⟩
  set c := f.eval 0
  have ne : f ^ 2 - C (c ^ 2) ≠ 0 := fun e => hf <| by
    have := congrArg natDegree e
    rw [natDegree_sub_C] at this
    simpa using this
  obtain ⟨x, hx⟩ := ((f ^ 2 - C (c ^ 2)).roots.toFinset.finite_toSet.preimage
    (mul_right_injective₀ (a := c * N.factorial) (by positivity)).injOn).exists_notMem
  obtain ⟨y, hy⟩ := sub_dvd_eval_sub (c * N.factorial * x) 0 f
  have e : f.eval (c * N.factorial * x) = c * (N.factorial * (x * y) + 1) := by linear_combination hy
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd (n := (N.factorial * (x * y) + 1).natAbs) fun u => hx <| by
    rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots ne]
    simp [e, mul_pow, Int.isUnit_sq (Int.isUnit_iff_natAbs_eq.2 u)]
  rw [← Int.natCast_dvd] at dvd
  refine ⟨p, _, not_lt.1 fun lt => hp.not_dvd_one ?_, hp, e ▸ dvd.mul_left c⟩
  exact_mod_cast (dvd_add_right ((Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hp.pos lt.le)).mul_right _)).1 dvd

theorem exists_generator {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) :
    ∃ a : Qbar, IsIntegral ℤ a ∧ ∀ σ : GalQ, σ a = a → σ ∈ H := by
  obtain ⟨K, _, rfl⟩ := Galois.exists_fixingSubgroup o
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨n, hn, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b.gen.1)).exists_integral_multiple
  refine ⟨_, h, fun σ e x => ?_⟩
  exact DFunLike.congr_fun (b.algHom_ext (f := σ.toAlgHom.comp K.val) (g := K.val) (by simpa [hn] using e)) x

theorem exists_isFrob_mem {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) (N : ℕ) :
    ∃ (v : AlgebraicPrime) (σ : H), N ≤ v.p ∧ v.IsFrob σ := by
  classical
  obtain ⟨a, ha, gen⟩ := exists_generator o
  have mon := minpoly.monic ha
  let s := ((minpoly ℤ a).aroots Qbar).toFinset
  have mem (b) : b ∈ s ↔ aeval b (minpoly ℤ a) = 0 := by simp only [s, Multiset.mem_toFinset, mem_aroots, and_iff_right mon.ne_zero]
  obtain ⟨N', big⟩ := eventually_atTop.1 <| (eventually_ge_atTop N).and <|
    s.eventually_all.2 fun b _ => s.eventually_all.2 fun c _ => eventually_integral (b - c)⁻¹
  obtain ⟨p, n, le, hp, dvd⟩ := exists_prime_dvd_eval (minpoly.natDegree_pos ha).ne' N'
  obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = p := ⟨_, AlgebraicPrime.base_p (.inr hp)⟩
  obtain ⟨b, hb, near⟩ : ∃ b ∈ s, v.abs (n - b) < 1 := by
    by_contra! h
    refine ((AlgebraicPrime.abs_intCast_lt_iff hp _).2 dvd).not_ge ?_
    have := (IsAlgClosed.splits ((minpoly ℤ a).map (algebraMap ℤ Qbar))).eval_eq_prod_roots_of_monic (mon.map _) n
    rw [eval_intCast_map, eq_intCast, Int.cast_id] at this
    rw [this, map_multiset_prod, Multiset.map_map]
    exact Multiset.one_le_prod (Multiset.forall_mem_map_iff.2 fun b hb => h b (Multiset.mem_toFinset.2 hb))
  have F := AlgebraicPrime.isFrob_frob hp
  have fix : v.frob b = b := by
    by_contra ne
    have near' : v.abs (v.frob b - n) < 1 := by rwa [← F.abs_apply, map_sub, map_intCast, v.abs.map_sub] at near
    have := (big _ le).2 (v.frob b) ((mem _).2 <| by
      have := aeval_algHom_apply (v.frob : Qbar →+* Qbar).toIntAlgHom b (minpoly ℤ a)
      rwa [(mem b).1 hb, map_zero] at this) b hb v rfl
    rw [map_inv₀, inv_le_one₀ (v.abs.pos (sub_ne_zero.2 ne))] at this
    exact this.not_gt (AlgebraicPrime.abs_sub_lt_trans hp near' near)
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := b) (y := a) (Algebra.IsAlgebraic.isAlgebraic _) <| by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, aeval_map_algebraMap, ← mem]
  exact ⟨g⁻¹ • v, ⟨g⁻¹ * v.frob * g⁻¹⁻¹, gen _ (by simp [hg, fix, AlgEquiv.symm_apply_eq])⟩, (big _ le).1, F.conj _⟩

end ShtukaTheory.Abelian.Reference.Ordinary
