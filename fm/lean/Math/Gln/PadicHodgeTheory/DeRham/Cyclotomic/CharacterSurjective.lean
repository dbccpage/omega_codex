import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Character

noncomputable section

namespace DeRhamLocal.ChainAux

open Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : 0 < 𝐪 := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem eps_pow_eq_iff (n a b : ℕ) :
    (eps p).1 n ^ a = (eps p).1 n ^ b ↔ (a : ZMod (p ^ n)) = (b : ZMod (p ^ n)) := by
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hf : IsOfFinOrder ((eps p).1 n) := (eps_prim n).isOfFinOrder hp
  rw [ZMod.natCast_eq_natCast_iff, hf.pow_eq_pow_iff_modEq, ← (eps_prim n).eq_orderOf]

theorem norm_pow_le (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    {x : PadicAlgCl p} (hx : x ∈ K) (lt : ‖x‖ < 1) : ‖x‖ ^ Module.finrank ℚ_[p] K ≤ 𝐪 := by
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hi
  have hD : (minpoly ℚ_[p] x).natDegree ≤ Module.finrank ℚ_[p] K := by
    have := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : K)
    rwa [IntermediateField.minpoly_eq] at this
  have e : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hd.ne']
  refine (pow_le_pow_of_le_one (norm_nonneg _) lt.le hD).trans ?_
  have h1 : ‖(minpoly ℚ_[p] x).coeff 0‖ < 1 := e ▸ pow_lt_one₀ (norm_nonneg _) lt hd.ne'
  rw [e]
  have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one ((minpoly ℚ_[p] x).coeff 0) 0).1 (by simpa using h1)
  simpa using this

theorem aeval_cyclotomic {n : ℕ} {ζ : PadicAlgClIntegers₃ p} (h : IsPrimitiveRoot ζ (p ^ n)) :
    aeval (ζ : PadicAlgCl p) (cyclotomic (p ^ n) ℚ_[p]) = 0 := by
  have h' : IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ n) :=
    h.map_of_injective (f := (integralClosure ℤ_[p] (PadicAlgCl p)).val) Subtype.val_injective
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact h'.isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos n)

theorem minpoly_eq {n : ℕ} {ζ : PadicAlgClIntegers₃ p} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    minpoly ℚ_[p] (ζ : PadicAlgCl p) = cyclotomic (p ^ (n + 1)) ℚ_[p] := by
  have hp : p.Prime := Fact.out
  have hi : IsIntegral ℚ_[p] (ζ : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (cyclotomic.monic _ _)
    (minpoly.dvd _ _ (aeval_cyclotomic h)) ?_).symm
  have fin := adjoin.finiteDimensional hi
  have nm : ‖(ζ : PadicAlgCl p) - 1‖ = 𝐪 ^ (1 / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
    rw [← norm_primitiveRoot_sub_one h, ← PadicComplex.norm_extends]
    congr 1
    exact (map_sub (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (by rw [map_one]; rfl)
  have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pos : 0 < ((p : ℝ) - 1) * (p : ℝ) ^ n := mul_pos (by linarith) (by positivity)
  have := norm_pow_le ℚ_[p]⟮(ζ : PadicAlgCl p)⟯ (sub_mem (mem_adjoin_simple_self _ _) (one_mem _))
    (nm ▸ Real.rpow_lt_one q_pos.le q_lt_one (one_div_pos.2 pos))
  rw [nm, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le, adjoin.finrank hi] at this
  conv_rhs at this => rw [← Real.rpow_one 𝐪]
  rw [Real.rpow_le_rpow_left_iff_of_base_lt_one q_pos q_lt_one, one_div_mul_eq_div, one_le_div pos] at this
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp, ← Nat.cast_le (α := ℝ), Nat.cast_mul,
    Nat.cast_sub hp.one_le]
  push_cast
  linarith

theorem exists_chi_near (u : ℤ_[p]ˣ) (n : ℕ) : ∃ g : PadicAbsoluteGaloisGroup₃ p, ‖(chi p g : ℤ_[p]) - u‖ ≤ 𝐪 ^ (n + 1) := by
  have e (x : ℤ_[p]) : PadicInt.toZModPow (n + 1) x = (x.appr (n + 1) : ZMod (p ^ (n + 1))) := rfl
  have co : ((u : ℤ_[p]).appr (n + 1)).Coprime (p ^ (n + 1)) := by
    rw [← ZMod.isUnit_iff_coprime, ← e]
    exact u.isUnit.map _
  have h := (eps_prim (p := p) (n + 1)).pow_of_coprime _ co
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[p])
    (Algebra.IsAlgebraic.isAlgebraic (((eps p).1 (n + 1) : PadicAlgClIntegers₃ p) : PadicAlgCl p))
    (by rw [minpoly_eq (eps_prim (n + 1))]; exact aeval_cyclotomic h)
  refine ⟨g, ?_⟩
  have hg' : g • (eps p).1 (n + 1) = (eps p).1 (n + 1) ^ (u : ℤ_[p]).appr (n + 1) := Subtype.ext hg
  rw [smul_eps, eps_pow_eq_iff, ← e, ← e, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hg'
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at hg'

theorem chi_onto : Function.Surjective (chi p) := by
  intro u
  have h1 : Continuous (chi p) := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)
  have h2 : Continuous fun g => (chi p g : ℤ_[p]) := Units.continuous_val.comp h1
  have cl := (isCompact_range h2).isClosed
  have mem : (u : ℤ_[p]) ∈ closure (Set.range fun g => (chi p g : ℤ_[p])) := by
    refine Metric.mem_closure_iff.2 fun η pos => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
    obtain ⟨g, hg⟩ := exists_chi_near u n
    refine ⟨_, ⟨g, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hg.trans (pow_le_pow_of_le_one q_pos.le q_lt_one.le n.le_succ)).trans_lt hn
  obtain ⟨g, hg⟩ := cl.closure_eq ▸ mem
  exact ⟨g, Units.ext hg⟩

end DeRhamLocal.ChainAux
