import Gln.GaussianModel.Foundations.Hecke.LaplaceTransforms
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth
import Gln.GaussianModel.Foundations.ArtinReciprocity.RayClassGroups

noncomputable section
namespace RankTwoForms.FewZeros
open GaussianFoundations GaussianFoundations.Statement Hecke NumberField Filter Complex Ideal
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

variable (E) in
def archTypes : Submonoid (E → ℂ) where
  carrier := {f | ∃ t n, ∀ a ≠ 0, f a = arch t n a}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := fun ⟨t, n, e⟩ ⟨t', n', e'⟩ => ⟨t + t', n + n', fun a z => by simp [arch_add z, e a z, e' a z]⟩

theorem wave_mem_archTypes (t n) (σ : E →+* ℂ) : (fun a => unitaryComplexCharacter t n (σ a)) ∈ archTypes E := by
  classical
  have k n (w : InfinitePlace E) (a : E) : arch (Pi.single w t) (Pi.single w n) a = unitaryComplexCharacter t n (w.embedding a) :=
    (Fintype.prod_eq_single w fun v ne => by simp [ne]).trans (by simp)
  obtain e | e := InfinitePlace.embedding_mk_eq σ
  · exact ⟨_, _, fun a _ => (e ▸ k n (.mk σ) a).symm⟩
  · exact ⟨_, _, fun a z => .symm <| (k (-n) (.mk σ) a).trans (by rw [e, ComplexEmbedding.conjugate_coe_eq, unitaryChar_conj (by simpa), neg_neg])⟩

theorem arch_norm_mem (t n) : (fun a => arch t n (Algebra.norm K a)) ∈ archTypes E := by
  simp only [arch_apply, ← Finset.prod_fn]
  refine prod_mem fun v _ => ?_
  let := v.embedding.toAlgebra
  convert prod_mem (t := .univ) fun (σ : E →ₐ[K] ℂ) _ => wave_mem_archTypes (t v) (n v) σ.toRingHom with a
  rw [Finset.prod_apply, show v.embedding _ = _ from Algebra.norm_eq_prod_embeddings K ℂ a]
  exact map_prod (⟨⟨unitaryComplexCharacter _ _, unitaryComplexCharacter_one⟩, fun _ _ => unitaryComplexCharacter_mul⟩ : ℂ →* ℂ) ..

variable (E) in
theorem exists_baseChange (ψ : Hecke K) : ∃ φ : Hecke E, ∀ 𝔞, IsCoprime 𝔞 φ.𝔪 → φ.χ 𝔞 = ψ.χ (relNorm (𝓞 K) 𝔞) := by
  classical
  let r := ψ.𝔪.absNorm
  have le : span {(r : 𝓞 K)} ≤ ψ.𝔪 := span_singleton_absNorm_le _
  obtain ⟨t, n, e⟩ := arch_norm_mem (E := E) ψ.t ψ.n
  let f (𝔞 : Ideal (𝓞 E)) := if Artin.Away r 𝔞 then ψ.χ (relNorm (𝓞 K) 𝔞) else 0
  have k {𝔞} (a : Artin.Away r 𝔞) : f 𝔞 = _ := ite_eq_left a
  refine ⟨⟨⟨⟨f, by simp [f]⟩, by simp [f, Artin.Away], fun a b => by simp only [f, Artin.away_mul, map_mul, ite_zero_mul_ite_zero]⟩, span {(r : 𝓞 E)},
    by simpa using (ψ.absNorm_pos.ne' : r ≠ 0), fun 𝔞 z c => ?_, fun 𝔞 c => ite_eq_right (mt Artin.away_iff_isCoprime.1 c), t, n, fun a z m => ?_⟩,
    fun 𝔞 c => k (Artin.away_iff_isCoprime.2 c)⟩
  · have a := Artin.away_iff_isCoprime.2 c
    exact (congrArg norm (k a)).trans (ψ.norm_eq _ (by simpa) (coprime_mono (Artin.away_iff_isCoprime.1 (Artin.away_relNorm.2 a)) le))
  have d := mem_span_singleton.1 m
  refine (k (Artin.away_span d)).trans ?_
  rw [← arch_eq, ← e _ (by simpa), relNorm_singleton, ψ.eq_arch (by simpa) (le (mem_span_singleton.2 (Artin.dvd_intNorm_sub_one ψ.absNorm_pos d))),
    RingOfIntegers.coe_eq_algebraMap, Algebra.algebraMap_intNorm (L := E)]

variable (E) in
theorem exists_hecke_under (χ : Ideles.Class K →ₜ* Circle) : ∃ φ : Hecke E, ∀ v : Ideles.Place E, v.asIdeal.absNorm.Prime → IsCoprime v.asIdeal φ.𝔪 →
    φ.χ v.asIdeal = χ (Ideles.primeClass (v.under (𝓞 K))) := by
  obtain ⟨ψ, h⟩ := HeckeCharacters₂.exists_matches χ
  refine (exists_baseChange E ψ).imp fun φ e v p c => ?_
  rw [← absNorm_relNorm (𝓞 K)] at p
  have k := e _ c
  rw [((isPrime_of_irreducible_absNorm p).isMaximal (mt absNorm_eq_zero_iff.2 p.ne_zero)).eq_of_le (v.under (𝓞 K)).isPrime.ne_top (relNorm_le_comap ..)] at k
  rw [k, h.prime (ψ.ne_zero_iff.1 (k ▸ φ.ne_zero_iff.2 ⟨v.ne_bot, c⟩)).2]

theorem exists_monomial {ι : Type} [Fintype ι] (ψ : ι → Hecke K) (k : ι → ℤ) : ∃ φ : Hecke K, ∏ i, (ψ i).𝔪 ≤ φ.𝔪 ∧ φ.t = ∑ i, k i • (ψ i).t ∧
    φ.n = ∑ i, k i • (ψ i).n ∧ ∀ 𝔞 ≠ ⊥, (∀ i, IsCoprime 𝔞 (ψ i).𝔪) → φ.χ 𝔞 = ∏ i, (ψ i).χ 𝔞 ^ k i := by
  classical
  have m : k ∈ AddSubgroup.closure (.range (Pi.basisFun ℤ ι)) := by rw [← Submodule.span_int_eq_addSubgroupClosure]; simp
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨ψ i, prod_le_inf.trans (Finset.inf_le (by simp)), by simp [Pi.single_apply]⟩
  | zero => exact ⟨1, by simp +contextual [one_χ]⟩
  | add k l _ _ a b =>
    obtain ⟨φ, m, t, n, e⟩ := a; obtain ⟨φ', m', t', n', e'⟩ := b
    refine ⟨φ * φ', le_inf m m', ?_, ?_, fun 𝔞 z c => by simp [e 𝔞 z c, e' 𝔞 z c, zpow_add₀ ((ne_zero_iff _).2 ⟨z, c _⟩), Finset.prod_mul_distrib]⟩ <;>
      simp only [mul_t, mul_n, t, t', n, n', Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | neg k _ a =>
    obtain ⟨φ, m, t, n, e⟩ := a
    exact ⟨φ⁻¹, m, by simp [t], by simp [n], fun 𝔞 z c => by simp [e 𝔞 z c, ← inv_eq_conj (Hecke.norm_eq _ 𝔞 z (c _))]⟩

theorem exists_products {ι : Type} [Fintype ι] (ψ : ι → Hecke K) : ∃ C ≥ 0, ∀ k : ι → ℤ, ∃ φ : Hecke K,
    (∀ 𝔞 ≠ ⊥, (∀ i, IsCoprime 𝔞 (ψ i).𝔪) → φ.χ 𝔞 = ∏ i, (ψ i).χ 𝔞 ^ k i) ∧
    ∀ X ≥ (1 : ℝ), (∀ i, |(k i : ℝ)| ≤ X) → ∀ s, ‖s‖ ≤ X → φ.logCond s ≤ C * (1 + Real.log X) := by
  let ω := power 0 (∏ i, (ψ i).𝔪) (Finset.prod_ne_zero_iff.2 fun i _ => (ψ i).ne_bot)
  obtain ⟨A, a, e⟩ : ∃ A > 0, A = 3 + ∑ i, ‖(ψ i).n‖ + ∑ i, ‖(ψ i).t‖ := ⟨_, by positivity, rfl⟩
  refine ⟨Real.log ω.level + Module.finrank ℚ K * (A + 1), by positivity, fun k => (exists_monomial ψ k).imp fun φ ⟨m, t, n, h⟩ => ⟨h, fun X x l s u => ?_⟩⟩
  have b {M : Type} [NormedAddCommGroup M] (f : ι → InfinitePlace K → M) v : ‖(∑ i, k i • f i) v‖ ≤ X * ∑ i, ‖f i‖ := (norm_le_pi_norm ..).trans <| by
    rw [Finset.mul_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_zsmul_le ..).trans (mul_le_mul_of_nonneg_right (l i) (norm_nonneg _))
  have o := Real.log_nonneg x
  rw [add_mul, mul_assoc, ← sum_mult, Finset.sum_mul, logCond]
  gcongr ?_ + ∑ v, _ * ?_ with v
  · refine le_trans (Real.log_le_log (mod_cast φ.level_pos) (Nat.cast_le.2 ?_)) (le_mul_of_one_le_right (by positivity) (by simpa))
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd ω.absNorm_pos (absNorm_dvd_absNorm_of_le m))
  have c : ‖φ.shift v‖ ≤ ‖φ.n v‖ + ‖φ.t v‖ := by
    rw [shift, norm_div]
    refine (div_le_self (norm_nonneg _) (by simpa using InfinitePlace.one_le_mult)).trans (norm_sub_le_of_le ?_ (by simp))
    rw [Complex.norm_natCast, Int.norm_eq_abs]; norm_cast; rw [Hecke.order]; grind
  have : 2 + ‖s + φ.shift v‖ ≤ A * X := by rw [t, n] at c; rw [e]; linarith [norm_add_le s (φ.shift v), b (fun i => (ψ i).t) v, b (fun i => (ψ i).n) v]
  grw [this, Real.log_mul a.ne' (by positivity), Real.log_le_self a.le]; nlinarith

end RankTwoForms.FewZeros
