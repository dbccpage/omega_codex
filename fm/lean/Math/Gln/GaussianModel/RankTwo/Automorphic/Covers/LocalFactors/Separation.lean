import Gln.GaussianModel.Foundations.Hecke.LFunctions.Basic

noncomputable section
namespace Automorphic.Local
open NumberField NumberField.Units dirichletUnitTheorem GaussianFoundations.Statement Hecke Finset Classical
open Complex (I exp arg)
open scoped Real
variable {F : Type} [Field F] [NumberField F] {t : InfinitePlace F → ℝ} {n : InfinitePlace F → ℤ}

theorem exists_generator {𝔞 : Ideal (𝓞 F)} (h : 𝔞 ≠ ⊥) : ∃ a ≠ 0, 𝔞 ^ classNumber F = .span {a} := by
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff _).1 ((map_pow ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h⟩ (classNumber F)).trans pow_card_eq_one)
  exact ⟨a, fun z => pow_ne_zero _ h (e.trans (by simp [z])), e⟩

def Unramified (θ : F → ℂ) (ψ : Hecke F) : Prop := ψ.𝔪 = ⊤ ∧ ∀ {𝔞 a}, a ≠ 0 → 𝔞 ^ classNumber F = .span {a} → ψ.χ 𝔞 = θ (a : 𝓞 F)

theorem exists_unramified (h : ∀ u : (𝓞 F)ˣ, arch t n (u : F) = 1) : ∃ ψ, Unramified (arch t n) ψ := by
  choose! g ne e using fun 𝔞 => exists_generator (F := F) (𝔞 := 𝔞)
  let χ 𝔞 := if 𝔞 = ⊥ then 0 else arch t n (g 𝔞 : F)
  have key {𝔞 a} (z : a ≠ 0) (k : 𝔞 ^ classNumber F = .span {a}) : χ 𝔞 = arch t n ((a : 𝓞 F) : F) := by
    have b : 𝔞 ≠ ⊥ := ne_zero_pow (classNumber_ne_zero F) (by simpa [k])
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.1 ((e 𝔞 b).symm.trans k)
    simp [χ, b, h u]
  refine ⟨⟨⟨⟨χ, by simp [χ]⟩, (key one_ne_zero (by simp [-Ideal.one_eq_top, Ideal.one_eq_top.symm])).trans (by simp), fun 𝔞 𝔟 => ?_⟩, ⊤, top_ne_bot,
    fun 𝔞 b _ => ?_, fun 𝔞 k => (k (coprime_top 𝔞)).elim, classNumber F • t, classNumber F • n, fun a z _ => ?_⟩, rfl, key⟩
  · by_cases! z : 𝔞 = ⊥ ∨ 𝔟 = ⊥
    · obtain rfl | rfl := z <;> simp [χ]
    refine (key (mul_ne_zero (ne 𝔞 z.1) (ne 𝔟 z.2)) (by rw [mul_pow, e _ z.1, e _ z.2, Ideal.span_singleton_mul_span_singleton])).trans (by simp [χ, z])
  · exact (congrArg _ (key (ne 𝔞 b) (e 𝔞 b))).trans (norm_arch (by simpa using ne 𝔞 b))
  refine (key (pow_ne_zero _ z) (Ideal.span_singleton_pow ..)).trans (.trans ?_ arch_eq)
  generalize classNumber F = k
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, arch_add (by simpa), ← ih]; simp [pow_succ]

def coords (a : F) : Fin (rank F) → ℝ := ((basisUnitLattice F).ofZLatticeBasis ℝ _).equivFun fun w => w.1.mult * Real.log (w.1 a)

theorem coords_mul {a b : F} (h : a ≠ 0) (k : b ≠ 0) : coords (a * b) = coords a + coords b := by
  simp only [coords, ← map_add]; congr 1; ext w; simp [Real.log_mul, h, k, mul_add]

theorem coords_unit (ζ : torsion F) (k : Fin (rank F) → ℤ) : coords ((ζ * ∏ i, fundSystem F i ^ k i : (𝓞 F)ˣ) : F) = fun i => (k i : ℝ) := by
  rw [coords, ← LinearEquiv.eq_symm_apply]
  change logEmbedding F (.ofMul (ζ * ∏ i, fundSystem F i ^ k i)) = _
  simp only [ofMul_mul, map_add, logEmbedding_eq_zero_iff.2 ζ.2, ofMul_prod, map_sum, ofMul_zpow, map_zsmul, logEmbedding_fundSystem]
  simp [Int.cast_smul_eq_zsmul]

theorem exists_unramified_exp_mul_wave (z : Fin (rank F) → ℝ) (m : ℕ) (h : ∀ i, exp (z i * I) * unitaryComplexCharacter 0 (torsionOrder F * m) (w₀.embedding (fundSystem F i : F)) = 1) :
    ∃ ψ, Unramified (fun a : F => exp ((z ⬝ᵥ coords a : ℝ) * I) * unitaryComplexCharacter 0 (torsionOrder F * m) (w₀.embedding a)) ψ := by
  let l := dotProductBilin ℝ ℝ z ∘ₗ ((basisUnitLattice F).ofZLatticeBasis ℝ _).equivFun.toLinearMap
  obtain ⟨t, n, e⟩ : ∃ t n, ∀ a : F, a ≠ 0 → arch t n a = exp ((z ⬝ᵥ coords a : ℝ) * I) * unitaryComplexCharacter 0 (torsionOrder F * m) (w₀.embedding a) := by
    refine ⟨fun w => if h : w = w₀ then 0 else w.mult * l fun j => if ⟨w, h⟩ = j then 1 else 0, Pi.single w₀ (torsionOrder F * m), fun a ne => ?_⟩
    simp only [arch_apply, fun (w : InfinitePlace F) t n => unitaryComplexCharacter_eq (t := t) (n := n) ((map_ne_zero w.embedding).2 ne), prod_mul_distrib,
      ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum]
    congr 1
    · congr 3; refine .trans ?_ (l.pi_apply_eq_sum_univ _).symm
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]; simp only [dite_true, zero_mul, zero_add]
      exact sum_congr rfl fun w _ => by simp [w.2, InfinitePlace.norm_embedding_eq]; ring
    · rw [Fintype.prod_eq_single w₀] <;> simp +contextual
  obtain ⟨ψ, top, k⟩ := exists_unramified (t := t) (n := n) fun u => by
    let θ := ((arch t n).comp ((algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom _)))
    obtain ⟨⟨ζ, k⟩, rfl, -⟩ := exist_unique_eq_mul_prod F u
    refine θ.ker.mul_mem ((e _ (coe_ne_zero _)).trans ?_) (prod_mem fun i _ => zpow_mem ((e _ (coe_ne_zero _)).trans ?_) _)
    · have c : coords (ζ.1 : F) = 0 := by simpa using! coords_unit ζ 0
      have p : w₀.embedding (ζ.1 : F) ^ torsionOrder F = 1 := by rw [← map_pow, ← Units.coe_pow, pow_torsionOrder_eq_one F ζ.2]; simp
      simp [c, unitaryComplexCharacter, zpow_mul, Complex.norm_eq_one_of_pow_eq_one p (torsionOrder_ne_zero F), p]
    · have c : coords (fundSystem F i : F) = fun j => if j = i then 1 else 0 := by simpa using coords_unit 1 fun j => if j = i then 1 else 0
      simpa [c, dotProduct] using h i
  exact ⟨ψ, top, fun z g => (k z g).trans (e _ (by simpa))⟩

variable (F) in
theorem exists_separate : ∃ ψ : Option (Fin (rank F)) → Hecke F, (∀ i, (ψ i).𝔪 = ⊤) ∧
    ∀ 𝔞 ≠ ⊥, ∀ 𝔟 ≠ ⊥, Ideal.absNorm 𝔞 = Ideal.absNorm 𝔟 → (∀ i, (ψ i).χ 𝔞 = (ψ i).χ 𝔟) → 𝔞 = 𝔟 := by
  choose ψ top hψ using fun i => exists_unramified_exp_mul_wave (F := F) (Pi.single i (2 * π)) 0 fun j => by by_cases e : j = i <;> simp [e]
  obtain ⟨φ, top', hφ⟩ := exists_unramified_exp_mul_wave (F := F) (fun i => -(unitaryComplexCharacter 0 (torsionOrder F * (1 : ℕ)) (w₀.embedding (fundSystem F i : F))).arg) 1 fun i => by
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (unitaryComplexCharacter ..)]
    rw [norm_unitaryComplexCharacter (by simp)]; simp [← Complex.exp_add]
  refine ⟨(·.elim φ ψ), Option.forall.2 ⟨top', top⟩, fun 𝔞 na 𝔟 nb norm h => ?_⟩
  obtain ⟨a, za, ea⟩ := exists_generator na
  obtain ⟨b, zb, eb, c⟩ : ∃ b ≠ 0, 𝔟 ^ classNumber F = .span {b} ∧ coords (a : F) = coords ((b : 𝓞 F) : F) := by
    obtain ⟨b, zb, eb⟩ := exists_generator nb
    choose k e using fun i => Circle.exp_eq_exp.1 (Circle.ext (by simpa [hψ i za ea, hψ i zb eb] using h (some i)) :
      Circle.exp (2 * π * coords (a : F) i) = Circle.exp (2 * π * coords (b : F) i))
    obtain ⟨u, c⟩ : ∃ u : (𝓞 F)ˣ, coords (u : F) = _ := ⟨_, coords_unit 1 k⟩
    refine ⟨b * u, by simpa, eb.trans (Ideal.span_singleton_mul_right_unit u.isUnit _).symm, .trans ?_ (coords_mul (a := (b : F)) (by simpa) (coe_ne_zero u)).symm⟩
    ext i; rw [c, Pi.add_apply]; exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith [e i])
  have za' : (a : F) ≠ 0 := by simpa
  have zb' : (b : F) ≠ 0 := by simpa
  have all : ∑ w : InfinitePlace F, w.mult * Real.log (w a) = ∑ w : InfinitePlace F, w.mult * Real.log (w b) := by
    simp only [← Real.log_pow]
    rw [← Real.log_prod (by simp [za]), ← Real.log_prod (by simp [zb]), InfinitePlace.prod_eq_abs_norm, InfinitePlace.prod_eq_abs_norm,
      ← absNorm_span, ← absNorm_span, ← ea, ← eb, map_pow, map_pow, norm]
  simp only [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := F)), LinearEquiv.injective _ c, add_left_inj] at all
  have abs := Real.log_injOn_pos (InfinitePlace.pos_iff.2 za') (InfinitePlace.pos_iff.2 zb') (mul_left_cancel₀ InfinitePlace.mult_coe_ne_zero all)
  have pow : a ^ torsionOrder F = b ^ torsionOrder F := RingOfIntegers.ext (w₀.embedding.injective (by
    simpa [hφ za ea, hφ zb eb, c, unitaryComplexCharacter, InfinitePlace.norm_embedding_eq, abs, div_pow, zb] using h none))
  refine pow_left_injective (mul_ne_zero (classNumber_ne_zero F) (torsionOrder_ne_zero F)) ?_
  simp only [pow_mul, ea, eb, Ideal.span_singleton_pow, pow]

end Automorphic.Local
