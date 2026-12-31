import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.Main

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset Module Automorphic.Fourth.Large
open Units.dirichletUnitTheorem (w₀)
open Real (exp log)
open scoped Classical

variable {F J : Type} [Field F] [NumberField F] {𝔞 : Ideal (𝓞 F)}

abbrev Label (F : Type) [Field F] := (_ : Ideal (𝓞 F)) × (𝓞 F → ℂ)

def label (ψ : Hecke F) : Label F := ⟨ψ.𝔪, ψ.fin⟩

variable (F) in
def labels (Q : ℝ) : Finset (Label F) := (ideals F Q).sigma Automorphic.Fourth.chars

theorem label_mem {ψ : Hecke F} {Q : ℝ} (p : ψ.Primitive) (l : ψ.𝔪.absNorm ≤ Q) : label ψ ∈ labels F Q :=
  mem_sigma.2 ⟨mem_ideals.2 ⟨ψ.ne_bot, l⟩, Automorphic.Fourth.mem_chars.2 ⟨ψ, p, rfl, rfl⟩⟩

variable [IsTotallyReal F]

variable (F) in
theorem exists_unit : ∃ C ≥ 0, ∀ y : InfinitePlace F → ℝ, ∃ u : (𝓞 F)ˣ, ∀ w ≠ w₀, |y w - log (w u)| ≤ C := by
  obtain ⟨S, T, b⟩ := GaussianFoundations.Statement.Hecke.exists_tile F
  obtain ⟨C, p, b⟩ := b.exists_pos_norm_le
  refine ⟨C, p.le, fun y => ?_⟩
  obtain ⟨⟨_, u, _, rfl⟩, h, -⟩ := T.unique fun w => y w
  refine ⟨u.toMul, fun w k => ?_⟩
  have : |y w - w.mult * log (w u.toMul)| ≤ C := (norm_le_pi_norm _ (⟨w, k⟩ : {w // w ≠ w₀})).trans (b _ h)
  simpa using this

variable (F) in
theorem exists_balance : ∃ C, ∀ (R : InfinitePlace F → ℝ) X, (∀ w, 0 < R w) → ∏ w, R w ≤ X → ∃ u : (𝓞 F)ˣ, ∀ w, R w * w u ≤ C * root F X := by
  obtain ⟨C, c, h⟩ := exists_unit F
  have card : Fintype.card (InfinitePlace F) = finrank ℚ F := by simpa using InfinitePlace.sum_mult_eq (K := F)
  refine ⟨exp (finrank ℚ F * C), fun R X p le => (h fun w => log X / finrank ℚ F - log (R w)).imp fun u h w => ?_⟩
  rw [root, ← Real.exp_add]
  refine Real.le_exp_of_log_le ?_
  rw [Real.log_mul (p w).ne' (by simp)]
  rcases ne_or_eq w w₀ with k | rfl
  · linarith [(abs_le.1 (h w k)).1, le_mul_of_one_le_left c (mod_cast finrank_pos : (1 : ℝ) ≤ finrank ℚ F)]
  have z : ∑ w : InfinitePlace F, log (w u) = 0 := by simpa using Units.sum_mult_mul_log u
  replace le := Real.log_le_log (prod_pos fun w _ => p w) le
  rw [Real.log_prod fun w _ => (p w).ne'] at le
  have := sum_le_sum (s := univ.erase w₀) fun w m => (abs_le.1 (h w (ne_of_mem_erase m))).2
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, z, sum_const, card_univ, card, nsmul_eq_mul] at this
  rw [mul_div_cancel₀ _ (mod_cast finrank_pos.ne')] at this
  linarith

theorem skew_fractions (n : 𝔞 ≠ ⊥) : ∃ K ≥ 0, ∀ Q ≥ 1, ∀ {ι : Type} (s : Finset ι) (t : Finset J) (θ : ι → AddChar 𝔞 ℂ) (ν : J → 𝔞) (μ : 𝔞)
    (R : InfinitePlace F → ℝ), Set.InjOn ν t → (∀ w, 0 < R w) → (∀ n ∈ t, ∀ w : InfinitePlace F, w (ν n - μ).1 ≤ R w) → Set.InjOn θ s →
      (∀ i x, ‖θ i x‖ = 1) → (∀ i, ∃ 𝔠 ∈ ideals F Q, ∀ r ∈ 𝔠, ∀ x, θ i (r • x) = 1) → Bessel s t (fun i n => θ i (ν n)) (K * (∏ w, R w + Q ^ 2)) := by
  obtain ⟨C, bal⟩ := exists_balance F
  obtain ⟨K, k, h⟩ := fractions n C
  refine ⟨K, k, fun Q q ι s t θ ν μ R inj p le apart unit kill => ?_⟩
  have := prod_pos (s := univ) fun w _ => p w
  have sq := Real.sq_sqrt (x := ∏ w, R w + Q ^ 2) (by positivity)
  have big : Q ≤ √(∏ w, R w + Q ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨u, bal⟩ := bal R _ p (le_add_of_nonneg_right (sq_nonneg Q))
  refine ((h _ (q.trans big) s t (fun i => (θ i).compAddMonoidHom (DistribSMul.toAddMonoidHom _ u⁻¹)) (fun n => u • (ν n - μ))
    (fun a x b y e => inj x y (by simpa using e)) (fun n m w => ?_)
    ((AddChar.compAddMonoidHom_injective_left _ (MulAction.surjective u⁻¹)).comp_injOn apart) (fun _ _ => unit ..)
    fun i => (kill i).imp fun 𝔠 h => ⟨Automorphic.ideals_mono big h.1, fun r m x => ?_⟩).rows (D := 1)
      fun i _ => ⟨θ i μ, (unit ..).le, by simp [← AddChar.map_add_eq_mul]⟩).mono (by simp [sq])
  · grw [sq, ← bal w, ← le n m w]
    simp [Units.smul_def, mul_comm]
  · simpa [smul_comm u⁻¹ r] using h.2 r m (u⁻¹ • x)

theorem skew_residues (n : 𝔞 ≠ ⊥) {f : Ideal (𝓞 F) → 𝔞 →ₗ[𝓞 F] 𝓞 F} (onto : ∀ 𝔠 ≠ ⊥, ∃ α, f 𝔠 α - 1 ∈ 𝔠) : ∃ K ≥ 0, ∀ Q ≥ 1,
    ∀ (t : Finset J) (ν : J → 𝔞) (μ : 𝔞) (R : InfinitePlace F → ℝ), Set.InjOn ν t → (∀ w, 0 < R w) → (∀ n ∈ t, ∀ w : InfinitePlace F, w (ν n - μ).1 ≤ R w) →
      Bessel (labels F Q) t (fun i n => i.2 (f i.1 (ν n)) * √(i.1.absNorm / totient i.1)) (K * (∏ w, R w + Q ^ 2)) := by
  obtain ⟨K, k, h⟩ := skew_fractions (J := J) n
  refine ⟨4 * K, by positivity, fun Q q t ν μ R inj p le b => ?_⟩
  have (𝔠 : ideals F Q) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (mem_ideals.1 𝔠.2).1)
  let g (𝔠 : ideals F Q) : 𝔞 →+ 𝓞 F ⧸ 𝔠.1 := (Ideal.Quotient.mk _).toAddMonoidHom.comp (f 𝔠)
  have smul (𝔠) (r : 𝓞 F) (x) : g 𝔠 (r • x) = Ideal.Quotient.mk _ r * g 𝔠 x := by simp [g]
  have surj (𝔠) : Function.Surjective (g 𝔠) := Ideal.Quotient.mk_surjective.forall.2 fun r =>
    have ⟨α, e⟩ := onto _ (mem_ideals.1 𝔠.2).1
    ⟨r • α, by rw [smul, show g 𝔠 α = 1 from Ideal.Quotient.eq.2 e, mul_one]⟩
  have ann {𝔠} {θ : AddChar _ ℂ} (p : θ.IsPrimitive) (r) : r ∈ 𝔠.1 ↔ ∀ x, θ.compAddMonoidHom (g 𝔠) (r • x) = 1 := by
    simp only [AddChar.compAddMonoidHom_apply, smul, ← Ideal.Quotient.eq_zero_iff_mem (I := 𝔠.1)]
    exact ⟨by simp +contextual, fun h => not_not.1 fun n => p n (AddChar.ext _ _ ((surj 𝔠).forall.2 h))⟩
  specialize h Q q (univ.sigma fun 𝔠 : ideals F Q => {θ : AddChar (𝓞 F ⧸ 𝔠.1) ℂ | θ.IsPrimitive}) t (fun i => i.2.compAddMonoidHom (g i.1)) ν μ R inj p le ?_
    (fun i _ => i.2.norm_apply _) (fun i => ⟨_, i.1.2, fun r m x => by simp [smul, Ideal.Quotient.eq_zero_iff_mem.2 m]⟩) b
  · rintro ⟨𝔠, θ⟩ u ⟨𝔡, η⟩ v (e : θ.compAddMonoidHom (g 𝔠) = η.compAddMonoidHom (g 𝔡))
    simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at u v
    obtain rfl : 𝔠 = 𝔡 := by ext r; rw [ann u, ann v, e]
    rw [AddChar.compAddMonoidHom_injective_left _ (surj 𝔠) e]
  grw [mul_assoc 4, mul_assoc 4, ← h, labels, sum_sigma, sum_sigma, ← sum_coe_sort, mul_sum]
  refine sum_le_sum fun 𝔠 _ => le_trans (le_of_eq ?_) (sum_chars_le t b fun n => f 𝔠 (ν n))
  simp only [← mul_assoc, ← sum_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity), mul_comm]

end SteinbergRankThree.Analysis.Sieve.Hybrid
