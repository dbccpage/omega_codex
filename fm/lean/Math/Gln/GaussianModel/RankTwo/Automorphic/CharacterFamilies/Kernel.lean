import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.PoissonOnUnits
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.HeckeCharacters
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Family
open NumberField NumberField.Units dirichletUnitTheorem Finset Filter ComplexConjugate Classical
open GaussianFoundations.Statement.Hecke (arch arch_apply unitaryComplexCharacter_eq absNorm_span)
open scoped ContDiff FourierTransform SchwartzMap Real
variable {F : Type} [Field F] [NumberField F] {g : 𝓢(ℝ, ℂ)} {μ ν : 𝓞 F}

def angularCharacter : (InfinitePlace F → ℂ) →* ℂ := ⟨⟨fun z => z w₀ / ‖z w₀‖, by simp⟩, by simp [div_mul_div_comm]⟩

theorem angularCharacter_apply (z : InfinitePlace F → ℂ) : angularCharacter z = z w₀ / ‖z w₀‖ := rfl

theorem norm_angularCharacter (n : ν ≠ 0) : ‖angularCharacter (emb ν)‖ = 1 := by
  rw [angularCharacter_apply, norm_div, Complex.norm_real, norm_norm]; simp [norm_emb_apply, n]

def kernelOf (g : 𝓢(ℝ, ℂ)) (z : InfinitePlace F → ℂ) : ℂ := (∏ i, g (coords z i)) * conj (angularCharacter z)

theorem kernelOf_div (m : μ ≠ 0) (n : ν ≠ 0) :
    kernelOf g (emb μ / emb ν) = (∏ i, g ((coords (emb μ) - coords (emb ν)) i)) * (angularCharacter (emb ν) * conj (angularCharacter (emb μ))) := by
  unfold kernelOf; congr 1
  · simp only [coords, ← map_sub]; congr! 4; simp [norm_emb_apply, Real.log_div, m, n]
  have : angularCharacter (emb μ / emb ν) = angularCharacter (emb μ) * (angularCharacter (emb ν))⁻¹ := by simp [angularCharacter_apply]; field_simp
  rw [this, Complex.inv_eq_conj (norm_angularCharacter n)]; simp [mul_comm]

variable (F) in
theorem exists_frequency : ∃ L : (Fin (rank F) → ℝ) →L[ℝ] InfinitePlace F → ℝ, ∀ s, ∀ a : 𝓞 F, a ≠ 0 →
    arch (L s) (Pi.single w₀ 1) (a : F) = conj (𝐞 (s ⬝ᵥ coords (emb a)) : ℂ) * angularCharacter (emb a) := by
  refine ⟨-(2 * π) • (toCoords F).toMatrix'.vecMulLinear.toContinuousLinearMap, fun s a n => ?_⟩
  simp only [arch_apply, fun (w : InfinitePlace F) t k => unitaryComplexCharacter_eq (t := t) (n := k) (z := w.embedding a) (by simpa), prod_mul_distrib,
    ← Complex.exp_sum, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  · rw [coords, ← LinearMap.toMatrix'_mulVec, Matrix.dotProduct_mulVec]
    simp [dotProduct, map_ofNat, mul_sum, sum_mul, norm_emb_apply, InfinitePlace.norm_embedding_eq, mul_assoc]
  · rw [Fintype.prod_eq_single w₀ (by simp +contextual), Pi.single_eq_same, zpow_one]; rfl

variable (F) (k : HasCompactSupport g)
include k

section
variable (p : open ComplexOrder in ∀ t, 0 ≤ 𝓕 g t) (A : ℕ)
include p

theorem exists_slice : ∀ᶠ B : ℝ in atTop, ∀ (𝔮 : Place F) η, Residual 𝔮 η → ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → Hecke F) (w : ι → ℝ),
    (∀ i, 0 ≤ w i ∧ Admissible 𝔮 B (ψ i)) ∧ ∀ 𝔟, ∀ ν ∉ 𝔮.asIdeal, ∃ S,
      HasSum (fun μ => η ν * conj (η μ) * if 𝔟 = .span {μ} then kernelOf g (emb μ / emb ν) else 0) S ∧
        ‖∑ i, w i * ((ψ i).χ (.span {ν}) * conj ((ψ i).χ 𝔟)) - S‖ ≤ (B ^ A)⁻¹ := by
  obtain ⟨C, w, pos, h⟩ := poisson_units F k p (2 * A + 1)
  obtain ⟨L, freq⟩ := exists_frequency F
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_sqrt_atTop.eventually_ge_atTop (1 ⊔ C ⊔ ‖L‖)] with B b l 𝔮 η r
  simp only [sup_le_iff] at l
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (𝓞 F)ˣ →* Circle, ∀ u, ρ u = η u * angularCharacter (emb u.1) :=
    ⟨.mk' (fun u => ⟨η u * angularCharacter (emb u.1), mem_sphere_zero_iff_norm.2 (by simp [r.norm u (𝔮.asIdeal.notMem_of_isUnit u.isUnit), norm_angularCharacter])⟩)
      fun u v => Circle.ext (by change _ * _ = _ * _ * (_ * _); simp; ring), fun _ => rfl⟩
  obtain ⟨s, m, h⟩ := h _ l.1.1 ρ
  choose ψ val zero using fun t : s => r.exists_hecke (t := L t) (n := Pi.single w₀ 1) fun u => by
    rw [freq _ _ u.ne_zero, mul_left_comm, ← hρ, ← (m t t.2).2, Complex.conj_mul']; simp
  have span (t ξ) := (val t ξ).2.2.2
  refine ⟨s × _, inferInstance, fun i => ψ i.1 i.2, fun i => w i.1 / Fintype.card (Dual (ClassGroup (𝓞 F))), fun ⟨t, ξ⟩ => ?_, fun 𝔟 ν n => ?_⟩
  · obtain ⟨x, y, z, -⟩ := val t ξ
    refine ⟨div_nonneg (pos _) (by simp), x, by simp [z], by simp +contextual [z], fun v => ?_⟩
    grw [y, ← Real.norm_eq_abs, norm_le_pi_norm, L.le_opNorm, l.2, (m t t.2).1, Real.mul_self_sqrt b.le]
  simp only [Fintype.sum_prod_type, span]
  by_cases q : 𝔟.IsPrincipal
  swap
  · refine ⟨0, by simp [show ∀ μ, 𝔟 ≠ .span {μ} from fun μ e => q ⟨μ, e⟩], ?_⟩
    simp only [← mul_sum, ← map_sum, zero _ _ q]; simp [b.le]
  obtain ⟨μ, rfl⟩ : ∃ μ, 𝔟 = .span {μ} := q.1
  simp only [span]
  by_cases o : μ ∈ 𝔮.asIdeal
  · refine ⟨0, hasSum_zero.congr_fun fun a => ?_, by simp [r.zero μ o, b.le]⟩
    split_ifs with e
    exacts [by simp [r.zero a (by rwa [← Ideal.dvd_span_singleton, ← e, Ideal.dvd_span_singleton])], by simp]
  have μ0 := ne_zero_of_notMem o
  have ν0 := ne_zero_of_notMem n
  obtain ⟨S, sum, le⟩ := h (coords (emb μ) - coords (emb ν))
  let c := η ν * angularCharacter (emb ν) * conj (η μ * angularCharacter (emb μ))
  refine ⟨c * S, ?_, ?_⟩
  · refine (((mul_right_injective₀ μ0).comp Units.val_injective).hasSum_iff fun a o => ?_).1 ((sum.mul_left c).congr_fun fun u => ?_)
    · exact mul_eq_zero_of_right _ (ite_eq_right (mt Ideal.span_singleton_eq_span_singleton.1 o))
    have : coords (emb (μ * u.1)) = coords (emb μ) + coords (emb u.1) := by
      simp only [coords, ← map_add]; congr 1; ext w; simp [norm_emb_apply, Real.log_mul, μ0]
    simp only [Function.comp, Ideal.span_singleton_mul_right_unit u.isUnit, ite_true, kernelOf_div (mul_ne_zero μ0 u.ne_zero) ν0, this]
    simp only [c, hρ, map_mul, add_sub_right_comm, Pi.add_apply]; ring
  calc _ = ‖c * (∑ t ∈ s, w t * (𝐞 (t ⬝ᵥ (coords (emb μ) - coords (emb ν))) : ℂ) - S)‖ := by
        rw [mul_sub, mul_sum, ← sum_coe_sort s]; congr! 3 with t
        simp [c, freq, μ0, ν0, AddChar.map_sub_eq_div, div_eq_mul_inv, ← Circle.coe_inv_eq_conj]; field_simp
    _ ≤ _ := by
      rw [norm_mul, show ‖c‖ = 1 by simp [c, r.norm, n, o, norm_angularCharacter, μ0, ν0]]
      grw [le, l.1.2, pow_succ, pow_mul, Real.sq_sqrt b.le]; apply le_of_eq; field_simp

theorem exists_mean : ∀ᶠ B : ℝ in atTop, ∀ 𝔮 : Place F, ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → Hecke F) (w : ι → ℝ),
    (∀ i, 0 ≤ w i ∧ Admissible 𝔮 B (ψ i)) ∧ ∀ 𝔞 𝔫 𝔪, ∀ ν ∉ 𝔮.asIdeal, 𝔞 * 𝔫 = .span {ν} → ‖∑ i, w i * ((ψ i).χ 𝔫 * conj ((ψ i).χ 𝔪)) -
      ∑' μ, if 𝔞 * 𝔪 = .span {μ} ∧ μ - ν ∈ 𝔮.asIdeal then kernelOf g (emb μ / emb ν) else 0‖ ≤ (B ^ A)⁻¹ := by
  filter_upwards [exists_slice F k p A] with B h 𝔮
  obtain ⟨κ, _, _, η, r, orth⟩ := exists_residual 𝔮
  choose ι _ ψ w adm h using fun j => h 𝔮 _ (r j)
  refine ⟨Σ j, ι j, inferInstance, fun i => ψ _ i.2, fun i => w _ i.2 / Fintype.card κ, fun i => (adm _ i.2).imp_left (div_nonneg · (by simp)),
    fun 𝔞 𝔫 𝔪 ν n e => ?_⟩
  choose S sum le using fun j => h j (𝔞 * 𝔪) ν n
  have := (hasSum_sum (s := univ) fun j _ => sum j).div_const (Fintype.card κ)
  rw [(this.congr_fun fun μ => by rw [← Fintype.expect_eq_sum_div_card, ← expect_mul, orth ν n]; grind).tsum_eq]
  refine le_of_eq_of_le (congrArg _ ?_) ((RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun j _ => le j))
  simp only [Fintype.expect_eq_sum_div_card, sum_sub_distrib, sub_div, Fintype.sum_sigma, sum_div, ← e, map_mul]
  congr! 3 with j _ i
  have u := Complex.mul_conj' ((ψ j i).χ 𝔞)
  rw [(ψ j i).norm_eq 𝔞 (left_ne_zero_of_mul (b := 𝔫) (by simpa [e] using ne_zero_of_notMem n))
    (.of_mul_left_left (y := 𝔫) (by rwa [e, (adm j i).2.modulus, coprime_span_iff]))] at u
  push_cast at u ⊢; linear_combination -(w j i / Fintype.card κ * (ψ j i).χ 𝔫 * conj ((ψ j i).χ 𝔪)) * u

end

theorem kernelOf_support : ∃ C ≥ 0, ∀ z : InfinitePlace F → ℂ, kernelOf g z ≠ 0 → ∀ w ≠ w₀, |Real.log ‖z w‖| ≤ C := by
  obtain ⟨R, p, h⟩ := k.exists_pos_le_norm
  let e := ((basisUnitLattice F).ofZLatticeBasis ℝ _).equivFunL
  refine ⟨‖e.symm.toContinuousLinearMap‖ * R, by positivity, fun z n w o => ?_⟩
  have a : ‖coords z‖ ≤ R := (pi_norm_le_iff_of_nonneg p.le).2 fun i => le_of_not_ge (mt (h _) (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) i (mem_univ i)))
  have b : e.symm.toContinuousLinearMap (coords z) ⟨w, o⟩ = w.mult * Real.log ‖z w‖ := congrFun (e.symm_apply_apply _) _
  grw [← a, ← ContinuousLinearMap.le_opNorm, ← norm_le_pi_norm _ ⟨w, o⟩, b, norm_mul, Real.norm_natCast, ← w.one_le_mult]; simp

theorem kernelOf_close : ∃ C ≥ (1 : ℝ), ∀ μ ν : 𝓞 F, μ ≠ 0 → ν ≠ 0 → kernelOf g (emb μ / emb ν) ≠ 0 →
    (Ideal.span {μ - ν}).absNorm ≤ C * (Ideal.span {ν}).absNorm ∨ (Ideal.span {μ - ν}).absNorm ≤ C * (Ideal.span {μ}).absNorm := by
  obtain ⟨C, p, h⟩ := kernelOf_support F k
  refine ⟨(1 + C.exp) ^ Module.finrank ℚ F, one_le_pow₀ (by simp [C.exp_nonneg]), fun μ ν m n z => ?_⟩
  have prod (a : 𝓞 F) : (Ideal.span {a}).absNorm = ∏ w : InfinitePlace F, w a ^ w.mult := by rw [InfinitePlace.prod_eq_abs_norm, ← absNorm_span]; rfl
  have key {μ ν : 𝓞 F} (n : ν ≠ 0) (l : ∀ w : InfinitePlace F, (w μ).log ≤ C + (w ν).log) :
      (Ideal.span {μ - ν}).absNorm ≤ (1 + C.exp) ^ Module.finrank ℚ F * (Ideal.span {ν}).absNorm := by
    simp only [prod, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← mul_pow]
    gcongr with w
    have a := Real.le_exp_of_log_le (l w)
    have b : w (μ - ν :) ≤ w μ + w ν := w.1.sub_le_add _ _
    rw [Real.exp_add, Real.exp_log (w.pos_iff.2 (by simpa))] at a; linarith
  have d (w : InfinitePlace F) (o : w ≠ w₀) : |(w μ).log - (w ν).log| ≤ C := by simpa [norm_emb_apply, Real.log_div, m, n] using h _ z w o
  refine (le_total (w₀ (μ : F)).log (w₀ (ν : F)).log).imp (fun l => key n fun w => if o : w = w₀ then by subst o; linarith else by linarith [le_of_abs_le (d w o)]) fun l => ?_
  rw [← Ideal.span_singleton_neg, neg_sub]; exact key m fun w => if o : w = w₀ then by subst o; linarith else by linarith [neg_le_of_abs_le (d w o)]

omit k in
theorem eventually_mul_lt (C : ℝ) : ∀ᶠ Q : ℝ in atTop, ∀ Z, Z ^ 2 ≤ Q → C * Z < Q :=
  (eventually_gt_atTop (C ^ 2)).mono fun Q h Z l => by linarith [sq_nonneg (C - Z)]

omit k in
theorem kernelOf_one (one : g 0 = 1) : kernelOf (F := F) g 1 = 1 := by simp [kernelOf, coords, ← Pi.zero_def, one]

omit k in
theorem exists_small_partner : ∃ D : ℕ, ∀ 𝔫 ≠ ⊥, ∃ 𝔞 : Ideal (𝓞 F), 𝔞.absNorm ≤ D ∧ ∃ ν ≠ 0, 𝔞 * 𝔫 = .span {ν} := by
  choose 𝔞 h using ClassGroup.mk0_surjective (R := 𝓞 F)
  obtain ⟨D, d⟩ := Finite.exists_le fun i => (𝔞 i).1.absNorm
  refine ⟨D, fun 𝔫 n => ?_⟩
  have := ClassGroup.mk0_eq_mk0_inv_iff.1 (h (ClassGroup.mk0 ⟨𝔫, mem_nonZeroDivisors_of_ne_zero n⟩)⁻¹)
  exact ⟨𝔞 _, d _, this⟩

theorem kernelOf_short (one : g 0 = 1) : ∀ᶠ Q : ℝ in atTop, ∀ 𝔮 : Place F, pnorm 𝔮 = Q → ∀ Z, Z ^ 2 ≤ Q → ∀ 𝔫 ∈ ideals F Z, ∀ 𝔪 ∈ ideals F Z,
    ∃ 𝔞, ∃ ν ∉ 𝔮.asIdeal, 𝔞 * 𝔫 = .span {ν} ∧
      (∑' μ, if 𝔞 * 𝔪 = .span {μ} ∧ μ - ν ∈ 𝔮.asIdeal then kernelOf g (emb μ / emb ν) else 0) = if 𝔫 = 𝔪 then 1 else 0 := by
  obtain ⟨C, c, close⟩ := kernelOf_close F k
  obtain ⟨D, partner⟩ := exists_small_partner F
  filter_upwards [eventually_mul_lt (C * D)]
  rintro _ lt 𝔮 rfl Z z 𝔫 n 𝔪 m
  obtain ⟨𝔞, d, ν, ν0, e⟩ := partner 𝔫 (mem_ideals.1 n).1
  have a : 𝔞 ≠ 0 := left_ne_zero_of_mul (b := 𝔫) (by simpa [e])
  have small {x 𝔟} (b : 𝔟 ∈ ideals F Z) (q : x ∈ 𝔮.asIdeal) (l : (Ideal.span {x}).absNorm ≤ C * (𝔞 * 𝔟).absNorm) : x = 0 := by
    by_contra o
    refine (lt Z z).not_ge (((absNorm_le_of_dvd (by simpa) (Ideal.dvd_span_singleton.2 q)).trans l).trans ?_)
    rw [Ideal.absNorm.map_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.2 d) (mem_ideals.1 b).2 (by simp) (by simp)) (by linarith)
  refine ⟨𝔞, ν, fun q => ν0 (small n q (by rw [e]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) c)), e, (tsum_eq_single ν fun μ o => ?_).trans ?_⟩
  · refine ite_eq_right_iff.2 fun ⟨f, q⟩ => by_contra fun z => o (sub_eq_zero.1 ?_)
    have := close μ ν (by simpa [f] using mul_ne_zero a (mem_ideals.1 m).1) ν0 z
    rw [← e, ← f] at this; exact this.elim (small n q) (small m q)
  have : emb ν / emb ν = 1 := funext fun w => div_self (norm_ne_zero_iff.1 (by simp [norm_emb_apply, ν0]))
  simp only [← e, mul_right_inj' a, sub_self, zero_mem, and_true, this, kernelOf_one F one, eq_comm (a := 𝔪)]

omit k

theorem sieve_of_near {ι κ : Type} [Fintype ι] [DecidableEq κ] {w : ι → ℝ} {χ : ι → κ → ℂ} {s : Finset κ} (c : κ → ℂ)
    (h : ∀ n ∈ s, ∀ m ∈ s, ‖∑ i, w i * (χ i n * conj (χ i m)) - if n = m then 1 else 0‖ ≤ (#s : ℝ)⁻¹) :
    ∑ i, w i * ‖∑ n ∈ s, c n * χ i n‖ ^ 2 ≤ 2 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have e : (∑ i, w i * ‖∑ n ∈ s, c n * χ i n‖ ^ 2 - ∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) =
      ∑ n ∈ s, ∑ m ∈ s, c n * conj (c m) * (∑ i, w i * (χ i n * conj (χ i m)) - if n = m then 1 else 0) := by
    push_cast; simp only [← Complex.mul_conj', mul_sub, sum_sub_distrib, map_sum, sum_mul_sum]
    congr 1
    · simp only [mul_sum, sum_comm (s := univ), map_mul]; congr! 3; ring
    · simp
  rw [two_mul, ← sub_le_iff_le_add]
  calc _ ≤ ∑ n ∈ s, ∑ m ∈ s, ‖c n‖ * ‖c m‖ / #s := (Real.le_norm_self _).trans (by
        rw [← Complex.norm_real, e]
        exact norm_sum_le_of_le _ fun n a => norm_sum_le_of_le _ fun m b => by grw [norm_mul, h n a m b]; simp [div_eq_mul_inv])
    _ ≤ _ := by
      simp only [← sum_div, ← sum_mul_sum, ← sq]
      exact div_le_of_le_mul₀ (by simp) (by positivity) (sq_sum_le_card_mul_sum_sq.trans_eq (mul_comm ..))

theorem exists_isKernel : ∃ φ : (InfinitePlace F → ℂ) → ℂ, IsKernel φ := by
  obtain ⟨g, k, one, p⟩ := exists_definite
  refine ⟨kernelOf g, fun {z} n => ?_, kernelOf_one F one, (kernelOf_support F k).imp fun _ => And.right, fun {l} A l0 => ?_⟩
  · have a (w) : ContDiffAt ℝ ∞ (fun z : InfinitePlace F → ℂ => ‖z w‖) z := (contDiffAt_apply ℝ ℂ w z).norm ℝ (n w)
    have b : ContDiffAt ℝ ∞ coords z := (toCoords F).toContinuousLinearMap.contDiff.comp_contDiffAt z (contDiffAt_pi.2 fun w => (a w).log (by simp [n]))
    have c : ContDiffAt ℝ ∞ (fun z : InfinitePlace F → ℂ => z w₀ * (‖z w₀‖ : ℂ)⁻¹) z :=
      (contDiffAt_apply ℝ ℂ w₀ z).mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt z (a w₀)).inv (by simp [n]))
    exact (contDiffAt_prod fun i _ => (g.smooth _).comp_contDiffAt z (contDiffAt_pi.1 b i)).mul (Complex.conjCLE.contDiff.comp_contDiffAt z c)
  obtain ⟨C, -, count⟩ := card_ideals_le F
  filter_upwards [exists_mean F k p (A + l + 1), eventually_ge_atTop 2,
    (tendsto_pow_atTop l0).eventually_forall_ge_atTop ((kernelOf_short F k one).and (eventually_mul_lt C))] with B h b large 𝔮
  by_cases q : 𝔮 ∈ moduli F (B ^ l)
  swap; exact ⟨⟨Empty, nofun, nofun, nofun, nofun, fun _ _ => by simp; positivity, by simp⟩, (absurd · q)⟩
  obtain ⟨-, lo, hi⟩ := mem_moduli.1 q
  obtain ⟨ι, _, ψ, w, adm, h⟩ := h 𝔮
  obtain ⟨short, lt⟩ := large _ lo
  have near {Z : ℝ} (z : Z ^ 2 ≤ pnorm 𝔮) {𝔫 𝔪} (n : 𝔫 ∈ ideals F Z) (m : 𝔪 ∈ ideals F Z) :
      ‖∑ i, w i * ((ψ i).χ 𝔫 * conj ((ψ i).χ 𝔪)) - if 𝔫 = 𝔪 then 1 else 0‖ ≤ (pnorm 𝔮 : ℝ)⁻¹ := by
    obtain ⟨𝔞, ν, o, e, s⟩ := short 𝔮 rfl Z z 𝔫 n 𝔪 m
    refine s ▸ (h 𝔞 𝔫 𝔪 ν o e).trans (inv_anti₀ (pnorm_pos 𝔮) (hi.trans ?_))
    rw [pow_succ']; gcongr <;> linarith
  refine ⟨⟨ι, ψ, w, fun i => (adm i).1, fun i => (adm i).2, fun {Z} c z => sieve_of_near c fun 𝔫 n 𝔪 m => (near z n m).trans ?_,
    fun z n m o => by simpa [o] using near z n m⟩, fun _ 𝔞 𝔫 𝔪 ν o e => (h 𝔞 𝔫 𝔪 ν o e).trans (by gcongr <;> linarith)⟩
  exact inv_anti₀ (mod_cast card_pos.2 ⟨𝔫, n⟩) ((count Z ((Nat.cast_nonneg _).trans (mem_ideals.1 n).2)).trans (lt Z z).le)

end Automorphic.Family
