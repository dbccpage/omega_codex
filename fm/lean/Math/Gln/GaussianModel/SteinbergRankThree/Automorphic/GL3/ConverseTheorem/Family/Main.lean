import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] {p₀ K N : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

namespace Main

theorem flickerIntegral₂_scale (t : ℂ) (f : G k N → ℂ) : flickerIntegral₂ (t • f) = t * flickerIntegral₂ f := by
  simp only [flickerIntegral₂, Pi.smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul, tsum_mul_left]

theorem reduced_scale {r m} (e : r + (m + 1) = N) (t : ℂ) (f : G k N → ℂ) (z h) :
    reduced e (t • f) z h = t • reduced e f z h := by
  ext g
  simp only [reduced, sharp, Pi.smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul, tsum_mul_left]

theorem period_scale (q : ℕ) (t : ℂ) (f : G k N → ℂ) :
    period (poincare (cut q (t • f))) = t * period (poincare (cut q f)) := by
  have e (g) : cut q (t • f) g = t * cut q f g := Set.indicator_const_mul _ f t g
  simp only [period, poincare, orbitSum, e, MeasureTheory.integral_const_mul, tsum_mul_left]

def HasSmallPartialPeriods (K : ℕ) (D ε : ℝ) (f : G k N → ℂ) : Prop := ∀ (r m : ℕ) (e : r + (m + 1) = N), 1 ≤ r → r ≤ K →
  ∀ z h, absDet h ≤ exp (-(9 / 10 * r * D)) → ‖flickerIntegral₂ (reduced e f z h)‖ ≤ ε

theorem norm_unscale_le (x y : ℝ) (z : ℂ) : ‖((exp (-x) : ℝ) : ℂ) * z‖ ≤ exp y ↔ ‖z‖ ≤ exp (x + y) := by
  rw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_le_iff₀ (exp_pos _), exp_add]

theorem norm_seq_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) {σ} (h : F.IsRegular σ) (x : Power k) :
    ‖F.seq σ x‖ ≤ exp ((2 * F.rank σ + 1) * deg x) := by
  have le : ‖F.seq σ x‖ ≤ F.rank σ := by
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp [hF.card_α]))
    simp only [Multiset.forall_mem_map_iff, norm_pow]
    exact fun z hz => pow_le_one₀ (norm_nonneg _) (by simpa [hF.tempered σ h] using hF.bound σ _ z hz)
  refine le.trans (le_trans ?_ (add_one_le_exp _))
  nlinarith [log_two_le_deg x, log_two_gt_d9, (F.rank σ).cast_nonneg (α := ℝ)]

theorem normalise {w : F.Form →₀ ℝ} (hw : ∀ σ, 0 ≤ w σ) {ζ : ℂ} {κ ε : ℝ} (hε : ε < κ) (one : ‖ζ * mean F w 1 - κ‖ ≤ ε) :
    ∃ w' : F.Form →₀ ℝ, (∀ σ, 0 ≤ w' σ) ∧ w'.support = w.support ∧ ∑ σ ∈ w'.support, w' σ = 1 ∧
      ∀ (B : Poly k) (A : ℝ), (∀ σ ∈ w.support, ‖eval (F.seq σ) B‖ ≤ A) → ‖ζ * mean F w B - κ * gauss B‖ ≤ ε →
        κ * ‖mean F w' B - gauss B‖ ≤ ε + ε * A := by
  set S := ∑ σ ∈ w.support, w σ
  rw [show mean F w 1 = S by simp [mean, S]] at one
  have ε0 := (norm_nonneg _).trans one
  have κ0 := ε0.trans hε.le
  have pos : 0 < S := (Finset.sum_nonneg fun σ _ => hw σ).lt_of_ne' fun (h : S = 0) => by
    simp [h, abs_of_nonneg κ0] at one; linarith
  have supp : (S⁻¹ • w).support = w.support := Finsupp.support_smul_eq (inv_ne_zero pos.ne')
  have nn (σ) : 0 ≤ (S⁻¹ • w) σ := mul_nonneg (inv_nonneg.2 pos.le) (hw σ)
  have total : ∑ σ ∈ w.support, (S⁻¹ • w) σ = 1 := (Finset.mul_sum _ _ _).symm.trans (inv_mul_cancel₀ pos.ne')
  refine ⟨S⁻¹ • w, nn, supp, by rwa [supp], fun B A hA hB => ?_⟩
  have e : mean F w B = S * mean F (S⁻¹ • w) B := by
    simp [mean, supp, Finset.mul_sum, ← mul_assoc, pos.ne']
  have le : ‖mean F (S⁻¹ • w) B‖ ≤ A := by
    rw [mean, supp, ← one_mul A, ← total, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun σ hσ => ?_
    rw [norm_mul, Complex.norm_of_nonneg (nn σ)]
    exact mul_le_mul_of_nonneg_left (hA σ hσ) (nn σ)
  calc _ = ‖κ * (mean F (S⁻¹ • w) B - gauss B)‖ := by rw [norm_mul, Complex.norm_of_nonneg κ0]
    _ = ‖(ζ * mean F w B - κ * gauss B) - (ζ * S - κ) * mean F (S⁻¹ • w) B‖ := by rw [e]; congr 1; ring
    _ ≤ _ := norm_sub_le_of_le hB (norm_mul_le_of_le one le)

theorem isTest_and_tame_smul_exp_neg {f : G k N → ℂ} {d y x} (h : IsTest p₀ ψ y f) (t : Tame d (exp x) f) :
    IsTest p₀ ψ y (((exp (-x) : ℝ) : ℂ) • f) ∧ Tame d 1 (((exp (-x) : ℝ) : ℂ) • f) :=
  ⟨⟨fun u hu g => by simp only [Pi.smul_apply, smul_eq_mul, h.whittaker u hu, mul_left_comm], h.smooth.smul _,
    fun a ha g => congrArg (_ * ·) (h.level a ha g), fun a ha g => congrArg (_ * ·) (h.real a ha g),
    (Function.support_const_smul_subset _ f).trans h.support⟩,
    (t.smul _).mono le_rfl (by rw [Complex.norm_of_nonneg (exp_pos _).le, ← exp_add]; simp)⟩

variable [IsImaginaryQuadratic k]

theorem geometric (hψ : IsChar p₀ ψ) (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ q : ℕ, exp (D / 2) ≤ q → ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f →
      Tame d (exp (a * D)) f → HasSmallPartialPeriods K D (exp (-d * D)) f →
      ‖period (poincare (cut q f)) - κ * flickerIntegral₂ f‖ ≤ exp (-c * D) := by
  obtain ⟨κ, hκ, h⟩ := geometric_side hψ hK hN
  obtain ⟨d, h⟩ := h (c + a)
  refine ⟨κ, hκ, d, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with D h hD q hq f hf t quiet
  have := h q hq _ (isTest_and_tame_smul_exp_neg hf t).1 (isTest_and_tame_smul_exp_neg hf t).2 fun r m e h₁ h₂ z g hg => by
    rw [reduced_scale, flickerIntegral₂_scale, norm_unscale_le]
    exact (quiet r m e h₁ h₂ z g hg).trans (exp_le_exp.2 (by nlinarith))
  rw [period_scale, flickerIntegral₂_scale, mul_left_comm, ← mul_sub, norm_unscale_le] at this
  exact this.trans (exp_le_exp.2 (by linarith))

theorem quiet_act_normal_of_tame (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) (hK : 2 ≤ K)
    (hN : 100 * K ^ 3 ≤ N) {θ : ℝ} (hθ : 2 * K ^ 2 ≤ θ * N) (a c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ (y : ℝ) (b : Poly k), IsNarrow F K N θ D y b → (∀ a, ‖b.coeff a‖ ≤ 1) →
      ∀ f : G k N → ℂ, IsTest p₀ ψ (y + 1) f → Tame d (exp (a * D)) f → HasSmallPartialPeriods K D (exp (-c * D)) (act (normal b) f) := by
  choose d h using fun i : {i : Fin N × Fin N // i.1.1 + (i.2.1 + 1) = N ∧ 1 ≤ i.1.1 ∧ i.1.1 ≤ K} =>
    flickerIntegral₂_reduced_normal_le hF hV hψ hK hN hθ i.2.1 i.2.2.1 i.2.2.2 (c + a)
  obtain ⟨d', hd⟩ := Finite.exists_le d
  refine ⟨d', ?_⟩
  filter_upwards [eventually_all.2 h] with D h y b hb le f hf t r m e h₁ h₂ z g hg
  have := h ⟨(⟨r, by omega⟩, ⟨m, by omega⟩), e, h₁, h₂⟩ y b hb le _ (isTest_and_tame_smul_exp_neg hf t).1
    ((isTest_and_tame_smul_exp_neg hf t).2.mono (hd _) le_rfl) z g hg
  rw [act_smul_right, reduced_scale, flickerIntegral₂_scale, norm_unscale_le] at this
  exact this.trans (exp_le_exp.2 (by linarith))

theorem eventually_quiet_of_isTest_half (p₀ : ℕ) (ψ : AddChar (Adele k) Circle) (K N : ℕ) :
    ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (D / 2) f → ∀ x, HasSmallPartialPeriods K D (exp x) f := by
  have big (m : Fin N) : ∀ᶠ D : ℝ in atTop, (((m.1 + 1).factorial : ℝ) * 2 ^ (m.1 + 1)) ^ 2 < exp (2 / 5 * D) :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).eventually_gt_atTop _
  filter_upwards [eventually_all.2 big, eventually_ge_atTop 0] with D big hD f hf x r m e h₁ _ z h hh
  have zero (g) : sharp e f (frame e h z g) = 0 := by
    by_contra ne
    have fr := isFramed_of_sharp_ne_zero e hf.support ne
    have lt := (det_of_mul_mem_intBox fr.quotient).2.2.trans_lt (big ⟨m, by omega⟩)
    have := fr.le_absDet.trans_lt (mul_lt_mul' hh lt (absDet_pos g).le (exp_pos _))
    rw [← exp_add, exp_lt_exp] at this
    nlinarith [(Nat.one_le_cast (α := ℝ)).2 h₁]
  simp [flickerIntegral₂, reduced, zero, exp_nonneg]

theorem exists_family (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) {p₁ : ℕ} (h₀ : Splits k p₀)
    (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (odd : Odd N) {θ : ℝ} (θ0 : 0 < θ)
    (hθ : 2 * K ^ 2 ≤ θ * N) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ D : ℝ in atTop, ∃ w, IsFamily F K N ({p₀, p₁} ∪ (discr k).natAbs.primeFactors) θ c D w := by
  classical
  set ex : Finset ℕ := {p₀, p₁} ∪ (discr k).natAbs.primeFactors
  have out {v : Place k} (h : below v ∉ ex) : below v ≠ p₀ ∧ below v ≠ p₁ ∧ ¬(below v : ℤ) ∣ discr k := by
    simpa [ex, prime_below, discr_ne_zero, Int.natCast_dvd] using h
  obtain ⟨a, ea⟩ : ∃ a : ℝ, a = 5 * K + (2 * N + 1) * K + 1 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ea]; positivity
  have K2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨κ, κ0, d, geo⟩ := geometric hψ hK hN a0 (c + a + 1)
  obtain ⟨d', orth⟩ := quiet_act_normal_of_tame hF hV hψ hK hN hθ a d
  obtain ⟨c₀, -, count⟩ := exists_mass_le k
  have N3 : 3 ≤ N := by have := Nat.pow_le_pow_left hK 3; omega
  filter_upwards [geo, orth, eventually_quiet_of_isTest_half p₀ ψ K N, eventually_ge_atTop 1, eventually_ge_atTop c₀,
    spectral_side hF hV hψ h₀ h₁ ne odd N3 (max d d') K (c := c + a + 1 + 5 * K) (by linarith),
    tendsto_exp_atTop.eventually_ge_atTop (((N : ℝ) + 2) ^ N),
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (show 0 < κ / 4 by positivity)]
    with D geo orth low D1 Dc spec DN Dκ
  obtain ⟨f, q, w, ζ, hq, hf, fl, tame, nn, forms, spec⟩ := spec
  have KD : 2 * D ≤ K * D := by gcongr
  have aD : 0 ≤ a * D := by positivity
  have cD : 0 ≤ c * D := by positivity
  have test {B : Poly k} {y} (av : ∀ x ∈ B.vars, below x.1 ∉ ex) (hy : HasDegreeLE y B) : IsTest p₀ ψ y (act B f) :=
    (hf.act hψ.prime (fun x hx => (out (av x hx)).1) hy).mono (zero_add y).le
  have size {B : Poly k} (hm : mass B ≤ exp (5 * K * D)) :
      mass B * exp ((2 * N + 1) * (K * D)) * exp D ≤ exp (a * D) := by
    grw [hm, ← exp_add, ← exp_add, ea]; exact exp_le_exp.2 (by linarith)
  have tame' {B : Poly k} (hy : HasDegreeLE (K * D) B) (hm : mass B ≤ exp (5 * K * D)) {i} (hi : i ≤ max d d') :
      Tame i (exp (a * D)) (act B f) := (tame.act hf.smooth hy).mono hi (size hm)
  have formula {B : Poly k} (av : ∀ x ∈ B.vars, below x.1 ∉ ex) (hy : HasDegreeLE (K * D) B) (hm : mass B ≤ exp (5 * K * D))
      (quiet : HasSmallPartialPeriods K D (exp (-d * D)) (act B f)) (free : flickerIntegral₂ (act B f) = gauss B * flickerIntegral₂ f) :
      ‖ζ * mean F w B - κ * gauss B‖ ≤ 2 * exp (-(c + a + 1) * D) := by
    have g := geo q hq _ (test av hy) (tame' hy hm (le_max_left _ _)) quiet
    rw [free, fl, mul_one] at g
    have s := spec B (fun x hx => ⟨(out (av x hx)).1, (out (av x hx)).2.1⟩) hy
    grw [norm_sub_rev, hm, ← exp_add] at s
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (s.trans (exp_le_exp.2 (by linarith))) g)
  have av₁ : ∀ x ∈ (1 : Poly k).vars, below x.1 ∉ ex := by simp
  have one := formula av₁ (HasDegreeLE.one.mono (by linarith)) (by rw [mass_one]; exact one_le_exp (by linarith))
    (low _ (test av₁ (HasDegreeLE.one.mono (by linarith))) _) (by simp)
  rw [gauss_one, mul_one] at one
  obtain ⟨w', nn', supp, total, close⟩ := normalise nn
    (by linarith [show exp (-(c + a + 1) * D) ≤ exp (-D) from exp_le_exp.2 (by linarith)]) one
  have main {B : Poly k} (av : ∀ x ∈ B.vars, below x.1 ∉ ex) (hy : HasDegreeLE (K * D) B) (hm : mass B ≤ exp (5 * K * D))
      (quiet : HasSmallPartialPeriods K D (exp (-d * D)) (act B f)) (free : flickerIntegral₂ (act B f) = gauss B * flickerIntegral₂ f) :
      ‖mean F w' B - gauss B‖ ≤ exp (-c * D) := by
    refine le_of_mul_le_mul_left ((close B (exp (a * D)) (fun σ hσ => ?_) (formula av hy hm quiet free)).trans ?_) κ0
    · refine (hy.norm_eval_le (c := 2 * N + 1) (by positivity) fun x _ => ?_).trans (le_trans ?_ (size hm))
      · rw [← (forms σ hσ).2.1]; exact norm_seq_le hF (forms σ hσ).1 x
      · exact le_mul_of_one_le_right (mul_nonneg (mass_nonneg _) (exp_nonneg _)) (one_le_exp (by linarith))
    have e₁ : exp (-(c + a + 1) * D) ≤ exp (-D) * exp (-c * D) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have e₂ : exp (-(c + a + 1) * D) * exp (a * D) = exp (-D) * exp (-c * D) := by simp only [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right Dκ (exp_nonneg (-c * D))]
  have mono (m : Power k →₀ ℕ) (av : ∀ x ∈ m.support, below x.1 ∉ ex) (hy : monomialDegree m ≤ D / 2) (hm : totalExponent m ≤ N) :
      ‖mean F w' (monomial m 1) - gauss (monomial m 1)‖ ≤ exp (-c * D) := by
    rw [← vars_monomial (one_ne_zero (α := ℂ))] at av
    have hy := (HasDegreeLE.monomial m 1).mono hy
    refine main av (hy.mono (by linarith)) (by rw [mass_monomial, norm_one]; exact one_le_exp (by linarith))
      (low _ (test av hy) _) (flickerIntegral₂_act hψ hf (fun x hx => ⟨(out (av x hx)).1, (out (av x hx)).2.2⟩) fun m' h => ?_)
    rwa [Finset.mem_singleton.1 (support_monomial_subset h)]
  clear close one formula spec geo
  rw [← supp] at forms
  refine ⟨w', nn', total, fun σ h => (forms σ h).1, fun σ h => (forms σ h).2.1,
    fun σ h => (forms σ h).2.2.1.trans Finset.subset_union_left, fun σ h => (forms σ h).2.2.2.1,
    fun σ h => (forms σ h).2.2.2.2.trans (by gcongr; linarith), fun x av hx hj => ?_,
    fun x x' av hx hj av' hx' hj' => ?_, fun y b B narrow hb hB => ?_⟩
  · exact mono (.single x 1) (fun z hz => by rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)])
      (by simp; linarith) (by rw [Finsupp.weight_single, one_smul]; omega)
  · rw [X, X, monomial_mul_monomial, mul_one]
    refine mono _ (fun z hz => ?_) (by simp; linarith) (by simp only [map_add, Finsupp.weight_single, one_smul]; omega)
    rcases Finset.mem_union.1 (Finsupp.support_add hz) with hz | hz <;>
      rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
  have y_le := narrow.le
  have avb : ∀ x ∈ (normal b).vars, below x.1 ∉ ex := fun x hx => hb.avoids x (vars_normal_subset b hx)
  have unram {B : Poly k} (av : ∀ x ∈ B.vars, below x.1 ∉ ex) : Unram B f := fun x hx g hg =>
    hf.level g (Cong_le_principalCongruenceAdelic (S := {x.1}) (e := 0) (by
      rintro v rfl h
      exact (out (av x hx)).1 (Nat.prime_eq_prime_of_dvd_pow (prime_below _) hψ.prime h)) hg)
  have light {B : Poly k} (h : IsHecke ex (y + 1 / 3) B) : mass B ≤ exp (2 * K * D) :=
    (count _ B h.monomialDegree_le h.coeff_le).trans (exp_le_exp.2 (by linarith))
  have room : 2 * (K * D) ≤ N * (θ * D) := by
    have := mul_le_mul_of_nonneg_right (show 2 * K ≤ θ * N by nlinarith only [hθ, K2]) (zero_le_one.trans D1)
    linarith
  refine main (fun x hx => (Finset.mem_union.1 (vars_mul _ _ hx)).elim (avb x) (hB.avoids x))
    (((HasDegreeLE.normal hb.monomialDegree_le).mul hB.monomialDegree_le).mono (by linarith)) ?_ ?_ ?_
  · have := mass_normal_le (HasDegreeLE.totalExponent_le hb.monomialDegree_le (t := θ * D) (w := N) (by positivity) (by linarith)
      fun x hx => (narrow.large x hx).le)
    grw [light hb, DN] at this
    refine (mass_mul_le _ _).trans ((mul_le_mul this (light hB) (mass_nonneg _) (by positivity)).trans ?_)
    rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by linarith)
  · rw [act_mul (unram avb) (unram hB.avoids)]
    exact orth y b narrow hb.coeff_le _ (test hB.avoids (HasDegreeLE.mono hB.monomialDegree_le (by linarith)))
      (tame' (HasDegreeLE.mono hB.monomialDegree_le (by linarith)) ((light hB).trans (exp_le_exp.2 (by linarith))) (le_max_right _ _))
  · refine flickerIntegral₂_act_normal_mul hψ hf (fun x hx => ⟨(out (hb.avoids x hx)).1, (out (hb.avoids x hx)).2.2, ?_⟩)
      (fun x hx => ⟨(out (hB.avoids x hx)).1, (out (hB.avoids x hx)).2.2⟩) narrow.near hB.monomialDegree_le
    have := log_le_log (exp_pos _) (narrow.large x hx).le
    rw [log_exp] at this
    linarith [mul_le_mul_of_nonneg_left this N.cast_nonneg]

end Main

theorem hasFamilies [IsImaginaryQuadratic k] (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) : HasFamilies F := by
  intro K hK θ θ0
  filter_upwards [eventually_ge_atTop (100 * K ^ 3),
    (tendsto_natCast_atTop_atTop.const_mul_atTop θ0).eventually_ge_atTop (2 * (K : ℝ) ^ 2)] with N hN hθ odd p _ hp
  obtain ⟨p₀, n₀, h₀⟩ := exists_splits (k := k) {p}
  obtain ⟨p₁, n₁, h₁⟩ := exists_splits (k := k) {p, p₀}
  obtain ⟨ψ, hψ⟩ := exists_isChar (k := k) (p₀ := p₀) (by obtain ⟨v, rfl, -⟩ := h₀; exact prime_below v)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n₀ n₁
  refine ⟨_, ?_, fun c hc => Main.exists_family hF hV hψ h₀ h₁ (Ne.symm n₁.2) hK hN odd θ0 hθ hc⟩
  simp [Ne.symm n₀, Ne.symm n₁.1, ← Int.natCast_dvd, hp]

end AutomorphicGLn.Family
