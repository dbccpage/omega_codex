import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.Level
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.WhittakerDecay

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField Filter MvPolynomial Real

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

namespace Small
open scoped Matrix ComplexConjugate
variable {N r m : ℕ} {f : G k N → ℂ} {z : Fin r → Adele k} {u g κ : G k (m + 1)} {t : Fin (m + 1) → (Adele k)ˣ}

theorem exists_hasLevel_sharp (e : r + (m + 1) = N) {q : ℕ} (hq : q ≠ 0) (hf : Fixed (PrincipalCongruenceAdelic k N q) f) (hu : u ∈ Uni k (m + 1))
    (hκ : κ ∈ Kmax k (m + 1)) (hg : g = u * torus t * κ) (hz : ∀ j, IsInt (z j)) (int : IsInt (t (.last m)).1) :
    ∃ l, HasLevel l (fun h => sharp e f (frame e h z g)) ∧ levelNorm l = q ^ 2 / ‖(t (.last m)).1.2‖ := by
  obtain ⟨w, hw⟩ : IsUnit (q : Adele k) := by
    simpa only [map_natCast] using (IsUnit.mk0 (q : k) (by simpa using hq)).map (principal k)
  obtain ⟨l, val, nm⟩ := exists_level (t := w * t (.last m)) (IsInt.mul (hw ▸ isInt_natCast q) int)
  rw [Units.val_mul, hw] at val nm
  refine ⟨l, fun a ha h => ?_, ?_⟩
  · have inf := infPart_of_mem_Cong ha
    have mem : a ∈ PrincipalCongruenceAdelic k r q := ⟨inf, fun v => (ha.2 v).1, fun i j v =>
      ((ha.2 v).2 i j).trans ((val v).ge.trans ((isMul_self q).mul_right int v))⟩
    have := fixed_sharp e hf _ (block_mem_principalCongruenceAdelic e a 0 1 mem (by simp) (one_mem _)) (frame e h z g)
    rw [frame_mul_block, mul_one] at this
    refine (sharp_frame_congr e hf (fun j => ?_) fun j v => ?_).symm.trans this
    · simp only [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.fst_mul, ← infPart_apply, inf]
      simp [Matrix.one_apply]
    · obtain ⟨i, hi⟩ := (content_eq hu hκ hg v).2
      let ν : Valuation (Adele k) _ := Valued.v.comap (compAt v)
      have eq : ν (q * g (.last m) i) = WithZero.exp (-l v : ℤ) := by
        rw [ν.map_mul, show ν (g _ i) = ν (t (.last m)) from hi, ← ν.map_mul]; exact val v
      refine ⟨i, le_of_le_of_eq (show ν ((z ᵥ* a.1 - z) j) ≤ _ from ?_) eq.symm⟩
      rw [show z ᵥ* a.1 - z = z ᵥ* (a.1 - 1) by simp [Matrix.vecMul_sub]]
      exact ν.map_sum_le fun i _ => (ν.map_mul _ _).trans_le (mul_le_of_le_one_of_le (hz i v) ((ha.2 v).2 i j))
  · have := finNorm_ratCast (k := k) (a := q) (by simpa using hq)
    rw [Rat.cast_natCast, map_natCast, Rat.cast_natCast] at this
    rw [nm, Prod.snd_mul, finNorm_mul, this, mul_inv, inv_inv, div_eq_mul_inv]

theorem exists_lastRow_eq (hu : u ∈ Uni k (m + 1)) (hκ : κ ∈ Kmax k (m + 1)) (hg : g = u * torus t * κ)
    (hz : ∀ j, ‖(z j).1‖ ≤ 2) (pos : 0 < ‖(t (.last m)).1.1‖) : ∃ c : Matrix (Fin (m + 1)) (Fin r) (Adele k),
      (g.1 * c) (.last m) = z ∧ ∀ i j, ‖(c i j).1‖ ≤ 2 / ‖(t (.last m)).1.1‖ := by
  have sum := sum_sq_lastRow hu hκ hg
  generalize ‖(t (.last m)).1.1‖ = ν at *
  let x : Matrix (Fin (m + 1)) (Fin r) (Adele k) := .of fun _ => z
  obtain ⟨y, hy⟩ : ∃ y : Matrix (Fin (m + 1)) (Fin r) (Adele k), g.1 * y = x :=
    ⟨g⁻¹.1 * x, by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩
  refine ⟨.of fun i j => (conj (g (.last m) i).1 * ((z j).1 / (ν ^ 2 : ℝ)), (y i j).2), funext fun j => Prod.ext ?_ ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Prod.fst_sum, Prod.fst_mul, Matrix.of_apply, ← mul_assoc, Complex.mul_conj', ← Finset.sum_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, sum]
    exact mul_div_cancel₀ _ (by simpa using pos.ne')
  · simpa only [Matrix.mul_apply, Prod.snd_sum, Prod.snd_mul, Matrix.of_apply, x] using congrArg (fun x => (x (.last m) j).2) hy
  · have : ‖(g (.last m) i).1‖ ≤ ν := le_of_sq_le_sq (sum ▸ Finset.single_le_sum (f := fun i => ‖(g (.last m) i).1‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) pos.le
    simp only [Matrix.of_apply, norm_mul, Complex.norm_conj, norm_div, Complex.norm_real, norm_of_nonneg (sq_nonneg ν)]
    grw [this, hz j]
    apply le_of_eq; field_simp

omit [IsImaginaryQuadratic k] in
theorem absDet_le_of_ratios (hu : u ∈ Uni k (m + 1)) (hκ : κ ∈ Kmax k (m + 1)) {ρ P : ℝ} (hρ : 1 ≤ ρ)
    (inf : ∀ i : Fin m, ‖(t i.castSucc).1.1‖ ≤ ρ * ‖(t i.succ).1.1‖) (fin : ∀ i, ‖(t i).1.2‖ ≤ P * ‖(t (.last m)).1.2‖) :
    absDet (u * torus t * κ) ≤ ((ρ ^ m) ^ 2 * P * (‖(t (.last m)).1.1‖ ^ 2 * ‖(t (.last m)).1.2‖)) ^ (m + 1) := by
  have le (i : Fin (m + 1)) : ‖(t i).1.1‖ ≤ ρ ^ (m - i) * ‖(t (.last m)).1.1‖ := by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      rw [show m - i.castSucc = m - i.succ + 1 by simp; omega, pow_succ', mul_assoc]
      exact (inf i).trans (by gcongr)
  rw [absDet_mul, absDet_mul, absDet_of_mem_Uni hu, absDet_of_mem_maximalCompact hκ, one_mul, mul_one, absDet_torus, ← Fin.prod_const (m + 1)]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _) (finNorm_nonneg _)) fun i _ => ?_
  rw [mul_mul_mul_comm, ← mul_pow]
  exact mul_le_mul (by gcongr; exact (le i).trans (by gcongr; omega)) (fin i) (finNorm_nonneg _) (sq_nonneg _)

end Small

open AutomorphicGLn.Family.Small in
theorem act_sharp_le (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) {K N r m : ℕ}
    (hK : 2 ≤ K) (hN : 100 * K ^ 3 ≤ N) (e : r + (m + 1) = N) (hr : 1 ≤ r) (hrK : r ≤ K) (c : ℝ) :
    ∃ d : ℕ, ∀ᶠ D : ℝ in atTop, ∀ f : G k N → ℂ, IsTest p₀ ψ (K * D) f → Tame d 1 f →
      ∀ b : Poly k, (∀ x ∈ b.vars, bigQ K N D < below x.1) → HasDegreeLE (K * D) b → mass b ≤ 1 →
      (∀ τ : Multiset (F.Form × ℝ), (τ.map fun x => F.rank x.1).sum = r →
        (∀ x ∈ τ, F.conductor x.1 ≤ bigQ K N D ^ K ∧ |x.2| ≤ r / 2) →
        ‖eval (τ.map fun x => shift (F.seq x.1) x.2).sum b‖ ≤ exp (-d * D)) →
      ∀ z g h, exp (-(K * D)) ≤ absDet g → ‖act b (fun h => sharp e f (frame e h z g)) h‖ ≤ exp (-c * D) := by
  have big : 11 * r ≤ N := by have := Nat.le_self_pow three_ne_zero K; omega
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ > (0 : ℝ), K = 8 * θ * N := ⟨K / (8 * N), by positivity, by field_simp⟩
  have hQ (D) : bigQ K N D = exp (16 * θ * D) := by rw [bigQ, hθ]; congr 1; field_simp; ring
  obtain ⟨C₁, C₁0, tm⟩ := tame_sharp k e
  obtain ⟨C₂, C₂0, ht⟩ := exists_mul_mem_heightLE k r m
  obtain ⟨C₃, C₃0, decay⟩ := whittaker_decay (n := m + 1) hψ
  obtain ⟨a, ha⟩ : ∃ a, a = (C₁ + C₂ + 1) * (K + 1) := ⟨_, rfl⟩
  obtain ⟨d₀, main⟩ := norm_act_le hF hV hr θ0 (a := a) (by rw [ha]; positivity) (abs_nonneg c)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), θ = 4 * (m + 1) * δ := ⟨θ / (4 * (m + 1)), by positivity, by field_simp⟩
  obtain ⟨d, hd, hd'⟩ := ((eventually_ge_atTop d₀).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (((2 * r + 1) * K + a + c) / δ))).exists
  rw [div_le_iff₀ δ0] at hd'
  refine ⟨d, ?_⟩
  filter_upwards [main, eventually_ge_atTop 1, (tendsto_exp_mul δ0).eventually_ge_atTop C₃,
    (tendsto_exp_mul θ0).eventually_ge_atTop (p₀ ^ (2 * m)),
    (tendsto_exp_mul θ0).eventually_ge_atTop ((p₀ ^ 2 * (r * (2 * (m + 1)))) ^ 2)]
    with D main D1 DC Dp Dr f hf tame b large deg mass ignore z g h det
  by_cases! zero : ∀ h, sharp e f (frame e h z g) = 0
  · simp [zero, ← Pi.zero_def, exp_nonneg]
  obtain ⟨h₀, ne⟩ := zero
  have D0 : 0 < D := by linarith
  have θD := mul_pos θ0 D0
  have δD := mul_pos δ0 D0
  have le_a {C} (h : C ≤ C₁ + C₂ + 1) : C * (K * D + 1) ≤ a * D := by
    rw [ha, mul_assoc]; gcongr; linarith
  have tame' : Tame d (exp (a * D)) (sharp e f) := (tm _ (by positivity) f d 1 hf.smooth hf.support tame).mono le_rfl
    (by simpa using le_a (by linarith))
  obtain ⟨u, hu, t, κ, hκ, hg, pos⟩ := iwasawa g
  have t0 (i) : 0 < ‖(t i).1.1‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one (congrArg Prod.fst (t i).mul_inv))
  obtain ⟨int, ν2, dvd⟩ := content_dvd e hψ hf ne hu hκ hg
  by_cases! ratio : ∃ i : Fin m, exp (2 * δ * D) * ‖(t i.succ).1.1‖ < ‖(t i.castSucc).1.1‖
  · obtain ⟨i, hi⟩ := ratio
    have le : ‖(t i.succ).1.1‖ / ‖(t i.castSucc).1.1‖ ≤ exp (-(2 * δ * D)) := by
      rw [div_le_iff₀ (t0 _), exp_neg, le_inv_mul_iff₀ (exp_pos _)]; exact hi.le
    have each (h) : ‖sharp e f (frame e h z g)‖ ≤ (exp (δ * D) * exp (-(2 * δ * D))) ^ d * exp (a * D) :=
      hg ▸ (decay d _ _ (isWhittaker_sharp e hf.whittaker h z) (tame_frame e tame' h z) u hu t pos κ hκ i.castSucc i.succ rfl).trans
        (by gcongr)
    obtain ⟨S, w, eq, -, bound⟩ := act_eq_sum r b
    rw [eq]
    refine (norm_sum_le_of_le _ fun x _ => norm_mul_le_of_le le_rfl (each _)).trans ?_
    grw [← Finset.sum_mul, (bound _ deg).1, mass]
    simp only [one_mul, ← exp_add, ← exp_nat_mul, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hd' D0.le]
  have content : exp (-(11 * θ * D)) ≤ ‖(t (.last m)).1.1‖ ^ 2 * ‖(t (.last m)).1.2‖ := by
    by_contra! lt
    have fin := finNorm_pos (t (.last m))
    have : exp (-(K * D)) ≤ ((exp (2 * δ * D) ^ m) ^ 2 * exp (θ * D) * exp (-(11 * θ * D))) ^ (m + 1) :=
      (hg ▸ det).trans ((absDet_le_of_ratios hu hκ (one_le_exp (by positivity)) ratio dvd).trans (by gcongr))
    simp only [← exp_nat_mul, ← exp_add, exp_le_exp, hθ] at this
    have big : 10 * (N : ℝ) ≤ 11 * (m + 1) := by exact_mod_cast (by omega : 10 * N ≤ 11 * (m + 1))
    have h1 := mul_le_mul_of_nonneg_left big θD.le
    have h2 : (m + 1 : ℝ) * (4 * m * (δ * D)) < (m + 1) * (θ * D) := by gcongr ?_ * ?_; rw [hδ]; linarith
    have h3 := mul_pos N0 θD
    push_cast at this
    linarith
  have fr := isFramed_of_sharp_ne_zero e hf.support ne
  obtain ⟨l, lev, nm⟩ := exists_hasLevel_sharp e (pow_ne_zero 2 hψ.prime.ne_zero) hf.level hu hκ hg (fun j => (fr.row j).1) int
  obtain ⟨x, hx, hx'⟩ := exists_lastRow_eq hu hκ hg (fun j => (fr.row j).2) (t0 _)
  have eq : (fun h => sharp e f (frame e h z g)) = fun h => sharp e f (block e h (g.1 * x) g) :=
    funext fun h => by rw [sharp_block e h (g.1 * x), hx]
  have ν0 := t0 (.last m)
  have R1 : 1 ≤ 2 * (m + 1) / ‖(t (.last m)).1.1‖ := (one_le_div ν0).2 ν2
  have R1' := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hr) R1
  have small : levelNorm l * (r * (2 * (m + 1) / ‖(t (.last m)).1.1‖)) ^ 2 ≤ exp (12 * θ * D) :=
    calc _ = (p₀ ^ 2 * (r * (2 * (m + 1)))) ^ 2 / (‖(t (.last m)).1.1‖ ^ 2 * ‖(t (.last m)).1.2‖) := by rw [nm]; push_cast; ring
      _ ≤ exp (θ * D) / exp (-(11 * θ * D)) := by gcongr
      _ = _ := by rw [← exp_sub]; ring_nf
  refine (main _ l _ (eq ▸ (isSmooth_sharp e hf.smooth hf.compactMod).1.comp (by fun_prop) (block_mul_flow e _ g) ⟨l, eq ▸ lev⟩) lev
    (fun γ hγ h => sharp_global_mul e hψ hf.whittaker hγ h z g)
    (fun h hh => low_mono (exp_le_exp.2 (le_a (by linarith))) (ht _ h z g (isFramed_of_sharp_ne_zero e hf.support hh) det))
    R1' small (fun j hj => eq ▸ tame_block e (tame'.mono (by omega) le_rfl) hr R1 (fun i j => (hx' i j).trans (by gcongr; simp)) g)
    b (fun x hx => level_eq_zero (Nat.cast_lt.1 (lt_of_le_of_lt ?_ (large x hx))))
    (fun x hx => by linarith [deg x hx, le_a (C := 1) (by linarith)]) mass (fun τ hτ H => ?_) h).trans (by gcongr; exact le_abs_self c)
  · exact ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ R1')).trans small).trans (by rw [hQ]; gcongr; norm_num)
  · rw [powerSums_params]
    exact (ignore τ hτ.1 fun x hx => ⟨(H x hx).trans (hQ D ▸ pow_le_pow_right₀ (one_le_exp (by positivity)) hrK), (hτ.2 x hx).1⟩).trans (by gcongr)

end AutomorphicGLn.Family
