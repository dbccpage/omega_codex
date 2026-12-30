import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IntervalRingWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.MatrixBinomialSeries
import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.DeRhamEndomorphisms

set_option maxHeartbeats 200000

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

namespace NablaAux

section
variable {K E ι : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype ι] {N : Module.End K E} {S : Submodule K E}

theorem mul_mem {x : ι → E} (V P : Matrix ι ι K) (h : ∀ a, ∑ b, P a b • x b ∈ S) (a : ι) :
    ∑ b, (V * P) a b • x b ∈ S := by
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact S.sum_mem fun c _ => Finset.smul_sum (r := V a c) (f := fun b => P c b • x b) ▸ S.smul_mem _ (h c)

theorem aeval_sub_mem [DecidableEq ι] (st : ∀ v ∈ S, N v ∈ S) {x : ι → E} {D : Matrix ι ι K}
    (h : ∀ a, N (x a) - ∑ b, D a b • x b ∈ S) (q : Polynomial K) (a : ι) :
    Polynomial.aeval N q (x a) - ∑ b, Polynomial.aeval D q a b • x b ∈ S := by
  have pw : ∀ n : ℕ, (N ^ n) (x a) - ∑ b, (D ^ n) a b • x b ∈ S := fun n => by
    induction n with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      have e : ∑ b, (D ^ n * D) a b • x b = ∑ c, (D ^ n) a c • ∑ b, D c b • x b := by
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
        exact Finset.sum_comm
      have := S.add_mem (st _ ih) (S.sum_mem (t := Finset.univ) fun c _ => S.smul_mem ((D ^ n) a c) (h c))
      rw [pow_succ' N, pow_succ D, e, Module.End.mul_apply]
      simpa only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using this
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    have := S.add_mem hf hg
    simp only [map_add, LinearMap.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    rwa [add_sub_add_comm]
  | monomial n c =>
    have := S.smul_mem c (pw n)
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_smul]
    rwa [smul_sub, Finset.smul_sum] at this

theorem exists_companion (st : ∀ v ∈ S, N v ∈ S) {y : E} {b : Polynomial K} (ne : b ≠ 0)
    (h : Polynomial.aeval N b y ∈ S) : ∃ (m : ℕ) (x : Fin (m + 1) → E) (D : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      x 0 = y ∧ ∀ a, N (x a) - ∑ c, D a c • x c ∈ S := by
  refine ⟨b.natDegree, fun a => (N ^ (a : ℕ)) y,
    Matrix.of fun a c => (Polynomial.X ^ ((a : ℕ) + 1) % b).coeff c, by simp, fun a => ?_⟩
  have lt := Nat.lt_succ_of_le
    (Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt (Polynomial.X ^ ((a : ℕ) + 1)) ne).le)
  have e := congrArg (fun q => Polynomial.aeval N q y)
    (EuclideanDomain.div_add_mod' (Polynomial.X ^ ((a : ℕ) + 1)) b)
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, LinearMap.add_apply, Module.End.mul_apply] at e
  rw [Polynomial.aeval_eq_sum_range' lt, Finset.sum_range, LinearMap.sum_apply, pow_succ' N,
    Module.End.mul_apply] at e
  simp only [Matrix.of_apply, LinearMap.smul_apply] at e ⊢
  rw [← e, add_sub_cancel_right]
  exact Polynomial.aeval_apply_smul_mem_of_le_comap h _ N st

theorem exists_aeval_mem (F : ℕ → Submodule K E) (zero : F 0 = ⊤) {b : Polynomial K} (ne : b ≠ 0)
    (h : ∀ k : ℕ, ∀ v ∈ F k, Polynomial.aeval (N - k) b v ∈ F (k + 1)) (y : E) (k : ℕ) :
    ∃ c : Polynomial K, c ≠ 0 ∧ Polynomial.aeval N c y ∈ F k := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, zero ▸ Submodule.mem_top⟩
  | succ k ih =>
    obtain ⟨c, nc, hc⟩ := ih
    refine ⟨b.comp (Polynomial.X + Polynomial.C (-k : K)) * c,
      mul_ne_zero (Polynomial.comp_X_add_C_ne_zero_iff.2 ne) nc, ?_⟩
    rw [map_mul, Module.End.mul_apply, Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_neg, map_natCast, ← sub_eq_add_neg]
    exact h k _ hc
end

theorem map_bin {A B : Type} [Ring A] [Algebra ℚ_[p] A] [Ring B] [Algebra ℚ_[p] B] (φ : A →ₐ[ℚ_[p]] B) (x : A)
    (i : ℕ) : φ (bin p x i) = bin p (φ x) i := by
  induction i with
  | zero => simp [bin]
  | succ i ih => rw [bin, bin, map_smul, map_mul, map_sub, map_natCast, ih]

theorem bin_eq {A : Type} [CommRing A] [Algebra ℚ_[p] A] (x : A) (i : ℕ) :
    ∃ c : ℚ_[p], bin p x i = c • ∏ j ∈ Finset.range i, (x - j) := by
  induction i with
  | zero => exact ⟨1, by simp [bin]⟩
  | succ i ih =>
    obtain ⟨c, e⟩ := ih
    exact ⟨_, by rw [bin, e, Finset.prod_range_succ_comm, mul_smul_comm, smul_smul]⟩

theorem bin_add {A : Type} [Ring A] [Algebra ℚ_[p] A] (x : A) (i k : ℕ) : ∃ c : ℚ_[p], bin p (x + i) (i + k) =
    c • Polynomial.aeval x (∏ j ∈ Finset.Ico (-i : ℤ) k, (Polynomial.X - Polynomial.C (j : ℚ_[p]))) := by
  obtain ⟨c, e⟩ := bin_eq (p := p) (Polynomial.X + (i : Polynomial ℚ_[p])) (i + k)
  have m := map_bin (Polynomial.aeval (R := ℚ_[p]) x) (Polynomial.X + (i : Polynomial ℚ_[p])) (i + k)
  rw [map_add, Polynomial.aeval_X, map_natCast, e, map_smul] at m
  refine ⟨c, m.symm.trans (congrArg (fun q => c • Polynomial.aeval x q) ?_)⟩
  refine Finset.prod_nbij' (fun j : ℕ => (j : ℤ) - i) (fun j : ℤ => (j + i).toNat) ?_ ?_ ?_ ?_ fun j _ => ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro j _
    simp
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · simp only [Int.cast_sub, Int.cast_natCast, map_sub, map_natCast]
    ring

theorem exists_near {δ : ℝ} (pos : 0 < δ) :
    ∃ γ : PadicAbsoluteGaloisGroup₃ p, chi p γ ≠ 1 ∧ ‖cyclotomicCharSubOne γ‖ ≤ δ ∧ (p : ℤ_[p]) ^ 2 ∣ (chi p γ : ℤ_[p]) - 1 := by
  obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one pos (AnalyticAux.q_lt (p := p))
  obtain ⟨γ, -, k, le, e⟩ := exists_norm_cyclotomicCharSubOne_eq_pow (p := p) Filter.univ_mem (max k₀ 2)
  have bd : ∀ l ≤ k, ‖cyclotomicCharSubOne γ‖ ≤ (p : ℝ)⁻¹ ^ l := fun l hl =>
    e.trans_le (pow_le_pow_of_le_one AnalyticAux.q_pos.le AnalyticAux.q_lt.le hl)
  refine ⟨γ, fun one => ?_, (bd k₀ (le_of_max_le_left le)).trans hk.le, ?_⟩
  · have z : cyclotomicCharSubOne γ = 0 := by rw [cyclotomicCharSubOne, one]; simp
    rw [z, norm_zero] at e
    exact (pow_pos AnalyticAux.q_pos k).ne e
  · rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact bd 2 (le_of_max_le_right le)

open SenAux ExpansionAux

variable {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} {n : ℕ} {Q : Matrix d d (ExtendedRobbaInterval p)} {N : Module.End ℚ_[p] (span n Q)} {δ : ℝ}

theorem coe_sum {ι : Type} [Fintype ι] (c : ι → ℚ_[p]) (x : ι → span n Q) :
    (∑ b, c b • x b).1 = ∑ b, c b • (x b).1 := by
  rw [Submodule.coe_sum]
  rfl

theorem star_eq_self (h : IsNabla ρ N δ) {g : PadicAbsoluteGaloisGroup₃ p} (hg : chi p g = 1) (v : span n Q) : DeRhamLocal.star ρ g v.1 = v.1 := by
  obtain ⟨C, -, pos, -, -, hs⟩ := h
  have z : cyclotomicCharSubOne g = 0 := by rw [cyclotomicCharSubOne, hg]; simp
  have s := hs g (by rw [z, norm_zero]; exact pos.le) v
  rw [z] at s
  have s' := hasSum_single (f := fun k => (0 : ℚ_[p]) ^ k • (bin p N k v).1) 0 fun k hk => by simp [hk]
  simpa [bin] using s.unique s'

theorem star_sub_mem (h : IsNabla ρ N δ) {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {x : ι → span n Q}
    {D : Matrix ι ι ℚ_[p]} (hx : ∀ a, N (x a) - ∑ b, D a b • x b ∈ fil n Q k) {g : PadicAbsoluteGaloisGroup₃ p} (hg : ‖cyclotomicCharSubOne g‖ ≤ δ)
    {a : ι} {ψ : ι → ℚ_[p]} (hψ : ∀ b, HasSum (fun i => cyclotomicCharSubOne g ^ i * bin p D i a b) (ψ b)) :
    DeRhamLocal.star ρ g (x a).1 - ∑ b, ψ b • (x b).1 ∈ tSub p d k := by
  have m : ∀ i, (bin p N i (x a)).1 - ∑ b, bin p D i a b • (x b).1 ∈ tSub p d k := fun i => by
    have := aeval_sub_mem (h.stable k) hx (bin p Polynomial.X i) a
    rw [map_bin, map_bin, Polynomial.aeval_X, Polynomial.aeval_X] at this
    rw [← coe_sum]
    exact this
  obtain ⟨C, -, -, -, -, hs⟩ := h
  have s : HasSum (fun i => ∑ b, (cyclotomicCharSubOne g ^ i * bin p D i a b) • (x b).1) (∑ b, ψ b • (x b).1) :=
    hasSum_sum fun b _ => (hψ b).smul_const _
  refine (isClosed_tSub k).mem_of_tendsto ((hs g hg (x a)).sub s) (.of_forall fun T => ?_)
  refine (tSub p d k).sum_mem fun i _ => ?_
  simp only [mul_smul]
  rw [← Finset.smul_sum, ← smul_sub]
  exact (tSub p d k).smul_mem _ (m i)

theorem aeval_mem (h : IsNabla ρ N δ) {Y : Matrix d d (ExtendedRobbaInterval p)} (inv : Q * Y = 1) {s : Finset ℤ} {k : ℕ}
    (H : Kills ρ s k) (y : span n Q) :
    Polynomial.aeval N (∏ j ∈ s, (Polynomial.X - Polynomial.C (j : ℚ_[p]))) y ∈ fil n Q k := by
  obtain ⟨b, ne, sen⟩ := h.exists_sen inv
  obtain ⟨c, nc, hc⟩ := exists_aeval_mem (fil n Q) fil_zero ne sen y k
  obtain ⟨m, x, D, rfl, hx⟩ := exists_companion (h.stable k) nc hc
  obtain ⟨δ', pos, B⟩ := exists_binomial D s
  obtain ⟨γ, one, near, dvd⟩ := exists_near (p := p) (lt_min h.choose_spec.2.1 pos)
  obtain ⟨ψ, V, sm, hψ, e⟩ := B (chi p γ) one (near.trans (min_le_right _ _))
  have K := H _ γ ψ (fun a => (x a).1) dvd sm
    (fun g hg a => by rw [star_eq_self h hg, sub_self]; exact zero_mem _)
    fun a => star_sub_mem h hx (near.trans (min_le_left _ _)) (hψ a)
  have := (fil n Q k).add_mem (aeval_sub_mem (h.stable k) hx
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (j : ℚ_[p]))) 0) (e ▸ mul_mem (x := x) V _ (fun a => by
    change (∑ b, _ • x b).1 ∈ tSub p d k
    rw [coe_sum]
    exact K a) 0)
  rwa [sub_add_cancel] at this

end NablaAux

theorem deRham_of_kills {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (cont : Continuous ρ) {i : ℕ} (h : ∀ k : ℕ, Kills ρ (Finset.Ico (-i : ℤ) k) k) :
    IsDeRhamRepresentation ρ := by
  obtain ⟨n, Y, Q, inv, fix, mem, -⟩ := exists_overconvergent cont
  obtain ⟨N, C, δ, hN⟩ := ExpansionAux.exists_nabla_span cont inv fix mem
  replace hN : SenAux.IsNabla ρ N δ := ⟨C, hN⟩
  have hY : Y ∈ ExpansionAux.span n Q := fun a b => by simpa only [star_one'] using mem 1 a b
  refine ⟨i, i, hN.hasWeightsIn (y := ⟨Y, hY⟩) inv fun k => ?_⟩
  obtain ⟨c, e⟩ := NablaAux.bin_add (p := p) N i k
  rw [e]
  exact Submodule.smul_mem _ c (NablaAux.aeval_mem hN inv (h k) _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
