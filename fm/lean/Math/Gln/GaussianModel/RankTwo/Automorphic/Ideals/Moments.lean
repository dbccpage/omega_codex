import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts

noncomputable section
namespace Automorphic
open NumberField Finset Filter Topology ComplexConjugate Known
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F) {v : Place F} {α β : ℂ} {m : ℕ} {σ : ℝ}

theorem norm_det (h : ¬v.asIdeal ∣ f.level) : ‖f.α v * f.β v‖ = 1 := by
  obtain ⟨ϖ, e⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
  rw [f.det v (.mk0 ϖ fun z => WithZero.exp_ne_zero (by rw [← e, z, map_zero])) h e, Circle.norm_coe]

def rootSize (v : Place F) : ℝ := max 1 (max ‖f.α v‖ ‖f.β v‖)

theorem one_le_rootSize (v) : 1 ≤ rootSize f v := le_max_left ..

theorem rootSize_pos (v) : 0 < rootSize f v := one_pos.trans_le (one_le_rootSize f v)

theorem norm_α_le (v) : ‖f.α v‖ ≤ rootSize f v := by simp [rootSize]

theorem norm_β_le (v) : ‖f.β v‖ ≤ rootSize f v := by simp [rootSize]

theorem pow_le_sym (h : ‖α * β‖ = 1) (m) : ‖α‖ ^ m ≤ 2 * ‖sym α β m‖ + 1 := by
  obtain l | l := le_total ‖α‖ 1
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_one₀ (norm_nonneg _) l)
  have b : ‖β‖ ≤ 1 := by rw [norm_mul] at h; nlinarith
  have e : sym α β m * (α - β) = α ^ (m + 1) - β ^ (m + 1) := geom_sum₂_mul α β (m + 1)
  have := norm_sub_norm_le (α ^ (m + 1)) (β ^ (m + 1))
  grw [← e, norm_mul, norm_sub_le, norm_pow, norm_pow, pow_le_one₀ (norm_nonneg _) b, b.trans l, pow_succ] at this
  nlinarith

theorem rootSize_pow_le (h : ¬v.asIdeal ∣ f.level) (m k : ℕ) : (rootSize f v ^ (2 * m)) ^ k ≤ 8 * ‖sym (f.α v ^ k) (f.β v ^ k) m‖ ^ 2 + 2 := by
  have d : ‖f.α v ^ k * f.β v ^ k‖ = 1 := by rw [← mul_pow, norm_pow, norm_det f h, one_pow]
  have : (rootSize f v ^ k) ^ m ≤ 2 * ‖sym (f.α v ^ k) (f.β v ^ k) m‖ + 1 := by
    obtain e | e | e : rootSize f v = 1 ∨ rootSize f v = ‖f.α v‖ ∨ rootSize f v = ‖f.β v‖ := by unfold rootSize; grind
    · simp [e]
    · simpa [e] using pow_le_sym d m
    · rw [e, sym_comm, ← norm_pow]; exact pow_le_sym (by rwa [mul_comm]) m
  have p := rootSize_pos f v
  grw [pow_right_comm, pow_mul', this]; nlinarith [sq_nonneg (2 * ‖sym (f.α v ^ k) (f.β v ^ k) m‖ - 1)]

def logCoeff (m : ℕ) (v : Place F) (k : ℕ) : ℝ := ‖sym (f.α v ^ k) (f.β v ^ k) m‖ ^ 2 / k

theorem logCoeff_nonneg (m v k) : 0 ≤ logCoeff f m v k := by unfold logCoeff; positivity

@[simp] theorem logCoeff_one : logCoeff f m v 1 = ‖sym (f.α v) (f.β v) m‖ ^ 2 := by simp [logCoeff]

theorem logTerm_eq (m S s x) : logTerm f m S s x = logCoeff f m x.1 x.2 / (pnorm x.1.1 ^ (x.2 : ℕ) : ℕ) ^ s := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  simp only [logTerm, logCoeff, sym, Complex.cpow_neg, mul_pow, pow_right_comm _ (x.2 : ℕ), div_eq_mul_inv]

theorem logTerm_ofReal (m S) (σ : ℝ) : logTerm f m S σ = fun x => ((logCoeff f m x.1 x.2 / ((pnorm x.1.1 : ℝ) ^ σ) ^ (x.2 : ℕ) : ℝ) : ℂ) := by
  ext x; rw [logTerm_eq, Real.rpow_pow_comm (by positivity), Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; simp

variable (F) in
theorem summable_pnorm (l : 1 < σ) : Summable fun v : Place F => ((pnorm v : ℝ) ^ σ)⁻¹ :=
  (summable_ideals F l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective

theorem summable_prod_geometric {ι : Type} {u : ι → ℝ} (p : ∀ i, 0 ≤ u i) (l : ∀ i, u i < 1) (s : Summable u) (j : ℕ) :
    Summable fun x : ι × ℕ => (x.2 + 2) ^ j * u x.1 ^ (x.2 + 1) := by
  have fin := eventually_cofinite.1 (s.tendsto_cofinite_zero.eventually_le_const (u := 1 / 2) (by norm_num))
  have all : ∀ᶠ θ in 𝓝 (1 : ℝ), ∀ i ∈ {i | ¬u i ≤ 1 / 2}, u i ≤ θ := fin.eventually_all.2 fun i _ => le_mem_nhds (l i)
  obtain ⟨θ, o, h, b⟩ := ((lt_mem_nhds (one_half_lt_one (α := ℝ))).and all).exists_lt
  have z : 0 < θ := by positivity
  have le (i) : u i ≤ θ := by by_cases c : u i ≤ 1 / 2; exacts [c.trans h.le, b i c]
  have g := summable_pow_mul_geometric_of_norm_lt_one j ((Real.norm_of_nonneg z.le).trans_lt o)
  rw [← summable_nat_add_iff 2] at g
  have m := s.mul_of_nonneg g p fun _ => by dsimp; positivity
  refine (m.div_const (θ ^ 2)).of_nonneg_of_le (fun x => by have := p x.1; positivity) fun ⟨i, k⟩ => ?_
  have := p i
  grw [pow_succ, pow_le_pow_left₀ (p i) (le i)]; push_cast; field_simp; exact le_of_eq (by ring)

theorem moment_sym {α β : Place F → ℂ} {ρ : Place F → ℝ} {j} (a : ∀ v, ‖α v‖ ≤ ρ v) (b : ∀ v, ‖β v‖ ≤ ρ v) (le : ∀ v, ρ v ^ j ≤ pnorm v)
    (s : ∀ σ > (1 : ℝ), Summable fun v => ρ v ^ j / (pnorm v : ℝ) ^ σ) : Moment (euler fun v => sym (α v) (β v)) j := by
  have one (v) : sym (α v) (β v) 0 = 1 := sym_zero
  have p (v) := (norm_nonneg _).trans (a v)
  refine moment_iff.2 fun σ l => summable_of_local (d := fun v k => ‖sym (α v) (β v) k‖ ^ j / ((pnorm v : ℝ) ^ σ) ^ k)
    (by simp [euler_top one]) (fun v k 𝔫 n => ?_) (by simp) ?_
  · rw [euler_pow_mul one n, norm_mul, map_mul, map_pow, Nat.cast_mul, Real.mul_rpow, Nat.cast_pow, ← Real.rpow_pow_comm] <;> first | positivity | ring
  refine (summable_prod_geometric (fun v => by have := p v; positivity) (fun v => ?_) (s σ l) j).of_nonneg_of_le (fun _ => by positivity) fun ⟨v, k⟩ => ?_
  · exact (div_lt_one (Real.rpow_pos_of_pos (pnorm_pos v) _)).2 ((le v).trans_lt (Real.self_lt_rpow_of_one_lt (mod_cast one_lt_pnorm v) l))
  grw [norm_sym_le (a v) (b v), mul_pow]; push_cast; exact le_of_eq (by ring_nf)

end Automorphic
