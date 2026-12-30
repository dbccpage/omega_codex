import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F]

theorem exists_dense_multiple {V : Set (Adele F)} (m : V ∈ 𝓝 0) : ∃ t, ∀ z, ∃ a : F, t * algebraMap F _ a - z ∈ V := by
  obtain ⟨N, n, s⟩ := exists_small_subset m
  obtain ⟨r, p, d⟩ := exists_domain_subset F
  set t : Adele F := withArch (algebraMap ℝ _ ((N : ℝ)⁻¹ / r)) (algebraMap F _ N)
  have i : t * withArch (algebraMap ℝ _ ((N : ℝ)⁻¹ / r)⁻¹) (algebraMap F _ (N : F)⁻¹) = 1 := by
    refine Adele.ext ?_ fun v => ?_
    · rw [map_mul, arch_withArch, arch_withArch, ← map_mul, mul_inv_cancel₀ (by positivity), map_one, map_one]
    · rw [map_mul, ev_withArch, ev_withArch, ← map_mul, ← map_mul, mul_inv_cancel₀ (by simpa), map_one]
  have j : t ∈ small F N ((N : ℝ)⁻¹ / r) := ⟨by rw [arch_withArch, norm_algebraMap', Real.norm_of_nonneg (by positivity)], fun v => by simp [t]⟩
  refine ⟨t, fun z => ?_⟩
  obtain ⟨z', e⟩ := (IsUnit.of_mul_eq_one _ i).dvd (a := -z)
  obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z'
  have := mul_mem_small j (d m)
  rw [div_mul_cancel₀ _ p.ne', mul_add, ← e, neg_add_eq_sub] at this
  exact ⟨a, s this⟩

theorem exists_borelGL {g : GA F} (d : g.det = 1) (z : g.1 1 0 = 0) : ∃ x t, g = borelGL x t := by
  obtain ⟨x, a, b, rfl⟩ := exists_triangular g z
  rw [map_mul, det_upper, one_mul, det_diagonalGL] at d
  exact ⟨x, a, by rw [borelGL, inv_eq_of_mul_eq_one_right d]⟩

theorem borel_induction {P : GA F → Prop} (c : IsClosed {g | P g}) (h : ∀ γ : GL (Fin 2) F, γ.det = 1 → ∀ x t, P (rationalToAdelicGL2 γ * borelGL x t))
    {g : GA F} (d : g.det = 1) : P g := by
  by_contra n
  let y (u : Adele F × Adele F) := (g⁻¹.1 1 + ![u.1, u.2]) ᵥ* g.1
  have entry (i j) : Continuous fun z : (Adele F × Adele F) × GA F => z.2.1 i j := (Units.continuous_val.comp continuous_snd).matrix_elem i j
  have : ∀ᶠ u in 𝓝 (0, 0), ∀ k ∈ maxCompact F, ¬(k.det = 1 ∧ (∀ x t, P (g * k⁻¹ * borelGL x t)) ∧ k.1 1 0 * y u 1 = k.1 1 1 * y u 0) := by
    have cy (i) : Continuous fun z : (Adele F × Adele F) × GA F => y z.1 i :=
      (continuous_apply i).comp (.matrix_vecMul (by fun_prop) continuous_const)
    have a : IsClosed {k : GA F | k.det = 1} := isClosed_eq Matrix.GeneralLinearGroup.continuous_det continuous_const
    have b : IsClosed {k : GA F | ∀ x t, P (g * k⁻¹ * borelGL x t)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun t => c.preimage ((continuous_inv.const_mul g).mul_const (borelGL x t))
    have := (a.preimage continuous_snd).inter ((b.preimage continuous_snd).inter (isClosed_eq ((entry 1 0).fun_mul (cy 1)) ((entry 1 1).fun_mul (cy 0))))
    refine isCompact_maxCompact.eventually_forall_of_forall_eventually fun k _ => this.compl_mem_nhds ?_
    · rintro ⟨d, p, e⟩
      have : y (0, 0) = (g⁻¹ * g).1 1 := by rw [row_mul]; exact congrArg (· ᵥ* g.1) (by ext i; fin_cases i <;> simp)
      obtain ⟨x, t, e⟩ := exists_borelGL d (by simpa [this] using e)
      exact n (by simpa [← e] using p x t)
  rw [nhds_prod_eq] at this
  obtain ⟨V, m, s⟩ := Filter.mem_prod_self_iff.1 this
  obtain ⟨t, a⟩ := exists_dense_multiple m
  choose a m using fun i => a (g⁻¹.1 1 i)
  obtain ⟨γ, o, r, rfl⟩ : ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ r : F, a = r • γ.1 1 := by
    by_cases z : a 1 = 0
    · exact ⟨weylGL, det_weylGL, a 0, by ext i; fin_cases i <;> simp [z]⟩
    · exact ⟨lowerGL (a 0 / a 1), det_lowerGL _, a 1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ z]⟩
  obtain ⟨x, b, k, i, u, e⟩ := exists_iwasawa_special (g := rationalToAdelicGL2 γ * g) (by simp [Matrix.GeneralLinearGroup.map_det, o, d])
  refine s (Set.mk_mem_prod (m 0) (m 1)) k i ⟨u, fun x' t' => ?_, ?_⟩
  · obtain ⟨x'', t'', f⟩ := exists_borelGL (g := rationalToAdelicGL2 γ * g * k⁻¹ * borelGL x' t') (by simp [Matrix.GeneralLinearGroup.map_det, o, d, u])
      (by rw [e, mul_inv_cancel_right]; simp)
    simpa [← f, mul_assoc] using h γ⁻¹ (by simp [o]) x'' t''
  · generalize q : y _ = z
    have : z = (t * algebraMap F _ r) • (rationalToAdelicGL2 γ * g).1 1 := by
      rw [← q, row_mul, ← Matrix.smul_vecMul]; exact congrArg (· ᵥ* g.1) (by ext i; fin_cases i <;> simp [mul_assoc])
    rw [this, e, mul_assoc, row_upper_mul, row_diagonal_mul]
    simp only [Pi.smul_apply, smul_eq_mul]; ring

end Automorphic.Shimura
