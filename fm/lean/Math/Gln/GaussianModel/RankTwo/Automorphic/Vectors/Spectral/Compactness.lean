import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Eigenspace
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators
import Gln.GaussianModel.RankTwo.Automorphic.Measure.ReductionTheory
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F) {𝔫 : Ideal (𝓞 F)}

theorem level_mem_nhds (n : 𝔫 ≠ ⊥) : ∀ᶠ h : GA F in 𝓝 1, ∀ v, map (ev v) h ∈ localLevel v 𝔫 := by
  obtain ⟨N, n, l⟩ := exists_nat_mul_le (fun _ : Unit => 1) n
  have : ∀ᶠ h : GA F in 𝓝 1, ∀ i j v, ‖((map (ev v) h).1 - 1) i j‖ ≤ absAt v 𝔫 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
    filter_upwards [((Units.continuous_val.sub (continuous_const (y := 1))).matrix_elem i j).tendsto' (1 : GA F) 0 (by simp)
      ((isOpen_multiples n).mem_nhds (zero_mem _))] with h m v
    rw [map_sub_one]; exact (m v).trans (by simpa using l () v)
  filter_upwards [this, continuous_inv.tendsto' 1 1 inv_one this] with h a b v using ⟨(a · · v), (b · · v)⟩

theorem exists_net {V : Set (GA F)} (m : V ∈ 𝓝 1) : ∃ t : Finset (GA F), ∀ {φ ε}, Eigen f 𝔫 φ → (∀ g, ∀ h ∈ V, ‖φ (g * h) - φ g‖ ≤ ε) →
    (∀ p ∈ t, ‖φ p‖ ≤ ε) → ∀ g, ‖φ g‖ ≤ 2 * ε := by
  obtain ⟨Ω, c, red⟩ := reduction F
  have near : ∀ᶠ x : Adele F in 𝓝 0, ∀ k ∈ Ω, k⁻¹ * upperRightHom x * k ∈ V := c.eventually_forall_of_forall_eventually fun k _ =>
    Continuous.tendsto' (f := fun p : Adele F × GA F => p.2⁻¹ * upperRightHom p.1 * p.2) (by fun_prop) _ _ (by rw [AddChar.map_zero_eq_one]; simp) m
  have : Filter.Tendsto (realIdele F) .atTop (fine F) := Filter.tendsto_comap_iff.2 (Real.tendsto_exp_neg_atTop_nhds_zero.congr (by simp))
  obtain ⟨T, high⟩ := (this.eventually (exists_round near)).exists_forall_of_atTop
  obtain ⟨t, -, cover⟩ := (((isCompact_Icc (a := 0) (b := T)).image (continuous_diagonalGL (continuous_realIdele.comp continuous_neg)
    (continuous_const (y := 1)))).mul c).elim_nhds_subcover (fun p => (p⁻¹ * ·) ⁻¹' V) fun p _ => (continuous_const_mul _).tendsto' _ _ (by simp) m
  refine ⟨t, fun {φ ε} e l small g => ?_⟩
  obtain ⟨γ, s, t, pos, k, m', rfl⟩ := red g
  rw [e.left, e.central, norm_mul, Circle.norm_coe, one_mul]
  obtain h | h := le_total t T
  · obtain ⟨p, a, b⟩ := Set.mem_iUnion₂.1 (cover ⟨_, ⟨t, ⟨pos, h⟩, rfl⟩, k, m', rfl⟩)
    exact (norm_le_insert' _ (φ p)).trans (two_mul ε ▸ add_le_add (small p a) (by simpa using l p _ b))
  obtain ⟨a, round, -⟩ := high t h 0
  set g := diagonalGL (realIdele F (-t)) 1 * k
  have (x : Adele F) : ‖φ (upperRightHom x * g) - φ g‖ ≤ ε := by
    refine le_of_eq_of_le ?_ (l g _ (round (realIdele F t * x) k m'))
    rw [← e.left (upperRightHom (a (realIdele F t * x))) (g * _), map_upper]
    simp only [g, ← mul_assoc, mul_inv_cancel_right]
    rw [mul_assoc _ _ (upperRightHom _), diagonalGL_mul_upper, ← mul_assoc, ← AddChar.map_add_eq_mul]
    exact congrArg (fun x => ‖φ (upperRightHom x * diagonalGL (realIdele F (-t)) 1 * k) - φ g‖) (by simp [site, realIdele_neg, mul_sub])
  have b := norm_integral_le_of_norm_le_const (μ := volume.restrict (domain F)) (.of_forall this)
  rw [integral_sub (Tate.integrableOn_domain (φ.continuous.comp' (continuous_upperRightHom.mul_const g))) (integrable_const _), 
    show ∫ x in domain F, φ (upperRightHom x * g) = 0 from e.cuspidal g, integral_const, probReal_univ] at b
  simp at b; linarith [norm_nonneg (φ g)]

def Steady (T : Fn F →L[ℂ] Fn F) : Prop := ∀ ε > 0, ∀ᶠ y in 𝓝 1, ∀ φ, ‖rightBy (archGL y) (T φ) - T φ‖ ≤ ε * ‖φ‖

theorem Steady.isCompactOperator {T : Fn F →L[ℂ] Fn F} (s : Steady T) (n : 𝔫 ≠ ⊥) (e : ∀ φ, Eigen f 𝔫 φ → Eigen f 𝔫 (T φ)) :
    IsCompactOperator (T ∘L (eigen f 𝔫).subtypeL) := by
  refine Spectral.isCompactOperator_of_finset _ fun ε pos => ?_
  have : Continuous fun h : GA F => map arch h := .units_map _ (continuous_id.matrix_map continuous_arch)
  refine (exists_net (𝔫 := 𝔫) f ((level_mem_nhds n).and ((this.tendsto' 1 1 (map_one _)).eventually (s _ (half_pos pos))))).imp fun t net φ l small =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 (net (e φ φ.2) (fun g h m => ?_) small)
  change ‖T φ _ - _‖ ≤ _
  rw [← mul_inv_cancel_left (archGL (map arch h)) h, ← mul_assoc, (e φ φ.2).right _ (mem_congruence.2 (by simpa using m.1))]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ g).trans ((m.2 φ).trans (by grw [Submodule.norm_coe, l]; simp))

end Automorphic.Vectors
