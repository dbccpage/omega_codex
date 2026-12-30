import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.BoundedOscillation
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Basic

open NumberField MeasureTheory Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG)

namespace FontaineMazurTheory.Automorphy

open Bridges

variable {K : Type} [Field K] [NumberField K] {n N m : ℕ} {β τ : Place K → Fin n → ℂ} {v : Place K}

theorem IsCuspidal.congr (h : IsCuspidal β)
    (eq : ∀ᶠ v in cofinite, Finset.univ.val.map (β v) = Finset.univ.val.map (τ v)) : IsCuspidal τ :=
  h.imp fun _ h => ⟨h.1, (h.2.and eq).mono fun _ k => k.2 ▸ k.1⟩

theorem HasComplexity.exists_sat (h : HasComplexity N m β) :
    0 < N ∧ ∃ ψ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ ∀ v, ¬Divides v N → RamanujanSelberg.Sat v ψ (AutomorphicRepresentationsGL.ms (β v)) := by
  obtain ⟨φ, form, osc, g, large⟩ := h
  have ne : N ≠ 0 ∧ φ g ≠ 0 := by simpa using (one_pos.trans_le large).ne'
  exact ⟨Nat.pos_of_ne_zero ne.1, exists_isCuspForm form osc.norm_le ne.2⟩

theorem HasComplexity.isCuspidal (h : HasComplexity N m β) : IsCuspidal β :=
  h.exists_sat.2.imp fun _ k => ⟨k.1, (eventually_not_divides h.exists_sat.1).mono k.2⟩

theorem Bridges.norm_eq_one_of_bounded {H : Type} [Group H] {φ : H → ℂ} {C : ℝ} (le : ∀ g, ‖φ g‖ ≤ C) {g z : H}
    (ne : φ g ≠ 0) {c : ℂ} (hc : ∀ g, φ (z * g) = c * φ g) : ‖c‖ = 1 := by
  have pos : 0 < ⨆ g, ‖φ g‖ := (norm_pos_iff.2 ne).trans_le (le_ciSup ⟨C, Set.forall_mem_range.2 le⟩ g)
  refine (mul_eq_right₀ pos.ne').1 ?_
  simp only [Real.mul_iSup_of_nonneg (norm_nonneg c), ← norm_mul, ← hc]
  exact (Equiv.mulLeft z).iSup_comp (g := fun g => ‖φ g‖)

theorem Bridges.exists_smooth_vector (hn : 0 < n) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (unit : π.Unitary) :
    ∃ φ : RankinSelbergTheory.G K n → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ ∧ (∃ g, φ g ≠ 0) ∧ (∀ z, ∃ c, ∀ g, φ (AutomorphicRepresentationsGL.scA z * g) = c * φ g) ∧
      ∀ v α γ, AutomorphicRepresentationsGL.HeckeM (π.loc v) α → AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms γ → IsEigenAt v γ fun g => φ (tG g) := by
  obtain ⟨ψ, fin, ne, sph⟩ := RamanujanSelberg.upV K n π
  have hψ := RamanujanSelberg.bdd K n π hn unit ψ fin ne
  obtain ⟨U, hU, fix⟩ := GT.Bd.lev (LocalHarmonicAnalysis.NumberFieldFlath.dat π).some LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, fin.1⟩) fin
  obtain ⟨g₀, (ne : ψ g₀ ≠ 0)⟩ := Function.ne_iff.1 ne
  obtain ⟨ν, haar⟩ : ∃ ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n), ν.IsHaarMeasure := ⟨.haar, inferInstance⟩
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  have cont (g) : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => ψ (g * (x, 1)) := hψ.cont.comp (by fun_prop)
  obtain ⟨a, test, a0, mass, supp⟩ := open scoped Matrix.Norms.Operator in LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n) ν
    (((Complex.continuous_re.comp ((cont g₀).div_const (ψ g₀))).tendsto 1).eventually_const_le (u := 1 / 2)
      (by norm_num [Prod.mk_one_one, ne]))
  have int (g) : Integrable (fun x => (a (RankinSelbergTheory.rI x) : ℂ) * ψ (g * (x, 1))) ν :=
    open scoped Matrix.Norms.Operator in LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.int_t ν test (cont g)
  refine ⟨_, RankinSelbergTheory.S1.scOf K n π hn unit ν haar ψ fin.1 U hU fix _ test, ⟨g₀, fun zero => ?_⟩,
    fun z => (hψ.cen z).imp fun c hc g => ?_, fun v α γ hα e => ?_⟩
  · have le := integral_mono ((integrable_of_integral_eq_one mass).mul_const (1 / 2)) ((int g₀).div_const (ψ g₀)).re
      fun x => by
        change a (RankinSelbergTheory.rI x) * _ ≤ Complex.re _
        rw [mul_div_assoc, Complex.re_ofReal_mul]
        by_cases h : a (RankinSelbergTheory.rI x) = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (supp x h) (a0 _)
    rw [integral_re ((int g₀).div_const _), integral_div, zero, integral_mul_const, mass] at le
    norm_num at le
  · simp only [mul_assoc, hc, mul_left_comm _ c, integral_const_mul]
  obtain ⟨eK, -, -, orbit⟩ := RamanujanSelberg.hkL K n v
  have comm (g : G K n) (k x) : tG (g * single v k) * (x, 1) = tG g * (x, 1) * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := by
    rw [modelTransfer_mul, tG_single_eq_jF, mul_assoc, mul_assoc]; simp [AutomorphicRepresentationsGL.finitePlaceEmbeddingGL]
  refine ⟨fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · have (g : RankinSelbergTheory.G K n) : ψ (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) = ψ g := congrFun (sph v hα.1 k (eK ▸ hk)) g
    simp only [comm, this]
  · have eigen := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ fin (sph v hα.1) ϖ hϖ i hi
    simp only [heckeAt, finsum_mem_eq_finite_toFinset_sum _ (orbit ϖ hϖ i hi).1, e] at eigen ⊢
    rw [← integral_finsetSum _ fun _ _ => int _, ← integral_const_mul]
    simp only [comm, ← Finset.mul_sum, eigen]
    congr 1; ext x; ring

theorem IsCuspidal.hasComplexity (h : IsCuspidal β) (hn : 0 < n) (m : ℕ) : ∀ᶠ N in divisible, HasComplexity N m β := by
  obtain ⟨π, α, unit, sat⟩ := h.exists_cusp hn
  obtain ⟨φ, hφ, ⟨g, ne⟩, central, eigen⟩ := exists_smooth_vector hn unit
  obtain ⟨B, osc⟩ := exists_eventually_hasOscillation hφ m
  filter_upwards [osc, eventually_off sat, eventually_ge ‖(B : ℂ)⁻¹ * φ g‖⁻¹] with N osc sat large
  have le (g) : ‖φ g‖ ≤ B := osc.norm_le (jG g)
  have form : IsForm N β fun g => φ (tG g) := by
    refine ⟨hφ.cont.comp continuous_modelTransfer, fun γ g => by simp only [modelTransfer_mul, modelTransfer_rat, hφ.inv],
      fun k => constantTerm_eq_zero hφ.toCu le, fun z => ?_, fun v hv => eigen v _ _ (sat v hv).1 (sat v hv).2⟩
    obtain ⟨y, hy⟩ := exists_modelTransfer_scalar_eq (n := n) z
    exact (central y).imp fun c hc => ⟨norm_eq_one_of_bounded le ne hc, fun g => by rw [modelTransfer_mul, hy, hc]⟩
  have : B ≠ 0 := ((norm_pos_iff.2 ne).trans_le (le g)).ne'
  exact ⟨_, form.const_mul _, osc.normalize, jG g,
    (inv_le_iff_one_le_mul₀ (a := ‖(B : ℂ)⁻¹ * φ g‖) (norm_pos_iff.2 (by simp [ne, this]))).1 large⟩

theorem IsCuspidal.inv (h : IsCuspidal β) (hn : 0 < n) : IsCuspidal β⁻¹ := by
  obtain ⟨c, -, hc⟩ := exists_hasComplexity_inv K n
  obtain ⟨N, hN, inv⟩ := ((h.hasComplexity hn 0).and (divisible_le_atTop (hc 0))).exists
  exact (inv β hN).isCuspidal

private theorem bounds (h : HasComplexity N m β) (hv : ¬Divides v N) (i : Fin n) :
    ‖β v i‖ ^ 2 < RamanujanSelberg.q v ∧ ‖(β v i)⁻¹‖ ^ 2 < RamanujanSelberg.q v := by
  obtain ⟨pos, ψ, hψ, sat⟩ := h.exists_sat
  obtain ⟨π, α, unit, hα⟩ := Bridges.exists_cusp i.pos hψ
  let S := (eventually_cofinite.1 (eventually_not_divides (K := K) pos)).toFinset
  have hS : RankinSelbergTheory.Sat π S α := fun w hw => (hα w _ (sat w (by simpa [S] using hw))).1
  have off : v ∉ S := by simpa [S]
  obtain ⟨γ, dual, hγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual hS
  obtain ⟨j, hj⟩ := exists_eq_of_multiset_eq (hα v _ (sat v hv)).2 i
  obtain ⟨l, (hl : _ = (α v j)⁻¹)⟩ := exists_eq_of_multiset_eq (hγ v off) j
  rw [← hj, ← hl]
  exact ⟨(RankinSelbergTheory.Main.js K n π S α i.pos unit hS).1 v off j,
    (RankinSelbergTheory.Main.js K n _ S γ i.pos (RankinSelbergTheory.EqualRankIntegral.dual_unit unit) dual).1 v off l⟩

theorem HasComplexity.norm_sq_lt (h : HasComplexity N m β) (hv : ¬Divides v N) (i : Fin n) : ‖β v i‖ ^ 2 < RamanujanSelberg.q v :=
  (bounds h hv i).1

theorem HasComplexity.norm_inv_sq_lt (h : HasComplexity N m β) (hv : ¬Divides v N) (i : Fin n) :
    ‖(β v i)⁻¹‖ ^ 2 < RamanujanSelberg.q v :=
  (bounds h hv i).2

theorem HasComplexity.prod_norm_eq_one (h : HasComplexity N m β) (hv : ¬Divides v N) : ∏ i, ‖β v i‖ = 1 :=
  (_root_.norm_prod ..).symm.trans (h.norm_prod hv)

end FontaineMazurTheory.Automorphy
