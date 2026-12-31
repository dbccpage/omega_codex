import Gln.Results.AllFields.RankTwo.ContinuousFactor
import Gln.Results.AllFields.RankTwo.PrincipalCongruenceSubgroups

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G Ad Pl finitePlaceEmbedding KO IsCuspForm Sat Blk)
open RankTwoForms.Statement (adeleAt InCompletion diagonalGL)
open GeneralLinearForms.Examples₂.RankTwoSatakeParameters (p0 uni_eq dia_two_eq_diagonalGL heckeOperatorU_eq_finsum)

namespace Level
variable {K : Type} [Field K] [NumberField K]

theorem of_val (v : Pl K) (t : (v.adicCompletion K)ˣ) : (IdeleGroup.ofAdicCompletion (𝓞 K) K v t).val = 1 + adeleAt v (t.val - 1) := by
  refine ad_ext (by rw [map_add, infiniteComponent_adeleAt, add_zero]; rfl) fun w => ?_
  by_cases h : w = v
  · subst h
    rw [map_add, proj_adeleAt_self, map_one, add_sub_cancel]
    exact RestrictedProduct.mulSingle_eq_same (fun u : Pl K => u.adicCompletionIntegers K) w t.val
  · rw [map_add, proj_adeleAt_of_ne h, map_one, add_zero]
    exact RestrictedProduct.mulSingle_eq_of_ne (fun u : Pl K => u.adicCompletionIntegers K) t.val h
theorem j_diag (v : Pl K) (a d : (v.adicCompletion K)ˣ) :
    finitePlaceEmbedding v (diagonalGL a d) = diagonalGL (IdeleGroup.ofAdicCompletion (𝓞 K) K v a) (IdeleGroup.ofAdicCompletion (𝓞 K) K v d) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [localEmbedding_val_apply]
  simp only [diagonalGL, of_val]
  fin_cases i <;> fin_cases j <;> simp [at_zero]
theorem j_upper (v : Pl K) (x : v.adicCompletion K) : finitePlaceEmbedding v (upperRightHom x) = upperRightHom (adeleAt v x) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [localEmbedding_val_apply]
  fin_cases i <;> fin_cases j <;> simp [upperRightHom, at_zero]
theorem diag_eq (z : (Ad K)ˣ) : diagonalGL z z = GeneralLinearGroup.scalar (Fin 2) z := by rw [RamanujanSelberg.HeckeSumCosetOrbit.scal_eq, dia_two_eq_diagonalGL]
theorem diag_comm (z : (Ad K)ˣ) (g : G K 2) : g * diagonalGL z z = diagonalGL z z * g := by
  rw [diag_eq]
  exact Units.ext (Matrix.scalar_commute z.val (fun _ => Commute.all _ _) g.val).symm.eq

theorem character {φ : G K 2 → ℂ} (h : IsCuspForm φ) : ∃ ω : (Ad K)ˣ →ₜ* Circle, ∀ z g, φ (diagonalGL z z * g) = ω z * φ g := by
  choose c hc hφ using RamanujanSelberg.HeckeSumCosetOrbit.central h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h.ne
  have hg : φ g ≠ 0 := hg
  have hs : Continuous (GeneralLinearGroup.scalar (Fin 2) : (Ad K)ˣ → G K 2) :=
    Continuous.units_map _ (show Continuous fun x : Ad K => Matrix.diagonal fun _ : Fin 2 => x from (continuous_pi fun _ => continuous_id).matrix_diagonal)
  have c1 : Continuous fun z : (Ad K)ˣ => φ (GeneralLinearGroup.scalar (Fin 2) z * g) := h.cont.comp (hs.mul continuous_const)
  have cont : Continuous c := continuous_factor c1 hg fun z => hφ z g
  refine ⟨⟨MonoidHom.mk' (fun z => ⟨c z, mem_sphere_zero_iff_norm.2 (hc z)⟩) fun a b => Circle.ext ?_, cont.subtype_mk _⟩, fun z x => ?_⟩
  · show c (a * b) = c a * c b
    refine mul_right_cancel₀ hg ?_
    rw [← hφ, map_mul, mul_assoc, hφ, hφ, mul_assoc]
  · rw [diag_eq]; exact hφ z x

theorem constant {φ : G K 2 → ℂ} (h : IsCuspForm φ) [MeasurableSpace (Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)]
    [BorelSpace (Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)] (ν : Measure (Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K)) [ν.IsAddHaarMeasure] (g : G K 2) :
    ∫ x, φ (upperRightHom x.out * g) ∂ν = 0 := by
  obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := RamanujanSelberg.sanDom K 2 1
  let e : (Blk 2 1 → Ad K) →+ Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K :=
    (QuotientAddGroup.mk' _).comp (Pi.evalAddMonoidHom (fun _ => Ad K) p0)
  have he : Continuous e := QuotientAddGroup.continuous_mk.comp (continuous_apply p0)
  have hs : Function.Surjective e := fun y => ⟨fun _ => y.out, y.out_eq⟩
  have hP : ∀ p ∈ RamanujanSelberg.UnipotentRadicalParametrization.PS K 2 1, e p = 0 := fun p hp => (QuotientAddGroup.eq_zero_iff _).2 (hp p0 trivial)
  have out (x : Ad K) : φ (upperRightHom (x : Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K).out * g) = φ (upperRightHom x * g) := by
    obtain ⟨⟨_, a, rfl⟩, ha⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 K) K) x
    have : upperRightHom (algebraMap K (Ad K) a) = GeneralLinearGroup.map (algebraMap K (Ad K)) (upperRightHom a) := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [upperRightHom]
    rw [ha, add_comm, AddChar.map_add_eq_mul, mul_assoc]
    show φ (upperRightHom (algebraMap K (Ad K) a) * _) = _
    rw [this, h.inv]
  have hu : Continuous fun x : Ad K => φ (upperRightHom x * g) :=
    (h.cont.comp (((RamanujanSelberg.UnipotentRadicalParametrization.uni_cont (K := K) (n := 2) (i := 1)).comp (continuous_pi fun _ => continuous_id)).mul_const g)).congr fun x => by
      show φ (RamanujanSelberg.uni (fun _ : Blk 2 1 => x) * g) = _
      rw [uni_eq]
  have hf : Continuous fun x : Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K => φ (upperRightHom x.out * g) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (hu.congr fun x => (out x).symm)
  have := RamanujanSelberg.LatticeQuotientHaarMeasure.restrictedPushforward_isAddHaarMeasure he hs hP hD (h2 μ μ D D hD hD).2.1
  rw [Measure.isAddLeftInvariant_eq_smul ν (RamanujanSelberg.LatticeQuotientHaarMeasure.RestrictedPushforward e μ D), integral_smul_nnreal_measure, RamanujanSelberg.LatticeQuotientHaarMeasure.integral_pushforwardRestrict he hf]
  have z := h.cusp 1 one_pos one_lt_two μ D hD g
  refine smul_eq_zero_of_right _ (Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) z)
  show φ (upperRightHom (x p0 : Ad K ⧸ AdeleRing.principalSubgroup (𝓞 K) K).out * g) = φ (RamanujanSelberg.uni x * g)
  rw [out, uni_eq]

end Level
open Level

theorem s_level : St_level := fun k _ _ => ⟨finiteLevel, fun φ S a h hl hS => by
  obtain ⟨m, hm⟩ := fixed hl S fun v hv => (hS v hv).2.1
  obtain ⟨ω, hω⟩ := character h
  have : ∀ v, ∃ α β : ℂ, v ∉ S → a v = {α, β} := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, 0, fun h' => absurd hv h'⟩
    · obtain ⟨α, β, e⟩ := Multiset.card_eq_two.1 (hS v hv).1
      exact ⟨α, β, fun _ => e⟩
  choose α β hab using this
  have key (v : Pl k) (hv : ¬v.asIdeal ∣ lev S m) := by
    have hv' := mt (dvd_lev S m v).2 hv
    exact ((GeneralLinearForms.Examples₂.s_cos k v φ (α v) (β v)).1 (hab v hv' ▸ hS v hv')).2
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h.ne
  have hg : φ g ≠ 0 := hg
  refine ⟨{ φ := φ, ne_zero := h.ne, continuous := h.cont, bounded := h.bdd, left := h.inv, ω := ω, central := hω
            level := lev S m, level_ne_bot := lev_ne S m, right := fun g x hx => hm x (cong_lev hx) g
            cuspidal := fun μ _ g => constant h μ g, α := α, β := β
            hecke := fun v ϖ hv hϖ x => ?_, det := fun v ϖ hv hϖ => ?_ }, rfl, dvd_lev S m, fun v hv => (hab v hv).symm⟩
  · have := (key v hv ϖ hϖ x).1
    rw [heckeOperatorU_eq_finsum, GeneralLinearForms.Examples₂.opV] at this
    simp only [map_mul, j_diag, j_upper, map_one, ← mul_assoc] at this
    exact this
  · have := (key v hv ϖ hϖ g).2
    rw [dia_two_eq_diagonalGL, j_diag, diag_comm, hω] at this
    exact (mul_right_cancel₀ hg this).symm⟩

end MainClauses.ArithmeticGeometry.Eigen
