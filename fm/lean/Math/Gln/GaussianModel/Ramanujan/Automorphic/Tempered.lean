import Gln.GaussianModel.Ramanujan.Automorphic.AdelicAction
import Gln.GaussianModel.Ramanujan.Automorphic.Defs
import Gln.GaussianModel.Ramanujan.Automorphic.Generic.Main

set_option backward.isDefEq.respectTransparency false
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ} {α : Fin n → ℂ}

theorem tempered (law : GenericTempered (v.adicCompletionIntegers E) (v.adicCompletion E) n) (c : IsCuspForm φ) (s : HasSatake v φ α) (i) :
    ‖α i‖ = 1 := by
  obtain ⟨Γ, fg, alg, law⟩ := law
  obtain ⟨D⟩ : Nonempty (Domain n E) := inferInstance
  obtain ⟨g, A, away, ne⟩ := exists_latFun_ne s.1 c.ne_zero
  let σ := (slAt v).comp Γ.subtype
  let : MulAction Γ D.set := .compHom _ σ
  have := (Group.fg_iff_subgroup_fg Γ).2 fg
  have int {K : Type} [Field K] [CharZero K] {_ : Algebra ℚ K} {x : K} (h : IsAlgebraic ℤ x) : IsIntegral ℚ x :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).1 h).isIntegral
  have : IsAdelic Γ D.set := D.isAdelic Γ.subtype (fun γ i j => int (alg γ γ.2 i j)) fun _ _ => rfl
  have : SMulInvariantMeasure Γ D.set D.measure := ⟨fun γ _ m => (D.measurePreserving (σ γ)).measure_preimage m.nullMeasurableSet⟩
  have eigen := isEigen_latFun c s
  have form : IsEigenform Γ α⁻¹ (D.form v φ g) := ⟨D.measurable_form c, fun _ => c.bounded.imp fun _ b _ => b _,
    fun γ => D.form_smul c s.1 away γ, eigen.map (LinearMap.funLeft ℂ ℂ fun ω : D.set => ω.1.toGL * g)⟩
  simpa using law _ D.measure _ _ form ⟨A, fun z => ne <| D.eq_zero_of_ae (c.continuous.comp (continuous_mul_const _))
    (fun γ g => by simp only [latFun, mul_assoc, c.left]) z⟩ (isGeneric c s.1 eigen) (by simpa using norm_prod_eq_one c s) i

theorem beyond_of_three_le [LocalLaw] (l : 3 ≤ n) : RamanujanBeyondDegreeOne n := fun E _ _ v φ α c s h => by
  obtain ⟨p, prime, m⟩ := exists_below v
  have := Fact.mk prime
  obtain ⟨_, _⟩ := exists_algebra m
  exact tempered (LocalLaw.out p _ _ l fun e => h (by rwa [← residues_eq, e])) c s

theorem ramanujan_of_le_one (l : n ≤ 1) : Ramanujan n := fun E _ _ v φ α c s i => by
  have := Fin.subsingleton_iff_le_one.2 l
  rw [← Fintype.prod_subsingleton α i, norm_prod_eq_one c s]

end RamanujanBound.Cusp
