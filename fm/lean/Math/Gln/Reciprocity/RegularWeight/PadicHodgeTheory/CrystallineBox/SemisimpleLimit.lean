import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.TraceFormNondegenerate
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
noncomputable section
namespace FramedDeformation.CrystallineBox.SemisimpleLimitInBox
open FramedDeformation.CrystallineBox.TraceLatticeStep HilbertGaloisRepresentation.A.PolynomialEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem lt_one : ‖(l : Ql l)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[l] (Ql l)) (l : ℚ_[l])‖ = ‖(l : ℚ_[l])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [h, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

def oz (a : ℤ_[l]) : Ol l :=
  ⟨algebraMap ℤ_[l] (Ql l) a, UnitarySimilitudeShimura.Cl.mem_Ol.2 (by
    simpa [Algebra.smul_def] using smul_le a (1 : Ql l))⟩

def var (H : Set G) (g : G) : MvPolynomial H (Ol l) :=
  if h : g ∈ H then MvPolynomial.X ⟨g, h⟩ else 0

def lin (H : Set G) (c : G →₀ ℤ_[l]) (x : G) : MvPolynomial H (Ol l) :=
  c.sum fun g a => MvPolynomial.C (oz a) * var H (x * g)

theorem ev_lin {H : Subgroup G} (ρ : Rep N (Ol l)) (hρ : IsHom H ρ) (c : G →₀ ℤ_[l])
    (hc : ∀ g ∈ c.support, g ∈ H) {x : G} (hx : x ∈ H) :
    ev H ρ (lin H c x) = ((gen ρ x).val * c.sum fun g a => a • (gen ρ g).val).trace := by
  rw [tr_sum, lin, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hxg : x * g ∈ (H : Set G) := H.mul_mem hx (hc g hg)
  have e : (gen ρ x).val * (gen ρ g).val = (gen ρ (x * g)).val := by
    rw [hρ.gen x hx g (hc g hg)]; rfl
  rw [map_mul, ev_C, var, dif_pos hxg, ev_X, e, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, Algebra.smul_def]
  rfl

theorem crystallineSemisimpleLimit_of_algebraBox (A : AlgBox) (T : TQs) : CrystallineSemisimpleLimit := by
  intro l _ N lo hi k _ P r hlo hP hl hrep hss hlim
  obtain ⟨s, C, hs, hC, hB⟩ := T l N (Gal k) (gen r) hrep.1.gen hss
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (lt_one (l := l))
  have hsub : loc k P ≤ Gal k := inf_le_right
  refine A l N lo hi k P r ((l : Ql l) ^ a) hlo ⟨inferInstance, hP, hl⟩ (hrep.mono hsub)
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) fun m => ?_
  obtain ⟨J, _, ρ, D, hD, hcl, hρ, h⟩ := hlim m
  obtain ⟨ε, ε0, hε⟩ := rel_of hD hcl (fun j => (hρ j).1) hrep h
  refine ⟨J, inferInstance, fun _ => N, ρ, (loc k P : Set G), subset_rfl, subset_closure,
    fun j => (hρ j).2, fun c hc hj => ?_⟩
  have hc' : ∀ g ∈ c.support, g ∈ Gal k := fun g hg => hsub (hc g hg)
  have hX : (c.sum fun g a => a • (gen r g).val) ∈
      Submodule.span (Ql l) ((fun g => (gen r g).val) '' (Gal k : Set G)) :=
    Submodule.sum_mem _ fun g hg => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨g, hc' g hg, rfl⟩)
  intro i j
  have hb := hB _ hX (‖(l : Ql l)‖ ^ m) (by positivity) (fun x hx => by
    rw [← ev_lin r hrep.1 c hc' (hs x hx)]
    refine hε _ fun j => ?_
    have e0 : (c.sum fun g a => a • (gen (ρ j) g).val) = 0 := hj j
    rw [ev_lin (ρ j) (hρ j).1.1 c hc' (hs x hx), e0]
    simpa using ε0) i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have B0 : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ m := by positivity
  have h1 : ‖(l : Ql l)‖ ^ a * C ≤ 1 := by
    have := mul_lt_mul_of_pos_right ha hC
    rw [inv_mul_cancel₀ hC.ne'] at this
    exact this.le
  calc _ ≤ ‖(l : Ql l)‖ ^ a * (C * ‖(l : Ql l)‖ ^ m) := by gcongr
    _ = (‖(l : Ql l)‖ ^ a * C) * ‖(l : Ql l)‖ ^ m := by ring
    _ ≤ _ := mul_le_of_le_one_left B0 h1

end FramedDeformation.CrystallineBox.SemisimpleLimitInBox
end
end
section

theorem FramedDeformation.CrystallineBox.tracesToMatrices_holds : FramedDeformation.CrystallineBox.TracesToMatrices := FramedDeformation.CrystallineBox.TraceLatticeStep.tq
theorem FramedDeformation.CrystallineBox.pointBoxOfAlgebraBox_holds : FramedDeformation.CrystallineBox.PointBoxOfAlgebraBox := FramedDeformation.CrystallineBox.PointInBox.pointBox_of_algebraBox
theorem FramedDeformation.CrystallineBox.tQs_holds : FramedDeformation.CrystallineBox.TQs := FramedDeformation.CrystallineBox.TraceFormBound.traceForm_auxiliary_statement
theorem FramedDeformation.CrystallineBox.semisimpleLimitOfAlgebraBox_holds : FramedDeformation.CrystallineBox.SemisimpleLimitOfAlgebraBox := FramedDeformation.CrystallineBox.SemisimpleLimitInBox.crystallineSemisimpleLimit_of_algebraBox

end
section
namespace FramedDeformation.CrystallineBox
theorem tLz (p : ℕ) [Fact p.Prime] : TLz p := integralTorsionLiuOfLattices_holds p (subLat_holds p) (admissibleLatticeSum_holds p)
theorem tLq (p : ℕ) [Fact p.Prime] : TLq p := rationalTorsionLiuOfLattices_holds p (subLat_holds p) (admissibleLatticeSum_holds p)
theorem torsionCrystallineLiu_holds (p : ℕ) [Fact p.Prime] : TorsionCrystallineLiu p := torsionLiuOfIntegralRational_holds p (tLz p) (tLq p)
theorem modBox : ModBox := (moduleBoxOfTorsionLiu_holds (fun p _ => torsionCrystallineLiu_holds p) placeBoxAndLocalBox_holds).1
theorem algBox : AlgBox := (moduleBoxOfTorsionLiu_holds (fun p _ => torsionCrystallineLiu_holds p) placeBoxAndLocalBox_holds).2
theorem ptBox : PtBox := pointBoxOfAlgebraBox_holds algBox tracesToMatrices_holds
theorem crLimS : CrystallineSemisimpleLimit := semisimpleLimitOfAlgebraBox_holds algBox tQs_holds
end FramedDeformation.CrystallineBox
end
