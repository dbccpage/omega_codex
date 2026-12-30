import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FaceInteriorInduction
def TGp (n : ℕ) (P : Finset ℕ → Prop) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ →
  UnitaryTraceFormula.IsLargeCMField F (2 * n) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ,
  ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → ∀ (σ : Finset ℕ), P σ → ∀ (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)),
  IsSphG p a → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), ∀ q ≤ B,
    Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S 0)) (HeckeCohomologyGL p a (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)
def MeetsOpenInterval₂ (n : ℕ) (σ : Finset ℕ) : Prop := ∃ j ∈ σ, 0 < j ∧ j < n
def ProperFaceInductionStep : Prop := ParKillG → FamProd → TwK → SphericalOperatorsAct → ∀ n, 0 < n → (∀ a, 0 < a → a < n → TGn a) → TGp n (MeetsOpenInterval₂ n)
def WholeGroupInductionStep : Prop := (∀ n, 0 < n → InteriorTorsionGalois n) → FlagStd → IntegralDuality.BdK → HochschildSerreIdealPower → ∀ n, 0 < n → TGp n (MeetsOpenInterval₂ n) →
  TGp n (fun σ => σ = ∅)
end FaceInteriorInduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FaceInductionReduction
theorem maximalParabolic_eq_top₂ (R : Type) [CommRing R] (N j : ℕ) (h : ¬ (0 < j ∧ j < N)) : AutomorphicCohomology.parJ R N j = ⊤ := by
  have hb : ∀ M : Matrix (Fin N) (Fin N) R, M.BlockTriangular (fun x : Fin N => decide (j ≤ x.val)) := by
    intro M u v huv
    exfalso
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at huv
    · have h1 := u.isLt
      have h2 := v.isLt
      simp [show ¬ j ≤ u.val by omega, show ¬ j ≤ v.val by omega] at huv
  refine eq_top_iff.2 fun g _ => ?_
  exact ⟨hb _, hb _⟩
theorem standardParabolic_eq_filter₂ (R : Type) [CommRing R] (N : ℕ) (σ : Finset ℕ) :
    AutomorphicCohomology.standardParabolic R N σ = AutomorphicCohomology.standardParabolic R N (σ.filter fun j => 0 < j ∧ j < N) := by
  unfold AutomorphicCohomology.standardParabolic
  apply le_antisymm
  · exact le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_filter.1 hj).1
  · refine le_iInf₂ fun j hj => ?_
    by_cases h : 0 < j ∧ j < N
    · exact iInf₂_le j (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [maximalParabolic_eq_top₂ R N j h]; exact le_top
theorem kills_mono {T : Type} [CommRing T] {I J : Ideal T} {M : Type} [AddCommGroup M] [Module T M]
    (h : Kills I M) (hJ : J ≤ I) : Kills J M := fun t ht x => h t (hJ ht) x
theorem powmap_le {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) {N N' : ℕ} (h : N ≤ N') :
    (I ^ N').map f ≤ (I ^ N).map f := Ideal.map_mono (Ideal.pow_le_pow_right h)
theorem tgn_of_two_cases (n : ℕ) (h₁ : FaceInteriorInduction.TGp n (FaceInteriorInduction.MeetsOpenInterval₂ n)) (h₀ : FaceInteriorInduction.TGp n fun σ => σ = ∅) : TGn n := by
  intro d B
  obtain ⟨N₁, h₁⟩ := h₁ d B
  obtain ⟨N₀, h₀⟩ := h₀ d B
  refine ⟨max N₁ N₀, ?_⟩
  intro F _ _ p _ ι E₀ S hd hb hB hS hp m₀ hsym
  obtain ⟨b₁, hb₁⟩ := h₁ F p ι E₀ S hd hb hB hS hp m₀ hsym
  obtain ⟨b₀, hb₀⟩ := h₀ F p ι E₀ S hd hb hB hS hp m₀ hsym
  refine ⟨b₁ ∪ b₀, fun ℓ hℓ hn hsp k m hm hk σ a ha => ?_⟩
  rw [standardParabolic_eq_filter₂ F n σ]
  by_cases he : σ.filter (fun j => 0 < j ∧ j < n) = ∅
  · obtain ⟨J, hJ, x, hx⟩ := hb₀ ℓ hℓ (fun h => hn (Finset.mem_union_right _ h)) hsp k m hm hk _ he a ha
    exact ⟨J, hJ, x, fun q hq => kills_mono (hx q hq) (powmap_le _ _ (le_max_right _ _))⟩
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hI : FaceInteriorInduction.MeetsOpenInterval₂ n (σ.filter fun j => 0 < j ∧ j < n) := ⟨j, hj, (Finset.mem_filter.1 hj).2⟩
    obtain ⟨J, hJ, x, hx⟩ := hb₁ ℓ hℓ (fun h => hn (Finset.mem_union_left _ h)) hsp k m hm hk _ hI a ha
    exact ⟨J, hJ, x, fun q hq => kills_mono (hx q hq) (powmap_le _ _ (le_max_left _ _))⟩
end FaceInductionReduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace BoundaryFaceTwist
theorem map_map_alg {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra R C] (f : A →ₐ[R] B) (g : B →ₐ[R] C) (I : Ideal A) : (I.map f).map g = I.map (g.comp f) :=
  Ideal.map_map (f : A →+* B) (g : B →+* C)
theorem tw_zero (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) :
    tw p n S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext; intro i; simp [tw]
theorem twist_comp_satake_zero (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (j : ℤ) :
    (tw p n S j).comp (siegelSatake p n S 0) = siegelSatake p n S j := by
  simp only [siegelSatake, tw_zero, AlgHom.id_comp]
theorem standardParabolic_empty₂ (F : Fld) (n : ℕ) : AutomorphicCohomology.standardParabolic F n ∅ = ⊤ := by simp [AutomorphicCohomology.standardParabolic]
theorem face_one {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
    (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (k B : ℕ) (σ : Finset ℕ) (hPK : ParKillG) (hTw : TwK)
    (ha : 0 < a) (hb : 0 < b) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (A₁ : (hyperspecialAwayLevel p a S).Act (HeckeRingGLAwayS p a S)) (A₂ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S))
    (hA : IsSphG p A) (hA₁ : IsSphG p A₁) (hA₂ : IsSphG p A₂) {J₁ J₂ J : Type}
    (x₁ : J₁ → GPt p ι E₀ (2 * a) S) (x₂ : J₂ → GPt p ι E₀ (2 * b) S) (x : J → GPt p ι E₀ (2 * (a + b)) S)
    (j₁ j₂ : ℤ) (ℓ Na Nb : ℕ)
    (hx : ((gI p ℓ (galoisPointVanishingIdeal p ι x)).map (siegelSatake p (a + b) S 0)).map (parabolicSatake p a b S) ≤
      ((gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (siegelSatake p a S j₁)).map (rename Sum.inl) ⊔
        ((gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (siegelSatake p b S j₂)).map (rename Sum.inr))
    (h₁ : ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₁)) ^ Na).map (siegelSatake p a S 0)) (HeckeCohomologyGL p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (h₂ : ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₂)) ^ Nb).map (siegelSatake p b S 0)) (HeckeCohomologyGL p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k q)) :
    ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1)))).map (siegelSatake p (a + b) S 0))
      (HeckeCohomologyGL p A (cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
  intro q hq
  rw [standardParabolic_empty₂, inf_top_eq] at h₁
  have k₁ : ∀ j ≤ q, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₁)).map (siegelSatake p a S j₁)) ^ Na) (HeckeCohomologyGL p A₁ (cong a S m) k j) := by
    intro j hj
    have := hTw F p a S m (cong a S m) A₁ k j j₁ _ hp hk le_rfl hA₁ (h₁ j (hj.trans hq))
    rwa [map_map_alg, twist_comp_satake_zero, Ideal.map_pow] at this
  have k₂ : ∀ j ≤ q, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x₂)).map (siegelSatake p b S j₂)) ^ Nb)
      (HeckeCohomologyGL p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k j) := by
    intro j hj
    have := hTw F p b S m _ A₂ k j j₂ _ hp hk inf_le_left hA₂ (h₂ j (hj.trans hq))
    rwa [map_map_alg, twist_comp_satake_zero, Ideal.map_pow] at this
  have hP := hPK F p a b S m σ A A₁ A₂ k q _ _ ha hb hS hp hk hA hA₁ hA₂ k₁ k₂
  refine FaceInductionReduction.kills_mono hP ?_
  rw [Ideal.map_pow, pow_mul]
  refine le_trans (Ideal.pow_right_mono ?_ _) (Ideal.pow_le_pow_right (Nat.mul_le_mul (by omega) (by omega)))
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow]
  exact le_trans (Ideal.pow_right_mono hx _) Ideal.sup_pow_add_le_pow_sup_pow
theorem face_at (hPK : ParKillG) (hFP : FamProd) (hTw : TwK) (hAct : SphericalOperatorsAct) {F : Fld} [NumberField F] [IsCMField F]
    (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hp : UnitaryTraceFormula.ovP F p ⊆ S) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (σ : Finset ℕ) (m : Pl F → ℕ) (k B ℓ : ℕ)
    (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) (Na Nb : ℕ)
    (ha1 : ∀ A₁ : (hyperspecialAwayLevel p a S).Act (HeckeRingGLAwayS p a S), IsSphG p A₁ → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * a) S),
      ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Na).map (siegelSatake p a S 0)) (HeckeCohomologyGL p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (hb1 : ∀ A₂ : (hyperspecialAwayLevel p b S).Act (HeckeRingGLAwayS p b S), IsSphG p A₂ → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * b) S),
      ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Nb).map (siegelSatake p b S 0)) (HeckeCohomologyGL p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k q))
    (A : (hyperspecialAwayLevel p (a + b) S).Act (HeckeRingGLAwayS p (a + b) S)) (hA : IsSphG p A) :
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * (a + b)) S), ∀ q ≤ B,
      Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1)))).map (siegelSatake p (a + b) S 0))
        (HeckeCohomologyGL p A (cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))) k q) := by
  obtain ⟨A₁, hA₁⟩ := hAct F p a S
  obtain ⟨A₂, hA₂⟩ := hAct F p b S
  obtain ⟨J₁, hJ₁, x₁, h₁⟩ := ha1 A₁ hA₁
  obtain ⟨J₂, hJ₂, x₂, h₂⟩ := hb1 A₂ hA₂
  obtain ⟨j₁, j₂, hj⟩ := hFP F p ι E₀ a b S ha hb hS hp
  obtain ⟨J, hJ, x, hx⟩ := hj ℓ J₁ J₂ x₁ x₂ hℓ hsp
  exact ⟨J, hJ, x, face_one p ι E₀ a b S m k B σ hPK hTw ha hb hS hp hk A A₁ A₂ hA hA₁ hA₂ x₁ x₂ x j₁ j₂ ℓ Na Nb
    hx h₁ h₂⟩
end BoundaryFaceTwist
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace BoundaryFaceCase
theorem unitaryCondition_of_le_rank (F : Fld) [NumberField F] [IsCMField F] {a n : ℕ} (h : a ≤ n) (hB : UnitaryTraceFormula.IsLargeCMField F (2 * n)) : UnitaryTraceFormula.IsLargeCMField F (2 * a) := by
  unfold UnitaryTraceFormula.IsLargeCMField UnitaryTraceFormula.Big at *
  obtain ⟨⟨hu, hq⟩, h2, h3⟩ := hB
  refine ⟨⟨hu, fun w hw => le_trans ?_ (hq w hw)⟩, le_trans ?_ h2, h3⟩
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * a ≤ 2 * n)) 2
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
theorem decomp (σ₀ : Finset ℕ) (hne : σ₀.Nonempty) :
    insert (σ₀.min' hne) (((σ₀.erase (σ₀.min' hne)).image (· - σ₀.min' hne)).image (σ₀.min' hne + ·)) = σ₀ := by
  rw [Finset.image_image]
  have e : (σ₀.erase (σ₀.min' hne)).image ((σ₀.min' hne + ·) ∘ (· - σ₀.min' hne)) = σ₀.erase (σ₀.min' hne) := by
    conv_rhs => rw [← Finset.image_id (s := σ₀.erase (σ₀.min' hne))]
    apply Finset.image_congr
    intro j hj
    have := Finset.min'_le σ₀ j (Finset.mem_of_mem_erase hj)
    simp only [Function.comp_apply, id]
    omega
  rw [e, Finset.insert_erase (Finset.min'_mem _ _)]
theorem face_gen (hPK : ParKillG) (hFP : FamProd) (hTw : TwK) (hAct : SphericalOperatorsAct) {F : Fld} [NumberField F] [IsCMField F]
    (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hp : UnitaryTraceFormula.ovP F p ⊆ S) (n a : ℕ) (ha : 0 < a) (han : a < n) (σ : Finset ℕ) (m : Pl F → ℕ) (k B ℓ : ℕ)
    (hℓ : ℓ.Prime) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) (Na Nb : ℕ)
    (ha1 : ∀ A₁ : (hyperspecialAwayLevel p a S).Act (HeckeRingGLAwayS p a S), IsSphG p A₁ → ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * a) S),
      ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Na).map (siegelSatake p a S 0)) (HeckeCohomologyGL p A₁ (cong a S m ⊓ AutomorphicCohomology.standardParabolic F a ∅) k q))
    (hb1 : ∀ A₂ : (hyperspecialAwayLevel p (n - a) S).Act (HeckeRingGLAwayS p (n - a) S), IsSphG p A₂ → ∃ (J : Type) (_ : Fintype J)
      (x : J → GPt p ι E₀ (2 * (n - a)) S), ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Nb).map (siegelSatake p (n - a) S 0))
        (HeckeCohomologyGL p A₂ (cong (n - a) S m ⊓ AutomorphicCohomology.standardParabolic F (n - a) σ) k q))
    (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (hA : IsSphG p A) :
    ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S), ∀ q ≤ B,
      Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ ((Na + Nb) * ((2 * B + 2) * (B + 1)))).map (siegelSatake p n S 0))
        (HeckeCohomologyGL p A (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n (insert a (σ.image (a + ·)))) k q) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb1
  exact BoundaryFaceTwist.face_at hPK hFP hTw hAct p ι E₀ S hS hp a b ha (by omega) σ m k B ℓ hℓ hsp hk Na Nb ha1 hb1 A hA
theorem properFaceInductionStep_holds : FaceInteriorInduction.ProperFaceInductionStep := by
  intro hPK hFP hTw hAct n hn hT d B
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ → ℕ, ∀ c (hc : 0 < c ∧ c < n), Nf c = Classical.choose (hT c hc.1 hc.2 d B) :=
    ⟨fun c => if h : 0 < c ∧ c < n then Classical.choose (hT c h.1 h.2 d B) else 0, fun c hc => dif_pos hc⟩
  refine ⟨(∑ c ∈ Finset.range n, Nf c + ∑ c ∈ Finset.range n, Nf c) * ((2 * B + 2) * (B + 1)), ?_⟩
  intro F _ _ p _ ι E₀ S hd hbase hBs hS hp m₀ hsym
  obtain ⟨badf, hbadf⟩ : ∃ badf : ℕ → Finset ℕ, ∀ c (hc : 0 < c ∧ c < n), badf c = Classical.choose
      (Classical.choose_spec (hT c hc.1 hc.2 d B) F p ι E₀ S hd hbase (unitaryCondition_of_le_rank F hc.2.le hBs) hS hp m₀ hsym) :=
    ⟨fun c => if h : 0 < c ∧ c < n then Classical.choose (Classical.choose_spec (hT c h.1 h.2 d B) F p ι E₀ S hd hbase
      (unitaryCondition_of_le_rank F h.2.le hBs) hS hp m₀ hsym) else ∅, fun c hc => dif_pos hc⟩
  refine ⟨(Finset.range n).biUnion badf, fun ℓ hℓ hnb hsp k m hm hk σ hσ A hA => ?_⟩
  have key : ∀ c (hc : 0 < c ∧ c < n) (σ' : Finset ℕ) (A₁ : (hyperspecialAwayLevel p c S).Act (HeckeRingGLAwayS p c S)), IsSphG p A₁ →
      ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * c) S), ∀ q ≤ B,
        Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Nf c).map (siegelSatake p c S 0)) (HeckeCohomologyGL p A₁ (cong c S m ⊓ AutomorphicCohomology.standardParabolic F c σ') k q) := by
    intro c hc σ' A₁ hA₁
    have hbad : ℓ ∉ badf c := fun h => hnb (Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 hc.2, h⟩)
    rw [hbadf c hc] at hbad
    rw [hNf c hc]
    exact Classical.choose_spec (Classical.choose_spec (hT c hc.1 hc.2 d B) F p ι E₀ S hd hbase
      (unitaryCondition_of_le_rank F hc.2.le hBs) hS hp m₀ hsym) ℓ hℓ hbad hsp k m hm hk σ' A₁ hA₁
  rw [FaceInductionReduction.standardParabolic_eq_filter₂ F n σ]
  have hne : (σ.filter fun j => 0 < j ∧ j < n).Nonempty := by
    obtain ⟨j, hj, h⟩ := hσ; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩
  have ha := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  rw [← decomp _ hne]
  obtain ⟨J, hJ, x, hx⟩ := face_gen hPK hFP hTw hAct p ι E₀ S hS hp n _ ha.1 ha.2 _ m k B ℓ hℓ hsp hk _ _
    (key _ ha ∅) (key _ ⟨by omega, by omega⟩ _) A hA
  refine ⟨J, hJ, x, fun q hq => FaceInductionReduction.kills_mono (hx q hq) (FaceInductionReduction.powmap_le _ _ (Nat.mul_le_mul_right _ ?_))⟩
  have h1 := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ha.2)
  have h2 := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show n - (σ.filter fun j => 0 < j ∧ j < n).min' hne < n by omega))
  omega
end BoundaryFaceCase
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace VanishingIdealMonotone₂
theorem principalCongruence_le_of_le {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ) {u v : ℕ} (h : u ≤ v) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N v ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N u := by
  apply Subgroup.closure_mono
  rintro g ⟨hg, hb⟩
  exact ⟨hg, fun i j => (hb i j).trans (pow_le_pow_of_le_one (by have := SymplecticTransfer.residueCard_pos₃ w; positivity)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) h)⟩
theorem cong_anti {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) {m m' : Pl F → ℕ}
    (h : ∀ w, m w ≤ m' w) : cong n S m' ≤ cong n S m :=
  iInf₂_mono fun w _ => Subgroup.comap_mono (principalCongruence_le_of_le w n (h w))
theorem kills_iso {T : Type} [CommRing T] {M N : ModuleCat.{0} T} (e : M ≅ N) (I : Ideal T) (h : Kills I M) :
    Kills I N := by
  intro t ht x
  obtain ⟨y, rfl⟩ : ∃ y, e.hom.hom y = x := ⟨e.inv.hom x, by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]⟩
  rw [← map_smul, h t ht, map_zero]
theorem kills_sub {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)}
    (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)) (h : Γ ≤ C) (k b : ℕ) (I : Ideal (HeckeRingGLAwayS p n S))
    (hk : Kills I (HeckeCohomologyGL p a Γ k b)) : Kills I (groupCohomology (Rep.res (Γ.subgroupOf C).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) C (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype))) b) :=
  kills_iso (groupCohomology.mapIso (Subgroup.subgroupOfEquivOfLe h) (LinearEquiv.refl _ _) (fun g => rfl) b).symm I hk
theorem kills_mul {T : Type} [CommRing T] {M : Type} [AddCommGroup M] [Module T M] (P : Submodule T M) (J K : Ideal T)
    (hJ : ∀ t ∈ J, ∀ y ∈ P, t • y = 0) (hK : Kills K (M ⧸ P)) : Kills (J * K) M := by
  intro t ht x
  refine Submodule.mul_induction_on ht ?_ ?_
  · intro s hs u hu
    have : u • x ∈ P := (Submodule.Quotient.mk_eq_zero P).1 (by rw [Submodule.Quotient.mk_smul]; exact hK u hu _)
    rw [mul_smul, hJ s hs _ this]
  · intro u v hu hv; rw [add_smul, hu, hv, add_zero]
theorem vanishingIdeal_le_comp (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) {F : Fld} [NumberField F] [IsCMField F] {E₀ : Fld} {N : ℕ}
    {S : Finset (Pl F)} {J J' : Type} (x : J → GPt p ι E₀ N S) (g : J' → J) : galoisPointVanishingIdeal p ι x ≤ galoisPointVanishingIdeal p ι (x ∘ g) :=
  le_iInf fun j => iInf_le _ (g j)
theorem gI_mono (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] {N : ℕ} {S : Finset (Pl F)} (ℓ : ℕ)
    {I I' : Ideal (HeckeRingUnitaryAwayS p N S)} (h : I ≤ I') : gI p ℓ I ≤ gI p ℓ I' := Ideal.mul_mono_right h
end VanishingIdealMonotone₂
end WeightedShifting
end
end
section
open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace InteriorInductionCase
theorem int_gam (hFl : FlagStd) (hBd : IntegralDuality.BdK) {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (S : Finset (Pl F)) (m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)) (k : ℕ)
    (hsph : IsSphG p a) (hc : cong n S m' ≤ Γ) (hΓ0 : Γ ≤ cong n S (fun _ => 0)) (I₀ : Ideal (HeckeRingGLAwayS p n S)) (Ni Nf B : ℕ)
    (hint : ∀ q ≤ B, ∀ t ∈ I₀ ^ Ni, ∀ y ∈ intG a Γ k q, t • y = 0)
    (hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ q ≤ B,
      Kills (I₀ ^ Nf) (HeckeCohomologyGL p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)) :
    ∀ q ≤ B, Kills (I₀ ^ (Ni + Nf * (B + 1) * 2 ^ n)) (HeckeCohomologyGL p a Γ k q) := by
  intro q hq
  have hflag : ∀ Fl : Finset (Submodule F (Fin n → F)), Fl.Nonempty →
      (∀ W ∈ Fl, (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W ∧ W ≠ ⊥) →
      (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) → ∀ j ≤ q, Kills ((I₀ ^ Nf) ^ (B + 1))
        (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
          (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j) := by
    intro Fl hne hW hch j hj
    obtain ⟨σ, hσne, hσ, hk⟩ := hFl F p n S m' Γ a k j Fl hsph hc hΓ0 hne (fun W h => hW W h) hch
    exact FaceInductionReduction.kills_mono (hk (I₀ ^ Nf) fun j' hj' => hface σ hσne hσ j' (by omega))
      (Ideal.pow_le_pow_right (by omega))
  have hr : ∀ W, (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).mem W → Module.finrank F W ≤ n :=
    fun W _ => (Submodule.finrank_le W).trans (by simp)
  obtain ⟨-, hq2⟩ := hBd _ _ _ _ ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) (IntegralDuality.InvariantSubspaceFamily.prop _)
    (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) _ n q hr hflag
  have hm := VanishingIdealMonotone₂.kills_mul _ (I₀ ^ Ni) _ (fun t ht y hy => hint q hq t ht y hy) hq2
  refine FaceInductionReduction.kills_mono hm (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]
theorem wholeGroupInductionStep_holds : FaceInteriorInduction.WholeGroupInductionStep := by
  intro hInt hFl hBd hNil n hn hFace d B
  obtain ⟨Ni, hI⟩ := hInt n hn d B
  obtain ⟨Nf, hF⟩ := hFace d B
  refine ⟨(Ni + Nf * (B + 1) * 2 ^ n) * (B + 1), ?_⟩
  intro F _ _ p _ ι E₀ S hd hbase hBs hS hp m₀ hsym
  obtain ⟨b1, hb1⟩ := hI F p ι E₀ S hd hbase hBs hS hp m₀ hsym
  obtain ⟨b2, hb2⟩ := hF F p ι E₀ S hd hbase hBs hS hp m₀ hsym
  refine ⟨b1 ∪ b2, fun ℓ hℓ hnb hsp k m hm hk σ hσ a ha => ?_⟩
  subst hσ
  obtain ⟨Γ, m', hΓ, hnorm, hc, hmm, hm', hx⟩ := hb1 ℓ hℓ (fun h => hnb (Finset.mem_union_left _ h)) hsp k m hm hk
  obtain ⟨J₀, hJ₀, x₀, hx₀⟩ := hx a ha
  have hk' : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w := fun w hw => (hk w hw).trans (hmm w)
  have hfam : ∀ σ : ↥((Finset.range n).powerset.filter (FaceInteriorInduction.MeetsOpenInterval₂ n)), ∃ (J : Type) (_ : Fintype J)
      (x : J → GPt p ι E₀ (2 * n) S), ∀ q ≤ B, Kills (((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ Nf).map (siegelSatake p n S 0))
        (HeckeCohomologyGL p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ.1) k q) := fun σ =>
    hb2 ℓ hℓ (fun h => hnb (Finset.mem_union_right _ h)) hsp k m' hm' hk' σ.1 (Finset.mem_filter.1 σ.2).2 a ha
  choose Jf hJf xf hxf using hfam
  haveI : ∀ σ, Fintype (Jf σ) := hJf
  let X : J₀ ⊕ (Σ σ, Jf σ) → GPt p ι E₀ (2 * n) S := Sum.elim x₀ fun s => xf s.1 s.2
  refine ⟨J₀ ⊕ (Σ σ, Jf σ), inferInstance, X, fun q hq => ?_⟩
  have hint : ∀ q ≤ B, ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι X)).map (siegelSatake p n S 0)) ^ Ni, ∀ y ∈ intG a Γ k q, t • y = 0 := by
    intro q hq t ht y hy
    refine hx₀ q hq t ?_ y hy
    rw [← Ideal.map_pow] at ht
    exact Ideal.map_mono (Ideal.pow_right_mono (VanishingIdealMonotone₂.gI_mono p ℓ (VanishingIdealMonotone₂.vanishingIdeal_le_comp p ι X Sum.inl)) _) ht
  have hface : ∀ σ : Finset ℕ, σ.Nonempty → (∀ j ∈ σ, 0 < j ∧ j < n) → ∀ q ≤ B,
      Kills (((gI p ℓ (galoisPointVanishingIdeal p ι X)).map (siegelSatake p n S 0)) ^ Nf) (HeckeCohomologyGL p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k q) := by
    intro σ hne hσ q hq
    have hmem : σ ∈ (Finset.range n).powerset.filter (FaceInteriorInduction.MeetsOpenInterval₂ n) := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun j hj => Finset.mem_range.2 (hσ j hj).2, let ⟨j, hj⟩ := hne; ⟨j, hj, hσ j hj⟩⟩
    refine FaceInductionReduction.kills_mono (hxf ⟨σ, hmem⟩ q hq) ?_
    rw [← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.pow_right_mono (VanishingIdealMonotone₂.gI_mono p ℓ
      (VanishingIdealMonotone₂.vanishingIdeal_le_comp p ι X (fun j => Sum.inr ⟨⟨σ, hmem⟩, j⟩))) _)
  have hΓ0 : Γ ≤ cong n S (fun _ => 0) := hΓ.trans (VanishingIdealMonotone₂.cong_anti n S fun w => Nat.zero_le _)
  have hG := int_gam hFl hBd p n S m' Γ a k ha hc hΓ0 _ Ni Nf B hint hface
  haveI := hnorm
  have hN := hNil _ _ (Γ.subgroupOf (cong n S m)) _ _ q
    (fun b hb => VanishingIdealMonotone₂.kills_sub p a Γ (cong n S m) hΓ k b _ (hG b (hb.trans hq)))
  rw [BoundaryFaceTwist.standardParabolic_empty₂, inf_top_eq]
  refine FaceInductionReduction.kills_mono hN ?_
  rw [Ideal.map_pow, ← pow_mul]
  exact Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ (by omega))
end InteriorInductionCase
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem torsionGaloisInduction_holds : TorsionGaloisInduction := by
  have hF := BoundaryFaceCase.properFaceInductionStep_holds
  have hI := InteriorInductionCase.wholeGroupInductionStep_holds
  intro hInt hFl hPK hBd hNil hFP hTw hAct n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h₁ := hF hPK hFP hTw hAct n hn fun a ha hlt => ih a hlt ha
    exact FaceInductionReduction.tgn_of_two_cases n h₁ (hI hInt hFl hBd hNil n hn h₁)
end WeightedShifting
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace AdelicOrderCharacter
variable {F : Type} [Field F] [NumberField F]
def unitsValuationHom (w : Pl F) : (Fv F w)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Valued.v : Valuation (Fv F w) (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom)
theorem unitsValuationHom_eq_one {w : Pl F} (u : (Fv F w)ˣ) (h : Valued.v (u : Fv F w) = 1) : unitsValuationHom w u = 1 := by
  simp [unitsValuationHom, h]; rfl
def dW (n : ℕ) (w : Pl F) : GLa F n →* Multiplicative ℤ :=
  (unitsValuationHom w).comp (Matrix.GeneralLinearGroup.det.comp (localComponentGL w))
theorem det_cmpGL_eq_map_det (n : ℕ) (w : Pl F) (g : GLa F n) :
    (Matrix.GeneralLinearGroup.det (localComponentGL w g) : (Fv F w)ˣ) = Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom (Matrix.GeneralLinearGroup.det g) :=
  Matrix.GeneralLinearGroup.map_det _ _
theorem fin_unit (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : {w : Pl F | Valued.v (AutomorphicRepresentationsGL.ev w u.val) ≠ 1}.Finite := by
  have h1 := (u.val : FiniteAdeleRing (𝓞 F) F).2
  have h2 := ((u⁻¹).val : FiniteAdeleRing (𝓞 F) F).2
  refine Filter.eventually_cofinite.1 ((h1.and h2).mono fun w hw => ?_)
  have a1 := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) (v := w)).1 hw.1
  have a2 := (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) (v := w)).1 hw.2
  have e : AutomorphicRepresentationsGL.ev w u.val * AutomorphicRepresentationsGL.ev w (u⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have e2 := congrArg (Valued.v (R := Fv F w)) e
  rw [map_mul, map_one] at e2
  exact le_antisymm a1 (calc (1 : WithZero (Multiplicative ℤ)) = _ := e2.symm
    _ ≤ Valued.v (AutomorphicRepresentationsGL.ev w u.val) * 1 := by gcongr; exact a2
    _ = _ := mul_one _)
theorem finite_detValuation_ne_one (n : ℕ) (g : GLa F n) : {w : Pl F | dW n w g ≠ 1}.Finite :=
  (fin_unit (Matrix.GeneralLinearGroup.det g)).subset fun w hw h => hw (by
    simp only [dW, MonoidHom.comp_apply]; rw [det_cmpGL_eq_map_det]; exact unitsValuationHom_eq_one _ h)
def expo (S : Finset (Pl F)) (j : ℤ) (n : ℕ) (w : Pl F) (g : GLa F n) : ℤ :=
  if w ∈ S then 0 else j * Multiplicative.toAdd (dW n w g)
theorem exponent_mul_eq_add (S : Finset (Pl F)) (j : ℤ) (n : ℕ) (w : Pl F) (g h : GLa F n) :
    expo S j n w (g * h) = expo S j n w g + expo S j n w h := by
  unfold expo; split_ifs <;> simp [mul_add]
end AdelicOrderCharacter
namespace AdelicOrderCharacter
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem fin_supp (S : Finset (Pl F)) (j : ℤ) (n : ℕ) (g : GLa F n) :
    (Function.mulSupport fun w => qu p w ^ expo S j n w g).Finite :=
  (finite_detValuation_ne_one n g).subset fun w hw h => hw (by simp [expo, h])
def nu (n : ℕ) (S : Finset (Pl F)) (j : ℤ) : GLa F n →* (Ol p)ˣ where
  toFun g := ∏ᶠ w, qu p w ^ expo S j n w g
  map_one' := by simp [expo]
  map_mul' g h := by
    rw [← finprod_mul_distrib (fin_supp p S j n g) (fin_supp p S j n h)]
    exact finprod_congr fun w => by rw [exponent_mul_eq_add, zpow_add]
end AdelicOrderCharacter
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LocalDeterminantOrder
open AdelicOrderCharacter
variable {F : Type} [Field F] [NumberField F]
theorem val_one_of_norm {w : Pl F} {x : Fv F w} (h : ‖x‖ = 1) : Valued.v x = 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have e : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v (R := Fv F w))).2 hx)).symm
  have h2 := SymplecticTransfer.norm_of_val w e
  rw [h] at h2
  have h3 := (zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ w).le (SymplecticTransfer.one_lt_residueCard₇ w).ne').1 h2.symm
  rw [e, h3, WithZero.exp_zero]
theorem unitsValuationHom_eq_ofAdd {w : Pl F} (u : (Fv F w)ˣ) {k : ℤ} (h : Valued.v (u : Fv F w) = WithZero.exp k) :
    unitsValuationHom w u = Multiplicative.ofAdd k := by
  apply WithZero.coe_injective
  simp [unitsValuationHom, h]
  rfl
theorem cmp_loc {n : ℕ} (w : Pl F) (x : GL (Fin n) (Fv F w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {n : ℕ} {w w' : Pl F} (h : w' ≠ w) (x : GL (Fin n) (Fv F w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem unitsValuationHom_det_eq_one {n : ℕ} {w : Pl F} {h : GL (Fin n) (Fv F w)} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    unitsValuationHom w (Matrix.GeneralLinearGroup.det h) = 1 :=
  unitsValuationHom_eq_one _ (val_one_of_norm (SymplecticTransfer.norm_det_integralGLSubgroup hh))
theorem dW_locGL_of_mem_integralGL {n : ℕ} {w : Pl F} {h : GL (Fin n) (Fv F w)} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (w' : Pl F) :
    dW n w' (localToAdelicGL w h) = 1 := by
  simp only [dW, MonoidHom.comp_apply]
  by_cases e : w' = w
  · subst e; rw [cmp_loc]; exact unitsValuationHom_det_eq_one hh
  · rw [cmp_loc_ne e]; simp
theorem dW_locGL_of_ne {n : ℕ} {w w' : Pl F} (e : w' ≠ w) (h : GL (Fin n) (Fv F w)) : dW n w' (localToAdelicGL w h) = 1 := by
  simp only [dW, MonoidHom.comp_apply]; rw [cmp_loc_ne e]; simp
theorem dW_locGL_tk {n i : ℕ} (hi : i ≤ n) (w : Pl F) : dW n w (localToAdelicGL w (UnitaryTraceFormula.tk w n i)) = Multiplicative.ofAdd (-(i : ℤ)) := by
  simp only [dW, MonoidHom.comp_apply]; rw [cmp_loc, UnitaryTraceFormula.BoxProductExpansion.det_uniformiserDiagonal hi]
  apply unitsValuationHom_eq_ofAdd
  rw [Units.val_pow_eq_pow_val, map_pow, QuaternionJacquetLanglands.CMQuadraticNormCharacter.val_unif, ← WithZero.exp_nsmul]
  congr 1; simp
end LocalDeterminantOrder
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace NormCharacterValues
open AdelicOrderCharacter
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem nu_eq_one_of {n : ℕ} {S : Finset (Pl F)} {j : ℤ} {g : GLa F n} (h : ∀ w ∉ S, dW n w g = 1) :
    nu p n S j g = 1 := by
  show ∏ᶠ w, qu p w ^ expo S j n w g = 1
  exact finprod_eq_one_of_forall_eq_one fun w => by
    unfold expo; split_ifs with hw
    · simp
    · simp [h w hw]
theorem nu_level {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (u : GLa F n) (hu : u ∈ (hyperspecialAwayLevel p n S).K) :
    nu p n S j u = 1 := by
  apply nu_eq_one_of
  intro w hw
  unfold hyperspecialAwayLevel ArithmeticGroupCohomology.Level.triv ArithmeticGroupCohomology.prodGL at hu
  have := (Subgroup.mem_iInf.1 hu) w
  simp only [Subgroup.mem_comap, if_neg hw] at this
  simp only [dW, MonoidHom.comp_apply]; exact LocalDeterminantOrder.unitsValuationHom_det_eq_one this
theorem nu_integralGLSubgroup {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (w : Pl F) (h : GL (Fin n) (Fv F w)) (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    nu p n S j (localToAdelicGL w h) = 1 :=
  nu_eq_one_of p fun w' _ => LocalDeterminantOrder.dW_locGL_of_mem_integralGL hh w'
theorem nu_heckeElement_eq_zpow {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (x : IxG n S) :
    nu p n S j (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      (qu p x.1.1) ^ (-(if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ)))) := by
  obtain ⟨⟨w, hwS, -⟩, i, b⟩ := x
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  show ∏ᶠ w', qu p w' ^ expo S j n w' _ = _
  rw [finprod_eq_single _ w (fun w' hne => by
    unfold expo; split_ifs <;> simp [LocalDeterminantOrder.dW_locGL_of_ne hne])]
  cases b
  · simp only [Bool.false_eq_true, if_false, map_inv, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
  · simp only [if_true, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
end NormCharacterValues
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace NormCharacterStatements
def valuationExponent {F : Fld} [NumberField F] (w : Pl F) (x : Fˣ) : ℤ :=
  Multiplicative.toAdd (AdelicOrderCharacter.unitsValuationHom w (Units.map (algebraMap F (Fv F w)).toMonoidHom x))
def DetLoc : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ)
  (γ : GLq F n), γ ∈ cong n S m → ∀ w ∈ S, ‖algebraMap F (Fv F w) (Matrix.GeneralLinearGroup.det γ : F)‖ = 1 ∧
    ‖algebraMap F (Fv F w) (Matrix.GeneralLinearGroup.det γ : F) - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w
def NormTr : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (m : Pl F → ℕ) (k : ℕ) (x : Fˣ), UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  (∀ w ∈ S, ‖algebraMap F (Fv F w) (x : F)‖ = 1 ∧ ‖algebraMap F (Fv F w) (x : F) - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w) →
  ∀ y : Ok p k, ((∏ᶠ w, qu p w ^ (if w ∈ S then 0 else valuationExponent w x) : (Ol p)ˣ) : Ol p) • y = y
def ProductFormulaAwayFromS : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (x : Fˣ),
  UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ S, ‖algebraMap F (Fv F w) (x : F)‖ = 1) →
  (((∏ᶠ w, qu p w ^ (if w ∈ S then 0 else valuationExponent w x) : (Ol p)ˣ) : Ol p) : Ql p) *
    algebraMap ℚ (Ql p) |Algebra.norm ℚ (x : F)| = 1
def NormCg : Prop := ∀ (F : Fld) [NumberField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (x : F), x ≠ 0 →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, ‖algebraMap F (Fv F w) x - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (k * Module.finrank ℚ F)) →
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ^ k ∣ a - b ∧ Algebra.norm ℚ x = a / b
end NormCharacterStatements
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace NormCharacterRational
open AdelicOrderCharacter NormCharacterStatements
theorem finprod_zpow' {α M : Type} [CommGroup M] {f : α → M} (hf : (Function.mulSupport f).Finite) (j : ℤ) :
    ∏ᶠ a, f a ^ j = (∏ᶠ a, f a) ^ j := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset) (fun a ha => by
      simp only [Set.Finite.coe_toFinset]; intro h; apply ha; simp [h]),
    finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset) (by simp), Finset.prod_zpow]
theorem pow_act {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {u : Rˣ} (h : ∀ y : M, (u : R) • y = y)
    (j : ℤ) (y : M) : ((u ^ j : Rˣ) : R) • y = y := by
  have hi : ∀ y : M, ((u⁻¹ : Rˣ) : R) • y = y := fun y => by
    have := h (((u⁻¹ : Rˣ) : R) • y)
    rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, eq_comm] at this
  induction j using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, mul_smul, h, ih]
  | pred i ih => rw [zpow_sub_one, Units.val_mul, mul_smul, hi, ih]
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem det_rat {n : ℕ} (w : Pl F) (γ : GLq F n) : Matrix.GeneralLinearGroup.det (localComponentGL w (rationalToAdelicGL₅ F n γ)) =
    Units.map (algebraMap F (Fv F w)).toMonoidHom (Matrix.GeneralLinearGroup.det γ) := by
  apply Units.ext
  simp [localComponentGL, rationalToAdelicGL₅, RingHom.map_det]
  rfl
theorem nu_rat {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (γ : GLq F n) : nu p n S j (rationalToAdelicGL₅ F n γ) =
    (∏ᶠ w, qu p w ^ (if w ∈ S then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ))) ^ j := by
  have e : ∀ w, expo S j n w (rationalToAdelicGL₅ F n γ) = (if w ∈ S then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ)) * j := by
    intro w; unfold expo valuationExponent; split_ifs
    · simp
    · simp only [dW, MonoidHom.comp_apply, det_rat]; ring
  show ∏ᶠ w, qu p w ^ expo S j n w (rationalToAdelicGL₅ F n γ) = _
  simp_rw [e, zpow_mul]
  refine finprod_zpow' ((finite_detValuation_ne_one n (rationalToAdelicGL₅ F n γ)).subset fun w hw h => hw ?_) j
  have : valuationExponent w (Matrix.GeneralLinearGroup.det γ) = 0 := by
    unfold valuationExponent; rw [← det_rat]; simp; exact h
  simp [this]
theorem nuEx_of (h1 : DetLoc) (h2 : NormTr) : TwistCharacterExistence.NuEx := by
  intro F _ _ p _ n S m k j hS hm
  refine ⟨nu p n S j, fun u hu => NormCharacterValues.nu_level p u hu, fun w _ h hh => NormCharacterValues.nu_integralGLSubgroup p w h hh,
    fun γ hγ y => ?_, fun x => NormCharacterValues.nu_heckeElement_eq_zpow p x⟩
  rw [nu_rat]
  exact pow_act (h2 F p S m k (Matrix.GeneralLinearGroup.det γ) hS hm (fun w hw => h1 F n S m γ hγ w hw)) j y
end NormCharacterRational
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LocalDeterminantCongruence
open AdelicOrderCharacter NormCharacterStatements
variable {F : Type} [Field F] [NumberField F]
theorem prod_close {w : Pl F} {ι : Type} (s : Finset ι) {a b : ι → Fv F w} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖a i‖ ≤ 1 ∧ ‖b i‖ ≤ 1 ∧ ‖a i - b i‖ ≤ r) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ r := by
  induction s using Finset.cons_induction with
  | empty => simp [hr]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have h1 := h i (Finset.mem_cons_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_cons_of_mem hj)
    have hb : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj => (h j (Finset.mem_cons_of_mem hj)).2.1
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j = a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (a i), norm_nonneg (∏ j ∈ s, a j - ∏ j ∈ s, b j)]
    · rw [norm_mul]; nlinarith [norm_nonneg (a i - b i), norm_nonneg (∏ j ∈ s, b j)]
theorem det_close {n : ℕ} {w : Pl F} (g : Matrix (Fin n) (Fin n) (Fv F w)) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ i j, ‖g i j‖ ≤ 1) (h2 : ∀ i j, ‖(g - 1) i j‖ ≤ r) : ‖g.det - 1‖ ≤ r := by
  rw [← Matrix.det_one (n := Fin n) (R := Fv F w), Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun σ _ => ?_
  rw [← smul_sub]
  have hp := prod_close (w := w) Finset.univ (a := fun i => g (σ i) i) (b := fun i => (1 : Matrix (Fin n) (Fin n) (Fv F w)) (σ i) i) hr
    fun i _ => ⟨h1 _ _, by rw [Matrix.one_apply]; split_ifs <;> simp, by rw [← Matrix.sub_apply]; exact h2 _ _⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · simpa using hp
  · rw [Units.neg_smul, norm_neg]; simpa using hp
theorem detLoc : DetLoc := by
  intro F _ _ n S m γ hγ w hw
  unfold cong at hγ
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at hγ
  have hK := hγ w hw
  obtain ⟨hK1, hK2⟩ := (((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 (m w)).2.2.1 _).1 hK
  have e : algebraMap F (Fv F w) (Matrix.GeneralLinearGroup.det γ : F) = (localComponentGL w (rationalToAdelicGL₅ F n γ)).val.det := by
    have := congrArg Units.val (NormCharacterRational.det_rat w γ); simpa using this.symm
  rw [e]
  exact ⟨SymplecticTransfer.norm_det_integralGLSubgroup hK1, det_close _ (pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _) (fun i j => (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hK1).1 i j) hK2⟩
end LocalDeterminantCongruence
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace OrderProductFormula
open AdelicOrderCharacter NormCharacterStatements
variable {F : Fld} [NumberField F]
theorem exp_valuationExponent (w : Pl F) (x : Fˣ) : WithZero.exp (valuationExponent w x) = Valued.v (algebraMap F (Fv F w) (x : F)) := by
  unfold valuationExponent unitsValuationHom
  simp [WithZero.exp]
theorem norm_eq_pow_valuationExponent (w : Pl F) (x : Fˣ) : ‖algebraMap F (Fv F w) (x : F)‖ = SymplecticTransfer.qv w ^ valuationExponent w x :=
  SymplecticTransfer.norm_of_val w (exp_valuationExponent w x).symm
theorem valuationExponent_eq_zero_of_norm_eq_one {w : Pl F} {x : Fˣ} (h : ‖algebraMap F (Fv F w) (x : F)‖ = 1) : valuationExponent w x = 0 := by
  have h2 := LocalDeterminantOrder.val_one_of_norm h
  rw [← exp_valuationExponent] at h2
  simpa using h2
theorem finite_valuationExponent_ne_zero (x : Fˣ) : {w : Pl F | valuationExponent w x ≠ 0}.Finite := by
  refine (fin_unit (Units.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).toMonoidHom x)).subset fun w hw h => hw ?_
  rw [← WithZero.exp_inj, WithZero.exp_zero, exp_valuationExponent]; exact h
theorem real_prod (x : Fˣ) : ∏ᶠ w : Pl F, SymplecticTransfer.qv w ^ valuationExponent w x = |Algebra.norm ℚ (x : F)|⁻¹ := by
  have := FinitePlace.prod_eq_inv_abs_norm x.ne_zero
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at this
  rw [← this]
  refine finprod_congr fun w => ?_
  rw [← norm_eq_pow_valuationExponent]
  rfl
theorem not_dvd {p : ℕ} (hp : p.Prime) (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) : ¬ p ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hc : p ∣ Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hc
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : x ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h3 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right h2
  apply hw
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h3
theorem residueCardUnit_eq_absNorm {p : ℕ} [Fact p.Prime] [IsCMField F] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) (not_dvd (Fact.out) w hw)
  unfold qu
  rw [dif_pos hu]
  rfl
theorem productFormulaAwayFromS_holds : ProductFormulaAwayFromS := by
  intro F _ _ p _ S x hS hx
  have he : ∀ w, (if w ∈ S then 0 else valuationExponent w x) = valuationExponent w x := fun w => by
    split_ifs with h
    · exact (valuationExponent_eq_zero_of_norm_eq_one (hx w h)).symm
    · rfl
  simp_rw [he]
  set T := (finite_valuationExponent_ne_zero x).toFinset with hT
  have sub : ∀ {M : Type} [CommMonoid M] (f : Pl F → M), (∀ w, valuationExponent w x = 0 → f w = 1) →
      Function.mulSupport f ⊆ T := fun f hf w hw => by
    simp only [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]; intro h; exact hw (hf w h)
  rw [finprod_eq_prod_of_mulSupport_subset _ (sub _ fun w h => by simp [h])]
  have hr := real_prod x
  rw [finprod_eq_prod_of_mulSupport_subset _ (sub _ fun w h => by simp [h])] at hr
  have hq : ∏ w ∈ T, ((Ideal.absNorm w.asIdeal : ℕ) : ℚ) ^ valuationExponent w x = |Algebra.norm ℚ (x : F)|⁻¹ := by
    unfold SymplecticTransfer.qv at hr
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_prod]; simpa [Rat.cast_zpow] using hr
  have hP : ((((∏ w ∈ T, qu p w ^ valuationExponent w x : (Ol p)ˣ) : Ol p) : Ql p)) =
      ∏ w ∈ T, ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) ^ valuationExponent w x := by
    let φ : (Ol p)ˣ →* (Ql p)ˣ := Units.map (Ol p).subtype.toMonoidHom
    have e : ∀ u : (Ol p)ˣ, (((u : Ol p)) : Ql p) = ((φ u : (Ql p)ˣ) : Ql p) := fun u => rfl
    rw [e, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    by_cases h0 : valuationExponent w x = 0
    · simp [h0]
    have hwS : w ∉ S := fun h => h0 (valuationExponent_eq_zero_of_norm_eq_one (hx w h))
    congr 1
    rw [← e, residueCardUnit_eq_absNorm w (fun h => hwS (hS h))]
    simp
  rw [hP]
  have h2 : ∏ w ∈ T, ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) ^ valuationExponent w x =
      algebraMap ℚ (Ql p) (|Algebra.norm ℚ (x : F)|⁻¹) := by
    rw [← hq, map_prod]; simp [map_zpow₀]
  rw [h2, ← map_mul, inv_mul_cancel₀ (abs_ne_zero.2 ((Algebra.norm_ne_zero_iff).2 x.ne_zero)), map_one]
end OrderProductFormula
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace ResidueNormValuation
variable {F : Type} [Field F] [NumberField F]
theorem norm_eq (w : Pl F) (z : F) : ‖algebraMap F (Fv F w) z‖ =
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F z) : ℝ) :=
  FinitePlace.norm_embedding' (K := F) (v := w) z
theorem residueCard_inv_pow_eq_toNNReal (w : Pl F) (m : ℕ) : ((SymplecticTransfer.qv w)⁻¹ ^ m : ℝ) =
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (WithZero.exp (-(m : ℤ))) : ℝ) := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero (a := -(m : ℤ)))]
  have e : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := -(m : ℤ)))) = -(m : ℤ) := rfl
  rw [e]; simp [SymplecticTransfer.qv, zpow_neg]
theorem val_le_of_norm (w : Pl F) (z : F) (m : ℕ) (h : ‖algebraMap F (Fv F w) z‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) :
    w.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  rw [norm_eq, residueCard_inv_pow_eq_toNNReal, NNReal.coe_le_coe] at h
  exact (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).le_iff_le.1 h
theorem absNorm_span_p (p : ℕ) : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton]
  have e : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) p := by simp
  rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
  simp
theorem val_p_ge (w : Pl F) (p : ℕ) (hp : p.Prime) :
    WithZero.exp (-(Module.finrank ℚ F : ℤ)) ≤ w.intValuation (p : 𝓞 F) := by
  set n := Module.finrank ℚ F with hn
  by_contra hlt
  rw [not_le] at hlt
  have h0 : w.intValuation (p : 𝓞 F) ≠ 0 :=
    w.intValuation_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h1 : w.intValuation (p : 𝓞 F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    rw [← WithZero.exp_log h0] at hlt ⊢
    rw [WithZero.exp_lt_exp] at hlt
    rw [WithZero.exp_le_exp]; push_cast; omega
  rw [intValuation_le_pow_iff_mem] at h1
  have h2 : Ideal.absNorm (w.asIdeal ^ (n + 1)) ∣ p ^ n := by
    rw [hn, ← absNorm_span_p]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h1)
  rw [map_pow] at h2
  have h3 := NumberField.HeightOneSpectrum.one_lt_absNorm w
  obtain ⟨f, hf, he⟩ := (Nat.dvd_prime_pow hp).1 (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) h2)
  rw [he, ← pow_mul] at h2
  have hf1 : 1 ≤ f := by
    rcases f with _ | f
    · rw [pow_zero] at he; omega
    · omega
  have h4 := Nat.le_of_dvd (pow_pos hp.pos _) h2
  have h5 := (Nat.pow_le_pow_iff_right hp.one_lt).1 h4
  nlinarith
end ResidueNormValuation
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace LocalIntegralityLemmas
variable {F : Type} [Field F] [NumberField F]
theorem int_mul (y : F) : ∃ m : ℤ, m ≠ 0 ∧ ∃ c : 𝓞 F, (m : F) * y = algebraMap (𝓞 F) F c := by
  obtain ⟨m, hm, hi⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ y)).exists_integral_multiple
  refine ⟨m, hm, ⟨m • y, hi⟩, ?_⟩
  exact (zsmul_eq_mul y m).symm
theorem val_int (w : Pl F) (m : ℤ) : w.valuation F (m : F) ≤ 1 := by
  have e : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by simp
  rw [e, valuation_of_algebraMap]; exact w.intValuation_le_one _
theorem loc_int (p : ℕ) (hp : p.Prime) (y : F)
    (hy : ∀ w : Pl F, (p : 𝓞 F) ∈ w.asIdeal → w.valuation F y ≤ 1) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ c : 𝓞 F, (d : F) * y = algebraMap (𝓞 F) F c := by
  obtain ⟨m, hm, c0, hc0⟩ := int_mul y
  have hfin : FiniteMultiplicity (p : ℤ) m :=
    Int.finiteMultiplicity_iff.2 ⟨by simp [hp.ne_one], hm⟩
  obtain ⟨d, hmd, hd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (p : ℤ) m = j at hmd
  refine ⟨d, hd, ?_⟩
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : (d : F) * y = algebraMap (𝓞 F) F c0 / (p : F) ^ j := by
    rw [eq_div_iff (pow_ne_zero _ hp0), ← hc0, hmd]; push_cast; ring
  rw [hu]
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F
    (algebraMap (𝓞 F) F c0 / (p : F) ^ j) (fun w => by
      by_cases hw : (p : 𝓞 F) ∈ w.asIdeal
      · rw [← hu, map_mul]; exact mul_le_one' (val_int w d) (hy w hw)
      · have hv : w.valuation F (p : F) = 1 := by
          have e : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
          rw [e, valuation_of_algebraMap, intValuation_eq_one_iff]; exact hw
        rw [map_div₀, map_pow, hv, one_pow, div_one, valuation_of_algebraMap]
        exact w.intValuation_le_one _)
  exact ⟨c, hc.symm⟩
end LocalIntegralityLemmas
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace WeightedShifting
namespace NormCongruenceModPrimePower
variable {F : Type} [Field F] [NumberField F]
theorem val_y (p : ℕ) (hp : p.Prime) (k : ℕ) (x : F) (w : Pl F)
    (h : ‖algebraMap F (Fv F w) x - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (k * Module.finrank ℚ F)) :
    w.valuation F ((x - 1) / (p : F) ^ k) ≤ 1 := by
  rw [← map_one (algebraMap F (Fv F w)), ← map_sub] at h
  have h1 := ResidueNormValuation.val_le_of_norm w (x - 1) _ h
  have h2 := ResidueNormValuation.val_p_ge w p hp
  have e : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  have hP : 0 < w.valuation F ((p : F) ^ k) := by
    rw [map_pow, e, valuation_of_algebraMap]
    exact pow_pos (zero_lt_iff.2 (w.intValuation_ne_zero _ (by exact_mod_cast hp.ne_zero))) _
  rw [map_div₀, div_le_one₀ hP]
  refine h1.trans ?_
  have e2 : WithZero.exp (-(((k * Module.finrank ℚ F : ℕ)) : ℤ)) =
      (WithZero.exp (-(Module.finrank ℚ F : ℤ))) ^ k := by
    rw [← WithZero.exp_nsmul]; congr 1; push_cast; ring
  rw [map_pow, e, valuation_of_algebraMap, e2]
  exact pow_le_pow_left₀ zero_le h2 k
theorem gen (p : ℕ) (hp : p.Prime) (k : ℕ) (x : F)
    (h : ∀ w : Pl F, (p : 𝓞 F) ∈ w.asIdeal →
      ‖algebraMap F (Fv F w) x - 1‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (k * Module.finrank ℚ F)) :
    ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ^ k ∣ a - b ∧ Algebra.norm ℚ x = a / b := by
  obtain ⟨d, hd, c, hc⟩ := LocalIntegralityLemmas.loc_int p hp ((x - 1) / (p : F) ^ k)
    (fun w _ => val_y p hp k x w (h w ‹_›))
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨Algebra.norm ℤ ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c), d ^ Module.finrank ℚ F,
    fun hh => hd (hpz.dvd_of_dvd_pow hh), ?_, ?_⟩
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub (d ^ Module.finrank ℚ F)
      (Algebra.norm ℤ ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c)) (p ^ k)).1
      (by rw [NormCongruence.norm_cong]; push_cast; rfl)
    exact_mod_cast this
  · have hx : algebraMap (𝓞 F) F ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c) = algebraMap ℚ F d * x := by
      rw [map_add, map_mul, map_pow, map_intCast, map_natCast, ← hc, map_intCast]
      field_simp; ring
    rw [Algebra.coe_norm_int,
      show (((d : 𝓞 F) + (p : 𝓞 F) ^ k * c : 𝓞 F) : F) = algebraMap (𝓞 F) F ((d : 𝓞 F) + (p : 𝓞 F) ^ k * c) from rfl, hx, map_mul, Algebra.norm_algebraMap]
    have : ((d : ℚ) ^ Module.finrank ℚ F) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd0)
    push_cast; field_simp
end NormCongruenceModPrimePower
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace NormCongruenceProof
theorem normCg_holds : NormCharacterStatements.NormCg := by
  intro F _ p hp k x _ h
  exact NormCongruenceModPrimePower.gen p hp.out k x (fun w hw => h w hw)
end NormCongruenceProof
end WeightedShifting
end
end
