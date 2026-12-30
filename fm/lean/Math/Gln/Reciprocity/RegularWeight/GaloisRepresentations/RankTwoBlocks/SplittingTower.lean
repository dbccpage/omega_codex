import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.GluingWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
section

noncomputable section
namespace DeRhamReciprocity
namespace SplittingTower
open WeightFamilyOverP

theorem seedF_of_rest (h1 : CMTypeCharacterWeights) (h2 : AbsCongP) (h3 : WeightsOverPGlue) (h4 : UPureUpP) : SeedF :=
  BaseCaseWeightStep.seedF_of ⟨SymmetricParallelWeights.parallelSymmetricWeightsExist_holds, h1, h2, TwistPolarisedPure.twBig, TwistPolarisedPure.twPol, TwistPolarisedPure.twPure h4, TwistPolarisedPure.twAbs,
    TwistPotentiallyCrystalline.weightsOfTwist_holds, h3⟩

end SplittingTower

theorem SeedF.x_holds : SeedF :=
  SplittingTower.seedF_of_rest WeightFamilyOverP.WeightFamilyAssembly.all_three.1 WeightFamilyOverP.WeightFamilyAssembly.all_three.2.1
    WeightFamilyOverP.WeightFamilyAssembly.all_three.2.2 PurityBaseChange.upure_up

theorem seedF_holds : SeedF := SeedF.x_holds

end DeRhamReciprocity

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.IrreducibleOfAdjoint
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
variable {p : ℕ} [Fact p.Prime]

def wV (V : Submodule (Ql p) (Fin 2 → Ql p)) : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p)) where
  carrier := {X | X.trace = 0 ∧ ∀ u, X *ᵥ u ∈ V}
  add_mem' := by
    intro X Y hX hY
    refine ⟨by rw [Matrix.trace_add, hX.1, hY.1, add_zero], fun u => ?_⟩
    rw [Matrix.add_mulVec]
    exact V.add_mem (hX.2 u) (hY.2 u)
  zero_mem' := ⟨by simp, fun u => by simp⟩
  smul_mem' := by
    intro c X hX
    refine ⟨by rw [Matrix.trace_smul, hX.1, smul_zero], fun u => ?_⟩
    rw [Matrix.smul_mulVec c X u]
    exact V.smul_mem c (hX.2 u)

theorem irr_of_adIrr {S : Subgroup G} {r : Rep 2 (Ql p)} (h : AdIrr S r) : Irr S r := by
  intro V hV
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h0, htop⟩ := hne
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have key := h (wV V) (fun X hX => hX.1) (fun g hg X hX => by
    refine ⟨?_, fun u => ?_⟩
    · rw [Matrix.trace_mul_cycle, (r g).inv_mul, one_mul]
      exact hX.1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hV g hg _ (hX.2 _))
  rcases key with hW | hW
  · let X₀ : Matrix (Fin 2) (Fin 2) (Ql p) := !![v 0 * -v 1, v 0 * v 0; v 1 * -v 1, v 1 * v 0]
    have hX : X₀ ∈ wV V := by
      refine ⟨?_, fun u => ?_⟩
      · simp [X₀, Matrix.trace_fin_two]
        ring
      · have : X₀ *ᵥ u = (-(v 1) * u 0 + v 0 * u 1) • v := by
          ext i
          fin_cases i <;> simp [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        rw [this]
        exact V.smul_mem _ hvV
    rw [hW] at hX
    have hz : X₀ = 0 := (Submodule.mem_bot _).1 hX
    apply hv0
    ext i
    fin_cases i
    · have := congrFun (congrFun hz 0) 1
      simp [X₀] at this
      simpa using this
    · have := congrFun (congrFun hz 1) 0
      simp [X₀] at this
      simpa using this
  · let D : Matrix (Fin 2) (Fin 2) (Ql p) := !![1, 0; 0, -1]
    have hD : D ∈ wV V := hW D (by simp [D, Matrix.trace_fin_two])
    apply htop
    rw [eq_top_iff]
    intro x _
    have : x = D *ᵥ (D *ᵥ x) := by
      ext i
      fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
    exact hD.2 _

end DeRhamReciprocity.F.IrreducibleOfAdjoint
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.GaloisOverTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.FieldAndWeightBounds

variable {p n : ℕ} [Fact p.Prime] {K L M X : Fld}

theorem galOver_up (hM : GalOver K M) (hl : K ≤ L) : GalOver L (M ⊔ L) := by
  refine ⟨le_sup_right, fun g hg h hh => mem_Gal_sup.2 ⟨hM.2 g (Gal_anti hl hg) h (mem_Gal_sup.1 hh).1, ?_⟩⟩
  exact mul_mem (mul_mem hg (mem_Gal_sup.1 hh).2) (inv_mem hg)

theorem galOver_cm (hL : Fd L) : GalOver (kp L) L := by
  refine ⟨hL.1.le, fun g hg h hh => ?_⟩
  by_cases hgL : g ∈ Gal L
  · exact mul_mem (mul_mem hgL hh) (inv_mem hgL)
  · have h1 : g * h ∉ Gal L := fun hx => hgL (by simpa using mul_mem hx (inv_mem hh))
    have h2 : g⁻¹ ∉ Gal L := fun hx => hgL (by simpa using inv_mem hx)
    exact hL.1.two (g * h) (mul_mem hg (Gal_anti hL.1.le hh)) g⁻¹ (inv_mem hg) h1 h2

theorem galOver_realSubfield_sup₃ (hM : GalOver (kp K) M) (hL : Fd L) (hKL : K ≤ L) : GalOver (kp L) (M ⊔ L) := by
  refine ⟨hL.1.le.trans le_sup_right, fun g hg h hh => mem_Gal_sup.2 ⟨?_, ?_⟩⟩
  · exact hM.2 g (Gal_anti (inf_le_inf_right _ hKL : kp K ≤ kp L) hg) h (mem_Gal_sup.1 hh).1
  · exact (galOver_cm hL).2 g hg h (mem_Gal_sup.1 hh).2

theorem loc_mono {P : Ideal Zb} (h : K ≤ L) : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc K P := inf_le_inf_left _ (Gal_anti h)

theorem reps_up {I : Type} {σ₀ σ : I → G} (hl : K ≤ L) (hσ : ∀ i, σ i ∈ Gal L)
    (hc : ∀ i, (σ₀ i)⁻¹ * σ i ∈ Gal M) (h : ∀ g ∈ Gal K, ∃! i, (σ₀ i)⁻¹ * g ∈ Gal M) :
    ∀ g ∈ Gal L, ∃! i, (σ i)⁻¹ * g ∈ Gal (M ⊔ L) := by
  intro g hg
  obtain ⟨i, hi, hu⟩ := h g (Gal_anti hl hg)
  refine ⟨i, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem (hσ i)) hg⟩, fun j hj => hu j ?_⟩
  · have := mul_mem (inv_mem (hc i)) hi
    simpa [mul_assoc] using this
  · have := mul_mem (hc j) (mem_Gal_sup.1 hj).1
    simpa [mul_assoc] using this

theorem irrH_of_image_subset {r : Rep n (Ol p)} (h : IsIrreducibleOnCyclotomicTower K r) (hm : ∀ g ∈ CyclotomicTowerGalois p K, ∃ h ∈ CyclotomicTowerGalois p L, r h = r g) : IsIrreducibleOnCyclotomicTower L r := by
  unfold IsIrreducibleOnCyclotomicTower Spans at h ⊢
  rw [eq_top_iff, ← h]
  apply Submodule.span_mono
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h', hh, e⟩ := hm g hg
  exact ⟨h', hh, by simp only [gen, e]⟩

end DeRhamReciprocity.F.GaloisOverTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.ConditionAtP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.FieldAndWeightBounds

theorem atP (hFl : PolarisedDeformation.K.Fl) (p : ℕ) [Fact p.Prime] {K₀ X Nf : Fld} (hK : Fd K₀) (hX : IsAvoidField K₀ X)
    (hN : FiniteDimensional ℚ Nf) (hNml : IsGaloisOverRat₂ Nf) :
    ∃ L', FieldTower₃ K₀ L' ∧ Fd L' ∧ LinearlyDisjointFromGalois K₀ L' X ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L' P ∧ AutomorphyLiftingStatement.loc L' P ≤ Gal Nf := by
  have hF : FiniteDimensional ℚ (kp K₀) := hK.1.tr.1
  obtain ⟨T, -, hT, -, hout⟩ := hFl.2.2.1 {P | P.IsMaximal ∧ (p : Zb) ∈ P} (kp K₀) {p} ∅ hF
    (fun P hP => ⟨hP.1, fun h => h p (Finset.mem_singleton_self p) (Fact.out) hP.2⟩)
    ⟨fun P hP => by simp at hP, fun P hP => by simp at hP⟩ (fun P hP => by simp at hP)
  obtain ⟨L', hTw, hFd, -, hD, hS⟩ := hFl.1 K₀ X T (fun _ => Nf) hK hX.fin hX.gal hT
    (fun P _ => ⟨hN, fun g _ h hh => hNml g h (Subgroup.mem_inf.1 hh).2⟩)
  refine ⟨L', hTw, hFd, hD, fun P hP hp => ?_⟩
  have ho := hout P ⟨hP, hp⟩
  unfold GreenbergWilesCohomology.Out at ho
  simp only [not_forall, not_not] at ho
  obtain ⟨P', hP', g, hg, rfl⟩ := ho
  refine ⟨(hS P' hP' g hg).1, fun y hy => ?_⟩
  have h1 := ((hS P' hP' g hg).2 (g⁻¹ * y * g)).1 (by simpa [mul_assoc] using hy)
  have h2 := hNml g _ (Subgroup.mem_inf.1 h1).2
  simpa [mul_assoc] using h2

end DeRhamReciprocity.F.ConditionAtP
end
end
