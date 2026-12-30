import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.Part01
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace SatakeValueAtFirstHecke
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem absNorm_conjugatePlace₄ (w : Pl F) : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := by
  show Ideal.absNorm (AutomorphyLiftingStatement.conjPlace F w).asIdeal = _
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj F).toRingEquiv ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj F).surjective _).symm

theorem normUnit_conjugatePlace (w : Pl F) : qu p (cP w) = qu p w := by
  unfold qu; simp only [absNorm_conjugatePlace₄]

theorem qE_conjPlace (E : Cf p) (w : Pl F) (n : ℤ) : SatakeCoefficientField.qE E (cP w) n = SatakeCoefficientField.qE E w n := by
  apply Subtype.ext
  show ((((qu p (cP w) ^ n : (Ol p)ˣ)) : Ol p) : Ql p) = ((((qu p w ^ n : (Ol p)ˣ)) : Ol p) : Ql p)
  rw [normUnit_conjugatePlace]

theorem qE_add_eq_mul (E : Cf p) (w : Pl F) (a b : ℤ) :
    SatakeCoefficientField.qE E w (a + b) = SatakeCoefficientField.qE E w a * SatakeCoefficientField.qE E w b := by
  apply Subtype.ext
  show ((((qu p w ^ (a + b) : (Ol p)ˣ)) : Ol p) : Ql p) =
    ((((qu p w ^ a : (Ol p)ˣ)) : Ol p) : Ql p) * ((((qu p w ^ b : (Ol p)ˣ)) : Ol p) : Ql p)
  rw [zpow_add, Units.val_mul]; rfl

theorem normPower_zero (E : Cf p) (w : Pl F) : SatakeCoefficientField.qE E w 0 = 1 := by
  apply Subtype.ext
  show ((((qu p w ^ (0 : ℤ) : (Ol p)ˣ)) : Ol p) : Ql p) = 1
  simp

theorem pow_eq {E E' : Cf p} (hE : E ≤ E') (K : ℕ) (w : Pl F) (u : (FramedDeformation.Trc E' K)ˣ)
    (hu : (u : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (NormFunctor.incO hE (SatakeCoefficientField.qE E w 1))) (n : ℤ) :
    ((u ^ n : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (NormFunctor.incO hE (SatakeCoefficientField.qE E w n)) := by
  have hinv : ((u⁻¹ : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (NormFunctor.incO hE (SatakeCoefficientField.qE E w (-1))) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hu, ← map_mul, ← map_mul, ← qE_add_eq_mul, show (1 : ℤ) + -1 = 0 by norm_num, normPower_zero, map_one, map_one]
  induction n using Int.induction_on with
  | zero => simp [normPower_zero]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, hu, ← map_mul, ← map_mul, ← qE_add_eq_mul]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← map_mul, ← map_mul, ← qE_add_eq_mul, sub_eq_add_neg]

theorem satakeValue_one (E : Cf p) (m : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w)
    (h1 : 1 < 2 * m + 1) :
    SatakeCoefficientField.sE E m S j ((⟨w, hw.1, hw.2⟩, ⟨1, h1⟩) : UnitaryTraceFormula.Ix (2 * m) S) =
      C (SatakeCoefficientField.qE E w (((1 * (m - 0) : ℕ)) : ℤ)) * SatakeCoefficientField.tvE E m S j w 1 true *
          SatakeCoefficientField.tvE E m S j (cP w) 0 false +
        C (SatakeCoefficientField.qE E w (((0 * (m - 1) : ℕ)) : ℤ)) * SatakeCoefficientField.tvE E m S j w 0 true *
          SatakeCoefficientField.tvE E m S j (cP w) 1 false := by
  have hm : 1 ≤ m := by omega
  unfold SatakeCoefficientField.sE
  rw [Finset.sum_eq_add_of_mem 1 0 (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) (by norm_num)]
  · congr 1
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
      · rw [if_pos (by rfl)]
      · intro b _ hb; rw [if_neg]; show ¬ 1 + b = 1; omega
    · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega))]
      · rw [if_pos (by rfl)]
      · intro b _ hb; rw [if_neg]; show ¬ 0 + b = 1; omega
  · intro c _ hc
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; show ¬ c + b = 1; omega

theorem main : NRCRjSt.SatOne := by
  intro p _ m F _ _ χ S K E E' hE j κ x w hw P φ h1 hS hχ hκ hx hcw hov hfr
  have hm : 1 ≤ m := by omega
  have hp : (p : 𝓞 F) ∉ w.asIdeal := fun h => hw.1 (hS.2 h)
  have hχw := hχ.frob w P φ hp hov hfr
  obtain ⟨o₂, hk2, ho2⟩ := hκ φ⁻¹
  obtain ⟨o₁, -, ho1⟩ := hκ φ
  have hN : sQ χ φ⁻¹ = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) := by
    unfold sQ; rw [hχw]; simp
  have hprod : sQ χ φ * sQ χ φ⁻¹ = 1 := by
    unfold sQ
    rw [← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; simp
  have hunit : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
    refine IsUnit.of_mul_eq_one (integersInclusion E' o₁) (Subtype.ext ?_)
    show ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) * (o₁ : Ql p) = 1
    rw [ho1, ← hN, mul_comm, hprod]
  have hqu : ((qu p w : Ol p) : Ql p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) := by
    unfold qu; rw [dif_pos hunit, IsUnit.unit_spec]; simp
  have hu : ((κ φ⁻¹ : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K (NormFunctor.incO hE (SatakeCoefficientField.qE E w 1)) := by
    rw [hk2]; congr 1; apply Subtype.ext
    show (o₂ : Ql p) = ((((qu p w ^ (1 : ℤ) : (Ol p)ˣ)) : Ol p) : Ql p)
    rw [ho2, hN, zpow_one, hqu]
  have hcc : cP (cP w) ≠ cP w := fun h => hw.2 (by rw [← h, UnitaryLift.conjPlace_conjPlace₆])
  rw [satakeValue_one E m S j w hw h1, pow_eq hE K w _ hu, pow_eq hE K w _ hu]
  have ht1 : SatakeCoefficientField.tvE E m S j w 1 true = C (SatakeCoefficientField.qE E w (j * ((1 : ℕ) : ℤ))) *
      X ((⟨w, hw.1, hw.2⟩, ⟨1, by omega⟩, true) : IxG m S) := by
    unfold SatakeCoefficientField.tvE; rw [if_neg one_ne_zero, dif_pos ⟨hw.1, hw.2, hm⟩]; rfl
  have ht2 : SatakeCoefficientField.tvE E m S j (cP w) 1 false = C (SatakeCoefficientField.qE E (cP w) (-(j * ((1 : ℕ) : ℤ)))) *
      X ((⟨cP w, hcw, hcc⟩, ⟨1, by omega⟩, false) : IxG m S) := by
    unfold SatakeCoefficientField.tvE; rw [if_neg one_ne_zero, dif_pos ⟨hcw, hcc, hm⟩]; rfl
  have hx1 : xv x w true 1 = x (X ((⟨w, hw.1, hw.2⟩, ⟨1, by omega⟩, true) : IxG m S)) := by
    unfold xv; rw [if_neg one_ne_zero, dif_pos ⟨hw.1, hw.2, hm⟩]
  have hx2 : xv x (cP w) false 1 = x (X ((⟨cP w, hcw, hcc⟩, ⟨1, by omega⟩, false) : IxG m S)) := by
    unfold xv; rw [if_neg one_ne_zero, dif_pos ⟨hcw, hcc, hm⟩]
  have ht0 : ∀ (v : Pl F) (b : Bool), SatakeCoefficientField.tvE E m S j v 0 b = 1 := fun v b => by
    unfold SatakeCoefficientField.tvE; rw [if_pos rfl]
  rw [ht1, ht2, ht0, ht0, hx1, hx2, qE_conjPlace]
  have hx' : ∀ o, x (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o) := hx
  rw [show ((1 * (m - 0) : ℕ) : ℤ) = (m : ℤ) by simp, show ((0 * (m - 1) : ℕ) : ℤ) = 0 by simp, normPower_zero]
  simp only [map_add, map_mul, map_one, hx', Nat.cast_one, mul_one]
  rw [qE_add_eq_mul, map_mul, map_mul]
  ring

end SatakeValueAtFirstHecke
end AutomorphicCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace GenericPointHom

theorem isHom_gen {p N : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep N (Ol p)} (h : AutomorphyLiftingStatement.IsHom H r) :
    AutomorphyLiftingStatement.IsHom H (AutomorphyLiftingStatement.gen r) := by
  intro a ha b hb
  simp only [AutomorphyLiftingStatement.gen, h a ha b hb, map_mul]

end GenericPointHom

theorem fldPt_holds : NRCRjSt.FldPt := by
  intro p _ F _ _ ι E₀ N S J _ Y κ _ c
  have hrep : ∀ y, AutomorphicRepresentationsGL.IsRepQ (Gal F) (AutomorphyLiftingStatement.gen (Y y).r) := fun y =>
    ⟨GenericPointHom.isHom_gen (Y y).at'.1.1, (Y y).at'.1.2⟩
  choose E hfd hE using fun y => AutomorphicRepresentationsGL.LB.def_fld (hrep y)
  obtain ⟨Ec, hfc, hc⟩ := LarsenPink.fin_fld fun k => (c k : Ql p)
  have : ∀ y, FiniteDimensional ℚ_[p] (E y) := hfd
  refine ⟨(⨆ y, E y) ⊔ Ec, inferInstance, ?_, ?_⟩
  · intro y g hg
    rw [Matrix.trace]
    exact sum_mem fun i _ => (le_sup_left : (⨆ y, E y) ≤ _) ((le_iSup E y) (hE y g hg i i))
  · intro k
    exact (le_sup_right : Ec ≤ _) (hc k)

end AutomorphicCohomology

end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Topology
noncomputable section
namespace AutomorphicCohomology
namespace FrobeniusSetDensity

theorem sub_gal (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F)) :
    NRCRjSt.DFr E₀ S ⊆ (Gal F : Set G) := by
  rintro d ⟨w, P, φ, -, -, -, -, -, -, hφ, rfl⟩
  exact (Gal F).inv_mem hφ.1

theorem gal_sub_closure (hF : WeightedShifting.FrobAp) (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F))
    (hB : UnitarySimilitudeShimura.Base F E₀) : (Gal F : Set G) ⊆ closure (NRCRjSt.DFr E₀ S) := by
  intro g hg
  rw [mem_closure_iff_nhds]
  intro U hU
  have h1 : (fun x : G => g * x) ⁻¹' U ∈ 𝓝 (1 : G) := by
    refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa using hU
  obtain ⟨M, hM, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  obtain ⟨w, P, φ, a1, a2, a3, a4, a5, a6, a7, hmem⟩ := hF F E₀ M S g hB hM hg
  have h2 : (φ * g)⁻¹ ∈ M.fixingSubgroup := M.fixingSubgroup.inv_mem hmem
  have h3 : g * (φ * g)⁻¹ ∈ U := hsub h2
  refine ⟨φ⁻¹, ?_, w, P, φ, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  simpa [mul_inv_rev] using h3

end FrobeniusSetDensity

theorem denseD_holds : NRCRjSt.DenseD := fun hF F _ _ E₀ S hB =>
  ⟨FrobeniusSetDensity.sub_gal F E₀ S, FrobeniusSetDensity.gal_sub_closure hF F E₀ S hB⟩

end AutomorphicCohomology

end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace ContinuousFunctionCongruence

theorem near {p : ℕ} [Fact p.Prime] {F : Fld} {J : Type} [Fintype J] (f : J → G → Ol p) (N : ℕ)
    (hf : ∀ y, ContinuousOn (fun g => (f y g : Ql p)) (Gal F)) (g : G) (hg : g ∈ Gal F) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ k ∈ Gal M, g * k ∈ Gal F → ∀ y, Cg p N (f y (g * k)) (f y g) := by
  have hpos : (0 : ℝ) < ‖(p : Ql p)‖ ^ N :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) N
  have h1 : ∀ᶠ h in nhdsWithin g (Gal F : Set G), ∀ y, Cg p N (f y h) (f y g) := by
    rw [Filter.eventually_all]
    intro y
    filter_upwards [(hf y g hg) (Metric.closedBall_mem_nhds _ hpos)] with h hh
    simpa [Metric.mem_closedBall, dist_eq_norm, Cg] using hh
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have h2 : (fun k => g * k) ⁻¹' u ∈ nhds (1 : G) := by
    apply (continuous_const_mul g).continuousAt.preimage_mem_nhds
    simpa using hu
  obtain ⟨M, hM, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h2
  exact ⟨M, hM, fun k hk hgk y => hsub ⟨hs hk, hgk⟩ y⟩

end ContinuousFunctionCongruence

theorem tauR_holds : NRCRjSt.TauR := by
  intro p _ m F _ _ E₀ χ S K E' j ρ ρ₂ κ J _ f τ N hFA hB hχ hT hf hτ hD g hg
  obtain ⟨M0, hM0, h0⟩ := ContinuousFunctionCongruence.near f N hf g hg
  obtain ⟨M1, hM1, h1⟩ := hT.h1.2.2
  obtain ⟨M2, hM2, h2⟩ := hT.h2.2.2
  obtain ⟨M3, hM3, h3⟩ := hχ.lc K
  have := hM0; have := hM1; have := hM2; have := hM3
  have hM : FiniteDimensional ℚ (F ⊔ M0 ⊔ M1 ⊔ M2 ⊔ M3 : Fld) := inferInstance
  obtain ⟨w, P, φ, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hφ⟩ := hFA F E₀ _ S g hB hM hg
  have hkM : (φ * g)⁻¹ ∈ Gal (F ⊔ M0 ⊔ M1 ⊔ M2 ⊔ M3) := (Gal _).inv_mem hφ
  have gal_le : ∀ L : Fld, L ≤ F ⊔ M0 ⊔ M1 ⊔ M2 ⊔ M3 → (φ * g)⁻¹ ∈ Gal L :=
    fun L hL => IntermediateField.fixingSubgroup_antitone hL hkM
  have hkF := gal_le F (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have hk0 := gal_le M0 (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have hk1 := gal_le M1 (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hk2 := gal_le M2 (le_sup_right.trans le_sup_left)
  have hk3 := gal_le M3 le_sup_right
  have hd : g * (φ * g)⁻¹ = φ⁻¹ := by rw [mul_inv_rev, mul_inv_cancel_left]
  have hdF : g * (φ * g)⁻¹ ∈ Gal F := mul_mem hg hkF
  have hDd : g * (φ * g)⁻¹ ∈ NRCRjSt.DFr E₀ S := ⟨w, P, φ, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hd⟩
  have e1 : τ g = τ (g * (φ * g)⁻¹) :=
    hτ g hg _ hdF (fun y => CongruenceTwistCharacter.cg_symm (h0 _ hk0 hdF y))
  have e2 : ρ (g * (φ * g)⁻¹) = ρ g := by rw [hT.h1.1 g hg _ hkF, h1 _ hkF hk1, mul_one]
  have e3 : ρ₂ (g * (φ * g)⁻¹) = ρ₂ g := by rw [hT.h2.1 g hg _ hkF, h2 _ hkF hk2, mul_one]
  have e4 : κ (g * (φ * g)⁻¹) = κ g := by
    obtain ⟨o, ho, ho'⟩ := hT.hk (g * (φ * g)⁻¹)
    obtain ⟨o', ho2, ho2'⟩ := hT.hk g
    ext
    rw [ho, ho2]
    apply CongruenceTwistCharacter.mkT_eq
    rw [ho', ho2', CongruenceTwistCharacter.sQ_mul]
    simpa using CongruenceTwistCharacter.cg_mul_left (h3 _ hk3) (CongruenceTwistCharacter.sQ_norm χ g)
  rw [e1, hD _ hDd, e2, e3, e4]

end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology

theorem satOne_holds : NRCRjSt.SatOne := SatakeValueAtFirstHecke.main

end AutomorphicCohomology

end
