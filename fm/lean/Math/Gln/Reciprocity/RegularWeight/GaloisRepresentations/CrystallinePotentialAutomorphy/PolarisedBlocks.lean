import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.SplittingTower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.GluingWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace PolarisedBlock
variable {p : ℕ} [Fact p.Prime]

theorem irr_of_big {M : Fld} {Y : Rep 2 (Ol p)} (h : HasBigAdjointImage M Y) : Irr (Gal M) (gen Y) := by
  obtain ⟨_, N, hMN, _, hA, _⟩ := h
  have hle : Gal N ≤ Gal M := IntermediateField.fixingSubgroup_antitone hMN
  exact fun V hV => DeRhamReciprocity.F.IrreducibleOfAdjoint.irr_of_adIrr hA V fun h hh => hV h (hle hh)

theorem automorphicBlock_of_automorphic_two {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep 2 (Ol p)}
    {π : Cusp K (Fin 2)} (h : Aut K ι e μ r π) : IsAttachedToUnitaryCuspForm False K ι e μ r π :=
  ⟨h.conjSelfDual₂.1, fun f => f.elim, h.att, h.reg, h.inf⟩

theorem hf_two : AutomorphyLifting.E.hf 2 = 1 := by norm_num

end PolarisedBlock
open PolarisedBlock

theorem polarisedBlocks_holds : RankTwoBlockInclusionAndAscent := by
  intro crystallineExactWeights₂ sphericalLocalCompatibility₃ trn jd0 jd1 relt jordanTypeFirst p _ ι M _ U a b Y π hM
  have fM : FiniteDimensional ℚ M := hM.1.fd
  constructor
  · intro B₀ hU hB
    have rY : IsRep (Gal M) Y := hB.aut.att.1
    have hIrr : Irr (Gal M) (gen Y) := irr_of_big hB.big
    have sph : IsSphericalOverP p π := fun P hP hp => hB.sph P hP fun hPU => hU P hPU hp
    have aut2 : Aut M ι (AutomorphyLifting.E.hf 2) (fun _ => {a, b}) Y π := by rw [hf_two]; exact hB.aut
    refine ⟨automorphicBlock_of_automorphic_two hB.aut, hB.big, fun P hP hp => ⟨fun hN => ?_, fun hPU => hB.nz P hPU⟩, sph,
      fun P hP hp => hB.pure P hP hp, fun P hP hp => ?_⟩
    · by_contra hPU
      have hu := ((sphericalLocalCompatibility₃ p 2 ι M 1 (fun _ => {a, b}) Y π (by norm_num) hM hB.aut hIrr P hP hp).1
        (by norm_num) (hB.sph _ hP hPU)).1
      obtain ⟨h, hh, hne⟩ := hN ⊥ inferInstance
      exact hne (hu h hh.1)
    · obtain ⟨c, d⟩ := crystallineExactWeights₂ p 2 ι M _ Y π rfl hM aut2 hB.big sph P hP hp
      exact ⟨⟨M, le_rfl, fM, c⟩, d⟩
  · intro h M' _ hM' le
    have fM' : FiniteDimensional ℚ M' := hM'.1.fd
    have rY : IsRep (Gal M) Y := h.aut.att.1
    have big' : HasBigAdjointImage M' Y := ((jd1 jd0 p 2 2 M Y Y fM rY rY h.big).2.2.2 M' le fM').2
    obtain ⟨π', aut', sph'⟩ := (trn p ι M hM).1 2 M' 1 _ Y π (by norm_num) hM' le h.aut (irr_of_big big')
    have pc := (relt p 2 M Y Y _ hM rY rY h.pcr h.pcr fun _ _ _ _ _ => Relation.ReflTransGen.refl).1 M' le hM'
    refine ⟨π', ⟨aut', big', fun P hP hp => ?_, fun P hP hp => sph' P hP (h.sph P hP hp),
      fun P hP hp => DeRhamReciprocity.F.PurityUnderExtension.isPureOfWeightAt_restrict hP hp rY (h.pure P hP hp), pc.1⟩⟩
    rw [← h.nz P hP hp]
    exact ⟨fun x => DeRhamReciprocity.F.PowerDegreeMonodromyUp.nz_up x, fun x => DeRhamReciprocity.F.PowerDegreeMonodromyUp.nz_up x⟩

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.SeedBreakStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def SdReg : Prop := SharedTransferHypotheses → BigAutomorphicHodgeTateRegular → ExistsCrystallineAlgebraicCharacter → TwX → SeparableCharpolyDetector → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L Y : Fld)
  [NumberField L] (m : ℕ) (e : ℤ) (ν ν' : HodgeTateWeightFamily p) (A : Rep m (Ol p)) (π : Cusp L (Fin m)), 1 < m → Fd K → ContainsTwoPRootsOfUnity p K →
  IsAvoidField K Y → Ext K L Y → IsInitialAutomorphicRep False L ι e ν A π → IsPotCrystallineWithWeights L ν' A → DworkFamily.IsRegularHodgeTate m ν'
def SdCalc : Prop := SharedTransferHypotheses → L1W → SeparableCharpolyDetector → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L Y : Fld)
  [NumberField L] (m : ℕ) (e : ℤ) (ν ν' : HodgeTateWeightFamily p) (A : Rep m (Ol p)) (π : Cusp L (Fin m)), 1 < m → Fd K → ContainsTwoPRootsOfUnity p K →
  IsAvoidField K Y → Ext K L Y → IsInitialAutomorphicRep False L ι e ν A π → IsPotCrystallineWithWeights L ν' A → DworkFamily.IsRegularHodgeTate m ν' → ν' = ν
def LocalCrystallineClusterBreak : Prop := (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p) → PotentiallyCrystallineLaws → ∀ (p : ℕ) [Fact p.Prime]
  (N d m : ℕ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep N (Ol p)) (A : Rep m (Ol p)) (ν ν' : HodgeTateWeightFamily p) (b : (Qb →+* Ql p) → ℤ) (C : ℤ), SplitFieldPair p L M σ B₀ → 1 < Fintype.card I →
    0 < d → 0 < m → IsRep (Gal M) Z → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → IsRep (Gal L) A →
    IsPotCrystallineWithWeights M (fun j => (ν j).map (· + b j)) Z → IsPotCrystallineWithWeights L ν' A → Sgn σ b →
    (∀ j, (multisetSumset (inducedWeights σ (fun j => (ν j).map (· + b j)) j) (ν' j)).Nodup) →
    (∀ j, ∀ x ∈ ν j, |x| ≤ C) → (∀ j, ∀ x ∈ ν' j, |x| ≤ C) →
    (∀ (j : Qb →+* Ql p) i i', i ≠ i' → 4 * C < |b (j.comp (σ i : Qb →+* Qb)) - b (j.comp (σ i' : Qb →+* Qb))|) →
    ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ (H : Subgroup (PadicHodge.Γ p)) (χ : Fin (N * m) → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (a : PadicHodge.Γ p → Fin (N * m) → ℤ)
      (c : Fin (N * m) → I) (i₀ : I) (γ₁ γ₂ : PadicHodge.Γ p), PhiModuleTheory.P.Chr H χ a ∧ (∀ γ, Function.Injective (a γ)) ∧
      PadicHodge.Rel (PadicHodge.localPullbackRep j (tn B A)) (PadicHodge.dgL χ) ∧ Function.Surjective c ∧
      ∀ x y, c x = i₀ → c y ≠ i₀ → a γ₁ x < a γ₁ y ∧ a γ₂ y < a γ₂ x

end DeRhamReciprocity.N.SeedBreakStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.ClusterNoBreak
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem not_break_of_opposite_order {n : ℕ} {J Γ' : Type} (a : Γ' → Fin n → ℤ) (c : Fin n → J) (i₀ : J) (γ₁ γ₂ : Γ')
    (hS : ∃ x, c x = i₀) (hT : ∃ y, c y ≠ i₀)
    (h : ∀ x y, c x = i₀ → c y ≠ i₀ → a γ₁ x < a γ₁ y ∧ a γ₂ y < a γ₂ x) :
    ∀ k, 0 < k → k < n → ¬ PhiModuleTheory.P.Brk a k := by
  rintro k hk hkn ⟨I, hI, hL⟩
  obtain ⟨x0, hx0'⟩ := hS
  obtain ⟨y0, hy0⟩ := hT
  have h1 : ∀ x y, c x = i₀ → c y ≠ i₀ → x ∉ I → y ∉ I := fun x y hx hy hxI hyI =>
    absurd (hL γ₁ y hyI x hxI) (not_lt.2 (h x y hx hy).1.le)
  have h2 : ∀ x y, c x = i₀ → c y ≠ i₀ → x ∈ I → y ∈ I := fun x y hx hy hxI => by
    by_contra hyI
    exact absurd (hL γ₂ x hxI y hyI) (not_lt.2 (h x y hx hy).2.le)
  by_cases hx0 : x0 ∈ I
  · have e : I = Finset.univ := by
      ext z
      simp only [Finset.mem_univ, iff_true]
      by_cases hz : c z = i₀
      · by_contra hzI
        exact h1 z y0 hz hy0 hzI (h2 x0 y0 hx0' hy0 hx0)
      · exact h2 x0 z hx0' hz hx0
    rw [e, Finset.card_univ, Fintype.card_fin] at hI
    omega
  · have e : I.card = 0 := by
      rw [Finset.card_eq_zero]
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hzI
      by_cases hz : c z = i₀
      · exact h1 x0 y0 hx0' hy0 hx0 (h2 z y0 hz hy0 hzI)
      · exact h1 x0 z hx0' hz hx0 hzI
    omega

theorem lattice {p : ℕ} [Fact p.Prime] (hR : PotentiallyCrystallineLaws) (N : ℕ) (K : Fld) (R S : Rep N (Ol p)) (μ : HodgeTateWeightFamily p) (hK : Fd K)
    (hRr : IsRep (Gal K) R) (hSr : IsRep (Gal K) S) (hμ : IsPotCrystallineWithWeights K μ R) (hI : Iso (Gal K) (gen R) (gen S))
    (hB : IsBreakFreeDiagonalisable R) : IsBreakFreeDiagonalisable S := by
  intro P j hP hp hj
  obtain ⟨H, χ, a, h1, h2, h3, h4⟩ := hB P j hP hp hj
  have hRP : IsConnectedOverP R R := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have hS : IsPotCrystallineWithWeights K μ S := ((hR p N K R R μ hK hRr hRr hμ hμ hRP).2.2 S S hSr hSr hI hI).1
  exact ⟨H, χ, a, h1, h2, h3,
    Relation.ReflTransGen.head (Or.inl (CrystallineTensorStep.step hS (CrystallineTensorStep.iso_symm hI) P j hP hp hj)) h4⟩

end DeRhamReciprocity.N.ClusterNoBreak
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.SeedBreakAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open SeedBreakStatements

theorem sdT_of (hR : SdReg) (hC : SdCalc) : SdT := by
  intro hT hL hRX hCX hTX hS hSd p _ ι K M Y m₀ κ e hK hMu hM hY
  obtain ⟨m, L, hL', π, A, ν, hm, hE, hA, hG, hAb⟩ := hSd p ι K M Y (m₀ + 1) κ e hK hMu hM hY
  obtain ⟨ν', hν', -⟩ := hA.pcr
  have hN := hR hT hRX hCX hTX hS p ι K L Y m (e m) ν ν' A π (by omega) hK hMu hY hE hA hν'
  have hq := hC hT hL hS p ι K L Y m (e m) ν ν' A π (by omega) hK hMu hY hE hA hν' hN
  subst hq
  exact ⟨m, L, hL', π, A, ν', by omega, hE, ⟨hA.aut, hA.sph, hA.pol, hA.big, hA.pure, ⟨ν', hν', fun _ => rfl⟩⟩, hG, hAb⟩

theorem noBreakOppositeClusters_of_localBreak (h : LocalCrystallineClusterBreak) : NoBreakOppositeClusters := by
  intro hLoc hRT p _
  refine ⟨?_, fun N K R S μ hK hR hS hμ hI hB => ClusterNoBreak.lattice hRT N K R S μ hK hR hS hμ hI hB⟩
  intro N d m L M I _ σ B₀ e Z B A ν ν' b C hF hI hd hm hZ hB hBr hA hZw hAw hSg hnd hC1 hC2 hgap P j hP hp hj
  obtain ⟨H, χ, a, c, i₀, γ₁, γ₂, h1, h2, h3, h4, h5⟩ := h hLoc hRT p N d m L M I σ B₀ e Z B A ν ν' b C hF hI hd hm
    hZ hB hBr hA hZw hAw hSg hnd hC1 hC2 hgap P j hP hp hj
  obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card hI i₀
  obtain ⟨y₁, hy₁⟩ := h4 i₁
  exact ⟨H, χ, a, h1, h2, ClusterNoBreak.not_break_of_opposite_order a c i₀ γ₁ γ₂ (h4 i₀) ⟨y₁, by rw [hy₁]; exact hi₁⟩ h5, h3⟩

end DeRhamReciprocity.N.SeedBreakAssembly
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.TwistedSeedStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def TwSeed : Prop := SharedTransferHypotheses → ExistsCrystallineAlgebraicCharacter → TwX → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L Y : Fld) [NumberField L]
  (m : ℕ) (e : ℤ) (ν : HodgeTateWeightFamily p) (A : Rep m (Ol p)) (π : Cusp L (Fin m)), 1 < m → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → Ext K L Y →
  IsInitialAutomorphicRep False L ι e ν A π →
  ∃ (L' : Fld) (_ : NumberField L') (θ : G → (Ol p)ˣ) (a : (Qb →+* Ql p) → ℤ) (π₁ : Cusp L' (Fin m)),
    L ≤ L' ∧ Fd L' ∧ Fd L ∧ IsRep (Gal L) A ∧ IsRep (Gal L') A ∧ IsRep (Gal L') (c1 θ) ∧ IsRep (Gal L') (TensorProductLifting.tw A θ) ∧
    IsPotCrystallineWithWeights L' (fun j => {a j}) (c1 θ) ∧ Aut L' ι (AutomorphyLifting.E.hf m) (fun j => (ν j).map (· + a j)) (TensorProductLifting.tw A θ) π₁ ∧
    IsSphericalOverP p π₁ ∧ IsSymmetricallyPolarised L' (AutomorphyLifting.E.hf m) (TensorProductLifting.tw A θ) ∧ HasBigAdjointImage L' (TensorProductLifting.tw A θ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPotentiallyUnramifiedPure ι L' P A
def SpanSelf : Prop := SeparableCharpolyDetector → SharedTransferHypotheses → ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (R : Rep m (Ol p)), 1 < m →
  FiniteDimensional ℚ K → IsRep (Gal K) R → HasBigAdjointImage K R → RegularElementsSpan₂ K R R
def GenericOfPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (m : ℕ) (K : Fld) (P : Ideal Zb) (R : Rep m (Ol p)),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P → IsRep (Gal K) R → IsPotentiallyUnramifiedPure ι K P R → IsPotentiallyGenericAt K P R
def HodgeTateWeightsUnique : Prop := ∀ (p m : ℕ) [Fact p.Prime] (K : Fld) (R : Rep m (Ol p)) (μ μ' : HodgeTateWeightFamily p), Fd K →
  IsPotCrystallineWithWeights K μ R → IsPotCrystallineWithWeights K μ' R → μ = μ'

end DeRhamReciprocity.N.TwistedSeedStatements
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.GenericTwistedSeed
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open TwistedSeedStatements
variable {p m : ℕ} [Fact p.Prime]

theorem isPotentiallyGenericAt_twist {K : Fld} {P : Ideal Zb} {A : Rep m (Ol p)} (θ : G → (Ol p)ˣ) (h : IsPotentiallyGenericAt K P A) :
    IsPotentiallyGenericAt K P (TensorProductLifting.tw A θ) := by
  intro N T hN hT
  refine h N T hN fun g hg => ?_
  have e := hT g hg
  have h1 : (gen (TensorProductLifting.tw A θ) g).val = algebraMap (Ol p) (Ql p) (θ g : Ol p) • (gen A g).val :=
    TwistPolarisedPure.map_tw_val (algebraMap (Ol p) (Ql p)) A θ g
  have hc : algebraMap (Ol p) (Ql p) (θ g : Ol p) * algebraMap (Ol p) (Ql p) ((θ g)⁻¹ : (Ol p)ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_comm] at e
  exact smul_right_injective _ (left_ne_zero_of_mul_eq_one hc) e


theorem twSeed : TwSeed := by
  intro hTl hCX hTX p _ ι K L Y _ m e ν A π hm hK hMu hY hE hA
  have hFdL : Fd L := hE.fd
  have hfL : FiniteDimensional ℚ L := WeightFamilyOverP.fd_fin hFdL
  obtain ⟨a, ha⟩ := WeightFamilyOverP.CMTypeCharacterWeights.x_holds p L (AutomorphyLifting.E.hf m - e) hFdL
  obtain ⟨Y', hY', -⟩ := hTl.avoidFieldsTransfer.1 L L hFdL hfL
  obtain ⟨L', _, θ, χ, hTw, hFd', hDj, hAχ, hSχ, hPχ, hcr⟩ := hCX p ι L Y' (AutomorphyLifting.E.hf m - e) a hFdL hY' ha
  have hLL : L ≤ L' := hTl.avoidFieldsTransfer.2.2.2.1 L L' Y' (hTl.avoidFieldsTransfer.2.2.1 L L' Y' hFdL hTw hDj)
  have hf' : FiniteDimensional ℚ L' := WeightFamilyOverP.fd_fin hFd'
  obtain ⟨π', hA'⟩ := (hTl.upL hTl.frattiniAvoidField₂ hTl.bc hTl.jd0 hTl.jd1 hTl.spanT hTl.relT p m ι L e ν A π (by omega)
    hFdL).2 False hA L' hFd' hLL
  have hArL : IsRep (Gal L) A := hA.aut.att.1
  have hAr : IsRep (Gal L') A := hA'.aut.att.1
  have hθr : IsRep (Gal L') (c1 θ) := hAχ.att.1
  have hJ := hTl.jd1 hTl.jd0 p m m L A A hfL hArL hArL hA.big
  have hIrr : Irr (Gal L') (gen A) := hJ.2.1 L' hLL hf'
  obtain ⟨π₁, hA1, hS1⟩ := hTX p m ι L' e (AutomorphyLifting.E.hf m - e) ν a A θ π' χ (by omega) hFd' hA'.aut hAχ hIrr
  have he : e + (AutomorphyLifting.E.hf m - e) = AutomorphyLifting.E.hf m := by ring
  rw [he] at hA1
  have hP := TwistPolarisedPure.twPol p m L' e (AutomorphyLifting.E.hf m - e) A θ hA'.pol hPχ
  rw [he] at hP
  exact ⟨L', inferInstance, θ, a, π₁, hLL, hFd', hFdL, hArL, hAr, hθr, hA1.att.1,
    fun P hP hp => ⟨WeightFamilyOverP.pcr_of_crystalline hf' (hcr P hP hp).1, (hcr P hP hp).2⟩, hA1,
    fun P hP hp => hS1 P hP (hA'.sph P hP hp) (hSχ P hP hp), hP,
    TwistPolarisedPure.twBig p m L' A θ (hJ.2.2.2 L' hLL hf').2, fun P hP hp => hA'.pure P hP hp⟩

end DeRhamReciprocity.N.GenericTwistedSeed
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.SeedRegularity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open SeedBreakStatements TwistedSeedStatements

theorem sdReg_of (hT : TwSeed) (hS : SpanSelf) (hG : GenericOfPure) (hU : HodgeTateWeightsUnique) : SdReg := by
  intro hTl hRX hCX hTX hSep p _ ι K L Y _ m e ν ν' A π hm hK hMu hY hE hA hν'
  obtain ⟨L', _, θ, a, π₁, hLL, hfd, hFdL, hArL, hAr, hθr, hA1r, hθw, hAut, hSph, hPol, hBig, hPure⟩ :=
    hT hTl hCX hTX p ι K L Y m e ν A π hm hK hMu hY hE hA
  have hf' : FiniteDimensional ℚ L' := WeightFamilyOverP.fd_fin hfd
  obtain ⟨ν₁, hν₁, hreg⟩ := hRX p m ι L' _ (TensorProductLifting.tw A θ) π₁ hm hfd hAut hSph hPol
    (hS hSep hTl p m L' (TensorProductLifting.tw A θ) hm hf' hA1r hBig)
    (fun P hP hp => GenericTwistedSeed.isPotentiallyGenericAt_twist θ (hG p ι m L' P A hf' hP hp hAr (hPure P hP hp)))
  have hRel : IsConnectedOverP A A := fun _ _ _ _ _ => Relation.ReflTransGen.refl
  have hν'L : IsPotCrystallineWithWeights L' ν' A := ((hTl.relT p m L A A ν' hFdL hArL hArL hν' hν' hRel).1 L' hLL hfd).1
  have htw := TwistPotentiallyCrystalline.weightsOfTwist_holds hTl.relT p m L' ν' a A θ hfd hAr hθr hν'L hθw
  have heq := hU p m L' (TensorProductLifting.tw A θ) ν₁ _ hfd hν₁ htw
  intro j
  have h1 := hreg j
  rw [heq] at h1
  exact ⟨Multiset.Nodup.of_map _ h1.1, by simpa using h1.2⟩

end DeRhamReciprocity.N.SeedRegularity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.HodgeTateWeightUniqueness
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open TwistedSeedStatements

theorem pcrUniq : HodgeTateWeightsUnique := by
  intro p m _ K R μ μ' _ h h'
  funext j
  obtain ⟨P, hP, hp, hj⟩ := (PadicHodge.trans p).ind j
  have a := ((h P hP hp).2.2 j hj).2
  have b := ((h' P hP hp).2.2 j hj).2
  ext i
  rw [a i, b i]

end DeRhamReciprocity.N.HodgeTateWeightUniqueness
end
end
