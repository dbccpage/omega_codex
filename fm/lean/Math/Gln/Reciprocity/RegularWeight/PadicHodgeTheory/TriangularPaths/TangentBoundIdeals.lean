import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.PeriodMatrixInvariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TangentDimensionCount
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.SmoothElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.DiagonalFrobeniusMonodromy
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.BoxIdealGenericTwist
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {k : Fld}

theorem pointIdeal_le_of_isQuot {S : Rep n (Ol p) → Prop} {I : Ideal R.R} (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal R.R) ρ) (q : LocalLiftingRing.IsQuot (loc k P) R ρ S I) :
    idS R ρ (loc k P) S ≤ I := fun r hr => by
  rw [← ((isRadical_iff_quotient_reduced _).2 q.red).radical, ← sInf_minimalPrimes, mem_sInf]
  refine fun 𝔮 m => by_contra fun c => ?_
  obtain ⟨x, a, b⟩ := (LocalLiftingRing.dens p E R fd).1 𝔮 m.1.1 (p_notMem q m) r c
  obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R x fd).2.2 n _ ρb ρ u).1
  exact b (mem_sInf.1 hr ⟨x, σ, hσ, (q.pts x σ hσ).1 (m.1.2.trans a), rfl⟩)

theorem generic_cyclotomic_twist {H : Subgroup (Γ p)} {σ τ : LRep p n} (c : ℤ)
    (e : ∀ g ∈ H, (σ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (τ g).val) (h : IsWeilDeligneGeneric H σ) : IsWeilDeligneGeneric H τ := by
  intro r N w Y hY hN
  refine h _ N (PhiModuleTheory.G.wdTwist p n H τ σ c r N e w) Y (fun g hg a b hd => ?_) hN
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm ((p : Qp p) ^ a), hY g hg a b hd, smul_comm]

theorem ht_tw (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {F : PadicCoeffField p} (τ : Γ p → GL (Fin n) (OE F)) (c : ℤ)
    {γ : Γ p} {M : Multiset ℤ} (h : HasHT H (toL τ) γ M) :
    HasHT H (toL (tw c τ)) γ (M.map (· + -c)) := fun i => by
  rw [(hL.twist n H (toL τ) (toL (tw c τ)) c fun g _ => toL_tw_val c τ g).2.2.2 γ i, ← h (i + c)]
  have e : i = (i + c) + -c := by ring
  conv_lhs => rw [e]
  exact Multiset.count_map_eq_count' _ _ (add_left_injective (-c)) _
end SemistableCompatibility.BoxIdealGenericTwist
end
section

open scoped Matrix
open IsLocalRing Ideal PadicHodge BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

namespace SemistableCompatibility.TangentBoundPointData
noncomputable section
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem ptData (hN : SemistableCompatibility.T.SemistableRepLaws p) (t : LocalLiftingRing.At p k P) (hj : Ind j P) {lo hi : ℤ} {J : Matrix (Fin n) (Fin n) ℤ}
    (z : FiniteExtensionPoint R) (bx : SemistableCompatibility.SemistableWeightBox.InBoxWithMonodromy z ρ j k P J lo hi) {σ : Rep n (Ol p)}
    (hσ : LocalLiftingRing.IsPt (loc k P) ρ (z.pt : R.R →+* Ql p) σ) (gen : GenAt k P σ) {M : LocalLiftingRing.HodgeTateWeightFamily p}
    (hM : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M) :
    IsHodgeTateLocal (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))) ∧
      IsWeilDeligneGeneric (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))) ∧
      ∀ γ : Γ p, HasHT (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))) γ
        ((M ((γ : Qp p →+* Qp p).comp j)).map (· + -lo)) := by
  have := t.1
  set τ₀ := psh z.x.toRingHom (rG j ρ)
  have htw := (local_admissibility_laws p).twist n (localGaloisComap j k P) (toL τ₀) (toL (tw lo τ₀)) lo fun g _ => toL_tw_val lo τ₀ g
  have sst : SSt (localGaloisComap j k P) (toL (tw lo τ₀)) := htw.2.1 bx.1.1
  have eqσ : ∀ g ∈ localGaloisComap j k P, toL τ₀ g = localPullbackRep j σ g := fun g hg => hσ _ hg
  refine ⟨(local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hN.dR _ _ _ sst), SemistableCompatibility.BoxIdealGenericTwist.generic_cyclotomic_twist (-lo) (fun g hg => ?_) (gen j hj),
    fun γ => SemistableCompatibility.BoxIdealGenericTwist.ht_tw (local_admissibility_laws p) τ₀ lo ?_⟩
  · rw [toL_tw_val, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      eqσ g hg]
  · have r := local_properties_restrict_iso (local_admissibility_laws p) (H := localGaloisComap j k P) (ρ := localPullbackRep j σ) (ρ' := toL τ₀) (isOpen_localGaloisSubgroup hj k) le_rfl
      (X := 1) (by simpa using eqσ)
    have h1 := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hM.2 j hj).1
    exact ((r.2.2.2.1 h1).2 γ _).1 (hM.ht hj γ)
end
end SemistableCompatibility.TangentBoundPointData
end
section

open scoped Matrix
open IsLocalRing Ideal PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility.DerivationDimensionBound
noncomputable section
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem derBound (hCr : SemistableCompatibility.SemistableCocycleSpace.SemistableCocycleDimBound p) (hC : SemistableCompatibility.T.LogCocycleLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hSq : SemistableCompatibility.T.SqP p)
    (hN : SemistableCompatibility.T.SemistableRepLaws p) (hCl : SemistableCompatibility.T.ClJ) (hReg : SemistableCompatibility.T.BoxReg)
    (S : PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ) (hj : Ind j P) {lo hi : ℤ} (hlh : lo ≤ hi) {I : Ideal R.R}
    (q : LocalLiftingRing.IsQuot (loc k P) R ρ (IsSemistableWeightsInRange n lo hi k P) I) (z : FiniteExtensionPoint R) (hz : I ≤ RingHom.ker z.x)
    {σ : Rep n (Ol p)} (hσ : LocalLiftingRing.IsPt (loc k P) ρ (z.pt : R.R →+* Ql p) σ) (gen : GenAt k P σ)
    {M : LocalLiftingRing.HodgeTateWeightFamily p} (hM : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M) :
    Module.Finite z.F (Der (xF z) (DerivationVanishingSet R I)) ∧ finrank z.F (Der (xF z) (DerivationVanishingSet R I)) ≤ PerfectRingCohomology.dm n k P M := by
  obtain ⟨t, fd, L, u⟩ := S
  have := t.1
  have := z.fd
  obtain ⟨J, hJ⟩ := hReg n
  have eqS : IsSemistableWeightsInRange n lo hi k P = IsSemistableInRangeMonodromyLe J lo hi k P := funext fun σ => propext (hJ p lo hi k P σ)
  have C := hCl n p k P E ρb R ρ J lo hi hlh ⟨t, fd, L, u⟩
  have hle : idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ I := eqS ▸ SemistableCompatibility.BoxIdealGenericTwist.pointIdeal_le_of_isQuot fd u.1 q
  obtain ⟨c1, c2⟩ := C.2 j hj (OE z.F) z.x.toRingHom (ffO z.fd) z.nil (hle.trans hz)
  have c1' : IsSpannedByInvariantPeriods (localGaloisComap j k P) (tw lo (psh z.x.toRingHom (rG j ρ))) (hi - lo).toNat := by
    obtain ⟨d, P₁, Q₁, a1, a2, -⟩ := c1; exact ⟨d, P₁, Q₁, a1, a2⟩
  obtain ⟨Pm, Q, iP, PQ⟩ := hSq (OE z.F) n _ (localGaloisComap j k P) _ (ffO z.fd) inferInstance (isOpen_localGaloisSubgroup hj k) c1' c2
  have bx : SemistableCompatibility.SemistableWeightBox.InBoxWithMonodromy z ρ j k P J lo hi := (SemistableCompatibility.SemistableWeightBox.box_iff_inBoxWithMonodromy (local_admissibility_laws p) hN t z hj hσ).1
    ((hJ p lo hi k P σ).1 ((q.pts _ σ hσ).1 (by rw [z.ker]; exact hz)))
  obtain ⟨hHT, hGen, hμ⟩ := SemistableCompatibility.TangentBoundPointData.ptData hN t hj z bx hσ gen hM
  have hom := hom_tw (hom_psh_rG_of_isHom z.x.toRingHom (j := j) u.1.hom) lo
  set ρt := tw lo (rG j ρ)
  have e0 : psh z.x.toRingHom ρt = tw lo (psh z.x.toRingHom (rG j ρ)) := psh_tw _ z.x.commutes lo _
  rw [← e0] at iP hom hHT hGen hμ
  obtain ⟨K, hK, eK⟩ := (trans p).fixed _ (isOpen_localGaloisSubgroup hj k)
  have := (finEmb (p := p) (P := P) t.1).fintype
  choose γ hγ using fun τ : PerfectRingCohomology.Emb p k P => exists_gal hj.max hj (ext_spec τ.2).1
  have hμ' : ∀ τ : PerfectRingCohomology.Emb p k P, HasHT (localGaloisComap j k P) (toL (psh z.x.toRingHom ρt)) (γ τ)
      ((M (PerfectRingCohomology.ext k P τ)).map (· + -lo)) := fun τ => by
    have := hμ (γ τ)
    rwa [show ((γ τ : Qp p →+* Qp p)).comp j = PerfectRingCohomology.ext k P τ from RingHom.ext (hγ τ)] at this
  rw [← eK] at iP hom hHT hGen hμ'
  have key := hCr z.F K n _ (psh z.x.toRingHom ρt) Pm Q (PerfectRingCohomology.Emb p k P) γ (fun τ => (M (PerfectRingCohomology.ext k P τ)).map (· + -lo)) hK
    (fun s v hv => eK ▸ (mem_localSubgroup_iff₃ hj).2 fun b => by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hv _ (z.le (L _ (Ind.gal hj s) b b.2))
      exact s.symm_apply_eq.2 this) iP PQ hHT hom hHT.1 hGen
    (fun s => by
      let τ : PerfectRingCohomology.Emb p k P := ⟨((s : Qp p →+* Qp p).comp j).comp k.val.toRingHom, _, Ind.gal hj s, fun _ => rfl⟩
      refine ⟨τ, (γ τ)⁻¹ * s, eK ▸ (mem_localSubgroup_iff₃ hj).2 fun b => (γ τ).symm_apply_eq.2 ?_, by group⟩
      rw [hγ, (ext_spec τ.2).2]; rfl)
    (fun τ τ' g hg e => Subtype.ext (RingHom.ext fun b => by
      rw [← (ext_spec τ.2).2, ← (ext_spec τ'.2).2, ← hγ, ← hγ, e, AlgEquiv.mul_apply,
        (mem_localSubgroup_iff₃ hj).1 (eK ▸ hg)])) hμ'
  let Ψ : Der (xF z) (DerivationVanishingSet R I) →ₗ[z.F] (K.fixingSubgroup → Matrix (Fin n) (Fin n) z.F) :=
    { toFun := fun D g => (ρt g).val.map D.1 * (rF (psh z.x.toRingHom ρt) g)⁻¹.val
      map_add' := fun D D' => funext fun g => by rw [Pi.add_apply, ← add_mul]; rfl
      map_smul' := fun c D => funext fun g => by rw [Pi.smul_apply, ← Matrix.smul_mul]; rfl }
  have p0 : ∀ N, (p : z.F) ^ N ≠ 0 := fun N =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have cN := (fn p _ (integerDualNumber_thickening z.F).ff).1
  have untw : rG j ρ = tw (-lo) ρt := by
    have := tw_tw (-lo) (rG j ρ); rw [neg_neg] at this; exact this.symm
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun D h0 => by
    obtain ⟨N, f, f1, f2, -, f4, f5⟩ := scale z hz D.2
    have := (integerDualNumber_thickening z.F).ff.1
    refine Subtype.ext (funext fun r => mul_left_cancel₀ (p0 N) ?_)
    have := uniq (F := RingHom.id _) (F' := (integerDualNumberInl z.F).toRingHom) (f := f) (f' := z.x.toRingHom) fd u hj z.fd
      (bdd_fin (integerDualNumberInl _) _) ⟨1, fun _ => 1, fun x => ⟨fun _ => x, by simp⟩⟩ f5 z.nil
      (fun x => (f4 x).trans (congrArg (integerDualNumberInl _) (DFunLike.congr_fun z.comp x).symm)) (fun g hg b c => by
        have e : D.1 ((ρt g).val b c) = 0 :=
          congrFun (congrFun (show (ρt g).val.map D.1 = 0 from
            (Units.mul_left_eq_zero _).1 (congrFun h0 ⟨g, eK ▸ hg⟩)) b) c
        have e' : toE _ (sD _ (f ((rG j ρ g).val b c))) = 0 := by
          rw [f2, untw, tw_val_apply, D.2.1, e, D.2.2.1 _ (algebraMap_mem_derivationVanishingSet _ _), mul_zero, zero_mul, add_zero, mul_zero]
        exact integerDualNumber_ext _ (f1 _) (Subtype.ext (congrArg (fun x : z.F => (x : Qp p)) e'))) r
    rw [← f2, show f r = _ from this]; exact (map_zero _).trans (mul_zero _).symm
  have rg : LinearMap.range Ψ ≤ SemistableCompatibility.SemistableCocycleSpace.SemistableCocycles z.F K.fixingSubgroup (psh z.x.toRingHom ρt) Pm := by
    rintro _ ⟨D, rfl⟩
    obtain ⟨N, f, f1, f2, f3, -, f5⟩ := scale z hz D.2
    have e : psh (yD z.F).toRingHom (psh f ρt) = psh z.x.toRingHom ρt :=
      congrArg (psh · ρt) (RingHom.ext f1 : (yD z.F).toRingHom.comp f = _)
    have a1 : IsSpannedByInvariantPeriods K.fixingSubgroup (psh f ρt) (hi - lo).toNat := by
      rw [eK, psh_tw _ (map_algebraMap_padicInt₃ f cN)]
      obtain ⟨d, P₁, Q₁, a1, a2, -⟩ := (C.2 j hj _ f (integerDualNumber_thickening _).ff f5 (hle.trans f3)).1
      exact ⟨d, P₁, Q₁, a1, a2⟩
    have := SemistableCompatibility.DeformationCocycleSemistable.cocycle_mem_semistableCocycles hC hI hK a1 (e ▸ iP) PQ
    rw [e] at this
    refine (Submodule.smul_mem_iff _ (p0 N)).1 ?_
    convert this using 1
    refine funext fun g => ?_
    rw [firstOrderDeformationCocycle, e]
    refine (Matrix.smul_mul ((p : z.F) ^ N) ((ρt g).val.map D.1) _).symm.trans ?_
    congr 1
    exact Matrix.ext fun b c => (f2 ((ρt g).val b c)).symm
  have := key.1
  have fr : Module.Finite z.F (LinearMap.range Ψ) := Submodule.finiteDimensional_of_le rg
  refine ⟨.equiv (LinearEquiv.ofInjective Ψ inj).symm, ?_⟩
  calc finrank z.F (Der (xF z) (DerivationVanishingSet R I)) = finrank z.F (LinearMap.range Ψ) :=
        (LinearMap.finrank_range_of_inj inj).symm
    _ ≤ finrank z.F (SemistableCompatibility.SemistableCocycleSpace.SemistableCocycles z.F K.fixingSubgroup (psh z.x.toRingHom ρt) Pm) :=
        Submodule.finrank_mono rg
    _ ≤ _ := key.2
    _ = PerfectRingCohomology.dm n k P M := by
      rw [PerfectRingCohomology.dm, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
      exact congrArg _ (Finset.sum_congr rfl fun τ _ => inv_shift _ _)
end
end SemistableCompatibility.DerivationDimensionBound
end
section

open IsLocalRing Ideal PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility
attribute [local instance] padicIntAlgebra₂
theorem tangent_bound_of_cocycle_bound (hCr : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.SemistableCocycleSpace.SemistableCocycleDimBound p)
    (hC : ∀ (p : ℕ) [Fact p.Prime], T.LogCocycleLaws p) (hI : ∀ (p : ℕ) [Fact p.Prime], T.PeriodInvariants₂ p)
    (hSq : ∀ (p : ℕ) [Fact p.Prime], T.SqP p) (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p)
    (hCl : T.ClJ) (hReg : T.BoxReg) : T.SemistableGenericTangentBound := by
  intro n p _ k P E ρb R ρ lo hi I hlh S q y hy σ hσ gen M hM
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind S.at'.2.1 S.at'.2.2
  obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  have := z.fd
  obtain ⟨h1, h2⟩ := SemistableCompatibility.DerivationDimensionBound.derBound (hCr p) (hC p) (hI p) (hSq p) (hN p) hCl hReg S hj hlh q z
    (hy.trans z.ker.le) hσ gen hM
  obtain ⟨m, e, he⟩ := PerfectRingCohomology.CrystallineLiftingDimension.exists_finite_family_derivation_eq_sum z.x (OE z.F).val.toRingHom (algebraMap_mem_derivationVanishingSet I)
  rw [tanDer, finrank_derivations_baseChange _ _ e fun r => ?_]
  · exact h2
  · obtain ⟨c, hc⟩ := he r
    exact ⟨fun i => toE _ (c i), hc⟩
end SemistableCompatibility
end
section

open Polynomial
open scoped Matrix Nat

namespace SemistableCompatibility.PolynomialPeriodMatrix
open PadicHodge PadicHodge.W BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))

def PeriodMatrixExpNilpotent : Matrix (Fin m) (Fin m) (SemistablePeriodRing₂ p (OE E)) := δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E)) • N.map C))

variable {δ N}

theorem invP_PX (hE : T.NilpotentExpLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E)} (hg : GalN δ N H ρ) :
    HasInvariantPeriodColumns H ρ (PeriodMatrixExpNilpotent δ N) := MonodromyExponential.ofN hE H m ρ δ.P N hg.mon.nil hg.fixN hg.inv

theorem PX_mul_nexp_mul_Q (hE : T.NilpotentExpLaws p) (hN : IsNilpotent N) :
    PeriodMatrixExpNilpotent δ N * (nilpotentExp ((X : SemistablePeriodRing₂ p (OE E)) • N.map C) * δ.Q.map C) =
      tSp p (OE E) ^ δ.c • (1 : Matrix (Fin m) (Fin m) _) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistablePeriodRing₂ p (OE E))) := hN.map C.mapMatrix
  rw [PeriodMatrixExpNilpotent, mul_assoc, ← mul_assoc (nilpotentExp _), ← neg_smul, NilpotentExponentialLaws.nilpotentExp_neg_smul_mul hE (IteratedTaylorDegree.fac_S hE) nS, one_mul,
    ← Matrix.map_mul, δ.PQ, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]

theorem derivative_PX_eq_neg_mul (hE : T.NilpotentExpLaws p) (hN : IsNilpotent N) :
    ((PeriodMatrixExpNilpotent δ N).map fun f => derivative f) = -(PeriodMatrixExpNilpotent δ N * N.map C) := by
  have f0 : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p (OE E)) := fun i => (hE.facB (OE E) i).1
  have e : ((PeriodMatrixExpNilpotent δ N).map fun f => derivative f) =
      δ.P.map C * (nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E)) • N.map C))).map fun f => derivative f := by
    ext i j; simp [PeriodMatrixExpNilpotent, Matrix.mul_apply, derivative_mul]
  rw [e, NilpotentExponentialLaws.derivative_nexp_neg_X_smul hE f0 N hN, Matrix.mul_neg, PeriodMatrixExpNilpotent, mul_assoc]

theorem PX_map_fSp_eq_mul (hE : T.NilpotentExpLaws p) (hM : IsMon δ N) :
    (PeriodMatrixExpNilpotent δ N).map (fSp p (OE E)) = PeriodMatrixExpNilpotent δ N * δ.A0.val.map C := by
  have nN := hM.nil
  have nN' : IsNilpotent (N.map (fB (OE E))) := nN.map (fB (OE E)).mapMatrix
  have e1 : (δ.P.map C).map (fSp p (OE E)) = (δ.P * δ.A0.val).map C := by
    rw [← δ.phi]; ext i j; simp [FrobeniusOnPeriodPolynomials.fSp_C]
  have e2 : (-((X : SemistablePeriodRing₂ p (OE E)) • N.map C)).map (fSp p (OE E)) =
      (-((p : SemistablePeriodRing₂ p (OE E)) * X)) • (N.map (fB (OE E))).map C := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, map_neg, map_mul,
      FrobeniusOnPeriodPolynomials.fSp_C, FrobeniusOnPeriodPolynomials.fSp_X]
    ring
  have e3 : (nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E)) • N.map C))).map (fSp p (OE E)) =
      nilpotentExp ((-((p : SemistablePeriodRing₂ p (OE E)) * X)) • (N.map (fB (OE E))).map C) := by
    rw [hE.map _ _ (fSp p (OE E)) m _ (IteratedTaylorDegree.fac_S hE) (by rw [← neg_smul]; exact MonodromyExponential.isNilpotent_smul_map_C nN _), e2]
  have e4 : nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E)) • N.map C)) * δ.A0.val.map C =
      δ.A0.val.map C * nilpotentExp ((-((p : SemistablePeriodRing₂ p (OE E)) * X)) • (N.map (fB (OE E))).map C) := by
    refine hE.expIntertwine _ m m _ _ _ (by rw [← neg_smul]; exact MonodromyExponential.isNilpotent_smul_map_C nN _) (MonodromyExponential.isNilpotent_smul_map_C nN' _) ?_
    have r := congrArg (·.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistablePeriodRing₂ p (OE E))) hM.rel
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul _), map_natCast] at r
    rw [Matrix.neg_mul, Matrix.smul_mul, r, smul_smul, neg_smul, mul_comm, Matrix.mul_neg, Matrix.mul_smul]
  rw [PeriodMatrixExpNilpotent, Matrix.map_mul, e1, e3, Matrix.map_mul, mul_assoc, ← e4, ← mul_assoc]

end
end SemistableCompatibility.PolynomialPeriodMatrix
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.MonodromyAsDerivative
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.MonodromyDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p)

theorem psi_f (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (x : SemistablePeriodRing₂ p (OE E)) :
    polynomialToBst G (fSp p (OE E) x) = algClosureTensorMap φS (polynomialToBst G x) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (polynomialToBst G).comp (fSp p (OE E)))
    (g := (algClosureTensorMap φS).toRingHom.comp (polynomialToBst G)) (RingHom.ext fun a => ?_) ?_) x
  · simp only [RingHom.comp_apply]
    rw [FrobeniusOnPeriodPolynomials.fSp_C, polynomialToBst_C, polynomialToBst_C, hf, tensorBcrisInclusion_frobenius]; rfl
  · simp only [RingHom.comp_apply]
    rw [FrobeniusOnPeriodPolynomials.fSp_X, map_mul, map_natCast, polynomialToBst_X]
    change _ = algClosureTensorMap φS (1 ⊗ₜ ((p : Bst p) * X))
    simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_natCast, φS_X]
    simp only [one_mul_p]

theorem psi_g (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z))
    (a4 : ∀ y, G (algebraMap (AmaxWithCoefficients p (OE E)) _ (cM p _ y)) = 1 ⊗ₜ cB (eA good_φ y)) (g : Γ p)
    (x : SemistablePeriodRing₂ p (OE E)) : polynomialToBst G (galoisActionPolynomial (OE E) g x) = algClosureTensorMap (σS g) (polynomialToBst G x) := polynomialToBst_galois G a3 a4 g x

theorem psi_N (x : SemistablePeriodRing₂ p (OE E)) :
    BstMonodromy.baseChange (Qp p) (polynomialToBst G x) = (p : Qp p ⊗[ℤ_[p]] Bst p) * polynomialToBst G (-derivative x) := by
  induction x using Polynomial.induction_on with
  | C a => simp [polynomialToBst_C, monodromy_tensorBcrisInclusion]
  | add f g hf hg => simp only [map_add, hf, hg, neg_add, mul_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, polynomialToBst_X, monodromy_mul_p_mul_X, h]
    simp only [derivative_mul, derivative_X, mul_one, map_neg, map_add, map_mul, polynomialToBst_X]
    ring

theorem monodromy_baseChange_mul_crystalline (y : Qp p ⊗[ℤ_[p]] Bst p) (c : Qp p ⊗[ℤ_[p]] Bcris p) :
    BstMonodromy.baseChange (Qp p) (y * inS c) = BstMonodromy.baseChange (Qp p) y * inS c := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => simp only [add_mul, map_add, h, h']
  | tmul a b =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c d h h' => simp only [mul_add, map_add, h, h']
    | tmul c d =>
      simp only [inS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.baseChange_tmul, BstMonodromy, LinearMap.neg_apply, LinearMap.coe_restrictScalars]
      simp [derivative_mul, TensorProduct.tmul_neg]

end
end SemistableCompatibility.MonodromyAsDerivative
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.OrthogonalIdempotentScalars
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F]
  (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) (ε : ZMod F → AinfWithCoefficients p (OE E))

def ek (ψ : ZMod F) : Qp p ⊗[ℤ_[p]] Bcris p := G (rB p _ (ε ψ))

def sc (x : ZMod F → Qp p) : Qp p ⊗[ℤ_[p]] Bcris p := ∑ ψ, ek G ε ψ * algebraMap (Qp p) _ (x ψ)

variable {G ε}

theorem completeOrthogonalIdempotents_ek (hε : Eps E F ε) : CompleteOrthogonalIdempotents (ek G ε) := hε.idem.map (G.comp (rB p _))

theorem tmap_phi_ek_eq_succ (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (ψ : ZMod F) :
    algClosureTensorMap φB (ek G ε ψ) = ek G ε (ψ + 1) := by
  have e := SmoothElementsIdempotents.frobenius_idempotent_eq_succ hε (AlgHom.id ℤ_[p] (OE E)) ψ
  rw [SmoothElementsIdempotents.eB_id_eq_rB, SmoothElementsIdempotents.eB_id_eq_rB] at e
  rw [ek, ek, ← e, hf]

theorem tmap_phi_iterate_ek (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (ψ : ZMod F) (k : ℕ) :
    (algClosureTensorMap φB)^[k] (ek G ε ψ) = ek G ε (ψ + k) := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, tmap_phi_ek_eq_succ hε hf, Nat.cast_succ, add_assoc]

theorem one_ne : (1 : Qp p ⊗[ℤ_[p]] Bcris p) ≠ 0 := fun h => by
  have e := congrArg (PadicHodge.Z.ΨX.comp PhiModuleTheory.X.SemistablePolynomialExtension.inS) h
  rw [map_one, map_zero] at e
  exact one_ne_zero (α := Polynomial (PadicHodge.Z.TT p)) e

theorem componentIdempotent_ne_zero (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (ψ : ZMod F) : ek G ε ψ ≠ 0 := by
  intro h
  have h0 : ∀ χ, ek G ε χ = 0 := fun χ => by
    have e := tmap_phi_iterate_ek hε hf ψ (χ - ψ).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel, h, iterate_map_zero] at e
    exact e.symm
  have := (completeOrthogonalIdempotents_ek (G := G) hε).complete
  simp only [h0, Finset.sum_const_zero] at this
  exact one_ne this.symm

end
end SemistableCompatibility.OrthogonalIdempotentScalars
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.IdempotentScalarFrobenius
open PadicHodge PadicHodge.W SemistableCompatibility.OrthogonalIdempotentScalars
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {F : ℕ} [NeZero F]
  {G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p} {ε : ZMod F → AinfWithCoefficients p (OE E)}

theorem sc_sub (x y : ZMod F → Qp p) : sc G ε x - sc G ε y = sc G ε (x - y) := by
  simp only [sc, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub, mul_sub]

variable [FiniteDimensional ℚ_[p] E] (hε : Eps E F ε)
include hε

theorem ek_mul_ek_eq_ite (ψ χ : ZMod F) : ek G ε ψ * ek G ε χ = if ψ = χ then ek G ε ψ else 0 := by
  split_ifs with h
  · subst h; exact ((completeOrthogonalIdempotents_ek (G := G) hε).idem ψ).eq
  · exact (completeOrthogonalIdempotents_ek (G := G) hε).ortho h

theorem sc_mul (x y : ZMod F → Qp p) : sc G ε x * sc G ε y = sc G ε (x * y) := by
  simp only [sc, Finset.sum_mul_sum, Pi.mul_apply, map_mul]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have e : ∀ χ, ek G ε ψ * algebraMap (Qp p) _ (x ψ) * (ek G ε χ * algebraMap (Qp p) _ (y χ)) =
      (ek G ε ψ * ek G ε χ) * (algebraMap (Qp p) _ (x ψ) * algebraMap (Qp p) _ (y χ)) := fun χ => by ring
  simp only [e, ek_mul_ek_eq_ite hε, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sc_const (c : Qp p) : sc G ε (fun _ => c) = algebraMap (Qp p) _ c := by
  rw [sc, ← Finset.sum_mul, (completeOrthogonalIdempotents_ek (G := G) hε).complete, one_mul]

theorem componentIdempotent_mul_scalar (x : ZMod F → Qp p) (χ : ZMod F) :
    ek G ε χ * sc G ε x = ek G ε χ * algebraMap (Qp p) _ (x χ) := by
  simp only [sc, Finset.mul_sum, ← mul_assoc, ek_mul_ek_eq_ite hε, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

variable (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z))
include hf

theorem sc_eq_zero {x : ZMod F → Qp p} (h : sc G ε x = 0) (ψ : ZMod F) : x ψ = 0 := by
  by_contra hx
  have e := congrArg (ek G ε ψ * ·) h
  simp only [componentIdempotent_mul_scalar hε, mul_zero] at e
  have u : IsUnit (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (x ψ)) := (isUnit_iff_ne_zero.2 hx).map _
  exact componentIdempotent_ne_zero hε hf ψ (u.mul_left_eq_zero.1 e)

theorem sc_inj {x y : ZMod F → Qp p} (h : sc G ε x = sc G ε y) : x = y := funext fun ψ =>
  sub_eq_zero.1 (sc_eq_zero hε hf (by rw [← sc_sub x y, h, sub_self]) ψ)

theorem sc_phi (x : ZMod F → Qp p) : algClosureTensorMap φB (sc G ε x) = sc G ε (fun ψ => x (ψ - 1)) := by
  simp only [sc, map_sum, map_mul, AlgHom.commutes, tmap_phi_ek_eq_succ hε hf]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun ψ => by simp

theorem sc_iter (x : ZMod F → Qp p) (k : ℕ) :
    (algClosureTensorMap φB)^[k] (sc G ε x) = sc G ε (fun ψ => x (ψ - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, sc_phi hε hf]
    congr 1; funext ψ; congr 1; push_cast; ring

end
end SemistableCompatibility.IdempotentScalarFrobenius
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.FrobeniusComponentRelation
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.OrthogonalIdempotentScalars SemistableCompatibility.IdempotentScalarFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F m : ℕ} [NeZero F]
  {G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p} {ε : ZMod F → AinfWithCoefficients p (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem G_sum (a1 : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) (x : ZMod F → OE E) :
    G (∑ ψ, rB p _ (ε ψ) * aB _ (x ψ)) = sc G ε (fun ψ => ((x ψ : OE E) : Qp p)) := by
  simp only [map_sum, map_mul, sc, ek, RingHom.comp_apply, a1]

omit [FiniteDimensional ℚ_[p] E] in
theorem eq_diagonal_sum_components {A : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {α : ZMod F → Fin m → OE E}
    (h : A = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l))) :
    A = Matrix.diagonal (fun l => ∑ ψ, rB p _ (ε ψ) * aB _ (α ψ l)) := by
  rw [h]; ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

omit [FiniteDimensional ℚ_[p] E] in
theorem N_eq {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
    (h : N = ∑ ψ, rB p _ (ε ψ) • (ν ψ).map (aB _)) (a b : Fin m) :
    N a b = ∑ ψ, rB p _ (ε ψ) * aB _ (ν ψ a b) := by
  rw [h]; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

variable (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z))
  (a1 : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a)
include hε hf a1

theorem comp_rel {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}
    {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
    (hA : δ.A0.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l)))
    (hN : N = ∑ ψ, rB p _ (ε ψ) • (ν ψ).map (aB _)) (hM : IsMon δ N) (ψ : ZMod F) (a b : Fin m) :
    ((ν ψ a b : OE E) : Qp p) * (α ψ b : Qp p) = p * (α ψ a : Qp p) * (ν (ψ - 1) a b : Qp p) := by
  have r := congrFun (congrFun hM.rel a) b
  rw [eq_diagonal_sum_components hA] at r
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.map_apply, smul_eq_mul] at r
  have g := congrArg G r
  rw [map_mul, map_mul, map_mul, map_natCast, show G (fB _ (N a b)) = algClosureTensorMap φB (G (N a b)) from hf _, N_eq hN]
    at g
  simp only [G_sum a1] at g
  rw [sc_phi hε hf, ← map_natCast (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p)), ← sc_const (G := G) hε,
    sc_mul hε, sc_mul hε, sc_mul hε] at g
  have := congrFun (sc_inj hε hf g) ψ
  simpa [mul_assoc] using this

theorem alpha_ne {A : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))} {α : ZMod F → Fin m → OE E}
    (hA : A.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l))) (ψ : ZMod F) (l : Fin m) :
    ((α ψ l : OE E) : Qp p) ≠ 0 := by
  intro h0
  have e : (A.val * A⁻¹.val) l l = 1 := by rw [Units.mul_inv]; simp
  rw [eq_diagonal_sum_components hA, Matrix.diagonal_mul] at e
  have g := congrArg G e
  rw [map_mul, G_sum a1, map_one] at g
  have e2 := componentIdempotent_mul_scalar (G := G) hε (fun χ => ((α χ l : OE E) : Qp p)) ψ
  rw [h0, map_zero, mul_zero] at e2
  refine componentIdempotent_ne_zero hε hf ψ ?_
  rw [← mul_one (ek G ε ψ), ← g, ← mul_assoc, e2, zero_mul]

end
end SemistableCompatibility.FrobeniusComponentRelation
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.CycleLengthDvdResidueDegree
open PadicHodge PadicHodge.W SemistableCompatibility.OrthogonalIdempotentScalars SemistableCompatibility.IdempotentScalarFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F]
  {G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p} {ε : ZMod F → AinfWithCoefficients p (OE E)}

omit [FiniteDimensional ℚ_[p] E] [NeZero F] in
theorem tmap_sigma_ek_eq_self (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) {g : Γ p}
    (hg : ∀ ψ, (mσ _ g).R (ε ψ) = ε ψ) (ψ : ZMod F) : algClosureTensorMap (σB g) (ek G ε ψ) = ek G ε ψ := by
  rw [ek, ← a3, Mor.morphism_map_toBmax, hg]

omit [FiniteDimensional ℚ_[p] E] [NeZero F] in
theorem residueDegree_of_deg {H : Subgroup (Γ p)} {g : Γ p} (hg : g ∈ H) {k : ℕ} (hk : 0 < k) (hd : Deg g 0 k ∨ Deg g k 0) :
    EichlerShimuraIwahori.ResidueFieldDegreeDivides H k := by
  refine ⟨hk, fun x hx h1 => ?_⟩
  rcases hd with hd | hd
  · have := hd x h1
    rwa [hx g hg, pow_zero, pow_one] at this
  · have := hd x h1
    rwa [hx g hg, pow_zero, pow_one, norm_sub_rev] at this

variable (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z))
include hε hf

theorem dvd_of {k : ℕ} (h : (algClosureTensorMap φB)^[k] (ek G ε 0) = ek G ε 0) : (F : ℤ) ∣ (k : ℤ) := by
  rw [tmap_phi_iterate_ek hε hf, zero_add] at h
  have hk : ((k : ℤ) : ZMod F) = 0 := by
    by_contra hk
    rw [Int.cast_natCast] at hk
    have e := ek_mul_ek_eq_ite (G := G) hε (k : ZMod F) 0
    rw [if_neg hk, h, ((completeOrthogonalIdempotents_ek (G := G) hε).idem 0).eq] at e
    exact componentIdempotent_ne_zero hε hf 0 e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hk

variable (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
  (hε0 : ∀ h ∈ H, ∀ ψ, (mσ _ h).R (ε ψ) = ε ψ)
include a3 hH hε0

theorem dvd_residueDegree {f : ℕ} (hr : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) : (F : ℤ) ∣ (f : ℤ) :=
  dvd_of hε hf ((EichlerShimuraIwahori.CrystallineFrobeniusInjective.fix_all H f hH hr).1 (ek G ε 0) fun g hg => tmap_sigma_ek_eq_self a3 (hε0 g hg) 0)

theorem dvd_deg {g : Γ p} (hg : g ∈ H) {a b : ℕ} (hd : Deg g a b) : (F : ℤ) ∣ (b : ℤ) - a := by
  obtain ⟨k, hk | hk⟩ := WeilGroupFrobeniusDegree.deg_norm hd
  · have e := InvariantMatrixCoefficients.deg_uniq hd hk
    have e2 : (b : ℤ) - a = -(k : ℤ) := by omega
    rw [e2, dvd_neg]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; simp
    · exact dvd_residueDegree hε hf a3 hH hε0 (residueDegree_of_deg hg h0 (.inr hk))
  · have e := InvariantMatrixCoefficients.deg_uniq hd hk
    have e2 : (b : ℤ) - a = (k : ℤ) := by omega
    rw [e2]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; simp
    · exact dvd_residueDegree hε hf a3 hH hε0 (residueDegree_of_deg hg h0 (.inl hk))

end
end SemistableCompatibility.CycleLengthDvdResidueDegree
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.IdempotentDiagonalMatrix
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.OrthogonalIdempotentScalars SemistableCompatibility.IdempotentScalarFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F m : ℕ} [NeZero F]
  (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) (ε : ZMod F → AinfWithCoefficients p (OE E))

def Tm (T : ZMod F → Fin m → Qp p) : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p) :=
  Matrix.diagonal fun l => inS (sc G ε fun ψ => T ψ l)

variable {G ε}

omit [FiniteDimensional ℚ_[p] E] in
theorem mul_Tm_map_NS_baseChange (M : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)) (T : ZMod F → Fin m → Qp p) :
    (M * Tm G ε T).map (BstMonodromy.baseChange (Qp p)) = M.map (BstMonodromy.baseChange (Qp p)) * Tm G ε T := by
  ext i j
  simp only [Tm, Matrix.mul_diagonal, Matrix.map_apply, MonodromyAsDerivative.monodromy_baseChange_mul_crystalline]

variable (hε : Eps E F ε)
include hε

theorem componentDiagonal_mul (T T' : ZMod F → Fin m → Qp p) : Tm G ε T * Tm G ε T' = Tm G ε (T * T') := by
  rw [Tm, Tm, Tm, Matrix.diagonal_mul_diagonal]
  congr 1; funext l
  rw [← map_mul, sc_mul hε]; rfl

theorem Tm_const_eq_diagonal (c : Fin m → Qp p) :
    Tm G ε (fun _ l => c l) = (Matrix.diagonal c).map (algebraMap (Qp p) _) := by
  rw [Tm, Matrix.diagonal_map (map_zero _)]
  congr 1; funext l
  rw [sc_const hε, AlgHom.commutes]

theorem componentDiagonal_mul_inv (T : ZMod F → Fin m → Qp p) (hT : ∀ ψ l, T ψ l ≠ 0) : Tm G ε T * Tm G ε T⁻¹ = 1 := by
  rw [componentDiagonal_mul hε, show T * T⁻¹ = fun _ _ => 1 from funext fun ψ => funext fun l => mul_inv_cancel₀ (hT ψ l),
    Tm_const_eq_diagonal hε (fun _ => 1), Matrix.diagonal_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Tm_map_tmap_phi (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (T : ZMod F → Fin m → Qp p) :
    (Tm G ε T).map (algClosureTensorMap φS) = Tm G ε (fun ψ l => T (ψ - 1) l) := by
  rw [Tm, Tm, Matrix.diagonal_map (map_zero _)]
  congr 1; funext l
  rw [← MonodromyDerivation.tensorBcrisInclusion_frobenius, sc_phi hε hf]

omit [FiniteDimensional ℚ_[p] E] hε in
theorem Tm_map_tmap_sigma (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) {g : Γ p}
    (hg : ∀ ψ, (mσ _ g).R (ε ψ) = ε ψ) (T : ZMod F → Fin m → Qp p) :
    (Tm G ε T).map (algClosureTensorMap (σS g)) = Tm G ε T := by
  rw [Tm, Matrix.diagonal_map (map_zero _)]
  congr 1; funext l
  rw [← inS_tmap_galois]
  congr 1
  simp only [sc, map_sum, map_mul, AlgHom.commutes, CycleLengthDvdResidueDegree.tmap_sigma_ek_eq_self a3 hg]

end
end SemistableCompatibility.IdempotentDiagonalMatrix
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.WeilDeligneBasisMonodromy
open PadicHodge PadicHodge.W BreuilKisin PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.MonodromyAsDerivative SemistableCompatibility.PolynomialPeriodMatrix SemistableCompatibility.OrthogonalIdempotentScalars SemistableCompatibility.IdempotentScalarFrobenius SemistableCompatibility.FrobeniusComponentRelation SemistableCompatibility.IdempotentDiagonalMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F m : ℕ} [NeZero F]
  {G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p} {ε : ZMod F → AinfWithCoefficients p (OE E)} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}

variable (G δ N) in
def W0 : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p) := (PeriodMatrixExpNilpotent δ N).map (polynomialToBst G)

variable (a1 : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a)
include a1

omit [FiniteDimensional ℚ_[p] E] [NeZero F] in
theorem psi_a (a : OE E) : polynomialToBst G (coeffToPolynomialPeriods p (OE E) a) = algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) (a : Qp p) := by
  rw [coeffToPolynomialPeriods, RingHom.comp_apply, polynomialToBst_C]
  change inS (G (rB p _ (aR p _ a))) = _
  rw [a1, AlgHom.commutes]

omit [NeZero F] in
theorem periodMatrix_galois_invariant (hE : T.NilpotentExpLaws p) (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z))
    (a4 : ∀ y, G (algebraMap (AmaxWithCoefficients p (OE E)) _ (cM p _ y)) = 1 ⊗ₜ cB (eA good_φ y)) {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin m) (OE E)} (hg : GalN δ N H ρ) {g : Γ p} (hgH : g ∈ H) :
    act σS (toL ρ) g (W0 G δ N) = W0 G δ N := by
  have i := congrArg (·.map (polynomialToBst G)) (invP_PX hE hg g hgH)
  simp only [Matrix.map_mul, Matrix.map_map] at i
  rw [act]
  conv_rhs => rw [W0, ← i]
  congr 1
  · ext a b; simp only [Matrix.map_apply, Function.comp_apply, psi_a a1]; rfl
  · ext a b; simp only [W0, Matrix.map_apply, Function.comp_apply, psi_g G a3 a4]

theorem periodMatrix_map_frobenius (hE : T.NilpotentExpLaws p) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z)) (hM : IsMon δ N)
    {α : ZMod F → Fin m → OE E}
    (hA : δ.A0.val = ∑ ψ, rB p _ (ε ψ) • Matrix.diagonal (fun l => aB _ (α ψ l))) :
    (W0 G δ N).map (algClosureTensorMap φS) = W0 G δ N * Tm G ε (fun ψ l => ((α ψ l : OE E) : Qp p)) := by
  have e := congrArg (·.map (polynomialToBst G)) (PX_map_fSp_eq_mul hE hM)
  simp only [Matrix.map_mul, Matrix.map_map] at e
  have e1 : (PeriodMatrixExpNilpotent δ N).map (⇑(polynomialToBst G) ∘ ⇑(fSp p (OE E))) = (W0 G δ N).map (algClosureTensorMap φS) := by
    ext a b; simp only [W0, Matrix.map_apply, Function.comp_apply, psi_f G hf]
  rw [← e1, e, W0]
  congr 1
  rw [eq_diagonal_sum_components hA, Tm, Matrix.diagonal_map (by simp)]
  congr 1; funext l
  simp only [Function.comp_apply, polynomialToBst_C, G_sum a1]

omit [NeZero F] a1 in
theorem W0_N (hE : T.NilpotentExpLaws p) (hn : IsNilpotent N) :
    (W0 G δ N).map (BstMonodromy.baseChange (Qp p)) =
      (p : Qp p ⊗[ℤ_[p]] Bst p) • (W0 G δ N * N.map (inS.toRingHom.comp G)) := by
  have e := derivative_PX_eq_neg_mul (δ := δ) hE hn
  have hm : (PeriodMatrixExpNilpotent δ N * N.map C).map (polynomialToBst G) = (PeriodMatrixExpNilpotent δ N).map (polynomialToBst G) * N.map (inS.toRingHom.comp G) := by
    rw [Matrix.map_mul, Matrix.map_map]
    congr 2; funext x; simp [polynomialToBst_C]
  ext a b
  have eab := congrFun (congrFun e a) b
  simp only [Matrix.map_apply, Matrix.neg_apply] at eab
  rw [Matrix.map_apply, W0, Matrix.map_apply, psi_N, eab, neg_neg, Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun hm a) b)

omit a1 in
theorem monodromy_mul_tangentMatrix_relation (hε : Eps E F ε) (nu : ZMod F → Matrix (Fin m) (Fin m) (Qp p)) (T : ZMod F → Fin m → Qp p)
    (hT : ∀ ψ a b, (p : Qp p) * nu ψ a b * T ψ b = T ψ a * nu 0 a b) :
    (p : Qp p ⊗[ℤ_[p]] Bst p) • (Matrix.of fun a b => inS (sc G ε fun ψ => nu ψ a b)) * Tm G ε T =
      Tm G ε T * (nu 0).map (algebraMap (Qp p) _) := by
  ext a b
  simp only [Tm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    smul_eq_mul]
  rw [show (p : Qp p ⊗[ℤ_[p]] Bst p) = inS (sc G ε fun _ => (p : Qp p)) by
      rw [sc_const hε, AlgHom.commutes, map_natCast],
    show algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) (nu 0 a b) = inS (sc G ε fun _ => nu 0 a b) by
      rw [sc_const hε, AlgHom.commutes],
    ← map_mul, ← map_mul, ← map_mul, sc_mul hε, sc_mul hε, sc_mul hε]
  congr 2; funext ψ
  simp only [Pi.mul_apply]
  exact hT ψ a b

end
end SemistableCompatibility.WeilDeligneBasisMonodromy
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.FrobeniusIterateProduct
open PadicHodge PadicHodge.W PhiModuleTheory.X.SemistablePolynomialExtension SemistableCompatibility.OrthogonalIdempotentScalars SemistableCompatibility.IdempotentScalarFrobenius SemistableCompatibility.IdempotentDiagonalMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F m : ℕ} [NeZero F]
  {G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p} {ε : ZMod F → AinfWithCoefficients p (OE E)}

theorem iter_map (V : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)) (k : ℕ) :
    V.map (algClosureTensorMap φS)^[k] = V.map ⇑(algClosureTensorMap φS ^ k) := by rw [AlgHom.coe_pow]

theorem iter_const (V : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)) (M : Matrix (Fin m) (Fin m) (Qp p))
    (k : ℕ) : (V * M.map (algebraMap (Qp p) _)).map (algClosureTensorMap φS)^[k] =
      V.map (algClosureTensorMap φS)^[k] * M.map (algebraMap (Qp p) _) := by
  rw [iter_map, iter_map, Matrix.map_mul, Matrix.map_map]
  congr 2; funext x; exact (algClosureTensorMap φS ^ k).commutes x

def gam (β : ZMod F → Fin m → Qp p) (k : ℕ) (ψ : ZMod F) (l : Fin m) : Qp p :=
  ∏ j ∈ Finset.range k, β (ψ - j) l

variable (hε : Eps E F ε) (hf : ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z))
include hε hf

theorem frob_k {V : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)} {β : ZMod F → Fin m → Qp p}
    (hV : V.map (algClosureTensorMap φS) = V * Tm G ε β) (k : ℕ) : V.map (algClosureTensorMap φS)^[k] = V * Tm G ε (gam β k) := by
  induction k with
  | zero =>
    rw [show gam β 0 = fun _ _ => 1 from rfl, Tm_const_eq_diagonal hε (fun _ => 1), Matrix.diagonal_one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    rfl
  | succ k ih =>
    have e : V.map (algClosureTensorMap φS)^[k + 1] = (V.map (algClosureTensorMap φS)^[k]).map (algClosureTensorMap φS) := by
      rw [Matrix.map_map, Function.iterate_succ']
    rw [e, ih, Matrix.map_mul, hV, Tm_map_tmap_phi hε hf, mul_assoc, componentDiagonal_mul hε]
    congr 2
    funext ψ l
    simp only [gam, Pi.mul_apply, Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    · simp

omit hε hf in
theorem gam_F (β : ZMod F → Fin m → Qp p) (ψ : ZMod F) (l : Fin m) : gam β F ψ l = ∏ χ, β χ l := by
  rw [gam, ← DiagonalFrobeniusMonodromy.prod_zmod (fun j => β (ψ - j) l)]
  exact Fintype.prod_equiv (Equiv.subLeft ψ) _ _ fun _ => rfl

theorem map_frobenius_iterate_mul_eq_diagonal_prod_pow {V : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)} {β : ZMod F → Fin m → Qp p}
    (hV : V.map (algClosureTensorMap φS) = V * Tm G ε β) (q : ℕ) :
    V.map (algClosureTensorMap φS)^[F * q] = V * ((Matrix.diagonal fun l => ∏ χ, β χ l) ^ q).map (algebraMap (Qp p) _) := by
  have hF : V.map (algClosureTensorMap φS)^[F] = V * (Matrix.diagonal fun l => ∏ χ, β χ l).map (algebraMap (Qp p) _) := by
    rw [frob_k hε hf hV F, ← Tm_const_eq_diagonal hε]
    congr 2; funext ψ l; exact gam_F β ψ l
  induction q with
  | zero => simp [Matrix.map_one _ (map_zero _) (map_one _)]
  | succ q ih =>
    have e : V.map (algClosureTensorMap φS)^[F * (q + 1)] = (V.map (algClosureTensorMap φS)^[F]).map (algClosureTensorMap φS)^[F * q] := by
      rw [Matrix.map_map, ← Function.iterate_add, mul_add, mul_one, add_comm]
    rw [e, hF, iter_const, ih, mul_assoc, ← Matrix.map_mul, pow_succ]

end
end SemistableCompatibility.FrobeniusIterateProduct
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.WeilActionMatrixRelation
open PadicHodge PadicHodge.W SemistableCompatibility.FrobeniusIterateProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

open scoped Classical in
def rW (F : ℕ) (c : Fin m → Qp p) (g : Γ p) : Matrix (Fin m) (Fin m) (Qp p) :=
  if h : ∃ a b, Deg g a b then
    Matrix.diagonal fun l => c l ^ ((((h.choose_spec.choose : ℕ) : ℤ) - (h.choose : ℤ)) / (F : ℤ))
  else 0

theorem rW_eq_diagonal_zpow (F : ℕ) (c : Fin m → Qp p) {g : Γ p} {a b : ℕ} (hd : Deg g a b) :
    rW F c g = Matrix.diagonal fun l => c l ^ (((b : ℤ) - a) / (F : ℤ)) := by
  have h : ∃ a b, Deg g a b := ⟨a, b, hd⟩
  rw [rW, dif_pos h]
  have e := InvariantMatrixCoefficients.deg_uniq hd h.choose_spec.choose_spec
  congr; funext l; congr 2; omega

theorem act_mul {n : ℕ} (ρ : LRep p n) (g : Γ p) (M M' : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act σS ρ g (M * M') = act σS ρ g M * M'.map (algClosureTensorMap (σS g)) := by
  rw [act, act, Matrix.map_mul, mul_assoc]

theorem rel_r {F : ℕ} (hF : 0 < F) {c : Fin m → Qp p} (hc : ∀ l, c l ≠ 0)
    {V : Matrix (Fin m) (Fin m) (Qp p ⊗[ℤ_[p]] Bst p)}
    (hV : ∀ q : ℕ, V.map (algClosureTensorMap φS)^[F * q] = V * ((Matrix.diagonal c) ^ q).map (algebraMap (Qp p) _))
    {g : Γ p} {a b : ℕ} (hd : Deg g a b) (hdv : (F : ℤ) ∣ (b : ℤ) - a) :
    V.map (algClosureTensorMap φS)^[b] = V.map (algClosureTensorMap φS)^[a] * (rW F c g).map (algebraMap (Qp p) _) := by
  obtain ⟨z, hz⟩ := hdv
  have hF' : (F : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hF.ne'
  rw [rW_eq_diagonal_zpow F c hd, hz, Int.mul_ediv_cancel_left _ hF']
  have shift : ∀ k j : ℕ, V.map (algClosureTensorMap φS)^[j + F * k] =
      V.map (algClosureTensorMap φS)^[j] * ((Matrix.diagonal c) ^ k).map (algebraMap (Qp p) _) := fun k j => by
    rw [Function.iterate_add, ← Matrix.map_map, hV, iter_const]
  rcases le_or_gt 0 z with hz0 | hz0
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    have h2 : (b : ℤ) = a + F * q := by linarith
    rw [show b = a + F * q by exact_mod_cast h2, shift, Matrix.diagonal_pow]
    congr 3; funext l; simp
  · obtain ⟨q, hq⟩ := Int.exists_eq_neg_ofNat hz0.le
    have h2 : (a : ℤ) = b + F * q := by rw [hq, mul_neg] at hz; linarith
    rw [show a = b + F * q by exact_mod_cast h2, shift, mul_assoc, ← Matrix.map_mul, Matrix.diagonal_pow,
      Matrix.diagonal_mul_diagonal, hq]
    have e1 : (Matrix.diagonal fun i => (c ^ q) i * c i ^ (-(q : ℤ))) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; funext l
      rw [Pi.pow_apply, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (hc l))]
    rw [e1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

end
end SemistableCompatibility.WeilActionMatrixRelation
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
open PadicHodge PadicHodge.W BreuilKisin PhiModuleTheory.X.SemistablePolynomialExtension PolynomialPeriodMatrix OrthogonalIdempotentScalars IdempotentScalarFrobenius IdempotentDiagonalMatrix WeilDeligneBasisMonodromy FrobeniusIterateProduct WeilActionMatrixRelation

theorem weilDeligneDiagonal (p : ℕ) [Fact p.Prime] : T.WeilDeligneOfDiagonalFrobenius p := by
  intro E _ m lam δ N F _ ε α ν H ρ f hε hA hN hHε hg hRD
  have hE : T.NilpotentExpLaws p := nilpotentExp_laws p
  obtain ⟨G, a1, ⟨u, hu⟩, a3, hf, a4⟩ := BmaxToBcris.ex_G2 E
  have hF0 : 0 < F := NeZero.pos F
  set α' : ZMod F → Fin m → Qp p := fun ψ l => ((α ψ l : OE E) : Qp p)
  set ν' : ZMod F → Matrix (Fin m) (Fin m) (Qp p) := fun ψ => (ν ψ).map (fun x : OE E => (x : Qp p))
  have hα : ∀ ψ l, α' ψ l ≠ 0 := FrobeniusComponentRelation.alpha_ne hε hf a1 hA
  have hR : ∀ ψ a b, ν' ψ a b * α' ψ b = p * α' ψ a * ν' (ψ - 1) a b := FrobeniusComponentRelation.comp_rel hε hf a1 hA hN hg.mon
  set T : ZMod F → Fin m → Qp p := fun ψ l => MonodromyComponentLevel.tk α' ψ.val l with hTd
  have hT0 : ∀ ψ l, T ψ l ≠ 0 := fun ψ l => MonodromyComponentLevel.tk_ne_zero hα _ l
  have hT : ∀ ψ a b, (p : Qp p) * ν' ψ a b * T ψ b = T ψ a * ν' 0 a b := fun ψ a b => by
    have := MonodromyComponentLevel.p_mul_mul_tk_eq_tk_mul hα hR (ZMod.val_lt ψ) a b
    rwa [ZMod.natCast_zmod_val] at this
  set β : ZMod F → Fin m → Qp p := fun ψ l => α' ψ l * T (ψ - 1) l / T ψ l with hβd
  have hβ : ∀ l, ∏ χ, β χ l = ∏ χ, α' χ l := fun l => by
    simp only [hβd, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [Fintype.prod_equiv (Equiv.subRight 1) (fun χ => T (χ - 1) l) (fun χ => T χ l) (fun _ => rfl),
      mul_div_assoc, div_self (Finset.prod_ne_zero_iff.2 fun χ _ => hT0 χ l), mul_one]
  let uS : (Qp p ⊗[ℤ_[p]] Bst p)ˣ := Units.map inS.toRingHom.toMonoidHom u
  have huS : polynomialToBst G (C (tB p _)) = uS.val := by rw [polynomialToBst_C, ← hu]; rfl
  obtain ⟨W0u, hW0u⟩ := PhiModuleTheory.X.CrystallineCoefficientTwist.gl_tw (polynomialToBst G) (PeriodMatrixExpNilpotent δ N) _ (C (tB p _)) δ.c 0 uS huS (PX_mul_nexp_mul_Q hE hg.mon.nil)
  have hW0 : W0u.val = W0 G δ N := by rw [hW0u, pow_zero, Units.val_one, one_smul]; rfl
  let TmU : GL (Fin m) (Qp p ⊗[ℤ_[p]] Bst p) := ⟨Tm G ε T, Tm G ε T⁻¹, componentDiagonal_mul_inv hε T hT0, by
    rw [componentDiagonal_mul hε, show T⁻¹ * T = T * T⁻¹ from mul_comm _ _, ← componentDiagonal_mul hε]; exact componentDiagonal_mul_inv hε T hT0⟩
  have hWv : (W0u * TmU).val = W0 G δ N * Tm G ε T := by rw [Units.val_mul, hW0]
  have hinv : ∀ g ∈ H, act σS (toL ρ) g (W0u * TmU).val = (W0u * TmU).val := fun g hgH => by
    rw [hWv, act_mul, periodMatrix_galois_invariant a1 hE a3 a4 hg hgH, Tm_map_tmap_sigma a3 (hHε g hgH)]
  have hNm : N.map (inS.toRingHom.comp G) = Matrix.of fun a b => inS (sc G ε fun ψ => ν' ψ a b) := by
    ext a b
    rw [Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply, FrobeniusComponentRelation.N_eq hN, FrobeniusComponentRelation.G_sum a1]
    rfl
  have hNrel : (W0u * TmU).val.map (BstMonodromy.baseChange (Qp p)) =
      (W0u * TmU).val * (ν' 0).map (algebraMap (Qp p) _) := by
    have key := monodromy_mul_tangentMatrix_relation (G := G) hε ν' T hT
    rw [← hNm] at key
    have k2 := congrArg (W0 G δ N * ·) key
    rw [hWv, mul_Tm_map_NS_baseChange, W0_N hE hg.mon.nil, mul_assoc, ← k2]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hV : (W0u * TmU).val.map (algClosureTensorMap φS) = (W0u * TmU).val * Tm G ε β := by
    rw [hWv, Matrix.map_mul, periodMatrix_map_frobenius a1 hE hf hg.mon hA, Tm_map_tmap_phi hε hf, mul_assoc, mul_assoc, componentDiagonal_mul hε, componentDiagonal_mul hε]
    congr 2; funext ψ l
    simp only [Pi.mul_apply, hβd]
    field_simp [hT0 ψ l]
    rw [mul_comm]
  have hVq := map_frobenius_iterate_mul_eq_diagonal_prod_pow hε hf hV
  simp only [hβ] at hVq
  refine ⟨Int.natCast_dvd_natCast.1 (CycleLengthDvdResidueDegree.dvd_residueDegree hε hf a3 hg.op hHε hRD), rW F (fun l => ∏ χ, α' χ l), ν' 0, 1,
    ⟨PadicHodge.G.isRepL_of hg.op hg.hom hg.cont, H, W0u * TmU, hg.op, le_rfl, hinv, hNrel, fun g hgH a b hd => ?_⟩,
    fun g hgH hd => ?_, ?_⟩
  · rw [hinv g hgH]
    exact rel_r hF0 (fun l => Finset.prod_ne_zero_iff.2 fun χ _ => hα χ l) hVq hd
      (CycleLengthDvdResidueDegree.dvd_deg hε hf a3 hg.op hHε hgH hd)
  · simp only [inv_one, Units.val_one, one_mul, mul_one]
    rw [rW_eq_diagonal_zpow F _ hd, Matrix.diagonal_pow]
    congr 1; funext l
    rw [Pi.pow_apply, Nat.cast_zero, sub_zero, ← Int.natCast_div, zpow_natCast]
    push_cast
    rfl
  · simp [ν']

end SemistableCompatibility
end
