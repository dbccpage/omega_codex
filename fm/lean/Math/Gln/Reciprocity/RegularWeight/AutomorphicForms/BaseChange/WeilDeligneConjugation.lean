import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.DeRhamCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.TrivialDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.RegularAlgebraicCuspForm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.LocalMatching
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.EigenformCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Main
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial
noncomputable section
namespace NonPolarizableAndCovers.WeilDeligneConjugation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem map_conj {T : Type} [CommRing T] [Algebra (_root_.PadicHodge.Qp p) T] (t : T →ₐ[_root_.PadicHodge.Qp p] T) (X : Matrix (Fin n) (Fin n) (_root_.PadicHodge.Qp p))
    (M : Matrix (Fin n) (Fin n) T) :
    (X.map (algebraMap (_root_.PadicHodge.Qp p) T) * M).map t = X.map (algebraMap (_root_.PadicHodge.Qp p) T) * M.map t := by
  ext i j
  simp [_root_.Matrix.mul_apply, Matrix.map_apply, _root_.map_sum, map_mul, AlgHom.commutes]

theorem map_algebraMap_mul₂ {T : Type} [CommRing T] [Algebra (_root_.PadicHodge.Qp p) T] (t : T →ₗ[_root_.PadicHodge.Qp p] T) (X : Matrix (Fin n) (Fin n) (_root_.PadicHodge.Qp p))
    (M : Matrix (Fin n) (Fin n) T) :
    (X.map (algebraMap (_root_.PadicHodge.Qp p) T) * M).map t = X.map (algebraMap (_root_.PadicHodge.Qp p) T) * M.map t := by
  ext i j
  simp only [_root_.Matrix.mul_apply, Matrix.map_apply, _root_.map_sum]
  refine Finset.sum_congr _root_.rfl fun k _ => ?_
  rw [← _root_.Algebra.smul_def, _root_.map_smul, _root_.Algebra.smul_def]

theorem inv_cancel {T : Type} [CommRing T] [Algebra (_root_.PadicHodge.Qp p) T] (X : GL (Fin n) (_root_.PadicHodge.Qp p)) :
    (X⁻¹).val.map (algebraMap (_root_.PadicHodge.Qp p) T) * X.val.map (algebraMap (_root_.PadicHodge.Qp p) T) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, _root_.Units.val_one, Matrix.map_one _ (_root_.map_zero _) (map_one _)]

theorem act_conj {H : Subgroup (_root_.PadicHodge.Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (_root_.PadicHodge.Qp p)) (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹)
    {g : _root_.PadicHodge.Γ p} (hg : g ∈ H) (W : Matrix (Fin n) (Fin n) (_root_.PadicHodge.Qp p ⊗[ℤ_[p]] _root_.PadicHodge.Bst p)) :
    _root_.PadicHodge.act _root_.PadicHodge.σS ρ' g (X.val.map (algebraMap _ _) * W) = X.val.map (algebraMap _ _) * _root_.PadicHodge.act _root_.PadicHodge.σS ρ g W := by
  unfold _root_.PadicHodge.act
  rw [map_conj, h g hg, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
  rw [show ∀ A B C D E : Matrix (Fin n) (Fin n) (_root_.PadicHodge.Qp p ⊗[ℤ_[p]] _root_.PadicHodge.Bst p), A * B * C * (D * E) = A * B * (C * D) * E from
    fun A B C D E => by simp only [Matrix.mul_assoc], inv_cancel, Matrix.mul_one, Matrix.mul_assoc]

theorem isWD_of_conj {H : Subgroup (_root_.PadicHodge.Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (_root_.PadicHodge.Qp p)) (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹)
    {r N} (hw : IsWeilDeligneRepOf H ρ r N) : IsWeilDeligneRepOf H ρ' r N := by
  obtain ⟨h0, H', W, o, le, h3, h4, h5⟩ := hw
  refine ⟨DworkFamily.SatakeParameterLemmas.isRepL_conj X h h0, H', _root_.Matrix.GeneralLinearGroup.map (algebraMap (_root_.PadicHodge.Qp p) (_root_.PadicHodge.Qp p ⊗[ℤ_[p]] _root_.PadicHodge.Bst p)) X * W,
    o, le, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · change _root_.PadicHodge.act _root_.PadicHodge.σS ρ' g (X.val.map (algebraMap _ _) * W.val) = X.val.map (algebraMap _ _) * W.val
    rw [_root_.NonPolarizableAndCovers.WeilDeligneConjugation.act_conj X h (le hg), h3 g hg]
  · change (X.val.map (algebraMap _ _) * W.val).map _ = X.val.map (algebraMap _ _) * W.val * _
    rw [map_algebraMap_mul₂, h4, Matrix.mul_assoc]
  · change (_root_.PadicHodge.act _root_.PadicHodge.σS ρ' g (X.val.map (algebraMap _ _) * W.val)).map _ = (X.val.map (algebraMap _ _) * W.val).map _ * _
    rw [_root_.NonPolarizableAndCovers.WeilDeligneConjugation.act_conj X h hg, ← AlgHom.coe_pow, ← AlgHom.coe_pow, map_conj, map_conj, AlgHom.coe_pow, AlgHom.coe_pow,
      h5 g hg a b hd, Matrix.mul_assoc]

theorem prod_succ (α : Fin n → _root_.PadicHodge.Qp p) (j : Fin n) :
    (∏ l : Fin n, if l.val < j.val + 1 then α l else 1) = (∏ l : Fin n, if l.val < j.val then α l else 1) * α j := by
  have e2 : ∀ l : Fin n, (if l.val < j.val + 1 then α l else 1) =
      (if l.val < j.val then α l else 1) * (if j = l then α l else 1) := fun l => by
    by_cases h1 : l.val < j.val
    · have h3 : j ≠ l := fun e => by subst e; omega
      simp [h1, h3, show l.val < j.val + 1 by omega]
    · by_cases h2 : j = l
      · subst h2; simp
      · have h4 : ¬ l.val < j.val + 1 := fun h => h2 (_root_.Fin.ext (by omega))
        simp [h1, h2, h4]
  rw [Finset.prod_congr _root_.rfl fun l _ => e2 l, Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp

theorem charpoly_eq_prod_of_admissible {H : Subgroup (_root_.PadicHodge.Γ p)} {f : ℕ} {ρ : LRep p n} {α : Fin n → _root_.PadicHodge.Qp p} (hα : ∀ i, α i ≠ 0)
    (hA : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f ρ α) {r} (hw : IsWeilDeligneRepOf H ρ r 0) {g : _root_.PadicHodge.Γ p} (hg : g ∈ H) (hd : Deg g 0 f) :
    (r g).charpoly = ∏ i, (_root_.Polynomial.X - _root_.Polynomial.C (α i)) := by
  obtain ⟨-, hF⟩ := hA
  obtain ⟨-, Y, hY, -⟩ := hF r 0 hw
  obtain ⟨ht, hdiag⟩ := hY g hg hd
  have e1 : (r g).charpoly = ((Y⁻¹).val * r g * Y.val).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, _root_.Units.val_one, Matrix.one_mul]
  rw [e1, Matrix.charpoly_of_isUpperTriangular _ ht]
  refine Finset.prod_congr _root_.rfl fun j _ => ?_
  have hs := hdiag j
  simp only [Fin.val_castSucc, Fin.val_succ] at hs
  rw [prod_succ] at hs
  have hne : (∏ l : Fin n, if l.val < j.val then α l else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => by split_ifs; exact hα l; exact one_ne_zero
  rw [mul_left_cancel₀ hne hs]

end NonPolarizableAndCovers.WeilDeligneConjugation
end
end
section
open scoped NumberField Classical
open NumberField
noncomputable section
namespace NonPolarizableAndCovers.TwistWeightHalfPowers
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl

theorem wt_tw {F : Fld} [NumberField F] (η : AutomorphicRepresentationsGL.Hecke F) (x : ℝ)
    (hinf : ∀ τ : F →+* ℂ, ∃ m : ℤ, η.cusp.inf τ = {(x : ℂ) - m}) :
    ∃ a, (η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-(x : ℂ)))).cusp.Wt a := by
  choose m hm using hinf
  refine ⟨fun τ _ => m τ, fun τ => ⟨fun i j _ => le_rfl, ?_⟩⟩
  rw [RegularReciprocity.HeckeCharacterAttachment.deep.inf, hm τ]
  have u1 : (Finset.univ : Finset (Fin 1)).val = {0} := rfl
  rw [u1]
  simp [AutomorphicRepresentationsGL.rhoB]
  ring

theorem pow_half {q : ℕ} (hq : q ≠ 0) {x : ℝ} {w : ℤ} (hx : x * 2 = w) :
    ((q : ℝ) : ℂ) ^ (x : ℂ) = ((Real.sqrt q : ℝ) : ℂ) ^ w := by
  have q1 := RegularReciprocity.HeckeCharacterAttachment.scal hq hx
  have h0 : ((q : ℝ) : ℂ) ^ (x : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hq (by exact_mod_cast h.1)
  rw [Complex.cpow_neg, mul_inv_eq_one₀ h0] at q1
  exact q1.symm

theorem val_at {F : Fld} [NumberField F] [IsCMField F] (η : AutomorphicRepresentationsGL.Hecke F) {w : ℤ} {x : ℝ} (hx : x * 2 = w) {ω : AutomorphicRepresentationsGL.Hecke F}
    (hω : (η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-(x : ℂ)))).cusp.IsCC ω) (P : Ideal Zb) (hP : P.IsMaximal)
    (hs : (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F P hP)).Sph) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((EichlerShimuraIwahori.SphericalCentralCharacter.ccN 1 ω).loc (RegularReciprocity.TensorDualLaws.pl F P hP)) ∧
      (((EichlerShimuraIwahori.SphericalCentralCharacter.ccN 1 ω).loc (RegularReciprocity.TensorDualLaws.pl F P hP) (SymplecticTransfer.unif (RegularReciprocity.TensorDualLaws.pl F P hP)) : ℂˣ) : ℂ) =
      ((AutomorphicTensorProduct.sat (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F P hP))).map fun z => ((Real.sqrt (DworkFamily.St.qN F P) : ℝ) : ℂ) ^ w * z).prod := by
  have s' : ((η.cusp.twAbs (-(x : ℂ))).loc (RegularReciprocity.TensorDualLaws.pl F P hP)).Sph := RegularReciprocity.HeckeCharacterAttachment.sph_tw RegularReciprocity.HeckeCharacterAttachment.deep η _ hs
  have s'' : ((η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-(x : ℂ)))).cusp.loc (RegularReciprocity.TensorDualLaws.pl F P hP)).Sph := by
    rwa [← RegularReciprocity.HeckeCharacterAttachment.cusp_mul]
  obtain ⟨h1, h2⟩ := EichlerShimuraIwahori.SphericalCentralCharacter.loc_cc _ hω _ s''
  refine ⟨h1, ?_⟩
  rw [h2, ← RegularReciprocity.HeckeCharacterAttachment.cusp_mul, RegularReciprocity.HeckeCharacterAttachment.deep.sat one_pos _ hs s', Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [show SymplecticTransfer.qv (RegularReciprocity.TensorDualLaws.pl F P hP) = (DworkFamily.St.qN F P : ℝ) from RegularReciprocity.HeckeCharacterAttachment.residueCard_point_eq_qN P hP, neg_neg, ← pow_half (RegularReciprocity.HeckeCharacterAttachment.qN_ne_zero P hP) hx]
  norm_num

end NonPolarizableAndCovers.TwistWeightHalfPowers
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open scoped Classical Matrix Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LocalLevelStep

theorem over_ex {k : Fld} [NumberField k] (w : AdelicSymplecticBasics.Pl k) : Nonempty (UnitarySimilitudeShimura.Over k w) := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 k) Zb) (by simpa using hx)
    simp [this])
  exact ⟨⟨P, hP, hPv.symm⟩⟩

theorem levAt_of {K : Fld} [NumberField K] [IsCMField K] {n : ℕ} (Pi : Cusp K (Fin n)) (u : AdelicSymplecticBasics.Pl K)
    (h1 : (Pi.loc u).Sph) (h2 : (Pi.loc (cP u)).Sph) : LevAt True Pi u ∧ LevAt True Pi (cP u) := by
  have hw : ∀ w, w = u ∨ w = cP u → (True → (Pi.loc w).Sph) ∧ AutomorphicRepresentationsGL.Fixes (Pi.loc w) (AutomorphicRepresentationsGL.Iw w n) := by
    rintro w (rfl | rfl)
    · exact ⟨fun _ => h1, NonPolarizableAndCovers.BaseChangeRegularAlgebraicTwist.fixes_of h1⟩
    · exact ⟨fun _ => h2, NonPolarizableAndCovers.BaseChangeRegularAlgebraicTwist.fixes_of h2⟩
  refine ⟨hw, fun w hw' => hw w ?_⟩
  rcases hw' with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (UnitaryLift.conjPlace_conjPlace₆ u)

theorem loc_step {p n : ℕ} [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (PadicHodge.Γ p)} {f : ℕ}
    {ρL rL : PadicHodge.LRep p n} (Z : GL (Fin n) (PadicHodge.Qp p)) (h : ∀ g ∈ H, ρL g = Z * rL g * Z⁻¹) (hcr : PadicHodge.Crys H rL)
    {α : Fin n → PadicHodge.Qp p} (hα : ∀ i, α i ≠ 0) (hA : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f rL α) :
    DworkFamily.St.IsCrystallineRep H ρL ∧ ∃ r, PadicHodge.IsWeilDeligneRepOf H ρL r 0 ∧ ∀ γ ∈ H, PadicHodge.Deg γ 0 f → (r γ).charpoly = ∏ i, (X - C (α i)) := by
  have hc : PadicHodge.Crys H ρL := DworkFamily.SatakeParameterLemmas.crys_conj Z h hcr
  obtain ⟨r0, J, hw⟩ := hW.ex n H H ρL hc.1 le_rfl (hN.cris n H ρL hc)
  have h0 := PadicHodge.Z.cris_N hw hc
  rw [h0] at hw
  refine ⟨hc, r0, hw, fun γ hγ hd => ?_⟩
  have h' : ∀ g ∈ H, rL g = Z⁻¹ * ρL g * Z⁻¹⁻¹ := by
    intro g hg; rw [h g hg, inv_inv]; group
  exact NonPolarizableAndCovers.WeilDeligneConjugation.charpoly_eq_prod_of_admissible hα hA (NonPolarizableAndCovers.WeilDeligneConjugation.isWD_of_conj Z⁻¹ h' hw) hγ hd

end NonPolarizableAndCovers.LocalLevelStep
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open scoped Classical Matrix Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CompatibilityRankGeTwo
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World NonPolarizableAndCovers.X

theorem p_mem {p : ℕ} [Fact p.Prime] {j₀ : Qb →+* PadicHodge.Qp p} {P₀ : Ideal Zb} (hj : PadicHodge.Ind j₀ P₀) : (p : Zb) ∈ P₀ := by
  refine (hj _).2 ?_
  have e : j₀ ((p : Zb) : Qb) = (p : PadicHodge.Qp p) := by simp
  rw [e, ← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  rw [one_div]
  exact inv_lt_one_of_one_lt₀ this

theorem crystalline_of_iwahori_two_le_rank {A : Prop} (hR : WorldLaws W0) (hLaw : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ SemistableCompatibility.T.WeilDeligneLaws p) (hI : RegularAlgebraicCMIrreducible)
    (hT : SplitPlaceBaseChangeExists A) (hG : NonPolarizableAndCovers.J.GeoB0 True) (hL : IwahoriLocalGlobalCompat) {p : ℕ} [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ)
    (n : ℕ) (ρ : DworkFamily.St.Rep p n) (P : Ideal Zb) (j : Qb →+* Ql p) (f : ℕ) (hn : 2 ≤ n) (hF : IsCMNumberField₂ F) (hrk : W0.rk π = n)
    (ha : Alg (W := W0) {π} w) (hreg : Reg (W := W0) {π}) (hrep : DworkFamily.St.IsRep F ρ) (hss : IsSemisimpleOver F ρ) (hunr : IsUnramifiedAlmostEverywhere F ρ)
    (hmt : FrobeniusSatakeMatch (W := W0) ι {π} w ρ) (hP : P.IsMaximal) (hj : DworkFamily.St.Ind j P) (hq : DworkFamily.St.qN F P = p ^ f)
    (hsph : SphAt A p π P) :
    DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) ∧ ∃ r, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) r 0 ∧
    ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, PadicHodge.Deg γ 0 f → (r γ).charpoly =
      (((W0.sat π P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom := by
  have hpP : (p : Zb) ∈ P := p_mem hj
  obtain ⟨K, iK1, iK2, E₀, Pi, wt, S, α, r, u, v, hFK, hD, hgood, hsphIn, hat, hiso, hvP, hloc, hsu, hscu, hmult⟩ :=
    hT hI p F ι π w n ρ P hF hrk hn ha hreg hrep hss hunr hmt hP hpP hsph
  obtain ⟨B, -, -, L, -⟩ := hR
  have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
  have hFd : IsFiniteOverRat F := by obtain ⟨_, _⟩ := hF; infer_instance
  have hKd : IsFiniteOverRat K := inferInstance
  have hsp : W0.sph π P := hsph P hP hpP (Or.inr ⟨1, Subgroup.one_mem _, (one_smul _ _).symm⟩)
  have h0 : (0 : ℂ) ∉ W0.sat π P := ((L.bas F hFn π).2.2.1 P hP hsp).2.1
  have hu : u ∈ UnitaryTraceFormula.ovP K p := by
    show (p : 𝓞 K) ∈ u.asIdeal
    rw [v.ov, Ideal.mem_comap, map_natCast, hvP]; exact hpP
  have hcu : cP u ∈ UnitaryTraceFormula.ovP K p := (UnitarySimilitudeShimura.E.nat_mem_cPl u p).2 hu
  obtain ⟨v'⟩ := NonPolarizableAndCovers.LocalLevelStep.over_ex (cP u)
  obtain ⟨lv1, lv2⟩ := NonPolarizableAndCovers.LocalLevelStep.levAt_of Pi u hsu hscu
  have hn0 : 0 < n := by omega
  obtain ⟨lo, hi, hb1⟩ := hG K p ι n n Pi wt r r 1 1 u v hn0 hgood hD.wt hsphIn hat hu lv1 hD.rep hD.irr
    (Matrix.one_mul 1) (fun g _ => by rw [Matrix.one_mul, Matrix.mul_one])
  obtain ⟨lo', hi', hb2⟩ := hG K p ι n n Pi wt r r 1 1 (cP u) v' hn0 hgood hD.wt hsphIn hat hcu lv2 hD.rep hD.irr
    (Matrix.one_mul 1) (fun g _ => by rw [Matrix.one_mul, Matrix.mul_one])
  have hqK : DworkFamily.St.qN K P = DworkFamily.St.qN F P := NonPolarizableAndCovers.ResidueDegreeDivisibility.residueCard_eq_of_loc_le_gal B hFd hKd hFK hP hloc
  have hqw : UnitarySimilitudeShimura.qw u = p ^ f := by
    rw [← hq, ← hqK]
    show Nat.card (𝓞 K ⧸ u.asIdeal) = Nat.card (𝓞 K ⧸ P.under (𝓞 K))
    rw [v.ov, hvP]
  have hjv : PadicHodge.Ind j v.P := hvP ▸ hj
  have hA := hL K p ι E₀ n Pi wt S α r u v v' hD hu hb1.2.1 hb2.2.1 j f hjv hqw
  have e : DworkFamily.St.localGaloisSubgroup j F P = PadicHodge.localGaloisComap j K v.P := by
    rw [hvP]; ext g
    exact ⟨fun hg => ⟨hg.1, hloc hg⟩, fun hg => ⟨hg.1, IntermediateField.fixingSubgroup_antitone hFK hg.2⟩⟩
  obtain ⟨Z, hZ⟩ := hiso
  have hconj : ∀ g ∈ PadicHodge.localGaloisComap j K v.P, DworkFamily.St.pullbackToLocalGalois j ρ g = Z * PadicHodge.localPullbackRep j r g * Z⁻¹ := fun g hg => hZ _ hg.2
  have hcr : PadicHodge.Crys (PadicHodge.localGaloisComap j K v.P) (PadicHodge.localPullbackRep j r) := (hb1.1 trivial).2 j hjv
  have hs0 : ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w) ≠ 0 := by
    refine zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
    rw [hq]; exact_mod_cast pow_pos (Fact.out : p.Prime).pos f
  have hα : ∀ i, ι.symm ((SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * α u i) ≠ 0 := fun i => by
    rw [_root_.map_ne_zero]
    have hm : (SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * α u i ∈
        (W0.sat π P).map fun z => (Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z := by
      rw [← hmult]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨z, hz, hz'⟩ := Multiset.mem_map.1 hm
    rw [← hz']
    exact mul_ne_zero hs0 fun h => h0 (h ▸ hz)
  obtain ⟨c1, r0, hw, hch⟩ := NonPolarizableAndCovers.LocalLevelStep.loc_step (hLaw p).1 (hLaw p).2 Z hconj hcr hα hA
  rw [e]
  refine ⟨c1, r0, hw, fun γ hγ hd => ?_⟩
  rw [hch γ hγ hd]
  have e2 : ((W0.sat π P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)) =
      ((W0.sat π P).map fun z => (Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z).map fun y => X - Polynomial.C y := by
    rw [Multiset.map_map]; rfl
  rw [e2, ← hmult, Multiset.map_map, Polynomial.map_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp

end NonPolarizableAndCovers.CompatibilityRankGeTwo
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial
noncomputable section
namespace NonPolarizableAndCovers.RankOneLocalCharpoly
variable {p : ℕ} [Fact p.Prime]

theorem frobeniusMatrix_congr {n f : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g) {A : Matrix (Fin n) (Fin n) (Qp p)}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ' f A := by
  obtain ⟨W, h1, h2⟩ := h
  refine ⟨W, fun g hg => ?_, h2⟩
  have := h1 g hg
  unfold PadicHodge.act at *
  rw [← e g hg]
  exact this

theorem charpoly_one (M : Matrix (Fin 1) (Fin 1) (Qp p)) : M.charpoly = X - C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.det_unique]

theorem loc_one (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hF : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f : ℕ} {ρ : LRep p 1}
    (hc : Crys H ρ) (hrd : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {c : Qp p} (hm : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) c)) :
    ∃ r, IsWeilDeligneRepOf H ρ r 0 ∧ ∀ γ ∈ H, Deg γ 0 f → (r γ).charpoly = X - C c := by
  obtain ⟨r0, J, hw⟩ := hW.ex 1 H H ρ hc.1 le_rfl (hN.cris 1 H ρ hc)
  have h0 := PadicHodge.Z.cris_N hw hc
  rw [h0] at hw
  refine ⟨r0, hw, fun γ hγ hd => ?_⟩
  have m2 := hF.wd 1 H ρ f r0 0 γ hrd hc hw hγ hd
  obtain ⟨Z, hZ⟩ := hF.uniq 1 H ρ f _ _ hc.1.1 hrd hm m2
  have h00 := congrFun (congrFun hZ 0) 0
  have z0 : Z.val 0 0 ≠ 0 := by
    have := (Matrix.isUnits_det_units Z).ne_zero
    rwa [Matrix.det_unique] at this
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
  rw [charpoly_one, mul_right_cancel₀ z0 (h00.trans (mul_comm _ _))]

end NonPolarizableAndCovers.RankOneLocalCharpoly
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.RankOneInfinityType
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem bridge {F : Fld} [NumberField F] (π : W0.C F) (hrk : W0.rk π = 1) : ∃ η : AutomorphicRepresentationsGL.Hecke F,
    (∀ Q (hQ : Q.IsMaximal), W0.sat π Q = AutomorphicTensorProduct.sat (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F Q hQ)) ∧
      (W0.sph π Q ↔ (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F Q hQ)).Sph)) ∧
    ∀ j : Qb →+* ℂ, W0.inf π j = η.cusp.inf (j.comp (algebraMap F Qb)) := by
  obtain ⟨fd, ⟨⟨m, Pc⟩, hm0, hu⟩⟩ := π
  change m = 1 at hrk
  subst hrk
  obtain ⟨η, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke Pc
  exact ⟨η, fun Q hQ => ⟨RegularReciprocity.TensorDualLaws.sat_eq _ Q hQ, RegularReciprocity.TensorDualLaws.sph_iff _ Q hQ⟩, fun j => rfl⟩

theorem inf_of {F : Fld} [NumberField F] (L : W0.Laws) (hFn : Nice F) (π : W0.C F) (hrk : W0.rk π = 1) {w : ℤ}
    (ha : Alg (W := W0) {π} w) (η : AutomorphicRepresentationsGL.Hecke F) (hinf : ∀ j : Qb →+* ℂ, W0.inf π j = η.cusp.inf (j.comp (algebraMap F Qb))) :
    ∀ τ : F →+* ℂ, ∃ m : ℤ, η.cusp.inf τ = {(((w : ℝ) / 2 : ℝ) : ℂ) - m} := by
  intro τ
  obtain ⟨j, rfl⟩ := NonPolarizableAndCovers.BaseChangeRegularAlgebraicTwist.ext_emb τ
  have hc : (W0.inf π j).card = 1 := ((L.bas F hFn π).2.2.2.2 j).1.trans hrk
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 hc
  obtain ⟨m, hm⟩ := ha j z (by
    show z ∈ ({π} : Multiset (W0.C F)).bind fun π => W0.inf π j
    rw [Multiset.singleton_bind, hz]; exact Multiset.mem_singleton_self z)
  refine ⟨m, ?_⟩
  rw [← hinf, hz, hm]
  push_cast
  ring_nf

theorem charpoly_one' {K : Type} [Field K] (M : Matrix (Fin 1) (Fin 1) K) : M.charpoly = X - C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.det_unique]

theorem nu_eq {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (π : W0.C F) {w : ℤ}
    (ρ : DworkFamily.St.Rep p 1) (η : AutomorphicRepresentationsGL.Hecke F) {x : ℝ} (hx : x * 2 = w)
    (hsat : ∀ Q (hQ : Q.IsMaximal), W0.sat π Q = AutomorphicTensorProduct.sat (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F Q hQ)) ∧
      (W0.sph π Q ↔ (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F Q hQ)).Sph))
    (hae : AEv (W0.sph π)) (hcard : ∀ Q, Q.IsMaximal → W0.sph π Q → (W0.sat π Q).card = 1)
    (hrep : DworkFamily.St.IsRep F ρ) (hmt : FrobeniusSatakeMatch (W := W0) ι {π} w ρ) {ω : AutomorphicRepresentationsGL.Hecke F}
    (hω : (η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-(x : ℂ)))).cusp.IsCC ω) {a ν} (hν : LocalCoefficients.IsRChar ι (EichlerShimuraIwahori.SphericalCentralCharacter.ccN 1 ω) a ν) :
    ∀ g ∈ DworkFamily.St.Gal F, ((ν g : Ol p) : Ql p) = (ρ g).val 0 0 := by
  intro g hg
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance hν.rc.1.2.2
    (((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hrep.2) ?_ hg
  obtain ⟨B1, h1⟩ := hmt
  obtain ⟨B2, h2⟩ := hae
  refine ⟨B1 ∪ B2 ∪ {p}, fun Q hQ hO φ hφ => ?_⟩
  have o1 : DworkFamily.St.Off B1 Q := fun q hq => hO q (by simp [hq])
  have o2 : DworkFamily.St.Off B2 Q := fun q hq => hO q (by simp [hq])
  have hpQ : (p : Zb) ∉ Q := hO p (by simp) Fact.out
  have hs := h2 Q hQ o2
  have hM := h1 Q hQ o1 φ hφ
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (hcard Q hQ hs)
  have e1 : satI (W := W0) {π} Q = W0.sat π Q := Multiset.singleton_bind _ _
  rw [e1, hz, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    charpoly_one'] at hM
  have hr := C_injective (sub_right_injective hM)
  have hsp : (η.cusp.loc (RegularReciprocity.TensorDualLaws.pl F Q hQ)).Sph := ((hsat Q hQ).2).1 hs
  obtain ⟨hU, hV⟩ := NonPolarizableAndCovers.TwistWeightHalfPowers.val_at η hx hω Q hQ hsp
  rw [← (hsat Q hQ).1, hz, Multiset.map_singleton, Multiset.prod_singleton] at hV
  have m : φ⁻¹ ∈ (AutomorphicRepresentationsGL.ptk F Q hQ).W := inv_mem (mem_weilGroup_of_isFrob hφ)
  have dg : deg F Q φ⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
  have c := hν.rc.2 Q hQ hpQ ⟨_, m⟩
  have vf := EichlerShimuraIwahori.RankOneFrobeniusValue.val_frob (x := AutomorphicRepresentationsGL.ptk F Q hQ) ((EichlerShimuraIwahori.SphericalCentralCharacter.ccN 1 ω).loc _) hU ⟨_, m⟩ dg
  show ((ν φ⁻¹ : Ol p) : Ql p) = (ρ φ⁻¹).val 0 0
  rw [hr]
  refine ι.injective ?_
  change ι _ = ι (ι.symm _)
  rw [RingEquiv.apply_symm_apply]
  exact c.trans ((congrArg Units.val vf).trans hV)

end NonPolarizableAndCovers.RankOneInfinityType
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.CompatibilityRankOne
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World NonPolarizableAndCovers.X

theorem crystalline_of_iwahori_rank_one {A : Prop} (hR : WorldLaws W0) (hLaw : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ SemistableCompatibility.T.WeilDeligneLaws p) (hR1 : EichlerShimuraIwahori.R1)
    (hRD : EichlerShimuraIwahori.RDw) (hFL : ∀ (l : ℕ) [Fact l.Prime], EichlerShimuraIwahori.Laws l) {p : ℕ} [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ)
    (π : W0.C F) (w : ℤ) (ρ : DworkFamily.St.Rep p 1) (P : Ideal Zb) (j : Qb →+* Ql p) (f : ℕ) (hF : IsCMNumberField₂ F)
    (hrk : W0.rk π = 1) (ha : Alg (W := W0) {π} w) (hrep : DworkFamily.St.IsRep F ρ) (hmt : FrobeniusSatakeMatch (W := W0) ι {π} w ρ)
    (hP : P.IsMaximal) (hj : DworkFamily.St.Ind j P) (hq : DworkFamily.St.qN F P = p ^ f) (hsph : SphAt A p π P) :
    DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) ∧ ∃ r, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) r 0 ∧
    ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, PadicHodge.Deg γ 0 f → (r γ).charpoly =
      (((W0.sat π P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom := by
  have hpP : (p : Zb) ∈ P := NonPolarizableAndCovers.CompatibilityRankGeTwo.p_mem hj
  obtain ⟨B, -, -, L, -⟩ := hR
  have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
  obtain ⟨nf, cm⟩ := hF
  have hsp : W0.sph π P := hsph P hP hpP (Or.inr ⟨1, Subgroup.one_mem _, (one_smul _ _).symm⟩)
  obtain ⟨η, hsat, hinf⟩ := NonPolarizableAndCovers.RankOneInfinityType.bridge π hrk
  have hx : ((w : ℝ) / 2) * 2 = w := by ring
  obtain ⟨a, ha'⟩ := NonPolarizableAndCovers.TwistWeightHalfPowers.wt_tw η ((w : ℝ) / 2) (NonPolarizableAndCovers.RankOneInfinityType.inf_of L hFn π hrk ha η hinf)
  obtain ⟨ω, hω⟩ := (η.mul (AutomorphicRepresentationsGL.Hecke.abs F (-((((w : ℝ) / 2 : ℝ)) : ℂ)))).cusp.exists_cc
  have al : LocalCoefficients.Alg (EichlerShimuraIwahori.SphericalCentralCharacter.ccN 1 ω) _ := LocalCoefficients.Det.alg_twistByAbsTriangularPower (π := ⟨F, inferInstance, _⟩) ha' hω
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ al ι
  have hcard : ∀ Q, Q.IsMaximal → W0.sph π Q → (W0.sat π Q).card = 1 := fun Q hQ hs =>
    ((L.bas F hFn π).2.2.1 Q hQ hs).1.trans hrk
  have hden := NonPolarizableAndCovers.RankOneInfinityType.nu_eq ι π ρ η hx hsat (L.bas F hFn π).2.1 hcard hrep hmt hω hν
  obtain ⟨hU, hV⟩ := NonPolarizableAndCovers.TwistWeightHalfPowers.val_at η hx hω P hP ((hsat P hP).2.1 hsp)
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (hcard P hP hsp)
  rw [← (hsat P hP).1, hz, Multiset.map_singleton, Multiset.prod_singleton] at hV
  let v : UnitarySimilitudeShimura.Over F (RegularReciprocity.TensorDualLaws.pl F P hP) := ⟨P, hP, rfl⟩
  obtain ⟨cr, fm⟩ := hR1 F p ι _ _ ν _ v hν hpP hU
  have hf : UnitarySimilitudeShimura.qw (RegularReciprocity.TensorDualLaws.pl F P hP) = p ^ f := hq
  have hjv : PadicHodge.Ind j v.P := hj
  have eq : ∀ g ∈ PadicHodge.localGaloisComap j F v.P, PadicHodge.localPullbackRep j (r1 ν) g = DworkFamily.St.pullbackToLocalGalois j ρ g := fun g hg => by
    refine Units.ext ?_
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact (LocalCoefficients.Gal.gen_r1 _ _).trans (hden _ hg.2)
  have hc : PadicHodge.Crys (PadicHodge.localGaloisComap j F v.P) (DworkFamily.St.pullbackToLocalGalois j ρ) := EichlerShimuraIwahori.CrystallineDeterminantScalar.crys_congr eq (cr.2 j hjv)
  have hrd := ((hRD p F _ v hpP).2 j hjv f hf).1
  obtain ⟨r0, hw, hch⟩ := NonPolarizableAndCovers.RankOneLocalCharpoly.loc_one (hLaw p).1 (hLaw p).2 (hFL p) hc hrd
    (NonPolarizableAndCovers.RankOneLocalCharpoly.frobeniusMatrix_congr eq (fm j hjv f hf))
  refine ⟨hc, r0, hw, fun γ hγ hd => ?_⟩
  rw [hch γ hγ hd, hz, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, hV]
  rfl

end NonPolarizableAndCovers.CompatibilityRankOne
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open scoped Classical Matrix Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

theorem crystallineOfIwahoriCompat_of_laws (hRD : EichlerShimuraIwahori.RDw) (hFL : ∀ (l : ℕ) [Fact l.Prime], EichlerShimuraIwahori.Laws l) : CrystallineOfIwahoriCompat := by
  intro A hR hLaw hR1 hI hT hG hL p _ F ι π w n ρ P j f hF hrk ha hreg hrep hss hunr hmt hP hj hq hsph
  by_cases h2 : 2 ≤ n
  · exact NonPolarizableAndCovers.CompatibilityRankGeTwo.crystalline_of_iwahori_two_le_rank hR hLaw hI hT hG hL F ι π w n ρ P j f h2 hF hrk ha hreg hrep hss hunr hmt hP hj hq hsph
  · have hFn : Nice F := by obtain ⟨i, c⟩ := hF; exact ⟨i, Or.inr c⟩
    have h0 : 0 < W0.rk π := (hR.2.2.2.1.bas F hFn π).1
    obtain rfl : n = 1 := by omega
    exact NonPolarizableAndCovers.CompatibilityRankOne.crystalline_of_iwahori_rank_one hR hLaw hR1 hRD hFL F ι π w ρ P j f hF hrk ha hrep hmt hP hj hq hsph

theorem crystallineOfIwahoriCompat_holds : CrystallineOfIwahoriCompat := crystallineOfIwahoriCompat_of_laws EichlerShimuraIwahori.rDw fun l _ => EichlerShimuraIwahori.laws_holds l

end NonPolarizableAndCovers.X
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace IwahoriBaseChangeTower
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem iwahoriTower_true_of_laws_of_refinements (h : WorldLaws W0) (I : IwahoriRefinements) : NonPolarizableAndCovers.X.SplitPlaceBaseChangeExists True := by
  intro hIrr p _ F ι π w n ρ P hNice hrk hn2 hAlg hReg hρ hSS hUnr hMt hP hpP hsph
  obtain ⟨i1, i2⟩ := hNice
  obtain ⟨B, hH, hHP, L, C⟩ := h
  have hF : Nice F := ⟨inferInstance, Or.inr inferInstance⟩
  have hn : 0 < n := by omega
  obtain ⟨Ts, hTs⟩ := (L.bas F hF π).2.1
  obtain ⟨Tu, hTu⟩ := id hUnr
  obtain ⟨Tm, hTm⟩ := id hMt
  set T : Finset ℕ := insert p (insert (SplitPrimeIrreducibleConj.otherP p) (Ts ∪ Tu ∪ Tm)) with hTdef
  obtain ⟨Y, fY, nY, hY⟩ := QuadraticCuspidalBaseChange.exists_nz B inferInstance ρ hρ hn
  obtain ⟨k₁, i3, i4, E₀, S₁⟩ := QuadraticTowerIteration.start (T := T) (M := 2 * n - 1) B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY
  set J : ℕ := 2 * (n ^ 2 + 4) * Module.finrank ℚ F + 4 * Module.finrank ℚ F + 2 * (2 * n - 1) + 8 with hJ
  obtain ⟨K, i5, i6, S, hdeg, rq⟩ := QuadraticTowerIteration.iter B L C UnitaryTraceFormula.qF ι w ρ hρ hUnr hMt fY nY hY J S₁
  have f1 : 0 < Module.finrank ℚ k₁ := Module.finrank_pos
  have hD : J ≤ Module.finrank ℚ K := by
    have t1 := Nat.lt_two_pow_self (n := J + 1)
    have t2 : 2 ^ (J + 1) ≤ 2 ^ (J + 1) * Module.finrank ℚ k₁ := Nat.le_mul_of_pos_right _ f1
    omega
  have bl := UnitaryTraceFormula.pLC.1 K E₀ (2 * n - 1) p Fact.out S.gd rq (le_trans (by omega) hD)
  have hK : Nice K := ⟨inferInstance, Or.inr inferInstance⟩
  obtain ⟨πK, hbc⟩ := S.bc
  obtain ⟨Pi, wt, r, X, hwt, hat, hX, hsat⟩ :=
    BaseChangeSatakeComparison.bridge ⟨B, hH, hHP, L, C⟩ ι S.le π πK hbc w n ρ hrk hAlg hReg hρ hSS hUnr hMt
  have hPL := UnitaryTraceFormula.pLC.2.2.1 K
  obtain ⟨u, v, hvP⟩ := hPL.1 P hP
  have sphK : ∀ Q : Ideal Zb, Q.IsMaximal → W0.sph π Q → W0.sph πK Q := fun Q hQ hs =>
    (BaseChangeLocalMatching.sph_single πK Q).1 (L.bcx F K hF hK S.le {π} {πK} hbc Q hQ ((BaseChangeLocalMatching.sph_single π Q).2 hs)).1
  have sph_ov : ∀ a ∈ UnitaryTraceFormula.ovP K p, (Pi.loc a).Sph := fun a ha => by
    let va : UnitarySimilitudeShimura.Over K a := Classical.choice (hPL.2.2.1 a)
    exact (hsat a va (sphK _ va.max (hsph va.P va.max ((hPL.2.2.2.1 a va p).1 ha) (Or.inl trivial)))).1
  let α : Pl K → Fin n → ℂ := fun a => if hα : ∃ x, HasIwahoriEigenvector (Pi.loc a) x then hα.choose else 0
  have hα : ∀ a ∈ UnitaryTraceFormula.ovP K p, HasIwahoriEigenvector (Pi.loc a) (α a) := fun a ha => by
    have ex := (I K a n (Pi.loc a) hn (TameTaylorWilesSystems.SupercuspidalCongruence.good_loc Pi a)).1 (BaseChangeRegularAlgebraicTwist.fixes_of (sph_ov a ha))
    simp only [α, dif_pos ex]
    exact ex.choose_spec
  have hS : ∀ a : Pl K, a ∈ (BaseChangeRegularAlgebraicTwist.fin_off (K := K) T).toFinset ↔ ∃ l ∈ T, l.Prime ∧ (l : 𝓞 K) ∈ a.asIdeal :=
    fun a => Set.Finite.mem_toFinset _
  have hu_ov : u ∈ UnitaryTraceFormula.ovP K p := (hPL.2.2.2.1 u v p).2 (hvP ▸ hpP)
  have rk : rank ({πK} : W0.I K) = rank ({π} : W0.I F) := (((C.a F hF).2.2 K hK S.le).1 {π} {πK} hbc).1
  have hrkK : W0.rk πK = n := by
    rw [QuadraticCuspidalBaseChange.rank_single, QuadraticCuspidalBaseChange.rank_single] at rk
    exact rk.trans hrk
  have hmK : FrobeniusSatakeMatch ι {πK} w ρ := (((C.m F hF p ι n {π} w ρ hρ hUnr).2 hMt).2.2.2.1 K {πK} hK S.le).1 hbc
  have oK := (B.ops p n F ρ inferInstance hρ).2.2.2.2.2 K inferInstance S.le
  have hss' : RegularReciprocity.St.IsSemisimpleOver K ρ := (B.bn p n F ρ inferInstance hρ).2.2.1 K inferInstance S.le hSS
  have hinf : ∀ j, isobaricInfinityType ({πK} : W0.I K) j = isobaricInfinityType ({π} : W0.I F) j := L.baseChangeInput F K hF hK S.le {π} {πK} hbc
  have algK : Alg (W := W0) {πK} w := fun j z hz => hAlg j z (by rw [← hinf j]; exact hz)
  have regK : Reg (W := W0) {πK} := fun j => by rw [hinf j]; exact hReg j
  have irrK := hIrr p K ι πK w n ρ ⟨i5, i6⟩ hrkK algK regK oK.1 hss' (oK.2.2.2.1 hUnr) hmK
  refine ⟨K, i5, i6, E₀, Pi, wt, (BaseChangeRegularAlgebraicTwist.fin_off (K := K) T).toFinset, α, r, u, v, S.le, ?_, ?_, ?_, hat,
    ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩, hvP, S.sp P hP hpP, sph_ov u hu_ov,
    sph_ov _ (BaseChangeTowerExistence.conjugate_place_mem_ovP hu_ov), ?_⟩
  · refine ⟨hn2, ⟨bl.1, ?_, ?_⟩, ?_, ?_, ?_, ?_, hwt, hα, hat.1, SplitPrimeIrreducibleConj.irr_conj hX irrK, ?_⟩
    · have := bl.2.1
      rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
    · obtain ⟨d, δ, hd, hδ, hsq⟩ := S.gd.two
      exact ⟨d, ⟨δ, S.gd.le hδ⟩, hd, Subtype.ext (by push_cast; exact hsq)⟩
    · intro a ha
      obtain ⟨l, hl, hlp, hla⟩ := (hS a).1 ha
      let va : UnitarySimilitudeShimura.Over K a := Classical.choice (hPL.2.2.1 a)
      have h1 := S.ts l hl hlp va.P va.max ((hPL.2.2.2.1 a va l).1 hla)
      have h2 := UnitaryTraceFormula.pLC.2.1 K E₀ a va S.gd.iq S.gd.le
      exact ⟨h2.1 h1, h2.2 (h2.1 h1), (hS _).2 ⟨l, hl, hlp, (UnitarySimilitudeShimura.E.nat_mem_cPl a l).2 hla⟩⟩
    · exact fun a ha => (hS a).2 ⟨p, by simp [hTdef], Fact.out, ha⟩
    · obtain ⟨Q, hQ, hqQ⟩ := SplitPrimeIrreducibleConj.exMax _ (SplitPrimeIrreducibleConj.otherP_prime p)
      obtain ⟨a, va, hva⟩ := hPL.1 Q hQ
      refine ⟨a, (hS a).2 ⟨SplitPrimeIrreducibleConj.otherP p, by simp [hTdef], SplitPrimeIrreducibleConj.otherP_prime p, (hPL.2.2.2.1 a va _).2 (hva ▸ hqQ)⟩,
        fun hpa => ?_⟩
      exact SplitPrimeIrreducibleConj.not_both Fact.out (SplitPrimeIrreducibleConj.otherP_prime p) (SplitPrimeIrreducibleConj.otherP_ne p) hQ (hva ▸ (hPL.2.2.2.1 a va p).1 hpa) hqQ
    · intro a ha
      have c1 := SplitFieldEmbeddingCount.card_embeddings_over_place_le_finrank ι S.le S.sp a
      have c2 : 2 * (n ^ 2 + 4) * Module.finrank ℚ F ≤ J := by rw [hJ]; linarith
      calc 2 * (n ^ 2 + 4) * (Finset.univ.filter fun τ => OvT ι τ a).card ≤ 2 * (n ^ 2 + 4) * Module.finrank ℚ F :=
            Nat.mul_le_mul_left _ c1
        _ ≤ Module.finrank ℚ K := c2.trans hD
    · intro a ha
      have ha' : a ∉ {u : Pl K | ∃ l ∈ T, l.Prime ∧ (l : 𝓞 K) ∈ u.asIdeal} := fun h' => ha ((hS a).2 h')
      have off : ∀ va : UnitarySimilitudeShimura.Over K a, DworkFamily.St.Off Ts va.P ∧ DworkFamily.St.Off Tu va.P ∧ DworkFamily.St.Off Tm va.P := fun va => by
        have o := BaseChangeRegularAlgebraicTwist.off_of ha' va
        exact ⟨fun l hl => o l (by simp [hTdef, hl]), fun l hl => o l (by simp [hTdef, hl]),
          fun l hl => o l (by simp [hTdef, hl])⟩
      refine ⟨?_, fun va => ?_⟩
      · let va : UnitarySimilitudeShimura.Over K a := Classical.choice (hPL.2.2.1 a)
        exact (hsat a va (sphK _ va.max (hTs va.P va.max (off va).1))).1
      · obtain ⟨o1, o2, o3⟩ := off va
        have hu' := hTu va.P va.max o2
        have mt := BaseChangeLocalMatching.baseChange_matching_at_spherical_place B L ι S.le π πK hbc w ρ hρ va.max (hTs va.P va.max o1) hu' (hTm va.P va.max o3)
        have st := hsat a va mt.1
        refine DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX (fun g hg => hu' g ⟨hg.1, CharactersWithLocalConditions.Gal_anti S.le hg.2⟩) fun φ hφ => ?_
        have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
        rw [mt.2 φ hφ, Polynomial.map_map, hid, Polynomial.map_id, BaseChangeLocalMatching.sat_single, UnitaryTraceFormula.NormalizedHeckePolynomial]
        have e := congrArg (fun s => (s.map fun t => Polynomial.X - Polynomial.C t).prod) st.2
        simp only [Multiset.map_map, Function.comp_def] at e
        exact e.symm
  · refine ⟨⟨E₀, bl.1⟩, ?_, fun a ha => ⟨bl.2.2 a ha, ?_⟩, fun h => absurd trivial h⟩
    · have := bl.2.1
      rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
    · have c1 := SplitFieldEmbeddingCount.card_embeddings_over_place_le_finrank ι S.le S.sp a
      have c0 : 4 * Module.finrank ℚ F ≤ J := by
        rw [hJ]; exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have c3 : 4 * Module.finrank ℚ F ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) :=
        le_trans c0 (hD.trans_eq (BaseChangeTowerExistence.two_mul_card_CP_eq_finrank K).symm)
      calc 2 * (Finset.univ.filter fun τ => OvT (k := K) ι τ a).card ≤ 2 * Module.finrank ℚ F := by omega
        _ ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := by omega
  · intro a ha
    let va : UnitarySimilitudeShimura.Over K a := Classical.choice (hPL.2.2.1 a)
    refine (hsat a va (sphK _ va.max ?_)).1
    by_contra hs
    have ho : ¬ DworkFamily.St.Off T va.P := fun o => hs (hTs va.P va.max fun l hl => o l (by simp [hTdef, hl]))
    simp only [DworkFamily.St.Off, not_forall, not_not] at ho
    obtain ⟨l, hl, hlp, hlv⟩ := ho
    have h1 := S.ts l hl hlp va.P va.max hlv
    have h2 := UnitaryTraceFormula.pLC.2.1 K E₀ a va S.gd.iq S.gd.le
    exact h2.2 (h2.1 h1) ha
  · have sP : W0.sph π P := hsph P hP hpP (Or.inl trivial)
    have ex := ((I K u n (Pi.loc u) hn (TameTaylorWilesSystems.SupercuspidalCongruence.good_loc Pi u)).2.2 (α u) (hα u hu_ov)).2.1 (sph_ov u hu_ov)
    have s2 := (hsat u v (by rw [hvP]; exact sphK P hP sP)).2
    rw [hvP] at s2
    have x := (L.bcx F K hF hK S.le {π} {πK} hbc P hP ((BaseChangeLocalMatching.sph_single π P).2 sP)).2
    rw [BaseChangeLocalMatching.sat_single, BaseChangeLocalMatching.sat_single] at x
    have qeq : DworkFamily.St.qN K P = DworkFamily.St.qN F P := by
      have := SplitPrimeIrreducibleConj.residueCard_eq_of_split S.le v (by rw [hvP]; exact S.sp P hP hpP)
      rwa [hvP] at this
    have hq1 := RegularReciprocity.AlmostEverywherePowerSumMatching.q_gt B (RegularReciprocity.AlmostEverywherePowerSumMatching.fin_of_nice hF) hP
    have hrel := RegularReciprocity.AlmostEverywherePowerSumMatching.q_rel B (RegularReciprocity.AlmostEverywherePowerSumMatching.fin_of_nice hF) (RegularReciprocity.AlmostEverywherePowerSumMatching.fin_of_nice hK) S.le hP
    rw [qeq] at hrel
    have hd1 : resDeg K P / resDeg F P = 1 := Nat.pow_right_injective hq1 (by simpa using hrel.symm)
    rw [hd1] at x
    calc (Finset.univ.val.map fun i => (SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * α u i)
        = (AutomorphicTensorProduct.sat (Pi.loc u)).map (fun a => (SymplecticTransfer.qv u : ℂ) ^ (((n : ℂ) - 1) / 2) * a) := by
          rw [ex, Multiset.map_map]; rfl
      _ = _ := s2
      _ = _ := by rw [x, qeq, Multiset.map_map]; simp

end IwahoriBaseChangeTower
end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers.X
theorem iwahoriTower_true_of_laws (h : NonPolarizableAndCovers.WorldLaws RegularReciprocity.W0) : SplitPlaceBaseChangeExists True := NonPolarizableAndCovers.IwahoriBaseChangeTower.iwahoriTower_true_of_laws_of_refinements h EichlerShimuraIwahori.iwahori_local_statement_holds
end NonPolarizableAndCovers.X
end
