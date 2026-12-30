import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.FixedVectorRefinement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.MonomialRepresentationLines
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
def lin : GL (Fin N) (Ql p) →* ((Fin N → Ql p) ≃ₗ[Ql p] (Fin N → Ql p)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv (Ql p) (Fin N → Ql p)).toMonoidHom.comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom
theorem lin_apply (A : GL (Fin N) (Ql p)) (v : Fin N → Ql p) : lin A v = A.val *ᵥ v := by
  simp [lin, Matrix.GeneralLinearGroup.toLin]

def IsPotentiallyScalar (k : Fld) (r : Rep N (Ol p)) : Prop :=
  ∃ L : Fld, FiniteDimensional ℚ L ∧ CharactersWithLocalConditions.Gal L ≤ CharactersWithLocalConditions.Gal k ∧
    ∀ g ∈ CharactersWithLocalConditions.Gal L, ∃ c : Ql p, ∀ v, (gen r g).val *ᵥ v = c • v
def IsMonomialRep (k : Fld) (r : Rep N (Ol p)) : Prop :=
  ∃ S : Finset (Submodule (Ql p) (Fin N → Ql p)), S.card = N ∧ (∀ l ∈ S, Module.finrank (Ql p) l = 1) ∧
    S.sup id = ⊤ ∧
    (∀ g ∈ CharactersWithLocalConditions.Gal k, ∀ l ∈ S, l.map ((lin (gen r g)) : (Fin N → Ql p) →ₗ[Ql p] (Fin N → Ql p)) ∈ S) ∧
    ∀ l ∈ S, ∀ l' ∈ S, ∃ g ∈ CharactersWithLocalConditions.Gal k, l.map ((lin (gen r g)) : (Fin N → Ql p) →ₗ[Ql p] (Fin N → Ql p)) = l'
section
variable {k : Fld} {r : Rep N (Ol p)}
theorem gen_mul (hr : IsRep (CharactersWithLocalConditions.Gal k) r) {a b : G} (ha : a ∈ CharactersWithLocalConditions.Gal k) (hb : b ∈ CharactersWithLocalConditions.Gal k) :
    gen r (a * b) = gen r a * gen r b := by
  simp [gen, hr.1 a ha b hb, map_mul]
theorem rep_one (hr : IsRep (CharactersWithLocalConditions.Gal k) r) : r 1 = 1 := by
  have h1 := hr.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h1
  exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
theorem gen_one (hr : IsRep (CharactersWithLocalConditions.Gal k) r) : gen r 1 = 1 := by
  simp [gen, rep_one hr]
def galoisRepLinearEquivHom (hr : IsRep (CharactersWithLocalConditions.Gal k) r) : CharactersWithLocalConditions.Gal k →* ((Fin N → Ql p) ≃ₗ[Ql p] (Fin N → Ql p)) where
  toFun g := lin (gen r g)
  map_one' := by simp [gen_one hr]
  map_mul' a b := by simp [gen_mul hr a.2 b.2]
theorem galoisRepLinearEquivHom_apply (hr : IsRep (CharactersWithLocalConditions.Gal k) r) (g : CharactersWithLocalConditions.Gal k) (v : Fin N → Ql p) :
    galoisRepLinearEquivHom hr g v = (gen r g).val *ᵥ v := lin_apply _ _
end
end EichlerShimuraIwahori.MonomialRepresentationLines
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialOfRoots
theorem hp_of_roots {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
    (w : Pl k) (α : Fin (n + 1) → ℂ) (a : Fin (n + 1) → Ql p)
    (h : Finset.univ.val.map (fun i : Fin (n + 1) => ι (a i)) =
      (ms α).map (fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z)) :
    (∏ i : Fin (n + 1), (X - C (a i))).map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (ms α) := by
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [Finset.prod_eq_multiset_prod]
  have h2 := congrArg (Multiset.map fun z : ℂ => X - C z) h
  simp only [Multiset.map_map, Function.comp_def] at h2
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Multiset.map_map]
  simp only [Function.comp_def]
  convert congrArg Multiset.prod h2 using 2 <;> rfl
end EichlerShimuraIwahori.HeckePolynomialOfRoots
end
end
section
open scoped NumberField Matrix Classical
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CliffordScalarOrMonomial
open MonomialRepresentationLines
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem gal_normal (K : Fld) : (CharactersWithLocalConditions.Gal (IntermediateField.normalClosure ℚ K Qb)).Normal := by
  unfold CharactersWithLocalConditions.Gal
  exact (InfiniteGalois.normal_iff_isGalois _).2 (IsGalois.normalClosure ℚ K Qb)

theorem scal_or_mono (k : Fld) (r : Rep N (Ol p)) (hN : N.Prime) (hr : IsRep (CharactersWithLocalConditions.Gal k) r)
    (hI : Irr (CharactersWithLocalConditions.Gal k) (gen r)) (hS : ¬ IwahoriCharpolyStatements.IsStronglyIrreducible k r) : IsPotentiallyScalar k r ∨ IsMonomialRep k r := by
  unfold IwahoriCharpolyStatements.IsStronglyIrreducible at hS
  push Not at hS
  obtain ⟨K, fK, hKk, hK⟩ := hS
  set L := IntermediateField.normalClosure ℚ K Qb with hL
  have fL : FiniteDimensional ℚ L := by rw [hL]; infer_instance
  have hLK : CharactersWithLocalConditions.Gal L ≤ CharactersWithLocalConditions.Gal K := IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure K)
  have hnorm := gal_normal K
  set φ := galoisRepLinearEquivHom hr with hφ
  have key := CharactersWithLocalConditions.clifford (Ql p) (Fin N → Ql p) φ.range (((CharactersWithLocalConditions.Gal L).subgroupOf (CharactersWithLocalConditions.Gal k)).map φ)
    (by rw [Module.finrank_fin_fun]; exact hN)
    (fun W hW => hI W fun h hh v hv => by
      have := hW (φ ⟨h, hh⟩) ⟨_, rfl⟩ v hv
      rwa [hφ, galoisRepLinearEquivHom_apply] at this)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨a * b * a⁻¹, ?_, by simp⟩
      simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hb ⊢
      simpa using hnorm.conj_mem _ hb a)
  rcases key with H | H | ⟨S, hc, h1, hs, hp, ht⟩
  · exfalso
    apply hK
    intro W hW
    apply H W
    rintro _ ⟨b, hb, rfl⟩ v hv
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hb
    rw [hφ, galoisRepLinearEquivHom_apply]
    exact hW b (hLK hb) v hv
  · left
    refine ⟨L, fL, hLK.trans hKk, fun g hg => ?_⟩
    have hgk : g ∈ CharactersWithLocalConditions.Gal k := hKk (hLK hg)
    obtain ⟨c, hc⟩ := H (φ ⟨g, hgk⟩) ⟨⟨g, hgk⟩, by simpa [Subgroup.mem_subgroupOf] using hg, rfl⟩
    exact ⟨c, fun v => by rw [← hc v, hφ, galoisRepLinearEquivHom_apply]⟩
  · right
    rw [Module.finrank_fin_fun] at hc
    refine ⟨S, hc, h1, hs, fun g hg l hl => hp (φ ⟨g, hg⟩) ⟨_, rfl⟩ l hl, fun l hl l' hl' => ?_⟩
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := ht l hl l' hl'
    exact ⟨a, a.2, h⟩
end EichlerShimuraIwahori.CliffordScalarOrMonomial
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.InducedCharpolyCompatibility
open MonomialRepresentationLines IwahoriCharpolyStatements
def NotScalarOnOpenSubgroup : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → Irr (CharactersWithLocalConditions.Gal k) (gen r) → ¬ IsPotentiallyScalar k r
def InducedFrobeniusCharpoly : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → Irr (CharactersWithLocalConditions.Gal k) (gen r) → IsMonomialRep k r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w →
    HasIwahoriEigenvector (P.loc w) α → HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
theorem polInd_of (hH : NotScalarOnOpenSubgroup) (hL : InducedFrobeniusCharpoly) : PolInd := by
  intro k _ _ p _ ι n P r hx hI hS w v α hw hc hα
  rcases CliffordScalarOrMonomial.scal_or_mono k r hx.1 hx.2.2.2.2.2.1 hI hS with h | h
  · exact absurd h (hH k p ι n P r hx hI)
  · exact hL k p ι n P r hx hI h w v α hw hc hα
end EichlerShimuraIwahori.InducedCharpolyCompatibility
end
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RefinementOfIwahoriEigenvector

theorem heckeOperator_mul_mem₂ {G : Type} [Group G] (ρ : Rp G) (J : Subgroup G) (t e : G) (he : e ∈ J) (y : ρ.Y) :
    UnitaryBaseChange.hk ρ J (t * e) y = UnitaryBaseChange.hk ρ J t y := by
  have h : UnitaryTraceComparison.dc J (t * e) = UnitaryTraceComparison.dc J t := by
    ext c
    simp only [UnitaryTraceComparison.dc, Set.mem_ofPred_eq]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have : ((u * (t * e) : G) : G ⧸ J) = ((u * t : G) : G ⧸ J) :=
      QuotientGroup.eq.2 (by rw [show (u * (t * e))⁻¹ * (u * t) = e⁻¹ by group]; exact J.inv_mem he)
    rw [this]
  unfold UnitaryBaseChange.hk
  rw [h]

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem exists_diagonalPowerOnSet_eq_mul_iwahori {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin N)) :
    ∃ e ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w N, TameTaylorWilesSystems.diagonalPowerOnSet ϖ S = TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) S * e := by
  refine ⟨TameTaylorWilesSystems.ParahoricBlocks.dgU fun i => (SymplecticTransfer.unif w ^ (if i ∈ S then (1 : ℤ) else 0))⁻¹ * ϖ ^ (if i ∈ S then (1 : ℤ) else 0),
    TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mem_iwahoriSubgroup TameTaylorWilesSystems.finIdx fun i => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, TameTaylorWilesSystems.ParahoricBlocks.v_zpow hϖ,
      TameTaylorWilesSystems.ParahoricBlocks.v_zpow EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser, inv_mul_cancel₀ WithZero.exp_ne_zero]
  · rw [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.ParahoricBlocks.uniformiserDiagonal_eq, TameTaylorWilesSystems.ParahoricBlocks.uniformiserDiagonal_eq, ← TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mul]
    congr 1
    funext i
    simp

theorem heckeOperator_diagonalPower_eq_iwahori {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (ρ : Rp (GLv (Fin N) w)) {y : ρ.Y}
    (hy : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w N, ρ.π k y = y) (j : ℕ) :
    TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS N j)) y =
      UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N j)) y := by
  have := (TameTaylorWilesSystems.finIdx E w N (fun i => i.val) (fun i => i.val) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS N j))).1
  obtain ⟨e, he, h⟩ := exists_diagonalPowerOnSet_eq_mul_iwahori hϖ (TameTaylorWilesSystems.firstS N j)
  rw [LocallySymmetricDeRham.HeckeIwahoriComparison.heckeOperator_eq_hk_of_fixed ρ _ _ hy, h, heckeOperator_mul_mem₂ ρ _ _ _ he, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_local_eq_iwahori, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.diagonalPowerOnSet_eq_fundamentalCoweight]

theorem of_eig {K : CharactersWithLocalConditions.Fld} [NumberField K] {l m : ℕ} [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ)
    (π : AutomorphicRepresentationsGL.Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → AutomorphyLiftingStatement.Ql l) (hϖ : TameTaylorWilesSystems.Unif ϖ)
    (h : FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ u) : ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector (π.loc w) α ∧
      ∀ i : Fin m, ι (FramedDeformation.IwahoriSelfPatching.aU w u i) = (SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * α i := by
  obtain ⟨y, hy, y0, hu⟩ := h
  have hy' : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, (π.loc w).π k y = y := (EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.mem_iso _ _ y).1 hy
  obtain ⟨α, hα, hc⟩ := EichlerShimuraIwahori.IwahoriEigenvalueOfEigenvector.hasIwahoriEigenvector_of_eig K w m (π.loc w) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) y
    (fun k => hy' k.1 (EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_le_iwahori_local k.2)) y0 (fun k => ι (u k))
    fun k hk => by rw [← heckeOperator_diagonalPower_eq_iwahori hϖ _ hy' k]; exact (hu k hk).2
  have hc' : ∀ k ≤ m, ι (u k) = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight m k) := hc
  refine ⟨α, hα, fun i => ?_⟩
  have hq : (Ideal.absNorm w.asIdeal : ℂ) = (SymplecticTransfer.qv w : ℂ) := by simp [SymplecticTransfer.qv]
  have Q0 : (Ideal.absNorm w.asIdeal : ℂ) ^ (((m : ℂ) - 1) / 2) ≠ 0 := by
    rw [hq, Ne, Complex.cpow_eq_zero_iff]; exact fun h => (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne' : (SymplecticTransfer.qv w : ℂ) ≠ 0) h.1
  have key := EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector.val_eq (w := w) hα.1 i
    (c := ι (FramedDeformation.IwahoriSelfPatching.aU w u i) / (Ideal.absNorm w.asIdeal : ℂ) ^ (((m : ℂ) - 1) / 2)) (by
      rw [div_mul_cancel₀ _ Q0, FramedDeformation.IwahoriSelfPatching.aU, map_div₀, map_mul, map_pow, map_natCast,
        hc' _ (by omega), hc' _ i.2.le])
  rw [← key, ← hq, mul_div_cancel₀ _ Q0]

end EichlerShimuraIwahori.RefinementOfIwahoriEigenvector
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace EichlerShimuraIwahori
theorem esAll : EichlerShimuraIwahori.IwahoriCharpolyStatements.EichlerShimuraAllFieldsOfIwahori := by
  intro h l _ m K _ ι π r w P ϖ u hc hra ha hirr hO hsp hl hϖ hI
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun s _ => by ext i; exact i.elim0, fun φ _ _ x hx => ?_⟩
    exfalso
    simp [Matrix.charpoly] at hx
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hP := hO.1
  obtain ⟨-, hcm, hcj⟩ := hc
  let _ := hcm
  obtain ⟨α, hα, hαu⟩ := EichlerShimuraIwahori.RefinementOfIwahoriEigenvector.of_eig ι π w ϖ u hϖ hI
  obtain ⟨rep, B, hB⟩ := ha
  have fr := AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB
  let v : UnitarySimilitudeShimura.Over K w := ⟨P, hP, hO.2.symm⟩
  have hw : w ∉ UnitaryTraceFormula.ovP K l := fun h' => hl ((UnitarySimilitudeShimura.Cg.nat_over v l).1 h')
  have hcw : UnitaryLift.cP w ≠ w := (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff hO).1 hsp
  have E := h K l ι n π r ⟨hra, hcj⟩ rep (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hirr) fr w v α hw hcw hα
  refine ⟨fun s hs => EichlerShimuraIwahori.IwahoriInertiaUnipotent₂.pow_eq_zero_of_nil _ (E.2 s hs), fun φ hφ hrc x hx => ?_⟩
  have hn := E.1 φ (EichlerShimuraIwahori.FrobeniusCosetHeckeRoot.isFrob_of_rc hO hφ hϖ hrc)
  obtain ⟨a, ha, e⟩ := EichlerShimuraIwahori.FrobeniusCosetHeckeRoot.root_HP ι (n + 1) w _ x (EichlerShimuraIwahori.FrobeniusCosetHeckeRoot.root_of_nil _ _ hn x hx)
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨i, ι.injective (e.trans (hαu i).symm)⟩
end EichlerShimuraIwahori
end
end
