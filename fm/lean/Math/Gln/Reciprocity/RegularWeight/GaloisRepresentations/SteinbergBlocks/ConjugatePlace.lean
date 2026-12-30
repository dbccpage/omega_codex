import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.RestrictionConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SteinbergPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.LocalDegree
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.CrystallineCharacters
section

open scoped NumberField Matrix Classical Pointwise
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility.SteinbergConjugatePlace
variable {p : ℕ} [Fact p.Prime]

theorem cc_apply {c : G} (hc : c * c = 1) (x : Qb) : c (c x) = x := by
  have := congrArg (fun g : G => g x) hc
  simpa using this

theorem ind_conj {c : G} (hc : c * c = 1) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) :
    Ind (j.comp (c : Qb →+* Qb)) (c • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_eq_of_mul_eq_one_left hc, hj]
  rfl

theorem res_conj {c : G} (hc : c * c = 1) (j : Qb →+* Ql p) (γ : Γ p) :
    res (j.comp (c : Qb →+* Qb)) γ = c * res j γ * c := by
  ext x
  have e1 := res_spec (j.comp (c : Qb →+* Qb)) γ x
  have e2 := res_spec j γ (c x)
  have e3 : c (res (j.comp (c : Qb →+* Qb)) γ x) = res j γ (c x) := j.injective (by
    rw [e2]; exact e1)
  show _ = c (res j γ (c x))
  rw [← e3, cc_apply hc]

theorem localSubgroup_le_complexConj {M : Fld} [NumberField M] [IsCMField M] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (j : Qb →+* Ql p) (P : Ideal Zb) :
    localGaloisComap j M P ≤ localGaloisComap (j.comp (c : Qb →+* Qb)) M (c • P) := fun γ hγ => by
  have hc2 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  obtain ⟨h1, h2⟩ := hγ
  change res (j.comp (c : Qb →+* Qb)) γ ∈ loc M (c • P)
  rw [res_conj hc2]
  refine ⟨?_, ?_⟩
  · change (c * res j γ * c) • (c • P) = c • P
    rw [mul_smul, mul_smul, ← mul_smul c c, hc2, one_smul]
    exact congrArg (c • ·) h1
  · have := PolarisedDeformation.quotientKrullDim.conj_mem_gal_of_isCx (K := M) hc h2
    rwa [inv_eq_of_mul_eq_one_left hc2] at this

theorem gal_of {M : Fld} [NumberField M] [IsCMField M] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (j : Qb →+* Ql p) (P : Ideal Zb)
    {γ : Γ p} (hγ : γ ∈ localGaloisComap (j.comp (c : Qb →+* Qb)) M (c • P)) : res j γ ∈ Gal M := by
  have hc2 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  have h2 : res (j.comp (c : Qb →+* Qb)) γ ∈ Gal M := hγ.2
  rw [res_conj hc2] at h2
  have := PolarisedDeformation.quotientKrullDim.conj_mem_gal_of_isCx (K := M) hc h2
  rwa [inv_eq_of_mul_eq_one_left hc2, ← mul_assoc, ← mul_assoc, hc2, one_mul, mul_assoc, hc2, mul_one] at this

theorem key {F : Type} [Field F] {n : ℕ} (U : GL (Fin n) F) (B Xt : Matrix (Fin n) (Fin n) F) (e : F) (he : e ≠ 0)
    (hX : Xt.det ≠ 0) (h : e • (U.valᵀ * Xt * B) = Xt) : Xt * B * Xt⁻¹ = e⁻¹ • (U⁻¹).valᵀ := by
  have h1 : U.valᵀ * (Xt * B) = e⁻¹ • Xt := by
    conv_rhs => rw [← h]
    rw [smul_smul, inv_mul_cancel₀ he, one_smul, mul_assoc]
  have hU : (U⁻¹).valᵀ * U.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have h2 : Xt * B = e⁻¹ • ((U⁻¹).valᵀ * Xt) := by
    rw [← Matrix.mul_smul, ← h1, ← mul_assoc, hU, one_mul]
  rw [h2, Matrix.smul_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), mul_one]

theorem atC (hN : SemistableCompatibility.T.SemistableRepLaws p) (hU : SemistableCompatibility.T.PurityLaws p) {M : Fld} [NumberField M] [IsCMField M] {ε : ℤˣ}
    {Y : Rep 2 (Ol p)} (hPol : SemistableCompatibility.HasPairingOfSign M 1 ε Y) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {j : Qb →+* Ql p} {P : Ideal Zb}
    (hj : Ind j P) {ι : Ql p ≃+* ℂ}
    (h : SSt (localGaloisComap (j.comp (c : Qb →+* Qb)) M (c • P)) (localPullbackRep (j.comp (c : Qb →+* Qb)) Y) ∧
      SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) (localGaloisComap (j.comp (c : Qb →+* Qb)) M (c • P)) (localPullbackRep (j.comp (c : Qb →+* Qb)) Y) ∧
      SemistableCompatibility.IsWeilDelignePure ι 1 (localGaloisComap (j.comp (c : Qb →+* Qb)) M (c • P)) (localPullbackRep (j.comp (c : Qb →+* Qb)) Y)) :
    SSt (localGaloisComap j M P) (localPullbackRep j Y) ∧ SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) (localGaloisComap j M P) (localPullbackRep j Y) ∧
      SemistableCompatibility.IsWeilDelignePure ι 1 (localGaloisComap j M P) (localPullbackRep j Y) := by
  obtain ⟨X, -, hXd, hX⟩ := hPol c hc
  have hc2 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  set j' := j.comp (c : Qb →+* Qb)
  have hXt : Xᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  set Y₀ : GL (Fin 2) (Qp p) := Matrix.GeneralLinearGroup.mkOfDetNeZero Xᵀ hXt
  have hY₀ : Y₀.val = Xᵀ := rfl
  set τ : LRep p 2 := fun γ => Y₀ * localPullbackRep j Y γ * Y₀⁻¹
  have hτ : ∀ γ ∈ localGaloisComap j' M (c • P), (τ γ).val = ((epsL γ ^ (-1 : ℤ) : (Qp p)ˣ) : Qp p) • (localPullbackRep j' Y γ)⁻¹.valᵀ := by
    intro γ hγ
    have hg := gal_of hc j P hγ
    have e1 := hX _ hg
    have e2 : localPullbackRep j' Y γ = gen Y (c * res j γ * c) := by
      show gen Y (res j' γ) = _
      rw [res_conj hc2]
    have e3 : (eps p (res j γ) : Qp p) = (epsL γ : Qp p) := (PadicHodge.trans p).eps j γ
    have e4 : eps p (res j γ) • ((gen Y (c * res j γ * c)).valᵀ * Xᵀ * (gen Y (res j γ)).val) = Xᵀ := by
      have := congrArg Matrix.transpose e1
      rw [zpow_one] at this
      refine Eq.trans ?_ this
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
    have he : eps p (res j γ) ≠ 0 := by
      rw [e3]; exact Units.ne_zero _
    have k := key _ _ _ _ he hXt e4
    rw [e2]
    show Xᵀ * (gen Y (res j γ)).val * (Y₀⁻¹).val = _
    rw [Matrix.coe_units_inv, hY₀, k, Units.val_zpow_eq_zpow_val, zpow_neg_one, ← e3]
  have hd : ∀ γ, ((localPullbackRep j' Y γ)⁻¹.valᵀ).det ≠ 0 := fun γ => by
    rw [Matrix.det_transpose]; exact (Matrix.isUnits_det_units _).ne_zero
  set σ : LRep p 2 := fun γ => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd γ)
  have hsσ : SSt (localGaloisComap j' M (c • P)) σ := hN.dual 2 _ (localPullbackRep j' Y) σ (fun γ _ => rfl) h.1
  have hsτ : SSt (localGaloisComap j' M (c • P)) τ := ((PadicHodge.local_admissibility_laws p).twist 2 _ σ τ (-1) (fun γ hγ => hτ γ hγ)).2.1 hsσ
  have d := hU.dual ι 1 2 _ (localPullbackRep j' Y) τ 1 (fun γ hγ => hτ γ hγ)
  have hP1 : SemistableCompatibility.IsWeilDelignePure ι 1 (localGaloisComap j' M (c • P)) τ := by simpa using d.1 h.2.2
  have hT := d.2.2 _ h.2.1
  have ho : IsOpen ((localGaloisComap j M P : Subgroup (Γ p)) : Set (Γ p)) := ((PadicHodge.trans p).op P j M hj inferInstance).1
  have C := PhiModuleTheory.G.RestrictionConjugationLocal.localProperties_conj_restrict hU (Y₀⁻¹) (localSubgroup_le_complexConj hc j P) ho (a := τ) (b := localPullbackRep j Y) (fun γ _ => by
    simp only [τ]; group)
  exact ⟨C.1 hsτ, C.2.2.1 _ hT, C.2.2.2.1 ι 1 hP1⟩

end SemistableCompatibility.SteinbergConjugatePlace
end
end
section

open scoped NumberField Matrix Classical Pointwise
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility
namespace SteinbergPlaceOver

def over_of {k : Fld} [NumberField k] {w : Pl k} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) : UnitarySimilitudeShimura.Over k w :=
  ⟨P, h.1, h.2.symm⟩

end SteinbergPlaceOver

theorem stFOf : T.SteinbergBlockReduction := by
  intro hPt hGal hIrr hAut hN hLoc hRD p _ ι M _ P₀ hBf hMu hdeg hmax hp
  have : IsCMField M := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds M hBf.fd).some
  obtain ⟨-, hOvIff, -, hSame, -, hpm, -, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict M hBf.fd
  obtain ⟨hLN, hLW, -, hLU, -⟩ := hLoc p
  set w : Pl M := (PolarisedDeformation.pt M P₀ hmax).v
  have hOv : TameTaylorWilesSystems.Ov w P₀ := (hOvIff w P₀).2 ⟨hmax, rfl⟩
  have hw : w ∈ ovP M p := (hpm p w P₀ hOv).1 hp
  obtain ⟨hB2, -, hsplit⟩ := AutomorphyLifting.U.baseField_conditions_and_split_over_ell (n := 1) hBf
  obtain ⟨m₀, hm₀⟩ := hPt M w hB2 (hsplit w hw)
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  obtain ⟨l, D, Y, lam, α, hl, hIrrS, hSph, hOff, hLocW, hα⟩ := hm₀ m (le_of_max_le_left hm)
  have hdeg' : ∀ (u : Pl M) (v : UnitarySimilitudeShimura.Over M u), u ∈ ovP M p → 2 ≤ PerfectRingCohomology.deg p M v.P :=
    fun u v hu => hdeg v.P v.max (SteinbergPlacePurity.p_mem hu v)
  obtain ⟨r, hG, hBC⟩ := hGal M p ι w m l D Y lam α hBf hMu hw hdeg' hl hIrrS hSph hOff hLocW hα
  have hm1 : 0 < m := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hm)
  have hSI := hIrr M p ι w m l D Y lam α r hBf hMu hw hm1 hl hIrrS hSph hOff hα hG
  obtain ⟨Pc, hPc⟩ := hBC (hSI M le_rfl inferInstance)
  obtain ⟨ε, π, hA, hBig, hPol, hDr, hsph⟩ := hAut M p ι w m l D Y lam α r Pc hBf hMu hw hm1 hl hIrrS hSph hOff hPc hG hSI
  have hNz := hN M p ι w m l.a lam α r ε π hBf hMu hw hm1 hα hG hA hBig hPol hDr hsph
  have hW := SteinbergPlacePurity.atW hLU hLW hRD hG hw hNz
  refine ⟨ε, r, π, ⟨hA, hBig, hPol, fun P hP hns => hsph P hP (SteinbergPlaceOver.over_of hOv) hns, hDr, ?_⟩⟩
  intro P hP hS j hj
  obtain ⟨w', hOv'⟩ : ∃ w' : Pl M, TameTaylorWilesSystems.Ov w' P := ⟨(PolarisedDeformation.pt M P hP).v, (hOvIff _ P).2 ⟨hP, rfl⟩⟩
  rcases (hSame w w' P₀ P hOv hOv').1 hS with e | e
  · rw [e] at hOv'
    exact hW (SteinbergPlaceOver.over_of hOv') j hj
  · obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    have hcM : c ∉ Gal M := hBf.fd.1.cx c hc
    have o := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul hOv' (PolarisedDeformation.kb.conj_mem hc) hcM
    rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, e, AutomorphyLiftingStatement.cPl_cPl] at o
    exact SteinbergConjugatePlace.atC hLN hLU hPol hc hj
      (hW (SteinbergPlaceOver.over_of o) _ (SteinbergConjugatePlace.ind_conj (AutomorphicRepresentationsGL.La.complexConjugation_sq hc) hj))

theorem stF_of (h1 : T.StPt) (h2 : T.StGal) (h3 : T.StIrr) (h4 : T.StAut) (h5 : T.StN) (h6 : T.SemistableLocalLaws)
    (h7 : EichlerShimuraIwahori.RDw) (h8 : T.MuDeg) : T.StF := fun p _ ι M _ P₀ hBf hMu hmax hp =>
  stFOf h1 h2 h3 h4 h5 h6 h7 p ι M P₀ hBf hMu (h8 p M inferInstance hMu) hmax hp

end SemistableCompatibility
end
end
section

open scoped Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.LocalCharacterCharpoly
open SplitReducibleGalois SplitCharacterCharpoly CharacterValueNorm LocalGroupConjugation RankOneFrobeniusMatrix

variable {p : ℕ} [Fact p.Prime]

theorem localCharacter_mul₂ (j : Qb →+* Ql p) (ψ ψ' : G → (Ol p)ˣ) : chL j (ψ * ψ') = chL j ψ * chL j ψ' := by
  funext γ; apply Units.ext; simp [chL]

theorem localCharacter_inv (j : Qb →+* Ql p) (ψ : G → (Ol p)ˣ) : chL j ψ⁻¹ = (chL j ψ)⁻¹ := by
  funext γ; apply Units.ext; simp [chL]

theorem chL_psx_eq_ite_mul_inv (j : Qb →+* Ql p) (ψ₀ ψ₁ θ : G → (Ol p)ˣ) (e : Bool) :
    chL j (characterRatioTwist ψ₀ ψ₁ θ e) =
      (if e then chL j ψ₀ * (chL j ψ₁)⁻¹ else chL j ψ₁ * (chL j ψ₀)⁻¹) * (chL j θ)⁻¹ := by
  have h : characterRatioTwist ψ₀ ψ₁ θ e = (if e then ψ₀ * ψ₁⁻¹ else ψ₁ * ψ₀⁻¹) * θ⁻¹ := by
    funext g; cases e <;> rfl
  rw [h]
  cases e <;> simp [localCharacter_mul₂, localCharacter_inv]

theorem mem_decomposition_of_mem_inertia₂ {P : Ideal Zb} {g : G} (h : g ∈ Ine P) : g ∈ Dec P := Ideal.inertia_le_stabilizer P h

theorem ab_ne (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] {w : Pl k} {α : Fin 2 → ℂ} (hc : ‖α 0 * α 1‖ = 1) :
    ι.symm (FrobeniusRatioNorm.hq w * α 0) ≠ 0 := by
  have hα : α 0 ≠ 0 := fun h => by rw [h, zero_mul, norm_zero] at hc; exact zero_ne_one hc
  have hq : FrobeniusRatioNorm.hq w ≠ 0 := by
    unfold FrobeniusRatioNorm.hq
    refine (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 ?_
    have : 0 < SymplecticTransfer.qv w := by
      unfold SymplecticTransfer.qv
      exact_mod_cast Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this.ne'
  exact (map_ne_zero ι.symm).2 (mul_ne_zero hq hα)

theorem charpoly_w (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] [IsCMField k] {w : Pl k} {α : Fin 2 → ℂ} {f : ℕ}
    (hf : UnitarySimilitudeShimura.qw w = p ^ f) (hα : α 1 = (SymplecticTransfer.qv w : ℂ) * α 0) {M : Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p)}
    (h : M.charpoly.map ι.toRingHom = NormalizedHeckePolynomial 2 w (Finset.univ.val.map α)) :
    M.charpoly = (X - C (ι.symm (FrobeniusRatioNorm.hq w * α 0))) * (X - C ((p : PadicHodge.Qp p) ^ f * ι.symm (FrobeniusRatioNorm.hq w * α 0))) := by
  apply Polynomial.map_injective ι.toRingHom ι.injective
  have hq : (SymplecticTransfer.qv w : ℂ) = (p : ℂ) ^ f := by
    rw [PhiModuleTheory.G.ResidueFieldCardinality₂.residueCard_eq_cast, hf]; push_cast; rfl
  have hm : (Finset.univ.val.map α : Multiset ℂ) = α 0 ::ₘ α 1 ::ₘ 0 := rfl
  rw [h, FrobeniusRatioNorm.hp_pol w, hm]
  simp only [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_cons, Multiset.prod_cons, Multiset.map_zero, Multiset.prod_zero, mul_one,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have e1 : ι.toRingHom (ι.symm (FrobeniusRatioNorm.hq w * α 0)) = FrobeniusRatioNorm.hq w * α 0 := ι.apply_symm_apply _
  have e2 : ι.toRingHom ((p : PadicHodge.Qp p) ^ f * ι.symm (FrobeniusRatioNorm.hq w * α 0)) = (p : ℂ) ^ f * (FrobeniusRatioNorm.hq w * α 0) := by
    rw [map_mul, map_pow, map_natCast, e1]
  rw [e1, e2, hα]
  unfold FrobeniusRatioNorm.hq
  simp only [hq]
  ring_nf

end SemistableCompatibility.LocalCharacterCharpoly
end
end
section

open scoped Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.SteinbergHodgeTateAll
open SplitReducibleGalois SplitCharacterCharpoly CharacterUnramifiedOff CharacterValueNorm LocalGroupConjugation RankOneFrobeniusMatrix LocalCharacterCharpoly

variable {p : ℕ} [Fact p.Prime]

theorem ht_all {k : Fld} [NumberField k] [IsCMField k] {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ}
    {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ} {r : Rep 2 (Ol p)} (hfd : PolarisedDeformation.Fd k) (hg : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r)
    {K : Fld} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r) (hkK : k ≤ K)
    (hKfd : FiniteDimensional ℚ K) {θ : G → (Ol p)ˣ}
    (hθd : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q → PadicHodge.DeR (PadicHodge.localGaloisComap j k Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ)))
    (e : Bool) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) {j : Qb →+* Ql p} (hjQ : PadicHodge.Ind j Q) :
    PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 (characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e))) := by
  have hL := PadicHodge.local_admissibility_laws p
  have hT := PadicHodge.trans p
  obtain ⟨u, hu⟩ := exists_place_under_of_isMaximal₂ hfd hQ
  have hu' : u ∈ ovP k p := (nat_mem_iff hfd hu p).1 hpQ
  obtain ⟨M, hdR, -⟩ := hg.box u (ovr hu) hu'
  have hdr : PadicHodge.DeR (PadicHodge.localGaloisComap j k Q) (PadicHodge.localPullbackRep j r) := (hdR.2 j hjQ).1
  have hO : IsOpen (PadicHodge.localGaloisComap j K Q : Set (PadicHodge.Γ p)) := (hT.op Q j K hjQ hKfd).1
  have hleQ : PadicHodge.localGaloisComap j K Q ≤ PadicHodge.localGaloisComap j k Q := localSubgroup_antitone₂ hkK
  have hdrK := (LocalScalarCharacter.res_sub hL hO hleQ).2.2.1 hdr
  have hres := hL.res 2 (PadicHodge.localGaloisComap j K Q) (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j r) (PadicHodge.dgL fun i => chL j (psi hs hr i))
    (ym hs.1) 1 hO (fun g hg' => by simpa using hg') (fun g hg' => by simpa using (ym_conj_pullL_eq_dgL hs hr j Q hg').symm)
  have hdc := ((hL.diag 2 _ _ hO).2.1).1 (hres.2.2.1 hdrK)
  have hθK := (LocalScalarCharacter.res_sub hL hO hleQ).2.2.1 (hθd Q hQ hpQ j hjQ)
  rw [localPullback_character] at hθK
  rw [localPullback_character, chL_psx_eq_ite_mul_inv]
  apply hL.hodgeTateOfDeRham
  cases e
  · exact (mul_laws hL).2.1 ((mul_laws hL).2.1 (hdc 1) ((inv_laws hL).2.1 (hdc 0))) ((inv_laws hL).2.1 hθK)
  · exact (mul_laws hL).2.1 ((mul_laws hL).2.1 (hdc 0) ((inv_laws hL).2.1 (hdc 1))) ((inv_laws hL).2.1 hθK)

theorem core_of (hTh : SemistableCompatibility.T.ThetaX) (hLS : SemistableCompatibility.T.LocSub2) (hLoc : SemistableCompatibility.T.SemistableLocalLaws) (hRF : EichlerShimuraIwahori.Laws p)
    {k : Fld} [NumberField k] [IsCMField k] {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ}
    {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ} {r : Rep 2 (Ol p)} (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k) (hw : w ∈ ovP k p)
    (hα : α 1 = (SymplecticTransfer.qv w : ℂ) * α 0) (hg : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r) {K : Fld} {v : Fin 2 → Fin 2 → Ql p}
    (hs : Split K r v) (hr : IsRep (Gal K) r) (hkK : k ≤ K) (hKfd : FiniteDimensional ℚ K) :
    SteinbergIrreducibility.Core ι k hs hr := by
  obtain ⟨hLN, hLWD, -, -, -, -, -⟩ := hLoc p
  have hL := PadicHodge.local_admissibility_laws p
  have hT := PadicHodge.trans p
  have hfd : PolarisedDeformation.Fd k := hB.fd
  obtain ⟨P₀, hOv⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hfd).2.2.1 w
  have hP₀ : P₀.IsMaximal := hOv.1
  have hpP₀ : (p : Zb) ∈ P₀ := (nat_mem_iff hfd hOv p).2 hw
  obtain ⟨j₀, hj₀⟩ := hT.ex P₀ hP₀ hpP₀
  have hHk : IsOpen (PadicHodge.localGaloisComap j₀ k P₀ : Set (PadicHodge.Γ p)) := (hT.op P₀ j₀ k hj₀ inferInstance).1
  have hHK : IsOpen (PadicHodge.localGaloisComap j₀ K P₀ : Set (PadicHodge.Γ p)) := (hT.op P₀ j₀ K hj₀ hKfd).1
  have hle : PadicHodge.localGaloisComap j₀ K P₀ ≤ PadicHodge.localGaloisComap j₀ k P₀ := localSubgroup_antitone₂ hkK
  have hsst : PadicHodge.SSt (PadicHodge.localGaloisComap j₀ k P₀) (PadicHodge.localPullbackRep j₀ r) := (hg.sst (ovr hOv)).1.2 j₀ hj₀
  obtain ⟨Mb, hdR, -⟩ := hg.box w (ovr hOv) hw
  have hdeR : PadicHodge.DeR (PadicHodge.localGaloisComap j₀ k P₀) (PadicHodge.localPullbackRep j₀ r) := (hdR.2 j₀ hj₀).1
  obtain ⟨R, J, hwd⟩ := hLWD.ex 2 _ _ _ hsst.1 le_rfl hsst
  obtain ⟨⟨f, hf⟩, hRD⟩ := EichlerShimuraIwahori.PowerNormCloseness.rDw' p k w (ovr hOv) hpP₀
  obtain ⟨-, g₀, hg₀, hd₀, -⟩ := hRD j₀ hj₀ f hf
  have hfpos : 0 < f := PhiModuleTheory.G.ResidueFieldCardinality₂.f_pos hf
  have hc := charpoly_w ι hf hα ((hg.sst (ovr hOv)).2 j₀ hj₀ f hf R _ g₀ hwd hg₀ hd₀)
  obtain ⟨s, A, Rs, Rb, hAinv, hqHT, hqA, hcs, hcb, hws, hwb, hpow⟩ :=
    HodgeTateSlopePair.slope hLN hLWD hL hLS hHk hHK hle hsst hdeR hwd hg₀ hfpos hd₀ (ab_ne ι hg.cen) hc
      (fun g hg' => ym_conj_pullL_eq_dgL hs hr j₀ P₀ hg')
  obtain ⟨θ, B, U, Rθ, hθr, hθu, hθn, hθd, hUo, hUle, hUc, hUh, hUw, hUn⟩ :=
    hTh p ι k w P₀ j₀ A hB hw hOv hj₀ (fun γ h hh => hAinv γ h hh)
  rw [localPullback_character] at hUc hUh hUw
  set V := PadicHodge.localGaloisComap j₀ K P₀ ⊓ U with hV
  have hVo : IsOpen (V : Set (PadicHodge.Γ p)) := by rw [hV, Subgroup.coe_inf]; exact hHK.inter hUo
  have hVK : V ≤ PadicHodge.localGaloisComap j₀ K P₀ := inf_le_left
  have hVU : V ≤ U := inf_le_right
  obtain ⟨N, hKN, hNfd, hNV⟩ := hT.exact P₀ j₀ K hj₀ hKfd V hVK hVo
  set χ : Fin 2 → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ := fun i => chL j₀ (psi hs hr i) with hχ
  set θL := chL j₀ θ with hθL
  have rK := fun {ρ : PadicHodge.LRep p 1} => LocalScalarCharacter.res_sub (ρ := ρ) hL hVo hVK
  have rU := fun {ρ : PadicHodge.LRep p 1} => LocalScalarCharacter.res_sub (ρ := ρ) hL hVo hVU
  have hcsV := rK.1 hcs
  have hcbV := rK.1 hcb
  have hθcV := rU.1 hUc
  have hyp511 := rK.2.2.2.2 _ _ hws
  have hwbV := rK.2.2.2.2 _ _ hwb
  have hθwV := rU.2.2.2.2 _ _ hUw
  have hqV := rK.2.2.2.1 hqHT
  have hθHT : PadicHodge.IsHodgeTateLocal U (d1 θL) := hL.hodgeTateOfDeRham 1 U _ (hL.cris_dR 1 U _ hUc)
  have hθV := rU.2.2.2.1 hθHT
  have hψc := LocalScalarCharacter.crystalline_psiL hL hcsV hcbV hθcV
  have hψh := LocalScalarCharacter.hasHodgeTate_psiL_zero hL hqV.1 (fun γ => hqV.2 γ _ (hqA γ)) hθV.1 (fun γ => hθV.2 γ _ (hUh γ))
  have hunr : ∀ g ∈ V, PadicHodge.Deg g 0 0 → d1 (LocalScalarCharacter.psiL (χ s) (χ (1 - s)) θL) g = 1 := fun g hg' hd => by
    have h1 := PhiModuleTheory.P.WeightZeroCharacterUnramified.unr_one hψc hψh hg' hd
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simpa using h1
  have : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := hNfd }
  set pN := WeilDeligneTheory.ptP N hNfd P₀ hP₀ with hpN
  let vN : UnitarySimilitudeShimura.Over N pN.v := ⟨P₀, hP₀, by rw [← pN.ov]; rfl⟩
  obtain ⟨⟨fN, hfN⟩, hRDN⟩ := EichlerShimuraIwahori.PowerNormCloseness.rDw' p N pN.v vN hpP₀
  obtain ⟨hRDV, g₁, hg₁, hd₁, hφ⟩ := hRDN j₀ hj₀ fN hfN
  change EichlerShimuraIwahori.ResidueFieldDegreeDivides (PadicHodge.localGaloisComap j₀ N P₀) fN at hRDV
  change g₁ ∈ PadicHodge.localGaloisComap j₀ N P₀ at hg₁
  change IsFrob N P₀ ((PadicHodge.res j₀) g₁)⁻¹ at hφ
  rw [hNV] at hRDV hg₁
  have hval := LocalScalarCharacter.norm_psiL_eq_inv_pow hRF ι hVo hcsV hcbV hθcV hψc hyp511 hwbV hθwV hfpos (ab_ne ι hg.cen) hg₁ hd₁ hRDV
    (hpow g₁ (hVK hg₁) fN hd₁).1 (hpow g₁ (hVK hg₁) fN hd₁).2
    (hUn g₁ (hVU hg₁) fN (PhiModuleTheory.G.ResidueFieldCardinality₂.f_pos hfN) hd₁) hunr
  have hqN : (GaloisComparison.qq N P₀ : ℝ) = (p : ℝ) ^ fN := by
    have e : GaloisComparison.qq N P₀ = UnitarySimilitudeShimura.qw pN.v := rfl
    rw [show GaloisComparison.qq N P₀ = p ^ fN from e.trans hfN]; push_cast; rfl
  set e : Bool := decide (s = 0) with he
  have hpsx : chL j₀ (characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e) = LocalScalarCharacter.psiL (χ s) (χ (1 - s)) θL := by
    rw [chL_psx_eq_ite_mul_inv]
    fin_cases s
    · simp [he, LocalScalarCharacter.psiL, hχ, hθL]
    · simp [he, LocalScalarCharacter.psiL, hχ, hθL]
  have hθK : IsRep (Gal K) (PolarisedDeformation.c1 θ) := SteinbergIrreducibility.isRep_mono hθr fun x hx => gal_mono hkK hx
  have hψr := isRep_psx_of_isRep (psi_rep hs hr 0) (psi_rep hs hr 1) hθK e
  have hhom := hom_of hψr
  set ψ := characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e with hψ
  have hg₁N : g₁ ∈ PadicHodge.localGaloisComap j₀ N P₀ := hNV ▸ hg₁
  have hxK : PadicHodge.res j₀ g₁ ∈ Gal K := gal_mono hKN (mem_localSubgroup_iff₂.1 hg₁N).2
  have hone : ψ 1 = 1 := by
    have h := hhom 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    exact (mul_eq_left.mp h.symm)
  have hinv : ψ (PadicHodge.res j₀ g₁)⁻¹ = (ψ (PadicHodge.res j₀ g₁))⁻¹ := by
    have h := hhom _ (inv_mem hxK) _ hxK
    rw [inv_mul_cancel, hone] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hv1 : (((ψ (PadicHodge.res j₀ g₁) : Ol p)) : Ql p) =
      ((LocalScalarCharacter.psiL (χ s) (χ (1 - s)) θL g₁ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
    rw [← hpsx, localCharacter_val₂]
  refine ⟨θ, e, B, N, P₀, (PadicHodge.res j₀ g₁)⁻¹, hθK, fun Q hQ hOff g hg' => ?_, fun Q hQ hOff _ φ hφ' =>
    hθn Q hQ hOff K hkK hKfd φ hφ', fun Q hQ hpQ j hjQ => ht_all hfd hg hs hr hkK hKfd hθd e hQ hpQ hjQ,
    hKN, hNfd, hP₀, hpP₀, fun g hg' => ?_, hφ, Or.inl ?_⟩
  · exact hθu Q hQ hOff g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg').1, gal_mono hkK (Subgroup.mem_inf.1 hg').2⟩)
  · rw [c1_eq_one]
    have hgI := (Subgroup.mem_inf.1 hg').1
    have hgN := (Subgroup.mem_inf.1 hg').2
    have hdec := mem_decomposition_of_mem_inertia₂ hgI
    have hrange : g ∈ (PadicHodge.res j₀).range := by rw [hT.range P₀ j₀ hj₀]; exact hdec
    obtain ⟨γ, rfl⟩ := hrange
    have hγV : γ ∈ V := hNV ▸ mem_localSubgroup_iff₂.2 ⟨hdec, hgN⟩
    have hdeg : PadicHodge.Deg γ 0 0 := (hT.ine P₀ j₀ γ hj₀).1 hgI
    have h1 := hunr γ hγV hdeg
    have h2 : ((LocalScalarCharacter.psiL (χ s) (χ (1 - s)) θL γ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1 := by
      have := congrArg (fun M : GL (Fin 1) (PadicHodge.Qp p) => (M : Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)) 0 0) h1
      simpa [d1_val] using this
    rw [← hpsx, localCharacter_val₂] at h2
    apply Units.ext
    exact Subtype.ext h2
  · change ‖ι (((ψ (PadicHodge.res j₀ g₁)⁻¹ : Ol p)) : Ql p)‖ = _
    rw [hinv, val_inv, map_inv₀, norm_inv, hv1, hval, inv_inv, hqN]


end SemistableCompatibility.SteinbergHodgeTateAll
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

namespace SemistableCompatibility

theorem stIrr_of (hGL : T.CharacterStatementSplitPlacesSign) (hSat : T.StSat) (hTh : T.ThetaX) (hLS : T.LocSub2) (hLoc : T.SemistableLocalLaws)
    (hRF : ∀ (l : ℕ) [Fact l.Prime], EichlerShimuraIwahori.Laws l) : T.StIrr := by
  intro k _ _ p _ ι w m l D Y lam α r hB hMu hw hm hl hirr hsph hoff hα hg
  exact SteinbergIrreducibility.stIrr_core hGL hSat k ι w m l D Y lam α r hB hMu hw hm hl hirr hsph hoff hg
    fun K v hs hr hkK hKfd => SteinbergHodgeTateAll.core_of hTh hLS hLoc (hRF p) hB hw hα hg hs hr hkK hKfd

end SemistableCompatibility
end
