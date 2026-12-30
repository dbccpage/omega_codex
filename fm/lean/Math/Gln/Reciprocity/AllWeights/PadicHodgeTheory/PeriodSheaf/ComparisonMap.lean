import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMapPart01
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMapPart02
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.IntegralBase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev φp : ℤ_[p] →+* Qp p := algebraMap ℤ_[p] (Qp p)

theorem coe_padicIntEmbedding (a : ℤ_[p]) : (io p a : ℂ_[p]) = (φp p a : Qp p) := by
  rw [padicIntEmbedding_apply, θ_alg]
  rfl

variable (p) in
def AlgClosureEmbCompletion : EtaleSheafToFunctor.Emb (io p) (φp p) where
  j := Z.eC.symm.toRingHom.comp (algebraMap (Qp p) ℂ_[p])
  h := RingHom.ext fun a => Z.eC.injective ((Z.eC.apply_symm_apply _).trans ((coe_padicIntEmbedding a).symm.trans (Z.localization_equiv_algebraMap (io p a)).symm))

def lcA (c : PerfectTestObject p) (k n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) : AA c k n :=
  c.lc (AA.mk c k n) (fun a : ZMod (p ^ n) => (a.val : AA c k n)) φ

namespace Alpha

theorem exists_hom (c : PerfectTestObject p) (k n : ℕ) :
    ∃ l : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n)) →+* AA c k n, ∀ φ, l φ = lcA c k n φ := by
  have h : ringChar (AA c k n) ∣ p ^ n := ringChar.dvd (by rw [Nat.cast_pow, p_pow])
  obtain ⟨l, hl⟩ := (PerfectRingCohomology.lc c).hom _ (AA.mk c k n) _ (ZMod.castHom h (AA c k n))
  refine ⟨l, fun φ => (hl φ).trans (congrArg (fun z => c.lc (AA.mk c k n) z φ) (funext fun a => ?_))⟩
  rw [← map_natCast (ZMod.castHom h (AA c k n)), ZMod.natCast_zmod_val]

theorem locallyConstantToPeriod_twist (c : PerfectTestObject p) (g : Γ p) (k n : ℕ) (φ) : AA.tw g c k n (lcA (c.tw g) k n φ) = lcA c k n φ := by
  rw [← twistRingHom_apply, lcA, lcA, lc_tw]
  exact lc_post (PerfectRingCohomology.lc c) _ _ _ (fun y => (twistRingHom_apply c g k n _).trans (AA.tw_mk g c k n y)) _ _ (fun _ => map_natCast _ _) φ

end Alpha

theorem locallyConstantToPeriod_add (c : PerfectTestObject p) (k n : ℕ) (φ ψ) : lcA c k n (φ + ψ) = lcA c k n φ + lcA c k n ψ := by
  obtain ⟨l, hl⟩ := Alpha.exists_hom c k n
  rw [← hl, ← hl, ← hl, map_add]

theorem locallyConstantToPeriod_smul (c : PerfectTestObject p) (k n : ℕ) (a : ℤ_[p]) (φ : (Lam p n).obj c) :
    lcA c k n (a • φ : (Lam p n).obj c) = algebraMap ℤ_[p] (Ainf p) a • lcA c k n φ := by
  obtain ⟨l, hl⟩ := Alpha.exists_hom c k n
  have e : ∀ ψ ψ' : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n)), (∀ q, ψ' q = PadicInt.toZModPow n a * ψ q) →
      lcA c k n ψ' = algebraMap ℤ_[p] (Ainf p) a • lcA c k n ψ := fun ψ ψ' h => by
    have : ψ' = ((PadicInt.toZModPow n a).val : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) * ψ :=
      LocallyConstant.ext fun q => by
        change _ = ((PadicInt.toZModPow n a).val : ZMod (p ^ n)) * ψ q
        rw [ZMod.natCast_zmod_val, h]
    rw [← hl, ← hl, this, map_mul, map_natCast, Algebra.smul_def, ← Alpha.map_eq_val (Alpha.p_pow c k n)
      ((algebraMap (Ainf p) (AA c k n)).comp (algebraMap ℤ_[p] (Ainf p))) a, RingHom.comp_apply]
  exact e φ _ fun _ => rfl

theorem locallyConstantToPeriod_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') (k n : ℕ) (φ : (Lam p n).obj c) :
    lcA c' k n ((Lam p n).map a φ) = AA.map a k n (lcA c k n φ) := by
  refine Eq.trans ?_ ((PerfectRingCohomology.lc c).nat c' a _ _ (AA.mk c k n) (AA.mk c' k n) (AA.map a k n).toRingHom (RingHom.ext (AA.map_mk a k n)) _
    (fun a : ZMod (p ^ n) => (a.val : AA c k n)) φ).symm
  exact congrArg (fun z => c'.lc (AA.mk c' k n) z (PerfectTestObject.Hom.lc a φ)) (funext fun b => (map_natCast (AA.map a k n).toRingHom _).symm)

def uA (h : PerfectTestObject p ⥤ Type) (k n : ℕ) :
    (ab ℤ_[p]).obj (CategoryOfElements.π h ⋙ Lam p n) ⟶ (ab (Ainf p)).obj (CategoryOfElements.π h ⋙ (cA p k n).F) :=
  semiMk (σ := algebraMap ℤ_[p] (Ainf p)) (F := CategoryOfElements.π h ⋙ Lam p n) (F' := CategoryOfElements.π h ⋙ (cA p k n).F)
    (fun c => { toFun := lcA c.1 k n, map_add' := locallyConstantToPeriod_add c.1 k n, map_smul' := locallyConstantToPeriod_smul c.1 k n }) fun a x => locallyConstantToPeriod_naturality a.1 k n x

namespace Alpha

open CategoryTheory.Abelian

theorem constantToPeriodSheaf_semilinear (h : PerfectTestObject p ⥤ Type) (k n : ℕ) : Semi (algebraMap ℤ_[p] (Ainf p)) (uA h k n) :=
  semiMk_semi (σ := algebraMap ℤ_[p] (Ainf p)) (F := CategoryOfElements.π h ⋙ Lam p n) (F' := CategoryOfElements.π h ⋙ (cA p k n).F)
    (fun c => { toFun := lcA c.1 k n, map_add' := locallyConstantToPeriod_add c.1 k n, map_smul' := locallyConstantToPeriod_smul c.1 k n }) fun a x => locallyConstantToPeriod_naturality a.1 k n x

theorem uA_app_locallyConstant (h : PerfectTestObject p ⥤ Type) (k n : ℕ) (c : h.Elements) (x : LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))) :
    (uA h k n).app c (ULift.up x) = ULift.up (lcA c.1 k n x) := rfl

theorem act_comp_constantToPeriodSheaf (P : Pts p) (k n q : ℕ) (g : Γ p)
    (y : Ext.{2} (ZZ P.h.Elements) ((PerfectRingCohomology.ab ℤ_[p]).obj (CategoryOfElements.π P.h ⋙ Lam p n)) q) :
    (((cA p k n).on P).H q).act g (y.comp (Ext.mk₀ (uA P.h k n)) (add_zero q)) =
      (pull (P.tw g) (idL P g n) q y).comp (Ext.mk₀ (uA P.h k n)) (add_zero q) :=
  (act_eq ((cA p k n).on P) q g _).trans (pull_post (P.tw g) (uA P.h k n) (uA P.h k n) _ _ (square (P.tw g) _ _ _ _ fun c x =>
    (congrArg _ (uA_app_locallyConstant P.h k n ((P.tw g).obj c) x.down)).trans ((tw_app P k n g c _).trans
      ((congrArg ULift.up (locallyConstantToPeriod_twist c.1 g k n x.down)).trans ((uA_app_locallyConstant P.h k n c x.down).symm.trans
        (congrArg _ (twistIdentity_app_locallyConstant P g n c x.down).symm))))) q y)

theorem gal_φp (g : Γ p) : (g : Qp p →+* Qp p).comp (φp p) = φp p :=
  RingHom.ext fun a => g.commutes (a : ℚ_[p])

theorem eC_Jp_j_eq_coe (x : Qp p) : Z.eC ((AlgClosureEmbCompletion p).j x) = (x : ℂ_[p]) := Z.eC.apply_symm_apply _

theorem Jp_j_comp_galois_eq (g : Γ p) : (AlgClosureEmbCompletion p).j.comp (g : Qp p →+* Qp p) = (EtaleSheafToFunctor.galoisActionAwayP g).comp (AlgClosureEmbCompletion p).j :=
  RingHom.ext fun x => Z.eC.injective (by
    rw [RingHom.comp_apply, RingHom.comp_apply, Z.eC_locG_eq_sigmaC_eC, eC_Jp_j_eq_coe, eC_Jp_j_eq_coe, σC_coe, RingHom.coe_coe])

end Alpha

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) (k i n : ℕ)

def alpha (x : EtaleCohomologyTheory.TorsionEtaleCohomology p (UnitarySimilitudeShimura.bc f (φp p)) n i) : (PeriodSheafCohomology f k i n).X :=
  Abelian.Ext.comp (EtaleSheafToFunctor.αf (f := f) (AlgClosureEmbCompletion p) i n x) (Abelian.Ext.mk₀ (uA (pt (io p) f) k n)) (add_zero i)

theorem Alpha.alpha_eq (x) : alpha f k i n x =
    Alpha.onH ((cA p k n).on (padicSchemePoints f)) _ (Alpha.constantToPeriodSheaf_semilinear (padicSchemePoints f).h k n) i (EtaleSheafToFunctor.αf (f := f) (AlgClosureEmbCompletion p) i n x) :=
  (Alpha.mapOnCohomology_apply ((cA p k n).on (padicSchemePoints f)) _ (Alpha.constantToPeriodSheaf_semilinear (padicSchemePoints f).h k n) i _).symm

theorem alpha_add (x y) : alpha f k i n (x + y) = alpha f k i n x + alpha f k i n y := by
  rw [Alpha.alpha_eq, Alpha.alpha_eq, Alpha.alpha_eq]
  exact (congrArg _ (Alpha.αf_add f (AlgClosureEmbCompletion p) i n x y)).trans
    ((Alpha.onH ((cA p k n).on (padicSchemePoints f)) _ (Alpha.constantToPeriodSheaf_semilinear (padicSchemePoints f).h k n) i).map_add _ _)

theorem alpha_smul (a : ℤ_[p]) (x) : alpha f k i n (a • x) = algebraMap ℤ_[p] (Ainf p) a • alpha f k i n x := by
  rw [Alpha.alpha_eq, Alpha.alpha_eq]
  exact (congrArg _ (Alpha.αf_smul f (AlgClosureEmbCompletion p) i n a x)).trans
    ((Alpha.onH ((cA p k n).on (padicSchemePoints f)) _ (Alpha.constantToPeriodSheaf_semilinear (padicSchemePoints f).h k n) i).map_smulₛₗ _ _)

theorem alpha_act (g : Γ p) (x) : (PeriodSheafCohomology f k i n).act g (alpha f k i n x) =
    alpha f k i n (EtaleCohomologyTheory.ConstantSheafCohomology.pull (UnitarySimilitudeShimura.galMap f (φp p) (g : Qp p →+* Qp p)) (EtaleCohomologyTheory.Zn p n) i x) :=
  (Alpha.act_comp_constantToPeriodSheaf (padicSchemePoints f) k n i g (EtaleSheafToFunctor.αf (f := f) (AlgClosureEmbCompletion p) i n x)).trans
    (congrArg (fun y : ZModPowCohomology (io p) f i n => Abelian.Ext.comp y (Abelian.Ext.mk₀ (uA (pt (io p) f) k n)) (add_zero i))
      (Alpha.αf_pull (G := (padicSchemePoints f).tw g) (EtaleSheafToFunctor.EtalePullbackFunctoriality.twD (f := f) (AlgClosureEmbCompletion p) ⟨g, mem_fix g⟩ _ (Alpha.gal_φp g) (Alpha.Jp_j_comp_galois_eq g)) i n
        (Alpha.idL (padicSchemePoints f) g n) (fun c _ => Alpha.twistIdentity_app_locallyConstant (padicSchemePoints f) g n c _) x).symm)

theorem smul_eq_zero_of_mem {a : Ainf p} (h : a ∈ (AinfSetting p).J k n) (x : (PeriodSheafCohomology f k i n).X) : a • x = 0 :=
  Alpha.smul_H ((cA p k n).on (padicSchemePoints f)) a (fun c => Alpha.smul_periodQuotient_eq_zero_of_mem c.1 h) i x

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
