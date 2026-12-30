import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors

set_option backward.isDefEq.respectTransparency false

open Filter Matrix IsDedekindDomain
open NumberField

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem cyclotomicCharacter_conj {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] (f : L →+* ℂ) (g : L ≃+* L)
    (h : ∀ x, f (g x) = starRingEnd ℂ (f x)) : (cyclotomicCharacter L p g).val = -1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L (p ^ n)
  have one : ‖f t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ht.pow_eq_one, map_one]) (NeZero.ne (p ^ n))
  have mul : g t * t = 1 := f.injective (by rw [map_mul, h, Complex.conj_mul', one, map_one]; simp)
  rw [cyclotomicCharacter.spec p g t ht.pow_eq_one, ← pow_succ, ht.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_succ,
    ZMod.natCast_zmod_val] at mul
  rw [map_neg, map_one, eq_neg_of_add_eq_zero_left mul]

theorem shift_shift {x : WeilDeligneTheory.Pt} (a b : ℝ) (φ : WeilDeligneTheory.Par x) :
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) a (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) b φ) = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (a + b) φ :=
  (Multiset.map_map ..).trans (Multiset.map_congr rfl fun c _ => Prod.ext rfl (show c.2 + b + a = c.2 + (a + b) by ring))

theorem map_add_zero {α : Type} (φ : Multiset (α × ℝ)) : φ.map (fun c : α × ℝ => (c.1, c.2 + 0)) = φ := by
  simp only [add_zero, Prod.mk.eta, Multiset.map_id']

theorem shift_zero {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) 0 φ = φ := map_add_zero φ

theorem par_twAbs (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (_pos : 0 < r) (y : ℝ) (v : HeightOneSpectrum (𝓞 F)) :
    AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) (P.twAbs y) = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) y (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) :=
  (LocalCoefficients.Det.parOps S r (WeilDeligneTheory.ptV F v) P).2.2.1 y

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics Classical in
theorem traceOfJ_twAbs (_pos : 0 < r) (y : ℝ) (u : AutomorphicRepresentationsGL.RP F) : (((P.twAbs y).parR u).map traceOfJ).sum = ((P.parR u).map traceOfJ).sum := by
  obtain ⟨χ, hχ⟩ := (LocalCoefficients.habs F).1 (y : ℂ)
  rw [show P.twAbs y = P.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ]]
  have hR (z : ℝˣ) : (χ.χ (adelicDet (jR u (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ) = chR false.toNat (y + (0 : ℝ) * Complex.I) z := by
    rw [hχ, show abI (adelicDet (jR u (GeneralLinearGroup.scalar (Fin 1) z))) = |(z : ℝ)| by
      simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
    simp [chR]
  rw [((LocalCoefficients.locInf F r P).1 u).2.2.2.1 χ false 0 y hR]
  refine congrArg Multiset.sum ((Multiset.map_bind ..).trans (.trans (Multiset.bind_congr fun a _ => ?_) (Multiset.bind_singleton _ traceOfJ)))
  rcases a with ⟨⟨b, t⟩ | c, x⟩ <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, traceOfJ]

theorem IsTwist.trace_conj (h : IsTwist m R R') {f : CharactersWithLocalConditions.Qb →+* ℂ} {c : Gal(CharactersWithLocalConditions.Qb/F)} (k : ComplexEmbedding.IsConj f c) :
    (R' c).val.trace = (-1) ^ m * (R c).val.trace := by
  have : kappa ℓ (c.restrictScalars ℚ) = -1 := by
    rw [kappa, cyclotomicCharacter_conj ℓ f _ fun x => k.eq x, map_neg, map_one]
  rw [h c, this, inv_neg, inv_one, trace_smul, smul_eq_mul]

theorem isUnramifiedWeilDeligne_map : IsUnramifiedWeilDeligne (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom) ↔ IsUnramifiedWeilDeligne V :=
  and_congr (AutomorphicRepresentationsGL.Wf.mapN1 _ V) (forall_congr' fun g => imp_congr_right fun _ => AutomorphicRepresentationsGL.Wf.map1 _ V g)

theorem sph_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (_pos : 0 < r) (h : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) :
    (P.loc v).Sph ↔ IsUnramifiedWeilDeligne V := by
  refine (LocalCoefficients.Det.parOps S r (WeilDeligneTheory.ptV F v) P).2.2.2.2.2.1.trans (.trans ?_ (isUnramifiedWeilDeligne_map (σ := σ)))
  rw [← h]
  exact ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr _, fun u => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).1⟩

theorem roots_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < r) (h : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P) {α}
    (hα : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) (Φ : (WeilDeligneTheory.ptV F v).W) (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1) :
    ((V.ρ Φ).charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α := by
  have u := (isUnramifiedWeilDeligne_map (σ := σ)).2 ((sph_iff S pos h).1 hα.1)
  have sat := (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ P v).1.1 hα).2
  have poly := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2).2
  have same := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom).ρ u.2 Φ
  rw [show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, neg_neg, zpow_one] at same
  rw [h] at poly
  have key : ((V.ρ Φ).map σ.toRingHom).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicRepresentationsGL.ms α) :=
    (congrArg Matrix.charpoly same).trans (poly.trans (congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol sat))
  rw [← Matrix.charpoly_map, key]
  exact Polynomial.roots_multiset_prod_X_sub_C _

theorem exists_heckeM (h : (P.loc v).Sph) : ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α := RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds _ _ P v).1.1 h

end ReciprocityAllWeights.LocalGlobalCompatibility
