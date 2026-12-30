import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.AdicCohomologyLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Matching
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.LinearFormProducts
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Ideal PadicHodge PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusSemilinearCohomology
variable {p : ℕ} [Fact p.Prime]

theorem amaxMap_algebraMap_wittVector {B C : Pf p} (s : B.T →+* C.T) (hs) (w : WittVector p B.T) :
    Pf.mM s hs (algebraMap (WittVector p B.T) B.M w) = algebraMap (WittVector p C.T) C.M (WittVector.map s w) := by
  change padicCompletionMap₂ p _ (algebraMap B.M0 (PadicCompletionRing₂ p B.M0) (algebraMap (WittVector p B.T) B.M0 w)) =
    algebraMap C.M0 (PadicCompletionRing₂ p C.M0) (algebraMap (WittVector p C.T) C.M0 (WittVector.map s w))
  rw [padicCompletionMap₂, compMap_of]
  have e : Pf.mP s (algebraMap (WittVector p B.T) B.WittAwayP w) =
      algebraMap (WittVector p C.T) C.WittAwayP (WittVector.map s w) := IsLocalization.map_eq _ _
  exact congrArg _ (Subtype.ext e)

theorem frobenius_locallyConstant_fixed (c : PerfectTestObject p) (χ : LocallyConstant (PrimeSpectrum c.A) ℤ) :
    Pf.mM c.toPf.frob.toRingHom (frob_mem_ideal_of_mem c.toPf) (Q.lcM c χ) = Q.lcM c χ := by
  have L := PerfectRingCohomology.lc c
  refine L.ext c.toPf.M (algebraMap (WittVector p c.T) c.toPf.M) _ _ fun q => ?_
  obtain ⟨e, he, hq, h⟩ := L.spec c.toPf.M (algebraMap (WittVector p c.T) c.toPf.M) ℤ (Int.castRingHom _) χ q
  rw [← Q.locallyConstantToAmax_eq] at h
  refine ⟨e, he, hq, ?_⟩
  have h2 := congrArg (Pf.mM c.toPf.frob.toRingHom (frob_mem_ideal_of_mem c.toPf)) h
  rw [map_mul, map_mul, amaxMap_algebraMap_wittVector, WittVector.map_teichmuller] at h2
  have e2 : c.toPf.frob.toRingHom e = e := by
    change e ^ p = e
    have g : ∀ m : ℕ, m ≠ 0 → e ^ m = e := fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact he.pow_succ_eq k
    exact g p (Fact.out : p.Prime).ne_zero
  rw [e2] at h2
  refine h2.trans ?_
  rw [h]
  simp

theorem frobenius_fixes_locallyConstant₂ (c : PerfectTestObject p) (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    Pf.amaxQuotientMap c.toPf.frob.toRingHom (frob_mem_ideal_of_mem c.toPf) n (Q.uc c n φ) = Q.uc c n φ := by
  rw [Q.uc_eq_mq_lcM_tl]
  refine (congrArg (c.toPf.mq n) (frobenius_locallyConstant_fixed c _))

theorem unit_comp_frobenius_eq (h : PerfectTestObject p ⥤ Type) (n : ℕ) : (Q.uD h).u n ≫ phA h n = (Q.uD h).u n := by
  ext c x
  exact congrArg ULift.up (frobenius_fixes_locallyConstant₂ c.1 n x.down)

theorem frob_alg (B : Pf p) (a : AmaxRing p) : Pf.mM B.frob.toRingHom (frob_mem_ideal_of_mem B) (algebraMap (AmaxRing p) B.M a) =
    algebraMap (AmaxRing p) B.M (frobeniusAmax p a) := by
  have e : B.frob.toRingHom.comp B.perfectStructureMap.f = B.perfectStructureMap.f.comp (Pf.O p).frob.toRingHom :=
    RingHom.ext fun t => (map_pow B.perfectStructureMap.f t p).symm
  have h1 : ∀ x ∈ (Pf.O p).tI, (B.frob.toRingHom.comp B.perfectStructureMap.f) x ∈ B.tI := fun x hx =>
    frob_mem_ideal_of_mem _ _ (B.perfectStructureMap.tI x hx)
  have h2 : ∀ (s t : (Pf.O p).T →+* B.T) (_ : s = t) hs ht, Pf.mM s hs a = Pf.mM t ht a := by
    rintro _ _ rfl _ _; rfl
  exact (Pf.amaxMap_comp _ _ B.perfectStructureMap.tI (frob_mem_ideal_of_mem _) h1 a).trans ((h2 _ _ e h1 (e ▸ h1)).trans
    (Pf.amaxMap_comp _ _ (frob_mem_ideal_of_mem _) B.perfectStructureMap.tI (e ▸ h1) a).symm)

theorem amaxQuotientMap_frob_smul (B : Pf p) (n : ℕ) (a : AmaxRing p) (y : B.AmaxModPow n) :
    Pf.amaxQuotientMap B.frob.toRingHom (frob_mem_ideal_of_mem B) n (a • y) = frobeniusAmax p a • Pf.amaxQuotientMap B.frob.toRingHom (frob_mem_ideal_of_mem B) n y := by
  obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n y
  rw [← map_smul]
  change B.mq n (Pf.mM B.frob.toRingHom (frob_mem_ideal_of_mem B) (a • y)) =
    frobeniusAmax p a • B.mq n (Pf.mM B.frob.toRingHom (frob_mem_ideal_of_mem B) y)
  rw [← map_smul, Algebra.smul_def, map_mul, frob_alg, ← Algebra.smul_def]

theorem frobenius_smul_id_semilinear (h : PerfectTestObject p ⥤ Type) (n : ℕ) (a : AmaxRing p) :
    (ab (AmaxRing p)).map (a • 𝟙 (onE h (AmaxModPowFunctor p n))) ≫ phA h n = phA h n ≫ (ab (AmaxRing p)).map (frobeniusAmax p a • 𝟙 (onE h (AmaxModPowFunctor p n))) := by
  ext c x
  exact congrArg ULift.up (amaxQuotientMap_frob_smul c.1.toPf n a x.down)

end EichlerShimuraIwahori.FrobeniusSemilinearCohomology
namespace EichlerShimuraIwahori.FrobeniusSemilinearCohomology
variable (p : ℕ) [Fact p.Prime]
theorem natPrim {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d : ℕ)
    (hB : Base ι) (hS : UnitarySimilitudeShimura.SP d f) : ∃ P : T.Prim ι f, ∀ i n x, P.u i n x = (Q.uD (pt ι f)).U i n x := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Q.acts p ι f
  exact ⟨Q.primOf (Q.uD (pt ι f)) (Q.zModP_cohomology_finite (pt ι f) (almostFiniteness_holds p ι f d hB hS))
    (Q.primitiveComparisonModP_holds p ι f d hB hS (almostFiniteness_holds p) (Q.uD (pt ι f)) (Q.U1_holds_uD (pt ι f))) a1 a2 a3 a4 a5 a6, fun _ _ _ => rfl⟩
variable {p}
theorem pullback_locallyConstant_natural (h h' : PerfectTestObject p ⥤ Type) (η : h' ⟶ h) (i n : ℕ) (x) :
    pbM η i n ((Q.uD h).U i n x) = (Q.uD h').U i n (pbL η i n x) :=
  FunctorExtGroup.res_semilinearMap (CategoryOfElements.map η) _ _ x
theorem frobenius_fixes_locallyConstant (h : PerfectTestObject p ⥤ Type) (i n : ℕ) (x) : phM h i n ((Q.uD h).U i n x) = (Q.uD h).U i n x :=
  (post_post x _ _).trans (congrArg (fun w => Ext.comp x (Ext.mk₀ w) (add_zero i)) (unit_comp_frobenius_eq h n))
theorem frobenius_cohomology_smul (h : PerfectTestObject p ⥤ Type) (i n : ℕ) (a : AmaxRing p) (x) : phM h i n (a • x) = frobeniusAmax p a • phM h i n x :=
  (post_post x _ _).trans ((congrArg (fun w => Ext.comp x (Ext.mk₀ w) (add_zero i)) (frobenius_smul_id_semilinear h n a)).trans
    (post_post x _ _).symm)
end EichlerShimuraIwahori.FrobeniusSemilinearCohomology
end
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.ComparisonNaturality
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X Y : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {g : Y ⟶ UnitarySimilitudeShimura.Sp R₀} {φ₀ : R₀ →+* CharactersWithLocalConditions.Qb}
def pointFunctorMapData (J : EtaleSheafToFunctor.Emb ι φ₀) (η : pt ι g ⟶ pt ι f) (a : EtaleSheafToFunctor.GeometricFibre₂ g φ₀ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀)
    (h : ∀ c : TestObjectOverScheme ι g, EtaleSheafToFunctor.y J (f := f) (CategoryTheory.Functor.Elements.mk (F := pt ι f) (obj := c.1) (η.app c.1 c.2)) = EtaleSheafToFunctor.y J c ≫ a) :
    EtaleSheafToFunctor.EtalePullbackFunctoriality.EtalePullbackDatum J J (CategoryOfElements.map η) a where
  B c := 𝟙 _
  iso c := IsIso.id _
  y c := by
    rw [Category.id_comp]
    exact h c
  nat a := by
    rw [Category.id_comp, Category.comp_id]
    rfl
end EichlerShimuraIwahori.ComparisonNaturality
namespace EichlerShimuraIwahori.ComparisonNaturality
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
theorem comparison_natural {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X Y : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (g : Y ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* CharactersWithLocalConditions.Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (η : pt ι g ⟶ pt ι f) (a : EtaleSheafToFunctor.GeometricFibre₂ g φ₀ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀)
    (h : ∀ c : TestObjectOverScheme ι g, EtaleSheafToFunctor.y J (f := f) (CategoryTheory.Functor.Elements.mk (F := pt ι f) (obj := c.1) (η.app c.1 c.2)) = EtaleSheafToFunctor.y J c ≫ a) (i n : ℕ) (x) :
    EtaleSheafToFunctor.alpha g J i n (EtaleCohomologyModPower.pb a x) = pbL η i n (EtaleSheafToFunctor.alpha f J i n x) := by
  obtain ⟨_, _, _, u, w, e1, e2, e3⟩ := EtaleSheafToFunctor.alpha_char f J n
  obtain ⟨_, _, _, u₁, w₁, e1', e2', e3'⟩ := EtaleSheafToFunctor.alpha_char g J n
  rw [e1' i (EtaleCohomologyModPower.pb a x), EtaleSheafToFunctor.EtalePullbackFunctoriality.pull_eq (pointFunctorMapData J η a h) u u₁ w w₁ (𝟙 ((ab ℤ_[p]).obj (ZModPowOnTestObjects ι g n)))
    (fun _ _ => rfl) e2 e2' e3 e3' x, ← e1 i x, EtaleSheafToFunctor.EtalePullbackFunctoriality.pull_apply]
  exact Ext.comp_mk₀_id _
end EichlerShimuraIwahori.ComparisonNaturality
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge LarsenPink UnitarySimilitudeShimura
noncomputable section
namespace EichlerShimuraIwahori.PowerNormCloseness
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p}

theorem norm_lt_one_add {a b : Qp p} (c : ‖a‖ < 1) (d : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)

theorem pow_close {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine norm_lt_one_add ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt ih
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)).trans_lt h

theorem frob_deg (hP : P.IsMaximal) (h : Ind j P) {γ : Γ p} {q : ℕ} (q0 : q ≠ 0)
    (I : ∀ z : Zb, ‖γ (j z) - j z ^ q‖ < 1) (x : Qp p) (hx : ‖x‖ ≤ 1) : ‖γ x - x ^ q‖ < 1 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [sub_eq_add_neg]
    refine norm_lt_one_add ((norm_gal γ x).trans_lt hx) ?_
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx q0
  obtain ⟨y, hy, -⟩ := dense j x one_pos
  have h1 : ‖j y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - j y))
      (by rw [norm_neg, hx]; exact hy.ne')
    rw [norm_neg, hx, max_eq_left hy.le] at this
    simpa using this
  obtain ⟨B, C, hB, e⟩ := frac hP h h1
  have b1 := norm_unit h hB
  have h2 : ‖γ (j y) - j y ^ q‖ < 1 := by
    have e2 : (γ (j y) - j y ^ q) * γ (j B) = (γ (j C) - j C ^ q) + -(j y ^ q * (γ (j B) - j B ^ q)) := by
      rw [← e]; simp only [map_mul]; ring
    have := norm_lt_one_add (I C) (b := -(j y ^ q * (γ (j B) - j B ^ q))) (by simpa [h1] using I B)
    rwa [← e2, norm_mul, norm_gal, b1, mul_one] at this
  have h3 := pow_close (n := q) h1.le hx.le (by rwa [norm_sub_rev])
  have := norm_lt_one_add (norm_lt_one_add ((norm_gal γ _).trans_lt hy) h2) h3
  rwa [map_sub, show γ x - γ (j y) + (γ (j y) - j y ^ q) + (j y ^ q - x ^ q) = γ x - x ^ q by ring] at this

theorem card_pow (l : ℕ) [Fact l.Prime] {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
    (hl : (l : Zb) ∈ v.P) : 1 < qw w ∧ ∃ f, qw w = l ^ f := by
  have hm : w.asIdeal.IsMaximal := w.isMaximal
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  have hl' : (l : 𝓞 k) ∈ w.asIdeal := by
    rw [v.ov, Ideal.mem_comap, map_natCast]; exact hl
  have : CharP (𝓞 k ⧸ w.asIdeal) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hl')
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) l
  exact ⟨Finite.one_lt_card, n, (Nat.card_eq_fintype_card).trans hn⟩

end EichlerShimuraIwahori.PowerNormCloseness
namespace EichlerShimuraIwahori.PowerNormCloseness
theorem rDw' : RDw := by
  intro l _ k _ w v hl
  obtain ⟨q1, hq⟩ := card_pow l v hl
  refine ⟨hq, fun j hj f hf => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_frob k v.P
  obtain ⟨γ, rfl⟩ := res_surj v.max hj (frob_Dec hφ)
  have hγ : γ ∈ localGaloisComap j k v.P := (mem_localGaloisSubgroup_iff hj).2 hφ.1
  have hc : Nat.card (𝓞 k ⧸ v.P.under (𝓞 k)) = l ^ f := by
    rw [← hf, qw, v.ov]
  have I : ∀ z : Zb, ‖γ (j z) - j z ^ l ^ f‖ < 1 := fun z => by
    have := (hj (res j γ • z - z ^ l ^ f)).1 (hc ▸ hφ.2 z)
    rwa [show ((res j γ • z - z ^ l ^ f : Zb) : Qb) = res j γ z - (z : Qb) ^ l ^ f from
      map_sub (algebraMap Zb Qb) _ _ |>.trans (by rw [map_pow]; rfl), map_sub, map_pow, res_spec] at this
  have D := frob_deg v.max hj (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) I
  have f0 : 0 < f := Nat.pos_of_ne_zero fun e => by
    rw [e, pow_zero] at hf; omega
  refine ⟨⟨f0, fun x hx h1 => ?_⟩, γ⁻¹, inv_mem hγ, fun x h1 => ?_, by simpa using hφ⟩
  · have := D x h1
    rwa [hx γ hγ, norm_sub_rev] at this
  · have := D (γ⁻¹ x) (by rwa [norm_gal])
    rw [show γ (γ⁻¹ x) = x from by simp, norm_sub_rev] at this
    simpa using this
end EichlerShimuraIwahori.PowerNormCloseness
end
end
section
namespace EichlerShimuraIwahori
theorem formal_properties_unit_frobenius (p : ℕ) [Fact p.Prime] : Nat p where
  prim := FrobeniusSemilinearCohomology.natPrim p
  u_pullback := FrobeniusSemilinearCohomology.pullback_locallyConstant_natural
  frobenius_u := FrobeniusSemilinearCohomology.frobenius_fixes_locallyConstant
  frobeniusSmul := FrobeniusSemilinearCohomology.frobenius_cohomology_smul
  al := ComparisonNaturality.comparison_natural
theorem etT (l : ℕ) [Fact l.Prime] : EtT (EtaleCohomologyTheory.W l) := EllAdicTensorLimit.adicCohomology_eq_tensor_limit l
theorem rDw : RDw := PowerNormCloseness.rDw'
end EichlerShimuraIwahori
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ResidueFrobeniusPower
open EichlerShimuraIwahori.SpecMapSmoothLift
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)

theorem toQ_comp_toO : (ClosureValuationRing.toQ v.P).comp v.toO = LocalizedIntegers.toQ w := by
  refine IsLocalization.ringHom_ext w.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  have h1 : v.toO (algebraMap (𝓞 k) (LocalizedIntegers w) a) = algebraMap Zb (ClosureValuationRing v.P) (algebraMap (𝓞 k) Zb a) :=
    Localization.localRingHom_to_map _ _ _ _ a
  have h2 : LocalizedIntegers.toK w (algebraMap (𝓞 k) (LocalizedIntegers w) a) = algebraMap (𝓞 k) k a := DominantMapLocalisationInjective.toK_algebraMap₃ w a
  simp only [RingHom.comp_apply, LocalizedIntegers.toQ, h1, h2]
  exact IsLocalization.lift_eq (M := v.P.primeCompl) (S := ClosureValuationRing v.P) _ _

theorem toQ_inj : Function.Injective (ClosureValuationRing.toQ v.P) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.P.primeCompl y
  simp only [ClosureValuationRing.toQ, IsLocalization.lift_mk'] at hy
  have hs : algebraMap Zb Qb s ≠ 0 := fun h => s.2 (by
    rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h]; exact v.P.zero_mem)
  have ha : algebraMap Zb Qb a = 0 := by
    rcases mul_eq_zero.1 hy with h | h
    · exact h
    · exact absurd (inv_eq_zero.1 (by simpa using h)) hs
  rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 ha]
  exact IsLocalization.mk'_zero _

instance toO_local : IsLocalHom v.toO := Localization.isLocalHom_localRingHom _ _ _ v.ov

instance instIsAlgClosedKPP : IsAlgClosed (primeResidueField v.P) := (EtaleCohomologyTheory.Van.trait_OP' v.P).cl'

theorem factor {B : Type} [CommRing B] (φ : B →+* Qb) (h : ∀ x, IsIntegral (ClosureValuationRing v.P) (φ x)) :
    ∃ κ : B →+* ClosureValuationRing v.P, (ClosureValuationRing.toQ v.P).comp κ = φ := by
  haveI := (EtaleCohomologyTheory.Van.trait_OP' v.P).fr
  haveI := (EtaleCohomologyTheory.Van.trait_OP' v.P).icl
  have hr : ∀ x, φ x ∈ (ClosureValuationRing.toQ v.P).range := fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h x)
    exact ⟨y, hy⟩
  have li : Function.LeftInverse (Function.invFun (ClosureValuationRing.toQ v.P)) (ClosureValuationRing.toQ v.P) :=
    Function.leftInverse_invFun (toQ_inj v)
  refine ⟨(RingEquiv.ofLeftInverse li).symm.toRingHom.comp (φ.codRestrict _ hr), RingHom.ext fun x => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.ofLeftInverse_symm_apply,
    RingHom.codRestrict_apply]
  exact Function.invFun_eq (hr x)

theorem in_open {X : SmallScheme₃} (y : Sp (ClosureValuationRing v.P) ⟶ X) (U : X.Opens)
    (h : y (spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) (IsLocalRing.closedPoint (primeResidueField v.P))) ∈ U) :
    Set.range y.base ⊆ (U : Set X) := by
  rintro _ ⟨q, rfl⟩
  have e : spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) (IsLocalRing.closedPoint (primeResidueField v.P)) = IsLocalRing.closedPoint (ClosureValuationRing v.P) :=
    @IsLocalRing.comap_closedPoint _ _ _ _ _ _ (IsLocalRing.residue (ClosureValuationRing v.P)) inferInstance
  rw [e] at h
  exact ((IsLocalRing.specializes_closedPoint q).map y.continuous).mem_open U.2 h

variable {p : ℕ} [Fact p.Prime]

theorem charP (hp : (p : Zb) ∈ v.P) : CharP (primeResidueField v.P) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  have : (p : ClosureValuationRing v.P) ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    have := Ideal.mem_map_of_mem (algebraMap Zb (ClosureValuationRing v.P)) hp
    simpa using this
  simpa using (IsLocalRing.residue_eq_zero_iff _).2 this

def residueFieldFrobeniusPow (f₀ r : ℕ) (hp : (p : Zb) ∈ v.P) : primeResidueField v.P →+* primeResidueField v.P :=
  haveI := charP v hp
  iterateFrobenius (primeResidueField v.P) p (f₀ * r)

theorem residueFieldFrobeniusPow_apply {f₀ : ℕ} (hq : qw w = p ^ f₀) (r : ℕ) (hp : (p : Zb) ∈ v.P) (x : primeResidueField v.P) :
    residueFieldFrobeniusPow v f₀ r hp x = x ^ qw w ^ r := by
  haveI := charP v hp
  rw [residueFieldFrobeniusPow, iterateFrobenius_def, hq, pow_mul]

theorem residueFieldFrobeniusPow_comp_toRes {f₀ : ℕ} (hq : qw w = p ^ f₀) (r : ℕ) (hp : (p : Zb) ∈ v.P) :
    (residueFieldFrobeniusPow v f₀ r hp).comp v.toRes = v.toRes := RingHom.ext fun x => by
  rw [RingHom.comp_apply, residueFieldFrobeniusPow_apply v hq, ← map_pow, ← sub_eq_zero, ← map_sub, Over.toRes, RingHom.comp_apply,
    IsLocalRing.residue_eq_zero_iff]
  exact map_nonunit v.toO _ (DominantMapLocalisationInjective.pow_q w r x)

theorem fr_iff {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} {f₀ : ℕ} (hq : qw w = p ^ f₀) (hp : (p : Zb) ∈ v.P) (r : ℕ)
    {B : Type} [CommRing B] (ι : Sp B ⟶ X) (κ : B →+* primeResidueField v.P) (z : Pts f v.toRes) (hz : z.1 = spectrumMap₂ κ ≫ ι)
    (z' : Pts f v.toRes) : v.Fr r z z' ↔ z'.1 = spectrumMap₂ ((residueFieldFrobeniusPow v f₀ r hp).comp κ) ≫ ι := by
  constructor
  · rintro ⟨σ, hσ, e⟩
    have : σ = residueFieldFrobeniusPow v f₀ r hp := RingHom.ext fun x => by rw [hσ, residueFieldFrobeniusPow_apply v hq, qw]
    rw [e, hz, this, specMap_comp₃, Category.assoc]
  · intro e
    refine ⟨residueFieldFrobeniusPow v f₀ r hp, fun x => by rw [residueFieldFrobeniusPow_apply v hq, qw], ?_⟩
    rw [e, hz, specMap_comp₃, Category.assoc]
end EichlerShimuraIwahori.ResidueFrobeniusPower
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ReductionPowerVanishing
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D) (sR : LocalizedIntegers w →+* Γ(X, O.U')) (hsR : O.h'.fromSpec ≫ f = spectrumMap₂ sR)
  (sB : LocalizedIntegers w →+* Γ(X, O.U)) (hsB : O.h.fromSpec ≫ f = spectrumMap₂ sB) {b : ℕ} (g : Fin b → Γ(X, O.U))

def lEpow (a : D.J) (i : Fin b) : Γ(D.S, PreimageOpenOverChart D O) := (chartPullbackSections D O a).hom (g i) ^ qw w ^ D.e a

include hsR hsB in
theorem red_zero (v : Over k w) {p : ℕ} [Fact p.Prime] (hp : (p : Zb) ∈ v.P) {f₀ : ℕ} (hq : qw w = p ^ f₀)
    (hRel : D.Rel v) (c : Option (Fin b) →₀ ℕ) (r : Γ(X, O.U'))
    (hr : (chartSectionsMap D O).hom r = (LinearFormProductCount.linearFormProductDiff (lEpow D O g) D.m).coeff c) (ψ : Γ(X, O.U') →+* primeResidueField v.P)
    (hψ : ψ.comp sR = v.toRes) : ψ r = 0 := by
  classical
  let z : Pts f v.toRes := ⟨spectrumMap₂ ψ ≫ O.h'.fromSpec, by rw [Category.assoc, hsR, ← specMap_comp₃, hψ]⟩
  obtain ⟨x, ⟨y, hyx, hyz⟩⟩ := hRel.1 z
  have hrange : Set.range y.1.base ⊆ Set.range O.h'.fromSpec.base := by
    rw [IsAffineOpen.range_fromSpec]
    refine ResidueFrobeniusPower.in_open v y.1 O.U' ?_
    show (spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ y.1) (IsLocalRing.closedPoint (primeResidueField v.P)) ∈ O.U'
    rw [hyz]
    show _ ∈ (O.U' : Set X)
    rw [← IsAffineOpen.range_fromSpec O.h']; exact ⟨_, rfl⟩
  obtain ⟨ψt, hψt⟩ := spec_hom (IsOpenImmersion.lift O.h'.fromSpec y.1 hrange)
  have hy : y.1 = spectrumMap₂ ψt ≫ O.h'.fromSpec := by rw [← hψt, IsOpenImmersion.lift_fac]
  have hres : (IsLocalRing.residue (ClosureValuationRing v.P)).comp ψt = ψ := specMap_injective (by
    rw [← cancel_mono O.h'.fromSpec, specMap_comp₃, Category.assoc, ← hy, hyz])
  have hs : ψt.comp sR = v.toO := specMap_injective (by rw [specMap_comp₃, ← hsR, ← Category.assoc, ← hy, y.2])
  obtain ⟨φ, hφ⟩ := ChartPointSurjectivity.exists_lift_point_chartSectionsMap D O sR hsR ((ClosureValuationRing.toQ v.P).comp ψt)
    (by rw [RingHom.comp_assoc, hs, ResidueFrobeniusPower.toQ_comp_toO])
  have hφs : (φ.comp (chartSectionsMap D O).hom).comp sR = LocalizedIntegers.toQ w := by rw [hφ, RingHom.comp_assoc, hs, ResidueFrobeniusPower.toQ_comp_toO]
  have hint : ∀ a x, IsIntegral (ClosureValuationRing v.P) (φ ((chartPullbackSections D O a).hom x)) := fun a x => by
    obtain ⟨q, hq1, hq2⟩ := integ D O a x
    refine ⟨q.map ψt, hq1.map ψt, ?_⟩
    have := congrArg φ hq2
    rw [Polynomial.hom_eval₂, map_zero, hφ] at this
    rw [Polynomial.eval₂_map]; exact this
  choose κ hκ using fun a => ResidueFrobeniusPower.factor v (φ.comp (chartPullbackSections D O a).hom) (hint a)
  have hκs : ∀ a, (κ a).comp sB = v.toO := fun a => RingHom.ext fun t => ResidueFrobeniusPower.toQ_inj v (by
    have e1 := RingHom.congr_fun (ChartPointSurjectivity.chartPullbackSections_comp_structure D O sR hsR sB hsB a) t
    have e2 := RingHom.congr_fun (hκ a) (sB t)
    have e3 := RingHom.congr_fun hφ (sR t)
    have e4 := RingHom.congr_fun (ResidueFrobeniusPower.toQ_comp_toO v) t
    have e5 := RingHom.congr_fun hs t
    simp only [RingHom.comp_apply] at e1 e2 e3 e4 e5 ⊢
    rw [e2, e1, e3, e5])
  have hdlSq' : ∀ a, (isAffineOpen_preimageOpenOverChart D O).fromSpec ≫ D.j a ≫ (D.c a).c₁ ≫ f = spectrumMap₂ (chartPullbackSections D O a).hom ≫ O.h.fromSpec ≫ f :=
    fun a => by simpa using congrArg (· ≫ f) (fromSpec_comp_leg_eq D O a)
  let yφ : Pts (D.b ≫ D.fK) (algebraMap k Qb) := ⟨spectrumMap₂ φ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec, ChartPointSurjectivity.chart_point_over_algebraMap D O sR hsR φ hφs⟩
  let xa : D.J → Pts f (LocalizedIntegers.toQ w) := fun a => ⟨yφ.1 ≫ D.j a ≫ (D.c a).c₁, by
    simp only [yφ, Category.assoc]
    rw [hdlSq', hsB, ← specMap_comp₃, ← specMap_comp₃, ChartPointSurjectivity.chartPullbackSections_comp_structure D O sR hsR sB hsB,
      ← RingHom.comp_assoc, hφs]⟩
  let za : D.J → Pts f v.toRes := fun a => ⟨spectrumMap₂ ((IsLocalRing.residue _).comp (κ a)) ≫ O.h.fromSpec, by
    rw [Category.assoc, hsB, ← specMap_comp₃, RingHom.comp_assoc, hκs]; rfl⟩
  have hred : ∀ a, v.Red (xa a) (za a) := fun a =>
    ⟨⟨spectrumMap₂ (κ a) ≫ O.h.fromSpec, by rw [Category.assoc, hsB, ← specMap_comp₃, hκs]⟩, by
      show spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ spectrumMap₂ (κ a) ≫ O.h.fromSpec = (spectrumMap₂ φ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec) ≫ D.j a ≫ (D.c a).c₁
      rw [← Category.assoc, ← specMap_comp₃, hκ a, specMap_comp₃, Category.assoc, Category.assoc, fromSpec_comp_leg_eq],
      by rw [← Category.assoc, ← specMap_comp₃]⟩
  have hsum := hRel.2 yφ xa za (fun a => ⟨rfl, hred a⟩)
  let Z : D.J → Pts f v.toRes := fun a =>
    ⟨spectrumMap₂ ((ResidueFrobeniusPower.residueFieldFrobeniusPow v f₀ (D.e a) hp).comp ((IsLocalRing.residue _).comp (κ a))) ≫ O.h.fromSpec, by
      rw [Category.assoc, hsB, ← specMap_comp₃, RingHom.comp_assoc, RingHom.comp_assoc, hκs]
      exact congrArg spectrumMap₂ (ResidueFrobeniusPower.residueFieldFrobeniusPow_comp_toRes v hq _ hp)⟩
  have hiff : ∀ a z', v.Fr (D.e a) (za a) z' ↔ Z a = z' := fun a z' => by
    rw [ResidueFrobeniusPower.fr_iff v hq hp (D.e a) O.h.fromSpec _ (za a) rfl z']
    exact ⟨fun e => Subtype.ext e.symm, fun e => (congrArg Subtype.val e).symm⟩
  let l : D.J → Fin b → primeResidueField v.P := fun a i => ResidueFrobeniusPower.residueFieldFrobeniusPow v f₀ (D.e a) hp (IsLocalRing.residue _ (κ a (g i)))
  have hZ : ∀ a a', Z a = Z a' → l a = l a' := fun a a' e => by
    have e1 := congrArg Subtype.val e
    have e2 := specMap_injective ((cancel_mono O.h.fromSpec).1 e1)
    funext i; exact RingHom.congr_fun e2 (g i)
  have h0 : LinearFormProductCount.linearFormProductDiff l D.m = 0 := LinearFormProductCount.linearFormProductDiff_eq_zero Z l D.m hZ fun z' => by
    have e : ∀ a, (if v.Fr (D.e a) (za a) z' then D.m a else 0) = (if Z a = z' then D.m a else 0) := fun a => by
      by_cases h : Z a = z'
      · rw [if_pos ((hiff a z').2 h), if_pos h]
      · rw [if_neg (fun h' => h ((hiff a z').1 h')), if_neg h]
    exact (Finset.sum_congr rfl fun a _ => (e a).symm).trans (hsum z')
  have hlE : ∀ a i, φ (lEpow D O g a i) = ClosureValuationRing.toQ v.P (κ a (g i) ^ qw w ^ D.e a) := fun a i => by
    simp only [lEpow, map_pow]
    rw [← RingHom.comp_apply φ, ← hκ a, RingHom.comp_apply]
  have e1 : ClosureValuationRing.toQ v.P (ψt r) =
      ClosureValuationRing.toQ v.P ((LinearFormProductCount.linearFormProductDiff (fun a i => κ a (g i) ^ qw w ^ D.e a) D.m).coeff c) := by
    have : ClosureValuationRing.toQ v.P (ψt r) = φ ((chartSectionsMap D O).hom r) := by rw [← RingHom.comp_apply φ, hφ]; rfl
    rw [this, hr, ← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff, ← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff]
    simp only [hlE]
  have e2 := ResidueFrobeniusPower.toQ_inj v e1
  rw [← hres, RingHom.comp_apply, e2, ← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff]
  rw [show (fun a i => IsLocalRing.residue (ClosureValuationRing v.P) (κ a (g i) ^ qw w ^ D.e a)) = l from by
    funext a i; simp only [l, map_pow, ResidueFrobeniusPower.residueFieldFrobeniusPow_apply v hq]]
  rw [h0, CompatibilityTheory.MvPolynomial.coeff_zero]
end EichlerShimuraIwahori.ReductionPowerVanishing
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.CoefficientPermutation
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift EichlerShimuraIwahori.ReductionPowerVanishing
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D) (sR : LocalizedIntegers w →+* Γ(X, O.U')) (hsR : O.h'.fromSpec ≫ f = spectrumMap₂ sR)
  (sB : LocalizedIntegers w →+* Γ(X, O.U)) (hsB : O.h.fromSpec ≫ f = spectrumMap₂ sB) {b : ℕ} (g : Fin b → Γ(X, O.U))

theorem prodP_comp_perm {T J : Type} [CommRing T] [Fintype J] {n : ℕ} (σ : J ≃ J) (l : J → Fin n → T) (e : J → ℕ) :
    LinearFormProductCount.linearFormProduct₂ l e = LinearFormProductCount.linearFormProduct₂ (fun a => l (σ a)) (fun a => e (σ a)) :=
  (Fintype.prod_equiv σ _ _ fun _ => rfl).symm

theorem diffP_comp_perm {T J : Type} [CommRing T] [Fintype J] {n : ℕ} (σ : J ≃ J) (l : J → Fin n → T) (m : J → ℤ) :
    LinearFormProductCount.linearFormProductDiff l m = LinearFormProductCount.linearFormProductDiff (fun a => l (σ a)) (fun a => m (σ a)) := by
  rw [LinearFormProductCount.linearFormProductDiff, LinearFormProductCount.linearFormProductDiff, prodP_comp_perm σ l, prodP_comp_perm σ l]

include hsR hsB in
theorem perm (φ φ' : Γ(D.S, PreimageOpenOverChart D O) →+* Qb) (hφs : (φ.comp (chartSectionsMap D O).hom).comp sR = LocalizedIntegers.toQ w)
    (h : φ.comp (chartSectionsMap D O).hom = φ'.comp (chartSectionsMap D O).hom) :
    LinearFormProductCount.linearFormProductDiff (fun a i => φ (lEpow D O g a i)) D.m = LinearFormProductCount.linearFormProductDiff (fun a i => φ' (lEpow D O g a i)) D.m := by
  have hφs' : (φ'.comp (chartSectionsMap D O).hom).comp sR = LocalizedIntegers.toQ w := by rw [← h]; exact hφs
  let y : Pts (D.b ≫ D.fK) (algebraMap k Qb) := ⟨spectrumMap₂ φ ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec, ChartPointSurjectivity.chart_point_over_algebraMap D O sR hsR φ hφs⟩
  let y' : Pts (D.b ≫ D.fK) (algebraMap k Qb) := ⟨spectrumMap₂ φ' ≫ (isAffineOpen_preimageOpenOverChart D O).fromSpec, ChartPointSurjectivity.chart_point_over_algebraMap D O sR hsR φ' hφs'⟩
  obtain ⟨σ, hσ⟩ := D.perm y y' (ChartPointSurjectivity.chart_point_base_eq D O sR hsR φ φ' h)
  have key : ∀ a, φ'.comp (chartPullbackSections D O (σ a)).hom = φ.comp (chartPullbackSections D O a).hom := fun a => specMap_injective (by
    rw [← cancel_mono O.h.fromSpec, specMap_comp₃, specMap_comp₃, Category.assoc, Category.assoc, ← fromSpec_comp_leg_eq, ← fromSpec_comp_leg_eq]
    have := (hσ a).1
    simpa [y, y'] using this)
  rw [diffP_comp_perm σ (fun a i => φ' (lEpow D O g a i))]
  congr 1
  · funext a i
    simp only [lEpow, map_pow, (hσ a).2.2]
    rw [← RingHom.comp_apply φ', key a, RingHom.comp_apply]
  · funext a; exact (hσ a).2.1.symm

include hsR hsB in
theorem coef {d : ℕ} (hf : SP d f) (v : Over k w) {p : ℕ} [Fact p.Prime] (hp : (p : Zb) ∈ v.P) {f₀ : ℕ}
    (hq : qw w = p ^ f₀) (hRel : D.Rel v) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) (c : Option (Fin b) →₀ ℕ) :
    ∃ r : Γ(X, O.U'), (chartSectionsMap D O).hom r = (LinearFormProductCount.linearFormProductDiff (lEpow D O g) D.m).coeff c ∧ sR ϖ ∣ r := by
  letI : Algebra (LocalizedIntegers w) Γ(X, O.U') := sR.toAlgebra
  letI : Algebra Γ(X, O.U') Γ(D.S, PreimageOpenOverChart D O) := (chartSectionsMap D O).hom.toAlgebra
  letI : Algebra (LocalizedIntegers w) Γ(D.S, PreimageOpenOverChart D O) := ((chartSectionsMap D O).hom.comp sR).toAlgebra
  haveI : IsScalarTower (LocalizedIntegers w) Γ(X, O.U') Γ(D.S, PreimageOpenOverChart D O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Smooth (LocalizedIntegers w) Γ(X, O.U') := smooth_of hf O.h' sR hsR
  haveI : Algebra.Etale Γ(X, O.U') Γ(D.S, PreimageOpenOverChart D O) := etale D O
  letI := DominantMapLocalisationInjective.localRingFractionAlgebra w
  haveI := DominantMapLocalisationInjective.away w ϖ hϖ
  have hm : (Ideal.span {ϖ}).IsMaximal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]; exact IsLocalRing.maximalIdeal.isMaximal _
  have hu : IsUnit (algebraMap (LocalizedIntegers w) Γ(D.S, PreimageOpenOverChart D O) ϖ) := by
    obtain ⟨t, ht⟩ := spec_hom ((isAffineOpen_preimageOpenOverChart D O).fromSpec ≫ D.b ≫ D.fK)
    have e : (chartSectionsMap D O).hom.comp sR = t.comp (LocalizedIntegers.toK w) := specMap_injective (by
      rw [specMap_comp₃, specMap_comp₃, ← hsR, ← ht, ← Category.assoc, ← fromSpec_comp_chartSectionsMap]
      simp only [Category.assoc]; rw [D.pbX.w])
    show IsUnit (((chartSectionsMap D O).hom.comp sR) ϖ)
    rw [e]; exact (IsLocalization.Away.algebraMap_isUnit (S := k) ϖ).map t
  set h := (LinearFormProductCount.linearFormProductDiff (lEpow D O g) D.m).coeff c
  have hi : IsIntegral Γ(X, O.U') h := by
    let IC := integralClosure Γ(X, O.U') Γ(D.S, PreimageOpenOverChart D O)
    have mem : ∀ a i, lEpow D O g a i ∈ IC := fun a i => pow_mem (integ D O a (g i)) _
    have e : LinearFormProductCount.linearFormProductDiff (lEpow D O g) D.m = MvPolynomial.map IC.val.toRingHom
        (LinearFormProductCount.linearFormProductDiff (fun a i => (⟨lEpow D O g a i, mem a i⟩ : IC)) D.m) := by rw [LinearFormProductCount.map_linearFormProductDiff]; rfl
    have : h = IC.val ((LinearFormProductCount.linearFormProductDiff (fun a i => (⟨lEpow D O g a i, mem a i⟩ : IC)) D.m).coeff c) := by
      simp only [h]; rw [e, CompatibilityTheory.MvPolynomial.coeff_map]; rfl
    rw [this]; exact (Subtype.prop _ : _ ∈ IC)
  obtain ⟨r, hr⟩ := SpreadingDescent.desc ϖ (algebraMap k Qb) hu
    (fun ψ hψ => ChartPointSurjectivity.exists_lift_point_chartSectionsMap D O sR hsR ψ hψ) h
    (fun φ φ' hφ hφφ' => by
      simp only [h]
      rw [← CompatibilityTheory.MvPolynomial.coeff_map, ← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff, LinearFormProductCount.map_linearFormProductDiff]
      exact congrArg _ (perm D O sR hsR sB hsB g φ φ' hφ hφφ'))
    hi (ReducedFibreVanishing.torsion_eq_zero_of_algebraMap_mul_eq_zero ϖ hϖ.ne_zero) (ReducedFibreVanishing.redFib ϖ hm)
  refine ⟨r, hr, ?_⟩
  have hres : v.toRes ϖ = 0 := by
    rw [Over.toRes, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact map_nonunit v.toO _ hϖ.not_isUnit
  exact ReducedFibreVanishing.vanish ϖ hm v.toRes hres r fun ψ hψ => red_zero D O sR hsR sB hsB g v hp hq hRel c r hr ψ hψ
end EichlerShimuraIwahori.CoefficientPermutation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.SeparatingFactorPiece
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift EichlerShimuraIwahori.ReductionPowerVanishing

theorem factorI {A L B : Type} [CommRing A] [CommRing L] [CommRing B] (alg : A →+* L) (inj : Function.Injective alg)
    (φ : B →+* L) (h : ∀ x, φ x ∈ alg.range) : ∃ κ : B →+* A, alg.comp κ = φ := by
  have li : Function.LeftInverse (Function.invFun alg) alg := Function.leftInverse_invFun inj
  refine ⟨(RingEquiv.ofLeftInverse li).symm.toRingHom.comp (φ.codRestrict _ h), RingHom.ext fun x => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.ofLeftInverse_symm_apply,
    RingHom.codRestrict_apply]
  exact Function.invFun_eq (h x)

variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D) (sR : LocalizedIntegers w →+* Γ(X, O.U')) (hsR : O.h'.fromSpec ≫ f = spectrumMap₂ sR)
  (sB : LocalizedIntegers w →+* Γ(X, O.U)) (hsB : O.h.fromSpec ≫ f = spectrumMap₂ sB) {b : ℕ} (g : Fin b → Γ(X, O.U))

theorem sepX {d : ℕ} (hf : SP d f) : X.IsSeparated := by
  obtain ⟨M, i, hi, -⟩ := hf.2
  have : IsSeparated i := IsSeparated.of_isAffineHom i
  refine ⟨?_⟩
  rw [show terminal.from X = i ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance

include hsR hsB in
theorem piece {d : ℕ} (hf : SP d f) (v : Over k w) {p : ℕ} [Fact p.Prime] (hp : (p : Zb) ∈ v.P) {f₀ : ℕ}
    (hq : qw w = p ^ f₀) (hRel : D.Rel v) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) {A : Type} [CommRing A]
    (hA : PerfectRingCohomology.IsAdicTotallyDisconnectedClosed (p : A)) (ρ : Γ(X, O.U') →+* A) (y : Sp (Localization.Away (p : A)) ⟶ D.S) (x₀ : Sp A ⟶ X)
    (x : D.J → (Sp A ⟶ X)) (h0 : x₀ = spectrumMap₂ ρ ≫ O.h'.fromSpec)
    (hy : spectrumMap₂ (algebraMap A _) ≫ x₀ = y ≫ D.b ≫ D.jX)
    (hx : ∀ a, spectrumMap₂ (algebraMap A _) ≫ x a = y ≫ D.j a ≫ (D.c a).c₁) :
    ∃ κ : D.J → (Γ(X, O.U) →+* A), (∀ a, x a = spectrumMap₂ (κ a) ≫ O.h.fromSpec) ∧ (∀ a, (κ a).comp sB = ρ.comp sR) ∧
      MvPolynomial.C (ρ (sR ϖ)) ∣ LinearFormProductCount.linearFormProductDiff (fun a i => κ a (g i) ^ qw w ^ D.e a) D.m := by
  have inj : Function.Injective (algebraMap A (Localization.Away (p : A))) := DominantMapLocalisationInjective.loc_inj hA.td.1
  have hG := PerfectRingCohomology.gen hA
  haveI : IsIntegrallyClosedIn A (Localization.Away (p : A)) := (hG.loc (Localization.Away (p : A))).2.2.1
  obtain ⟨τ, hτ1, hτ2⟩ := lift D O y ((algebraMap A _).comp ρ) (by rw [← hy, h0, ← Category.assoc, ← specMap_comp₃])
  have hint : ∀ a t, τ ((chartPullbackSections D O a).hom t) ∈ (algebraMap A (Localization.Away (p : A))).range := fun a t => by
    obtain ⟨q, hq1, hq2⟩ := integ D O a t
    have : IsIntegral A (τ ((chartPullbackSections D O a).hom t)) := ⟨q.map ρ, hq1.map ρ, by
      have := congrArg τ hq2
      rw [Polynomial.hom_eval₂, map_zero, hτ2] at this
      rw [Polynomial.eval₂_map]; exact this⟩
    obtain ⟨u, hu⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 this
    exact ⟨u, hu⟩
  choose κ hκ using fun a => factorI (algebraMap A _) inj (τ.comp (chartPullbackSections D O a).hom) (hint a)
  haveI := sepX hf
  haveI : _root_.IsReduced A := DominantMapLocalisationInjective.valuationProduct_red hA
  haveI := DominantMapLocalisationInjective.domMap (algebraMap A (Localization.Away (p : A))) inj
  have hxa : ∀ a, x a = spectrumMap₂ (κ a) ≫ O.h.fromSpec := fun a => ext_of_isDominant (spectrumMap₂ (algebraMap A _)) (by
    rw [hx a, hτ1, Category.assoc, fromSpec_comp_leg_eq, ← Category.assoc, ← specMap_comp₃, ← hκ a, specMap_comp₃, Category.assoc])
  have hκs : ∀ a, (κ a).comp sB = ρ.comp sR := fun a => RingHom.ext fun t => inj (by
    have e1 := RingHom.congr_fun (hκ a) (sB t)
    have e2 := RingHom.congr_fun (ChartPointSurjectivity.chartPullbackSections_comp_structure D O sR hsR sB hsB a) t
    have e3 := RingHom.congr_fun hτ2 (sR t)
    simp only [RingHom.comp_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3])
  refine ⟨κ, hxa, hκs, ?_⟩
  rw [CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff]
  intro c
  obtain ⟨r, hr, hdvd⟩ := CoefficientPermutation.coef D O sR hsR sB hsB g hf v hp hq hRel ϖ hϖ c
  have : (LinearFormProductCount.linearFormProductDiff (fun a i => κ a (g i) ^ qw w ^ D.e a) D.m).coeff c = ρ r := inj (by
    rw [← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff]
    have e : τ ((chartSectionsMap D O).hom r) = algebraMap A _ (ρ r) := RingHom.congr_fun hτ2 r
    rw [← e, hr, ← CompatibilityTheory.MvPolynomial.coeff_map, LinearFormProductCount.map_linearFormProductDiff]
    congr 2; funext a i; simp only [lEpow, map_pow]; congr 1; exact RingHom.congr_fun (hκ a) (g i))
  rw [this]; exact map_dvd ρ hdvd
end EichlerShimuraIwahori.SeparatingFactorPiece
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura MvPolynomial
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.OrthogonalIdempotentPiece
open EichlerShimuraIwahori.AffineOpenChartCover EichlerShimuraIwahori.SpecMapSmoothLift
variable {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
  (O : AffineOpenChart D) (sR : LocalizedIntegers w →+* Γ(X, O.U')) (hsR : O.h'.fromSpec ≫ f = spectrumMap₂ sR)
  (sB : LocalizedIntegers w →+* Γ(X, O.U)) (hsB : O.h.fromSpec ≫ f = spectrumMap₂ sB) {b : ℕ} (g : Fin b → Γ(X, O.U))
  (hext : ∀ {T : Type} [CommRing T] (φ₁ φ₂ : Γ(X, O.U) →+* T), φ₁.comp sB = φ₂.comp sB →
    (∀ i, φ₁ (g i) = φ₂ (g i)) → φ₁ = φ₂)

include hsR hsB hext in
open Classical in
theorem exists_orthogonalIdempotents_on_piece (hM : Match) {d : ℕ} (hf : SP d f) (v : Over k w) {p : ℕ} [Fact p.Prime] (hp : (p : Zb) ∈ v.P)
    {f₀ : ℕ} (hq : qw w = p ^ f₀) (hRel : D.Rel v) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) (N : ℕ) (uN : (LocalizedIntegers w)ˣ)
    (hN1 : 1 ≤ N) (hpN : (p : LocalizedIntegers w) = uN * ϖ ^ N) (s : ℕ) (hs1 : N ≤ p ^ (f₀ * s))
    (hs2 : Classical.choose (hM b (∑ a, (D.m a).natAbs)) * N ≤ p ^ (f₀ * s))
    {A : Type} [CommRing A] (hA : PerfectRingCohomology.IsAdicTotallyDisconnectedClosed (p : A)) (ρ : Γ(X, O.U') →+* A) (y : Sp (Localization.Away (p : A)) ⟶ D.S)
    (x₀ : Sp A ⟶ X) (x : D.J → (Sp A ⟶ X)) (h0 : x₀ = spectrumMap₂ ρ ≫ O.h'.fromSpec)
    (hy : spectrumMap₂ (algebraMap A _) ≫ x₀ = y ≫ D.b ≫ D.jX)
    (hx : ∀ a, spectrumMap₂ (algebraMap A _) ≫ x a = y ≫ D.j a ≫ (D.c a).c₁) :
    ∃ (k₂ : ℕ) (e₂ : Fin k₂ → A), CompleteOrthogonalIdempotents e₂ ∧ ∀ r, e₂ r ≠ 0 →
      ∀ (A' : Type) [CommRing A'] (g' : A →+* A'), g' (e₂ r) = 1 → ∀ z,
        ∑ a, (if FrPt p (f₀ * D.e a + f₀ * s) (spectrumMap₂ g' ≫ x a) z then D.m a else 0) = 0 := by
  obtain ⟨κ, hxa, hκs, hdiv⟩ := SeparatingFactorPiece.piece D O sR hsR sB hsB g hf v hp hq hRel ϖ hϖ hA ρ y x₀ x h0 hy hx
  set u := ρ (sR ϖ) with hu
  have hpu : (p : A) = ρ (sR uN) * u ^ N := by
    rw [← map_natCast (ρ.comp sR) p, hpN, RingHom.comp_apply, map_mul, map_mul, map_pow, map_pow]
  have hu1 : u ∣ (p : A) := ⟨ρ (sR uN) * u ^ (N - 1), by
    rw [hpu]; obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN1; rw [Nat.add_sub_cancel]; ring⟩
  have hu2 : (p : A) ∣ u ^ N := ⟨ρ (sR ↑uN⁻¹), by
    rw [hpu, mul_comm (ρ (sR uN)), mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, mul_one]⟩
  set F : D.J → Fin b → A := fun a i => κ a (g i) ^ qw w ^ D.e a with hF
  have hc : ∀ n : D.J → ℕ, (∀ a, n a ≤ (D.m a).natAbs) →
      Fintype.card (Σ a, Fin (n a)) ≤ ∑ a, (D.m a).natAbs := fun n hn => by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact Finset.sum_le_sum fun a _ => hn a
  have hdiv' : C u ∣ ∏ s : (Σ a, Fin (D.m a).toNat), (MvPolynomial.X none - ∑ i, C (F s.1 i) * MvPolynomial.X (some i)) -
      ∏ s : (Σ a, Fin (-D.m a).toNat), (MvPolynomial.X none - ∑ i, C (F s.1 i) * MvPolynomial.X (some i)) := by
    rw [LinearFormProductCount.prod_sigma_eq_linearFormProduct F, LinearFormProductCount.prod_sigma_eq_linearFormProduct F]; exact hdiv
  obtain ⟨k₂, e₂, he₂, hr⟩ := Classical.choose_spec (hM b (∑ a, (D.m a).natAbs)) A (p : A) u N
    (Σ a, Fin (D.m a).toNat) (Σ a, Fin (-D.m a).toNat) (fun s i => F s.1 i) (fun s i => F s.1 i) hA hu1 hu2
    (hc _ fun a => by omega) (hc _ fun a => by omega) hdiv'
  refine ⟨k₂, e₂, he₂, fun r hr0 A' _ g' hg' z => ?_⟩
  obtain ⟨σ, hσ⟩ := (hr r).resolve_left hr0
  have hx' : ∀ a, spectrumMap₂ g' ≫ x a = spectrumMap₂ (g'.comp (κ a)) ≫ O.h.fromSpec := fun a => by
    rw [hxa a, specMap_comp₃, Category.assoc]
  have hpu' : (p : A') ∣ (g' u) ^ N := by
    have := map_dvd g' hu2; rwa [map_natCast, map_pow] at this
  have e0 : ∀ a, (if FrPt p (f₀ * D.e a + f₀ * s) (spectrumMap₂ g' ≫ x a) z then D.m a else 0) =
      (if FrPt p (f₀ * D.e a + f₀ * s) (spectrumMap₂ (g'.comp (κ a)) ≫ O.h.fromSpec) z then D.m a else 0) := fun a => by
    rw [hx' a]
  rw [Finset.sum_congr rfl fun a _ => e0 a]
  refine FrobeniusPointCongruence.sum_zero sB g hext O.h.fromSpec D.m D.e (fun a => g'.comp (κ a)) (qw w) f₀ s hq σ ?_ ?_ z
  · intro a a' r'
    obtain ⟨t, ht⟩ := UniformiserPowerDivisibility.dvd_pow ϖ hϖ (D.e a) (D.e a') r'
    have e : (g'.comp (κ a)) (sB r') ^ qw w ^ D.e a - (g'.comp (κ a')) (sB r') ^ qw w ^ D.e a' =
        g' u * g' (ρ (sR t)) := by
      have h1 := RingHom.congr_fun (hκs a) r'
      have h2 := RingHom.congr_fun (hκs a') r'
      simp only [RingHom.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
      have e' : g' (ρ (sR r')) ^ qw w ^ D.e a - g' (ρ (sR r')) ^ qw w ^ D.e a' =
          (g'.comp (ρ.comp sR)) (r' ^ qw w ^ D.e a - r' ^ qw w ^ D.e a') := by
        simp only [RingHom.comp_apply, map_sub, map_pow]
      rw [e', ht, map_mul]; rfl
    rw [e, mul_pow]
    exact (hpu'.trans (pow_dvd_pow _ hs1)).mul_right _
  · intro t i
    have h1 := map_dvd g' (hσ t i)
    rw [map_mul, hg', one_mul, map_pow, map_sub] at h1
    have h2 : (p : A') ∣ ((g' (F t.1 i) - g' (F (σ t).1 i)) ^ Classical.choose (hM b (∑ a, (D.m a).natAbs))) ^ N :=
      hpu'.trans (pow_dvd_pow_of_dvd h1 N)
    rw [← pow_mul] at h2
    have h3 := h2.trans (pow_dvd_pow _ hs2)
    simpa [F, map_pow] using h3
end EichlerShimuraIwahori.OrthogonalIdempotentPiece
end
end
section
open CategoryTheory AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain UnitarySimilitudeShimura
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori

theorem sPR : SpreadingOfMatching := by
  intro hM p _ k _ w v X f d D hf hp hRel f₀ hq
  classical
  obtain ⟨n, C, hC⟩ := AffineOpenChartCover.exists_finite_affineOpenChart_cover hf D
  choose sR hsR using fun i => SpecMapSmoothLift.spec_hom ((C i).h'.fromSpec ≫ f)
  choose sB hsB b g hext using fun i => UniformiserPowerDivisibility.gens_of hf (C i).h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  obtain ⟨N, uN, hN1, hpN⟩ := UniformiserPowerDivisibility.pNpow hp ϖ hϖ
  let Mi : Fin n → ℕ := fun i => Classical.choose (hM (b i) (∑ a, (D.m a).natAbs))
  let s := N + ∑ i, Mi i * N
  have hf0 : 1 ≤ f₀ := by
    rcases Nat.eq_zero_or_pos f₀ with h | h
    · have := DominantMapLocalisationInjective.one_lt_q w; rw [hq, h, pow_zero] at this; omega
    · exact h
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have norms_le_uniformBound : ∀ t, t ≤ s → t ≤ p ^ (f₀ * s) := fun t ht => by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp2 s
    have h3 : p ^ s ≤ p ^ (f₀ * s) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left s hf0)
    omega
  refine ⟨s, fun A _ y x₀ x hA hy hx => ?_⟩
  have hG := PerfectRingCohomology.gen hA
  obtain ⟨n₁, e₁, kk, he₁, hfac⟩ := hG.cov' X x₀ (Fin n) (fun i => (C i).U') (fun q _ => hC (x₀ q))
  have piece : ∀ j, ∃ (k₂ : ℕ) (e₂ : Fin k₂ → A ⧸ Ideal.span {1 - e₁ j}), CompleteOrthogonalIdempotents e₂ ∧
      ∀ r, e₂ r ≠ 0 → ∀ (A' : Type) [CommRing A'] (g' : A ⧸ Ideal.span {1 - e₁ j} →+* A'), g' (e₂ r) = 1 → ∀ z,
        ∑ a, (if FrPt p (f₀ * D.e a + f₀ * s) (spectrumMap₂ g' ≫ spectrumMap₂ (Ideal.Quotient.mk _) ≫ x a) z then D.m a else 0) = 0 := by
    intro j
    have hone : Ideal.Quotient.mk (Ideal.span {1 - e₁ j}) (e₁ j) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {1 - e₁ j})), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-1, by ring⟩
    obtain ⟨yj, hyj⟩ := hfac j (.of (A ⧸ Ideal.span {1 - e₁ j})) (CommRingCat.ofHom (Ideal.Quotient.mk _))
      (by show IsUnit (Ideal.Quotient.mk _ (e₁ j)); rw [hone]; exact isUnit_one)
    obtain ⟨ρ, hρ⟩ := SpecMapSmoothLift.spec_hom (yj ≫ (C (kk j)).h'.isoSpec.hom)
    have h0 : spectrumMap₂ (Ideal.Quotient.mk (Ideal.span {1 - e₁ j})) ≫ x₀ = spectrumMap₂ ρ ≫ (C (kk j)).h'.fromSpec := by
      rw [← hρ, ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, hyj]
    have hAj : PerfectRingCohomology.IsAdicTotallyDisconnectedClosed (p : A ⧸ Ideal.span {1 - e₁ j}) := by
      have := PerfectRingCohomology.IsAdicTotallyDisconnectedClosed.quot hA (Ideal.Quotient.mk (Ideal.span {1 - e₁ j})) (he₁.idem j).one_sub
        Ideal.Quotient.mk_surjective (Ideal.mk_ker)
      rwa [map_natCast] at this
    haveI : IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {1 - e₁ j}) (p : A))
        (Localization.Away (p : A ⧸ Ideal.span {1 - e₁ j})) := by rw [map_natCast]; infer_instance
    let φL : Localization.Away (p : A) →+* Localization.Away (p : A ⧸ Ideal.span {1 - e₁ j}) :=
      IsLocalization.Away.map _ _ (Ideal.Quotient.mk (Ideal.span {1 - e₁ j})) (p : A)
    have hφL : φL.comp (algebraMap A _) = (algebraMap (A ⧸ Ideal.span {1 - e₁ j}) _).comp
        (Ideal.Quotient.mk (Ideal.span {1 - e₁ j})) := IsLocalization.map_comp _
    have hMi : Mi (kk j) * N ≤ s := by
      have := Finset.single_le_sum (f := fun i => Mi i * N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (kk j))
      simp only [s]; omega
    obtain ⟨k₂, e₂, he₂, hr⟩ := OrthogonalIdempotentPiece.exists_orthogonalIdempotents_on_piece D (C (kk j)) (sR (kk j)) (hsR (kk j)) (sB (kk j)) (hsB (kk j))
      (g (kk j)) (hext (kk j)) hM hf v hp hq hRel ϖ hϖ N uN hN1 hpN s (norms_le_uniformBound N (by simp only [s]; omega))
      (norms_le_uniformBound _ hMi) hAj ρ (spectrumMap₂ φL ≫ y) (spectrumMap₂ (Ideal.Quotient.mk _) ≫ x₀) (fun a => spectrumMap₂ (Ideal.Quotient.mk _) ≫ x a)
      h0 (by rw [← Category.assoc, ← SpecMapSmoothLift.specMap_comp₃, ← hφL, SpecMapSmoothLift.specMap_comp₃, Category.assoc, hy, Category.assoc])
      (fun a => by
        rw [← Category.assoc, ← SpecMapSmoothLift.specMap_comp₃, ← hφL, SpecMapSmoothLift.specMap_comp₃, Category.assoc, hx a, Category.assoc])
    exact ⟨k₂, e₂, he₂, fun r hr0 A' _ g' hg' z => hr r hr0 A' g' hg' z⟩
  choose k₂ e₂ he₂ hr using piece
  obtain ⟨r, e'', he'', hsel⟩ := SectionAnnihilatorFactor.drop (fun t : (Σ j, Fin (k₂ j)) => SectionAnnihilatorFactor.quotientOneSubSection (e₁ t.1) (e₂ t.1 t.2))
    (SectionAnnihilatorFactor.bind e₁ he₁ k₂ e₂ he₂)
  refine ⟨r, e'', he'', fun i A' _ gA hgA z => ?_⟩
  obtain ⟨t, ht, hne⟩ := hsel i
  rw [ht] at hgA
  obtain ⟨g', hg'1, hg'2⟩ := SectionAnnihilatorFactor.factor (he₁.idem t.1) (e₂ t.1 t.2) gA hgA
  have hne' : e₂ t.1 t.2 ≠ 0 := fun h0 => hne (by show SectionAnnihilatorFactor.quotientOneSubSection _ _ = 0; rw [h0, SectionAnnihilatorFactor.sec_zero (he₁.idem t.1)])
  have e : spectrumMap₂ gA = spectrumMap₂ g' ≫ spectrumMap₂ (Ideal.Quotient.mk (Ideal.span {1 - e₁ t.1})) := by
    rw [← hg'1, SpecMapSmoothLift.specMap_comp₃]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (hr t.1 t.2 hne' A' g' hg'2 z)
  rw [e, Category.assoc]
end EichlerShimuraIwahori
end
end
