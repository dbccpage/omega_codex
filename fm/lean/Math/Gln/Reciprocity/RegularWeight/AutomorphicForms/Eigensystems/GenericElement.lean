import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.TotalComplex
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LevelComparison
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementPlaces
variable [Rank]
theorem place_ne_of_residueChar_ne {E : Fld} [NumberField E] {p ℓ : ℕ} (hp : p.Prime) (hl : ℓ.Prime) (hne : ℓ ≠ p) {w w' : Pl E}
    (h1 : (ℓ : 𝓞 E) ∈ w.asIdeal) (h2 : (p : 𝓞 E) ∈ w'.asIdeal) : w ≠ w' := by
  rintro rfl
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hp).2 hne)).map (Int.castRingHom (𝓞 E))
  simp only [map_natCast] at hab
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hab ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)))
theorem genericElement_acts_by_doubleCosets {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (opZ : VectorRepresentationStatements.OpZ) {S₀ : Finset (Pl E)}
    {J : LocalLevelFamily E} {ℓ : ℕ} {ι : Ql p ≃+* ℂ} {v w₀ : Pl E} {l : UnitaryWeight E} {d k : ℕ}
    {W : AutomorphicComparison.GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)} {W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (Ol p)}
    {lam : J w₀ →* Multiplicative (ZMod (p ^ k))} {X : Type} {pl : X → Pl E}
    {z : ∀ x, MonoidAlgebra (Ql p) (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (pl x))}
    {Z : X ⊕ VectorRepresentationStatements.IxL E ℓ → UUa E →₀ Matrix (Fin d) (Fin d) (Ol p)} {N : Type} [AddCommGroup N] [Module (Ol p) N]
    {κ : Representation (Ol p) (unitaryProductLevel₂ J) N} {𝓝 : Rep.{0} (MvPolynomial (X ⊕ VectorRepresentationStatements.IxL E ℓ) (Ol p)) (UUq E)}
    {e : 𝓝.V →+ (UUa E → Fin d → N)} (hl : ℓ.Prime) (hne : ℓ ≠ p) (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀)
    (hset : VectorRepresentationStatements.FintzenShinSetting ι S₀ J v w₀ l k W W₀ lam ℓ pl z Z) (hM : VectorRepresentationStatements.PolynomialRingModel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ κ Z 𝓝 e) :
    VectorRepresentationStatements.IsGenericElementAction 𝓝 e ℓ (VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ) := by
  have hpv : ∀ w ∈ S₀, (p : 𝓞 E) ∈ w.asIdeal := fun w hw => by
    have : w ∈ (S₀ : Set (Pl E)) := Finset.mem_coe.2 hw
    rw [hset.ov] at this
    exact this
  refine ⟨VectorRepresentationStatements.tU E (Ol p) X ℓ, rfl, fun w hw => ⟨by simp [VectorRepresentationStatements.tU], fun i hi1 hi2 => ?_⟩⟩
  have hq : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r := ⟨hw, hi1, hi2⟩
  have ht : VectorRepresentationStatements.tU E (Ol p) X ℓ w i = MvPolynomial.X (Sum.inr ⟨(w, i), hq⟩) := dif_pos hq
  rw [ht]
  exact (opZ E p (Ol p) _ _ v d W 𝓝 e (fun _ _ h => h)).2 w i _ (Z (Sum.inr ⟨(w, i), hq⟩))
    (place_ne_of_residueChar_ne (Fact.out) hl hne hw (hpv v hset.hv)) (place_ne_of_residueChar_ne (Fact.out) hl hne hw (hpv _ ((hcj v).2 hset.hv)))
    (hset.op (Sum.inr ⟨(w, i), hq⟩)) (hM.ops _)
theorem nonempty_hermitian_lines (E : Fld) [NumberField E] [IsCMField E] : Nonempty (IntegralDuality.RepresentationLines ((IntegralDuality.unitaryStandardRep E).comp (MonoidHom.id (UUq E)))) :=
  ⟨Projectivization.mk _ (fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => (1 : E)) fun h => one_ne_zero (congrFun h (Sum.inl ⟨0, Rank.pos⟩))⟩
theorem out_mono {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S₀ S : Finset (Pl E))
    (J : LocalLevelFamily E) (v : Pl E) (l : UnitaryWeight E) {X Λ : Type} [CommRing Λ] (f : Λ →+* Ql p) (pl : X → Pl E)
    (z : ∀ x, MonoidAlgebra (Ql p) (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (pl x))) (P P' : MvPolynomial X Λ → Prop)
    (h : ∀ Q, P Q → P' Q) (hP : VectorRepresentationStatements.OutA ι S₀ S J v l f pl z P) : VectorRepresentationStatements.OutA ι S₀ S J v l f pl z P' := by
  obtain ⟨m, Pi, h1, h2⟩ := hP
  exact ⟨m, Pi, h1, fun jx Q hx hQ => h Q (h2 jx Q hx hQ)⟩
end GenericElementPlaces
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegerRepresentationHom
section gen
variable {Λ G M : Type} [CommRing Λ] [Monoid G] [AddCommGroup M] [Module Λ M]
def restrictScalarsInt (κ : Representation Λ G M) : Representation ℤ G M where
  toFun k := (κ k).toAddMonoidHom.toIntLinearMap
  map_one' := LinearMap.ext fun y => by simp
  map_mul' x y := LinearMap.ext fun z => by simp [Module.End.mul_apply]
theorem restrictScalarsInt_apply (κ : Representation Λ G M) (k : G) (y : M) : restrictScalarsInt κ k y = κ k y := rfl
end gen
section ind
variable {Λ T Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
theorem induced_restrictScalarsInt {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)}
    (h : IsInducedFunctionModule ι K κ 𝓜 ev) : IsInducedFunctionModule ι K (restrictScalarsInt κ) 𝓜 ev where
  inj := h.inj
  rng f := h.rng f
  act := h.act
  sca c x := by
    rw [algebraMap_int_eq, eq_intCast, Int.cast_smul_eq_zsmul, map_zsmul]
def eHom {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢} (hsp : IntegralDuality.SPartProjection ι K Kp Γ' e) : Γ' →* K where
  toFun γ := ⟨e (ι γ.1), (hsp.memG γ.1).1 γ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
theorem pow_comm {T₁ T₂ V₁ V₂ : Type} {c₁ : CommRing T₁} {c₂ : CommRing T₂} {a₁ : AddCommGroup V₁} {m₁ : Module T₁ V₁}
    {a₂ : AddCommGroup V₂} {m₂ : Module T₂ V₂} (b : V₁ →+ V₂) (g : T₁) (g' : T₂) (h : ∀ x, b (g • x) = g' • b x) :
    ∀ (n : ℕ) x, b (g ^ n • x) = g' ^ n • b x
  | 0, x => by rw [pow_zero, pow_zero, one_smul, one_smul]
  | n + 1, x => by rw [pow_succ, mul_smul, pow_comm b g g' h n, h, pow_succ, mul_smul]
end ind
end IntegerRepresentationHom

open IntegerRepresentationHom in
theorem KernelSubstatements.kerTr_holds [Rank] : KernelSubstatements.KerTr := by
  intro hK hS hP hU hI hA d
  obtain ⟨N₁, hN⟩ := hK d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hd hq hbs
  obtain ⟨bad, hbad⟩ := hN E p S J₀ hd hq hbs
  refine ⟨bad ∪ S.image (fun w => Nat.card (𝓞 E ⧸ w.asIdeal)), ?_⟩
  intro ℓ hℓ hℓb hsplit S₀ J hShp hJ₀ hS₀ J' Λ T M Λ₂ T₂ M₂ _ _ _ _ _ _ _ _ _ _ κ κ' 𝓜 ev 𝓜' ev' g φ b β s hsame hlev hle
    hoff hind hind' hgen hsmo hps hφi hφe hbev hβ y hy
  obtain rfl := hsame rfl
  have hnS : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S := fun w hw hwS =>
    hℓb (Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hwS, (hsplit w hw).1⟩))
  have hkc := hbad ℓ hℓ (fun h => hℓb (Finset.mem_union_left _ h)) hsplit S₀ J' hShp hJ₀ hS₀
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hU E S₀ fun w => hShp.cj w
  have hsp := ProductLevelAdmissible.spart hShp ℤ he hidem hcomm
  have hwa' := hwa (unitaryProductLevel₂ J') (ProductLevelAdmissible.isLevel_prodUU hShp)
  have hne : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → cP w ≠ w := fun w hw => splitC_ne E ℓ hℓ hsplit w hw
  obtain ⟨a, g', hg', -⟩ := hA E ℓ hℓ hsplit hne ℤ (fun w => if w ∈ S₀ then ⊤ else J' w) (unitaryLevelAwayFrom ℤ S₀ J')
    (fun w hw => by rw [if_neg fun h => hnS w hw (hShp.sub h)]; exact hShp.off w (hnS w hw)) rfl (fun k _ => rfl)
  have he1 : ∀ k : UUa E, e k = 1 → ∀ w ∈ S₀, unitaryLocalComponent w k = 1 := fun k hk w hw => by
    have := he k w
    rw [if_pos hw, hk, map_one] at this
    exact this.symm
  obtain ⟨m, hm⟩ := hsmo
  have ht' : ∀ k : unitaryProductLevel₂ J', e k.1 = 1 → κ' k = 1 := fun k hk =>
    hm k fun w hw => by rw [he1 k.1 hk w hw]; exact (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w _ m).one_mem
  have ht : ∀ k : unitaryProductLevel₂ J', e k.1 = 1 → κ k = 1 := fun k hk => LinearMap.ext fun x => hφi (by
    have := hφe k k.2 x
    rw [ht' k hk] at this
    exact this)
  let ρZ := (restrictScalarsInt κ).comp (eHom hsp)
  let ρZ' := (restrictScalarsInt κ').comp (eHom hsp)
  let 𝒮 := (unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily
  obtain ⟨b₁, hb₁, hβ₁⟩ := hS ℤ T _ (UUq E) (UUa E) M _ (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J') (unitaryLevelAwayFrom ℤ S₀ J').K (unitaryCongruenceSubgroup₂ S₀ J') e (restrictScalarsInt κ) 𝓜 ev a
    ρZ 𝒮 hsp hwa' (induced_restrictScalarsInt hind) (fun k hk => by ext x; exact congrArg (fun f => f x) (ht k hk)) (fun γ h => rfl)
  obtain ⟨b₂, hb₂, hβ₂⟩ := hS ℤ T₂ _ (UUq E) (UUa E) M₂ _ (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J') (unitaryLevelAwayFrom ℤ S₀ J').K (unitaryCongruenceSubgroup₂ S₀ J') e (restrictScalarsInt κ') 𝓜' ev' a
    ρZ' 𝒮 hsp hwa' (induced_restrictScalarsInt hind') (fun k hk => by ext x; exact congrArg (fun f => f x) (ht' k hk)) (fun γ h => rfl)
  obtain ⟨⟨β₁, hi₁, hs₁⟩, -⟩ := hβ₁ (middleDegree E)
  obtain ⟨⟨β₂, hi₂, -⟩, -⟩ := hβ₂ (middleDegree E)
  have hequiv : ∀ γ x, φ.toIntLinearMap (ρZ γ x) = ρZ' γ (φ.toIntLinearMap x) := fun γ x => hφe (eHom hsp γ) (eHom hsp γ).2 x
  let u := CoefficientModuleHom.fnHom a (ιU S₀ J') ρZ ρZ' φ.toIntLinearMap hequiv
  have hc : ∀ x, u.hom.toLinearMap.toAddMonoidHom (b₁ x) = b₂ (b x) := fun x => ArithmeticGroupCohomology.Fn.ext fun g0 => by
    show φ ((b₁ x).val g0) = (b₂ (b x)).val g0
    rw [hb₁, hb₂, hbev]
  have hsq := CoefficientModuleHom.sq_induces (unitaryCongruenceSubgroup₂ S₀ J').subtype 𝓜 𝓜' (coefficientModule a ρZ (ιU S₀ J')) (coefficientModule a ρZ' (ιU S₀ J')) b₁ b₂ b
    u.hom.toLinearMap.toAddMonoidHom (middleDegree E) β₁.toAddMonoidHom β₂.toAddMonoidHom β _ hi₁ hi₂ hβ (hI _ _ _ _ u _) hc y
  have h0 : (groupCohomology.map (MonoidHom.id (unitaryCongruenceSubgroup₂ S₀ J')) u (middleDegree E)).hom (β₁ y) = 0 := by
    have := hsq
    rw [hy] at this
    exact this.symm.trans (map_zero β₂.toAddMonoidHom)
  have hpad : IsPadicallyContinuous p ρZ' := fun s' => ⟨m, fun γ hγ v => ⟨0, by
    have h1 : κ' (eHom hsp γ) = 1 := hm (eHom hsp γ) fun w hw => by
      have hw' : w ∈ UnitaryTraceFormula.ovP E p := by rw [← hS₀]; exact hw
      show unitaryLocalComponent w (e (rationalToAdelicUnitary₂ E γ.1)) ∈ _
      rw [he, if_pos hw]; exact hγ w hw'
    show κ' (eHom hsp γ) v - v = _
    rw [h1]; simp⟩⟩
  have hz := hkc _ M M₂ a ρZ ρZ' φ g' s u hg' hpad hps hφi (fun γ x => hφe (eHom hsp γ) (eHom hsp γ).2 x)
    (fun x g => rfl) (β₁ y) h0
  have hnl : ∀ w ∈ S₀, (ℓ : 𝓞 E) ∉ w.asIdeal := fun w hw h => hnS w h (hShp.sub hw)
  have hpg := hP E p S₀ J' ℓ ℤ T _ M 𝓜 ev g a g' e b₁ hℓ hnl (fun w => hShp.cj w) he hgen hg' hb₁
  have hpow := hs₁ _ _ (pow_comm b₁ g g' hpg N₁) y
  exact (AddEquiv.map_eq_zero_iff β₁).1 (hpow.trans hz)
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementCondition
variable [Rank]
def GenericElementComplexTransfer : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X : Type) (ℓ : ℕ)
  (L : Level ℂ (UUa E)) (a : L.Act (MvPolynomial (X ⊕ VectorRepresentationStatements.IxL E ℓ) ℂ)), ℓ.Prime →
  (∀ q : VectorRepresentationStatements.IxL E ℓ, LocOp a q.1.1 (complexGroupAlgebraImage ι (VectorRepresentationStatements.dbL (Ql p) q.1.1 q.1.2)) (MvPolynomial.X (Sum.inr q))) →
  IsGen a ℓ (MvPolynomial.map (toC ι) (VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ))
end GenericElementCondition
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementLocalization
variable [Rank]
theorem monoidAlgebraToComplex_eq_mapRingHom {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [Group G] (z : MonoidAlgebra (Ql p) G) :
    complexGroupAlgebraImage ι z = MonoidAlgebra.mapRingHom G ι.toRingHom z := by
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single z]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MonoidAlgebra.mapRingHom_single]
  rfl
theorem mapRingHom_mapDomain {R S G H : Type} [CommRing R] [CommRing S] [Group G] [Group H] (j : G →* H) (f : R →+* S)
    (z : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom H f (MonoidAlgebra.mapDomain j z) = MonoidAlgebra.mapDomain j (MonoidAlgebra.mapRingHom G f z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy, map_add, MonoidAlgebra.mapDomain_add]
  | single g c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single,
      MonoidAlgebra.mapDomain_single]
theorem exists_eq_of_mem_support_mapDomain {R G H : Type} [CommRing R] [Group G] [Group H] (j : G →* H) (z : MonoidAlgebra R G) {g : H}
    (hg : g ∈ (MonoidAlgebra.mapDomain j z).coeff.support) : ∃ h, g = j h := by
  rw [MonoidAlgebra.coeff_mapDomain] at hg
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact ⟨h, rfl⟩
variable {E : Fld} [NumberField E] [IsCMField E]
theorem mem_prod_iff {J J₁ : LocalLevelFamily E} {w : Pl E} {e : GLv (Fin (2 * Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e)
    (h1 : J w = J₁ w) (h2 : J (cP w) = J₁ (cP w)) (g : GLv (Fin (2 * Rank.r)) w) : e g ∈ unitaryProductLevel₂ J ↔ e g ∈ unitaryProductLevel₂ J₁ := by
  simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun u => ?_
  by_cases hu : u = w
  · subst hu; rw [h1]
  by_cases hu' : u = cP w
  · subst hu'; rw [h2]
  rw [he.other g u hu hu']
  exact iff_of_true (one_mem _) (one_mem _)
theorem iso_eq {J J₁ : LocalLevelFamily E} {L : Level ℂ (UUa E)} {w w₀ : Pl E} {e : GLv (Fin (2 * Rank.r)) w →* UUa E}
    {σ : Rp (GLv (Fin (2 * Rank.r)) w)} (y : σ.Y) (hK : L.K = unitaryProductLevel₂ J) (hχ : ∀ x : L.K, unitaryLocalComponent w₀ x.1 = 1 → L.χ x = 1)
    (he : IsLocalUnitaryEmbedding w e) (h1 : J w = J₁ w) (h2 : J (cP w) = J₁ (cP w)) (hw : w₀ ≠ w) (hw' : w₀ ≠ cP w) :
    IsoAt L e σ y ↔ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J₁)) e σ y := by
  constructor
  · intro h z hz
    have hz' : e z ∈ L.K := hK ▸ (mem_prod_iff he h1 h2 z).2 hz
    rw [h z hz', hχ ⟨_, hz'⟩ (he.other z w₀ hw hw')]
    rfl
  · intro h z hz
    have hz' : e z ∈ unitaryProductLevel₂ J₁ := (mem_prod_iff he h1 h2 z).1 (hK ▸ hz)
    rw [h z hz', hχ ⟨_, hz⟩ (he.other z w₀ hw hw')]
    rfl
theorem span_ann {X Λ T M : Type} [CommRing Λ] [CommRing T] [AddCommGroup M] [Module T M] (φ : MvPolynomial X Λ →+* T) (x : M)
    (A : Set (MvPolynomial X Λ)) (hA : ∀ R ∈ A, φ R • x = 0) {Q : MvPolynomial X Λ} (hQ : Q ∈ Ideal.span A) : φ Q • x = 0 := by
  have h : Ideal.span A ≤ Ideal.comap φ (Submodule.span T {x}).annihilator := Ideal.span_le.2 fun R hR => by
    rw [SetLike.mem_coe, Ideal.mem_comap, Submodule.mem_annihilator_span_singleton]
    exact hA R hR
  have h' := h hQ
  rwa [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton] at h'
def renameInlMapToComplex {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X Y : Type) : MvPolynomial X (Ql p) →+* MvPolynomial (X ⊕ Y) ℂ :=
  (MvPolynomial.rename Sum.inl).toRingHom.comp (MvPolynomial.map ι.toRingHom)
theorem renameInlMapToComplex_apply {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X Y : Type) (R : MvPolynomial X (Ql p)) :
    renameInlMapToComplex ι X Y R = MvPolynomial.rename Sum.inl (MvPolynomial.map ι.toRingHom R) := rfl
theorem renameInlMapToComplex_map {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (X Y : Type) (Q : MvPolynomial X (Ol p)) :
    renameInlMapToComplex ι X Y (MvPolynomial.map (algebraMap (Ol p) (Ql p)) Q) = MvPolynomial.map (toC ι) (MvPolynomial.rename Sum.inl Q) := by
  rw [renameInlMapToComplex_apply, MvPolynomial.map_map, MvPolynomial.map_rename]
  rfl
theorem loc_eq (lu : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] {L : Level Λ (UUa E)} (a : L.Act T)
    {w : Pl E} {z : MonoidAlgebra Λ (GLv (Fin (2 * Rank.r)) w)} {t : T} (h : LocOp a w z t) {j : GLv (Fin (2 * Rank.r)) w →* UUa E}
    (hj : IsLocalUnitaryEmbedding w j) : a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal := by
  obtain ⟨hw, j', hj', h'⟩ := h
  rwa [(lu E w hw).unique hj' hj] at h'
theorem gen_step (opTr : OperatorTransfer.OpTr) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {𝒢 X Y : Type} [Group 𝒢] {e : 𝒢 →* 𝒢}
    (hid : HeckeProjectionAwayFactor.Idem e) {K : Subgroup 𝒢} {L : Level ℂ 𝒢} (a : L.Act (MvPolynomial (X ⊕ Y) ℂ)) (hfit : HeckeProjectionAwayFactor.Fit hid K L)
    {H : X → Type} [∀ x, Group (H x)] (jx : ∀ x, H x →* 𝒢) (z : ∀ x, MonoidAlgebra (Ql p) (H x)) (he : ∀ x h, e (jx x h) = 1)
    (hk : ∀ x, MonoidAlgebra.mapDomain (jx x) (MonoidAlgebra.mapRingHom (H x) ι.toRingHom (z x)) ∈ L.hecke)
    (hc : ∀ x x', MonoidAlgebra.mapDomain (jx x) (MonoidAlgebra.mapRingHom (H x) ι.toRingHom (z x)) *
      MonoidAlgebra.mapDomain (jx x') (MonoidAlgebra.mapRingHom (H x') ι.toRingHom (z x')) -
      MonoidAlgebra.mapDomain (jx x') (MonoidAlgebra.mapRingHom (H x') ι.toRingHom (z x')) *
      MonoidAlgebra.mapDomain (jx x) (MonoidAlgebra.mapRingHom (H x) ι.toRingHom (z x)) ∈ L.ideal)
    (hl : ∀ x, a.op (MvPolynomial.X (Sum.inl x)) - MonoidAlgebra.mapDomain (jx x) (MonoidAlgebra.mapRingHom (H x) ι.toRingHom (z x)) ∈ L.ideal)
    {H' : Type} [Group H'] (e' : H' →* 𝒢) (he' : ∀ h, e (e' h) = 1) (R : MvPolynomial X (Ql p)) (z' : MonoidAlgebra (Ql p) H')
    (hrel : ArithmeticGroupCohomology.polyOp (fun x => MonoidAlgebra.mapDomain (jx x) (z x)) R - MonoidAlgebra.mapDomain e' z' ∈ (Level.triv (Ql p) K).ideal) :
    a.op (renameInlMapToComplex ι X Y R) - MonoidAlgebra.mapDomain e' (complexGroupAlgebraImage ι z') ∈ L.ideal := by
  have h := opTr (Ql p) ℂ 𝒢 X _ ι.toRingHom e hid K L a (MvPolynomial.rename Sum.inl) (fun x => MonoidAlgebra.mapDomain (jx x) (z x)) R
    (MonoidAlgebra.mapDomain e' z') hfit
    (fun x g hg => by obtain ⟨h, rfl⟩ := exists_eq_of_mem_support_mapDomain _ _ hg; exact he x h)
    (fun g hg => by obtain ⟨h, rfl⟩ := exists_eq_of_mem_support_mapDomain _ _ hg; exact he' h)
    (fun x => by rw [mapRingHom_mapDomain]; exact hk x)
    (fun x x' => by rw [mapRingHom_mapDomain, mapRingHom_mapDomain]; exact hc x x')
    (fun x => by rw [MvPolynomial.rename_X, mapRingHom_mapDomain]; exact hl x) hrel
  rw [mapRingHom_mapDomain, ← monoidAlgebraToComplex_eq_mapRingHom, ← renameInlMapToComplex_apply] at h
  exact h
theorem loc_zero {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) {M : Type} [AddCommGroup M] [Module T M]
    {S : Finset (Pl E)} {x : M} {σ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)} (hx : SphericalOperatorEigenvalues.Loc a S x σ) {w : Pl E}
    {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hw : cP w ≠ w) (hj : IsLocalUnitaryEmbedding w j) {t : T} {z : MonoidAlgebra ℂ (GLv (Fin (2 * Rank.r)) w)}
    (ho : a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal) (hz : ∀ y, IsoAt L j (σ w) y → (σ w).π.asAlgebraHom z y = 0) :
    t • x = 0 := by
  have h := (hx w j hw hj).2.2 t z 0 ho fun y hy => by rw [hz y hy, zero_smul]
  rwa [map_zero, zero_smul] at h
end GenericElementLocalization
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel Induces)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementAssembly
open VectorRepresentationStatements
variable [Rank]
set_option maxHeartbeats 1600000 in
theorem asm (opTr : OperatorTransfer.OpTr) (genC : GenericElementCondition.GenericElementComplexTransfer) : AnnihilatorBaseCaseOfInputs := by
  intro decA twK brK chrK hkDn paV pU lu dd
  obtain ⟨N₁, hc⟩ := chrK dd
  refine ⟨N₁, fun E _ _ p _ S J₀ hd hq hb => ?_⟩
  obtain ⟨bad, hbad⟩ := hc E p S J₀ hd hq hb
  refine ⟨bad, fun ℓ hℓ hbd hsp S₀ J hsh hJ₀ => ?_⟩
  have chr := hbad ℓ hℓ hbd hsp S₀ J hsh hJ₀
  intro ι v w₀ l d k W W₀ lam X pl z Z s0 lam' κ 𝓜 ev J₁ hJ₁ hlam hκ hM
  have cc : ∀ w : Pl E, cP (cP w) = w := UnitaryLift.conjPlace_conjPlace₆
  have hS₀ : ∀ w, w ∈ S₀ ↔ w ∈ UnitaryTraceFormula.ovP E p := fun w => by rw [← Finset.mem_coe, s0.ov]
  obtain ⟨r₀, X₀, hfs⟩ := s0.fs
  obtain ⟨hfree, hfin, hsmo, htr, I, _, L, u, hdk, hL⟩ :=
    decA E p S₀ S J ι k r₀ w₀ lam X₀ lam' κ hsh ((hS₀ w₀).1 s0.hw) hfs s0.cj hlam hκ
  have := hfree
  have := hfin
  have hvw : ∀ w, (w = v ∨ w ∉ S₀) → w ≠ w₀ ∧ w ≠ cP w₀ ∧ cP w ≠ w₀ ∧ J w = J₁ w ∧ J (cP w) = J₁ (cP w) := by
    rintro w (rfl | hw)
    · exact ⟨s0.ne.symm, fun h => s0.ne' (by rw [h, cc]), fun h => s0.ne' h.symm, hJ₁ _ (Or.inr (Or.inl rfl)),
        hJ₁ _ (Or.inr (Or.inr rfl))⟩
    · exact ⟨fun h => hw (h ▸ s0.hw), fun h => hw (h ▸ (hsh.cj w₀).2 s0.hw), fun h => hw ((hsh.cj w).1 (h ▸ s0.hw)),
        hJ₁ w (Or.inl hw), hJ₁ _ (Or.inl fun h => hw ((hsh.cj w).1 h))⟩
  have hopl : ∀ y, (plS ℓ pl y = v ∨ plS ℓ pl y ∉ S₀) ∧ cP (plS ℓ pl y) ≠ plS ℓ pl y := fun y => by
    obtain ⟨h1, h2, -⟩ := s0.op y
    exact ⟨h1.imp_right fun h h' => h ((hS₀ _).1 h'), h2⟩
  have hR : ∀ w, cP w ∈ ({w₀, cP w₀} : Finset (Pl E)) ↔ w ∈ ({w₀, cP w₀} : Finset (Pl E)) := fun w => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · right; rw [← h, cc]
      · left; rw [← cc w, h, cc]
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, cc]
  have hRpl : ∀ y, plS ℓ pl y ∉ ({w₀, cP w₀} : Finset (Pl E)) ∧ cP (plS ℓ pl y) ≠ plS ℓ pl y := fun y => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨(hvw _ (hopl y).1).1, (hvw _ (hopl y).1).2.1⟩, (hopl y).2⟩
  have hk := fun i => hkDn E (Ql p) ℂ (X ⊕ IxL E ℓ) ι.toRingHom J J {w₀, cP w₀} (L i) (plS ℓ pl) (auxiliaryPlacePolynomial ℓ z) hR
    (fun _ _ => rfl) (hdk.K i) (fun x hx => (hL i).2.2 x (hx w₀ (by simp))) hRpl s0.hk
  choose hkf a ha using hk
  have hloc : ∀ i y, LocOp (a i) (plS ℓ pl y) (complexGroupAlgebraImage ι (auxiliaryPlacePolynomial ℓ z y)) (MvPolynomial.X y) := fun i y => by
    rw [GenericElementLocalization.monoidAlgebraToComplex_eq_mapRingHom]; exact ha i y
  obtain ⟨u', b, hdv, hb1, hb2, hb3⟩ := twK E p ι S₀ J v l d W W₀ (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) (X ⊕ IxL E ℓ) I κ L u
    (plS ℓ pl) (auxiliaryPlacePolynomial ℓ z) Z 𝓜 ev a s0.hv s0.wt s0.w0 hfree hfin hdk (fun i x hx => (hL i).2.2 x (hx w₀ s0.hw)) s0.op hM hloc
  obtain ⟨pth, ppak, -⟩ := paV E p ι S₀ (unitaryProductLevel₂ J) v l d W W₀ (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) κ s0.ov s0.hv s0.wt s0.w0
  have hth : Thru S₀ κ := fun x hx => htr x (hx w₀ s0.hw)
  have sm := fun i => ArithmeticGroupCohomology.semiMap _ _ _ _ (MonoidHom.id (UUq E)) 𝓜 (coefficientModule (a i) (matRep l.ρ) (rationalToAdelicUnitary₂ E)) (b i) (middleDegree E)
    (fun γ x => hb2 i γ x)
  choose β hβ1 hβ2 _ using sm
  have key := brK E p ι S₀ S J l _ _ _ I (vectorTensorRep W₀ κ) L u' 𝓜 ev a b (middleDegree E) β hb.1.1 hsh inferInstance inferInstance
    (pth hth) hM.ind hdv (fun i x g hg => hb1 i x g (hg v s0.hv)) hβ1
  have hgen : ∀ i, IsGen (a i) ℓ (MvPolynomial.map (toC ι) (polynomialGenericElement E (Ol p) X ℓ)) := fun i =>
    genC E p ι X ℓ (L i) (a i) hℓ fun q => hloc i (Sum.inr q)
  have chr' := fun i => chr ι l (MvPolynomial (X ⊕ IxL E ℓ) ℂ) (Fin d → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) I (vectorTensorRep W₀ κ) L u' i (a i) _
    inferInstance inferInstance (ppak hsmo) hdv (hL i).1 ⟨w₀, hsh.sub s0.hw, (hL i).2.1⟩ (hgen i)
  choose s hs1 hs2 using chr'
  obtain ⟨e, he1, he2, he3, -⟩ := pU E (S₀.filter fun w => w ≠ v ∧ w ≠ cP v) (fun w => by
    simp only [Finset.mem_filter]
    rw [hsh.cj]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h3 (by rw [h]), fun h => h2 (by rw [h, cc])⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h3 (by rw [← h, cc]), fun h => h2 (by rw [← cc w, h, cc])⟩)
  have hid : HeckeProjectionAwayFactor.Idem e := ⟨he2, he3⟩
  have mem' : ∀ u, u ∈ S₀.filter (fun w => w ≠ v ∧ w ≠ cP v) ↔ u ∈ S₀ ∧ u ≠ v ∧ u ≠ cP v := fun u => Finset.mem_filter
  have eone : ∀ w (j : GLv (Fin (2 * Rank.r)) w →* UUa E), IsLocalUnitaryEmbedding w j → (w = v ∨ w ∉ S₀) → ∀ h, e (j h) = 1 :=
    fun w j hj hw h => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.cmp_ext fun u => by
      rw [he1, map_one]
      split_ifs with hu
      · rw [mem'] at hu
        refine hj.other h u ?_ ?_
        · rintro rfl
          rcases hw with rfl | hw
          · exact hu.2.1 rfl
          · exact hw hu.1
        · rintro rfl
          rcases hw with rfl | hw
          · exact hu.2.2 rfl
          · exact hw ((hsh.cj w).1 hu.1)
      · rfl
  have hJS : ∀ u, u ∉ S₀.filter (fun w => w ≠ v ∧ w ≠ cP v) → J u = J₁ u := fun u hu => hJ₁ u (by
    rw [mem'] at hu
    by_cases h1 : u ∈ S₀
    · by_cases h2 : u = v
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by_contra fun h3 => hu ⟨h1, h2, h3⟩))
    · exact Or.inl h1)
  have hp : ∀ k' u, unitaryLocalComponent u (HeckeProjectionAwayFactor.proj hid k') = if u ∈ S₀.filter (fun w => w ≠ v ∧ w ≠ cP v) then 1 else unitaryLocalComponent u k' :=
    fun k' u => by
      rw [HeckeProjectionAwayFactor.proj_ap, map_mul, map_inv, he1]
      split_ifs
      · exact inv_mul_cancel _
      · rw [inv_one, one_mul]
  have hfit : ∀ i, HeckeProjectionAwayFactor.Fit hid (unitaryProductLevel₂ J₁) (L i) := fun i => by
    refine ⟨fun k' hk' => ?_, fun k' hk' => ?_, fun k' hk' => (hL i).2.2 k' ?_⟩
    · rw [hdk.K i]
      simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap] at hk' ⊢
      intro u
      rw [hp]
      split_ifs with hu
      · exact one_mem _
      · rw [hJS u hu]; exact hk' u
    · rw [hdk.K i] at hk'
      simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap] at hk' ⊢
      intro u
      rw [hp]
      split_ifs with hu
      · exact one_mem _
      · rw [← hJS u hu]; exact hk' u
    · have h := he1 k'.1 w₀
      rw [if_pos ((mem' w₀).2 ⟨s0.hw, s0.ne, s0.ne'⟩), hk', map_one] at h
      exact h.symm
  let Qt := {q : Σ i, s i // (MvPolynomial.map (toC ι) (polynomialGenericElement E (Ol p) X ℓ)) • q.2.1 ≠ 0}
  choose Pi o1 o2 o3 using fun q : Qt => hs2 q.1.1 q.1.2.1 q.1.2.2 q.2
  obtain ⟨m, ⟨eq⟩⟩ := Finite.exists_equiv_fin Qt
  refine ⟨m, fun j => Pi (eq.symm j), fun j => ⟨o1 _, o2 _, fun w hw => ?_, fun w e' hw hcw he' => ?_⟩,
    fun jx Q hjx hQ y => ?_⟩
  · by_cases hw' : cP w = w
    · exact o2 _ w hw'
    · exact (o3 _ w _ hw' (lu E w hw').exists.choose_spec).1 hw
  · obtain ⟨y, y0, hy⟩ := (o3 _ w e' hcw he').2.1
    obtain ⟨n1, n2, n3, h1, h2⟩ := hvw w hw
    exact ⟨y, y0, (GenericElementLocalization.iso_eq y (hdk.K _) ((hL _).2.2) he' h1 h2 n1.symm (Ne.symm n3)).1 hy⟩
  refine key _ fun i => ?_
  rw [hβ2 i _ _ (hb3 i _)]
  obtain ⟨c, hc⟩ := hs1 i (β i y)
  rw [hc, Finset.smul_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [smul_comm]
  refine smul_eq_zero_of_right _ ?_
  rw [map_mul, mul_comm, mul_smul]
  by_cases h0 : MvPolynomial.map (toC ι) (polynomialGenericElement E (Ol p) X ℓ) • x = 0
  · rw [h0, smul_zero]
  rw [smul_comm]
  refine smul_eq_zero_of_right _ ?_
  obtain ⟨j, hj⟩ := eq.symm.surjective (⟨⟨i, x, hx⟩, h0⟩ : Qt)
  suffices H : ∀ q' : Qt, q' = eq.symm j →
      MvPolynomial.map (toC ι) (MvPolynomial.rename Sum.inl Q) • q'.1.2.1 = 0 from H _ hj.symm
  rintro q' rfl
  have hQj := hQ j
  simp only at hQj
  suffices hsp : GenericElementLocalization.renameInlMapToComplex ι X (IxL E ℓ) (MvPolynomial.map (algebraMap (Ol p) (Ql p)) Q) • (eq.symm j).1.2.1 = 0 by
    rwa [GenericElementLocalization.renameInlMapToComplex_map] at hsp
  refine GenericElementLocalization.span_ann _ _ _ (fun R hR => ?_) hQj
  rw [Set.mem_setOf_eq] at hR
  obtain ⟨w, e', z', hw, hcw, he', hrel, hann⟩ := hR
  have hv5 := hvw w hw
  have ho := GenericElementLocalization.gen_step opTr ι hid (a (eq.symm j).1.1) (hfit (eq.symm j).1.1) jx z
    (fun x h => eone _ _ (hjx x) (hopl (Sum.inl x)).1 h) (fun x => (hkf (eq.symm j).1.1 (Sum.inl x) (jx x) (hjx x)).1)
    (fun x x' => (hkf (eq.symm j).1.1 (Sum.inl x) (jx x) (hjx x)).2 (Sum.inl x') (jx x') (hjx x'))
    (fun x => GenericElementLocalization.loc_eq lu (a (eq.symm j).1.1) (ha (eq.symm j).1.1 (Sum.inl x)) (hjx x)) e' (eone _ _ he' hw) R z' hrel
  exact GenericElementLocalization.loc_zero (a (eq.symm j).1.1) (o3 (eq.symm j)) hcw he' ho fun y hy =>
    hann y ((GenericElementLocalization.iso_eq y (hdk.K (eq.symm j).1.1) ((hL (eq.symm j).1.1).2.2) he' hv5.2.2.2.1 hv5.2.2.2.2 hv5.1.symm (Ne.symm hv5.2.2.1)).1 hy)
end GenericElementAssembly
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetGenericElement
theorem monoidAlgebraToComplex_eq {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [Group G] (z : MonoidAlgebra (Ql p) G) :
    complexGroupAlgebraImage ι z = MonoidAlgebra.mapRingHom G ι.toRingHom z := by
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single z]
  rw [Finsupp.sum, map_sum]
  simp [complexGroupAlgebraImage]
theorem map_dbl {S S' G H : Type} [CommRing S] [CommRing S'] [Nontrivial S] [Nontrivial S'] [Group G] [Group H]
    (φ : S →+* S') (j : H →* G) (K : Subgroup H) (δ : H) :
    MonoidAlgebra.mapRingHom G φ (ArithmeticGroupCohomology.dbl S j K δ) = ArithmeticGroupCohomology.dbl S' j K δ := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit K (δ : H ⧸ K)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, map_sum]
    simp
  · have h1 : ∀ {R : Type} [CommRing R] [Nontrivial R], (MulAction.orbit K (δ : H ⧸ K) ∩
        Function.support fun h : H ⧸ K => MonoidAlgebra.single (j h.out) (1 : R)).Infinite := fun {R} _ _ =>
      Set.Infinite.mono (fun h hh => ⟨hh, Function.mem_support.2 (by simp)⟩) hs
    rw [finsum_mem_eq_zero_of_infinite h1, finsum_mem_eq_zero_of_infinite h1, map_zero]
variable [Rank]
theorem gen_c : GenericElementCondition.GenericElementComplexTransfer := by
  intro E _ _ p _ ι X ℓ L a hℓ h
  refine ⟨fun w i => MvPolynomial.map (toC ι) (VectorRepresentationStatements.tU E (Ol p) X ℓ w i), ?_, fun w hw => ⟨?_, fun i h1 h2 => ?_⟩⟩
  · unfold VectorRepresentationStatements.polynomialGenericElement
    rw [finprod_mem_eq_finite_toFinset_prod _ (GenericTorsionPair.finite_places_over_prime E hℓ),
      finprod_mem_eq_finite_toFinset_prod _ (GenericTorsionPair.finite_places_over_prime E hℓ), map_prod]
    exact Finset.prod_congr rfl fun w _ => GenericTorsionPair.map_genericElement _ _ _ _
  · simp [VectorRepresentationStatements.tU]
  · have hq : (ℓ : 𝓞 E) ∈ w.asIdeal ∧ 1 ≤ i ∧ i ≤ 2 * Rank.r := ⟨hw, h1, h2⟩
    have h3 := h ⟨(w, i), hq⟩
    simp only [VectorRepresentationStatements.dbL] at h3
    rw [monoidAlgebraToComplex_eq, map_dbl] at h3
    simp only [VectorRepresentationStatements.tU, dif_pos hq, MvPolynomial.map_X]
    exact h3
end DoubleCosetGenericElement
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
noncomputable section
namespace AutomorphicCohomology
namespace OperatorTransferGeneric
theorem opTr_holds : OperatorTransfer.OpTr := PolynomialOperatorTransfer.op_tr
theorem genericElementComplexTransfer_holds [Rank] : GenericElementCondition.GenericElementComplexTransfer := DoubleCosetGenericElement.gen_c
end OperatorTransferGeneric
end AutomorphicCohomology
end
end
section
open IwahoriModel (Rank)
namespace AutomorphicCohomology
namespace GenericAnnihilationBase
theorem annihilatorBaseCaseOfInputs_holds [Rank] : VectorRepresentationStatements.AnnihilatorBaseCaseOfInputs := GenericElementAssembly.asm OperatorTransferGeneric.opTr_holds OperatorTransferGeneric.genericElementComplexTransfer_holds
end GenericAnnihilationBase
end AutomorphicCohomology
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InteriorCohomologyAnnihilation₂
theorem core {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (liftA : VectorRepresentationStatements.InteriorClassLifting) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y)
    (X : ShortComplex (Rep.{0} T Γ)) (n : ℕ) (t c : T) (hY : Nonempty Y) (hX : X.ShortExact)
    (hc : ∀ x : IntegralDuality.Hcs 𝒮 X.X₁ (n + 1), t • x = 0) (h0 : ∀ y' : groupCohomology X.X₂ n, (t * c) • y' = 0) :
    ∀ y ∈ IntegralDuality.InteriorCohomology 𝒮 X.X₃ n, (t * (t * c)) • y = 0 := by
  intro y hy
  obtain ⟨y', hy'⟩ := liftA T Γ Y 𝒮 X n t hY hX hc y hy
  rw [mul_comm, mul_smul, ← hy', ← map_smul, h0, map_zero]
theorem comps {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (sumH : VectorRepresentationStatements.ClassZeroOfComponentsZero) (indMap : VectorRepresentationStatements.IndMap)
    (intN1 : IntegralDuality.InteriorMapNaturality) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) {J : Type} [Fintype J] (M M' : Rep.{0} T Γ) (p : J → (M ⟶ M'))
    (s : J → (M' ⟶ M)) (hs : ∀ x, ∑ j, (s j).hom ((p j).hom x) = x) (n : ℕ) (c : T)
    (h : ∀ y ∈ IntegralDuality.InteriorCohomology 𝒮 M' n, c • y = 0) : ∀ y ∈ IntegralDuality.InteriorCohomology 𝒮 M n, c • y = 0 := by
  intro y hy
  refine sumH T Γ J M (fun _ => M') p s hs n (c • y) fun j => ?_
  rw [map_smul]
  apply h
  exact intN1 Γ Γ Y Y T T 𝒮 𝒮 M M' (IntegralDuality.Mor.ofLe (fun _ h => h) (fun _ _ h => h)) (p j).hom.toLinearMap.toAddMonoidHom n _
    (fun γ v => Rep.hom_comm_apply (p j) γ v) (indMap T Γ M M' (p j) n) y hy
end InteriorCohomologyAnnihilation₂
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericAnnihilationLift
variable [Rank]
theorem annihilatorSecondStepOfInputs_holds : VectorRepresentationStatements.AnnihilatorSecondStepOfInputs := by
  intro ga0 vanK exU morA sesA sumH indMap liftA aSes decA paV opZ intN1 d
  obtain ⟨N, hN⟩ := vanK d
  obtain ⟨N0, h0⟩ := ga0 d
  refine ⟨2 * N + 1, ?_⟩
  intro E _ _ p _ S J₀ hcard hIQ hBs
  obtain ⟨bad, hb⟩ := hN E p S J₀ hcard hIQ hBs
  obtain ⟨bad0, hb0⟩ := h0 E p S J₀ hcard hIQ hBs
  refine ⟨bad ∪ bad0 ∪ {p}, fun ℓ hℓ hbad hsp S₀ J hshp hJ => ?_⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hbad
  have hv := hb ℓ hℓ hbad.1.1 hsp S₀ J hshp hJ
  have hg0 := hb0 ℓ hℓ hbad.1.2 hsp S₀ J hshp hJ
  intro ι v w₀ l dd k W W₀ lam X pl z Z hset r 𝓜 ev J₁ hJ₁ hM
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let lw : unitaryProductLevel₂ J →* J w₀ :=
    ((unitaryLocalComponent w₀).comp (unitaryProductLevel₂ J).subtype).codRestrict (J w₀) fun u => Subgroup.mem_iInf.1 u.2 w₀
  let lam' : unitaryProductLevel₂ J →* Multiplicative (ZMod (p ^ k)) := lam.comp lw
  obtain ⟨κA, hκA⟩ := aSes.1 (Ol p) (unitaryProductLevel₂ J) p k lam' hp0
  obtain ⟨r₀, X₀, hfs⟩ := hset.fs
  have hw₀ : w₀ ∈ UnitaryTraceFormula.ovP E p := by rw [← hset.ov]; exact Finset.mem_coe.2 hset.hw
  obtain ⟨hfree, hfin, hsmo, htriv, -⟩ :=
    decA E p S₀ S J ι k r₀ w₀ lam X₀ lam' κA hshp hw₀ hfs hset.cj (fun u h => rfl) hκA
  obtain ⟨𝓜A, evA, hMA⟩ := exU E p S₀ J ℓ ι v w₀ l dd k W W₀ lam X pl z Z (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) κA hshp.cj hset htriv
  obtain ⟨𝓜k, evk, hMk⟩ := exU E p S₀ J ℓ ι v w₀ l dd k W W₀ lam X pl z Z (WeightedShifting.Ok p k) 1 hshp.cj hset (fun _ _ => rfl)
  have hout := hg0 ι v w₀ l dd k W W₀ lam X pl z Z hset lam' κA 𝓜A evA J₁ hJ₁ (fun u h => rfl) hκA hMA
  have hpav := paV E p ι S₀ (unitaryProductLevel₂ J) v l dd W W₀ (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) κA hset.ov hset.hv hset.wt hset.w0
  have hthru : VectorRepresentationStatements.Thru S₀ κA := fun u hu => htriv u (hu w₀ hset.hw)
  have := hfree
  have := hfin
  have hvk := hv (MvPolynomial (X ⊕ VectorRepresentationStatements.IxL E ℓ) (Ol p)) (Fin dd → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) (VectorRepresentationStatements.vectorTensorRep W₀ κA) 𝓜A evA
    (VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ) hMA.ind (hpav.1 hthru) (hpav.2.1 hsmo) inferInstance inferInstance
    (GenericElementPlaces.genericElement_acts_by_doubleCosets opZ hℓ hbad.2 hshp.cj hset hMA)
  obtain ⟨ψ, hinj, hex, hsurj, hψ⟩ := aSes.2 p k
  have hpow : ∀ (n : ℕ) y, ψ (AdjoinRoot.root _ ^ n * y) = ψ y := by
    intro n
    induction n with
    | zero => intro y; rw [pow_zero, one_mul]
    | succ n ih => intro y; rw [pow_succ', mul_assoc, hψ, ih]
  have hφκ : ∀ k' y, LinearMap.mulLeft (Ol p) (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) (κA k' y) =
      κA k' (LinearMap.mulLeft (Ol p) (AdjoinRoot.root _ - 1 : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) y) := by
    intro k' y
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hκA, hκA, mul_left_comm]
  have hψκ : ∀ k' y, ψ (κA k' y) = (1 : Representation (Ol p) (unitaryProductLevel₂ J) (WeightedShifting.Ok p k)) k' (ψ y) := by
    intro k' y
    rw [hκA, hpow]
    rfl
  obtain ⟨u, hu⟩ := morA (Ol p) (UUq E) (UUa E) (X ⊕ VectorRepresentationStatements.IxL E ℓ) dd (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ Z _ _ κA κA 𝓜A evA 𝓜A evA _ hMA hMA hφκ
  obtain ⟨u', hu'⟩ := morA (Ol p) (UUq E) (UUa E) (X ⊕ VectorRepresentationStatements.IxL E ℓ) dd (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ Z _ _ κA 1 𝓜A evA 𝓜k evk ψ hMA hMk hψκ
  obtain ⟨hz, hses⟩ := sesA (Ol p) (UUq E) (UUa E) (X ⊕ VectorRepresentationStatements.IxL E ℓ) dd (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ Z _ _ _ κA κA 1 𝓜A 𝓜A 𝓜k evA evA evk
    _ ψ u u' hMA hMA hMk hφκ hψκ hu hu' hinj hex hsurj
  have hp := fun j : Fin r => morA (Ol p) (UUq E) (UUa E) (X ⊕ VectorRepresentationStatements.IxL E ℓ) dd (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ Z _ _ 1 1 𝓜 ev 𝓜k evk
    (LinearMap.proj (R := Ol p) (φ := fun _ : Fin r => WeightedShifting.Ok p k) j) hM hMk (fun _ _ => rfl)
  choose pj hpj using hp
  have hs := fun j : Fin r => morA (Ol p) (UUq E) (UUa E) (X ⊕ VectorRepresentationStatements.IxL E ℓ) dd (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) W₀ Z _ _ 1 1 𝓜k evk 𝓜 ev
    (LinearMap.single (Ol p) (fun _ : Fin r => WeightedShifting.Ok p k) j) hMk hM (fun _ _ => rfl)
  choose sj hsj using hs
  have hsum : ∀ x, ∑ j, (sj j).hom ((pj j).hom x) = x := by
    intro x
    apply hM.ind.inj
    funext g i
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [hsj, hpj, LinearMap.coe_proj, Function.eval]
    exact Finset.univ_sum_single _
  refine GenericElementPlaces.out_mono ι S₀ S J₁ v l _ pl z _ _ (fun Q hQ => ?_) hout
  have e : VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ ^ (2 * N + 1) * MvPolynomial.rename Sum.inl Q = VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ ^ N *
      (VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ ^ N * (VectorRepresentationStatements.polynomialGenericElement E (Ol p) X ℓ * MvPolynomial.rename Sum.inl Q)) := by ring
  rw [e]
  refine InteriorCohomologyAnnihilation₂.comps sumH indMap intN1 _ 𝓜 𝓜k pj sj hsum (middleDegree E) _ ?_
  exact InteriorCohomologyAnnihilation₂.core liftA _ (ShortComplex.mk u u' hz) (middleDegree E) _ _ (GenericElementPlaces.nonempty_hermitian_lines E) hses
    (fun x => hvk.2 (middleDegree E + 1) (Nat.lt_succ_self _) x) (fun y' => by rw [mul_smul]; exact hvk.1 _ (hQ y'))
end GenericAnnihilationLift
end AutomorphicCohomology
end
end
