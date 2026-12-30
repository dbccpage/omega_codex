import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.InteriorBoundaryClasses
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev localComponentGL)
open WeightedShifting (IxG cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace EigenclassGeneralLevel
open AutomorphicCohomology AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.EigensystemOccurrenceProof MvPolynomial
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

theorem sPart_prodGL {S : Finset (Pl F)} (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (Γ : Subgroup (GLq F n))
    (hJS : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hΓ : ∀ γ, γ ∈ Γ ↔ ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ J w)
    (Λ : Type) [CommRing Λ] {e : GLa F n →* GLa F n}
    (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (hidem : ∀ g, e (e g) = e g)
    (hcomm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (prodGL J) (sphericalLevelOverRing Λ n S).K Γ e := by
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine mem_prod.2 fun w => ?_
    rw [he]; split_ifs
    · exact mem_prod.1 hk w
    · exact one_mem _
  · intro g
    show g ∈ prodGL _ ↔ _
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he]
    split_ifs with hw
    · simp
    · simp [hJS w hw]
  · intro γ
    rw [mem_prod, hΓ]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · exact hγ w hw
      · exact one_mem _
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw] at this

theorem levGL_prodGL {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJ : IsLev J) : IntegralDuality.IsGeneralLinearLevel (prodGL J) :=
  ⟨fun g hg => mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 hg w), _, hJ, le_rfl⟩

theorem baseUnit {Λ δ ε : Type} [CommRing Λ] [Algebra Λ ℂ] [Fintype δ] (u : (ε → Λ) →ₗ[Λ] (δ → ℂ)) (hu : IsBaseChange ℂ u) :
    IsBaseChange ℂ (LinearMap.pi fun _ : Unit => u) :=
  (IsBaseChange.iff_of_equiv_comm (LinearEquiv.refl Λ (ε → Λ)) (LinearEquiv.funUnique Unit ℂ (δ → ℂ)).symm
    (LinearMap.ext fun _ => rfl)).1 hu

theorem eigenclass_at_general_level (hB : CharZeroLiftStatements.Bridge) (hA : A2i) (hF : IntegralDuality.FinTop) (hP : IntegralDuality.PartGL) (hG : IntegralDuality.GeneralLinearGeometricData) (hS : IntegralDuality.GeometricDatumSLevel)
    (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (l : GeneralLinearWeight F n) (S : Finset (Pl F))
    (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (Γ : Subgroup (GLq F n)) (y : ∀ w, (P.loc w).Y)
    (Λ : Type) [CommRing Λ] [Algebra Λ ℂ] (a : (sphericalLevelOverRing Λ n S).Act (MvPolynomial (IxG n S) Λ)) (δ : Type) [Fintype δ]
    [DecidableEq δ] (W : Γ →* Matrix δ δ Λ) (u : (δ → Λ) →ₗ[Λ] (l.δ → ℂ))
    (hn : 0 < n) (hw : P.Wt l.a) (hJ : IsLev J) (hJS : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL J))
    (hΓ : ∀ γ, γ ∈ Γ ↔ ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ J w)
    (hy : ∀ w, y w ≠ 0 ∧ ∀ z ∈ J w, (P.loc w).π z (y w) = y w)
    (hev : ∀ x : IxG n S, (P.loc x.1.1).π.asAlgebraHom (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) (y x.1.1) = thC S P x • y x.1.1)
    (hfl : Module.Flat Λ ℂ) (hcoh : IntegralDuality.Coh Λ) (ha : IsSphericalActionOverRing a) (hu : IsBaseChange ℂ u)
    (hWu : ∀ γ v, u (W γ *ᵥ v) = Matrix.of (weightEntry l γ.1) *ᵥ u v) :
    ∃ j ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F),
      Module.Finite Λ (RestrictScalars Λ (MvPolynomial (IxG n S) Λ) (coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp Γ.subtype) j)) ∧
      ∀ t : MvPolynomial (IxG n S) Λ, (∀ x : coefficientCohomology a (matRep W) ((rationalToAdelicGL₅ F n).comp Γ.subtype) j, t • x = 0) →
        MvPolynomial.eval₂ (algebraMap Λ ℂ) (thC S P) t = 0 := by
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hP F n S
  obtain ⟨Wl, -, hWl⟩ := TensorEntries.first l
  have sp := sPart_prodGL J Γ hJS hΓ Λ he hidem hcomm
  have g0 := hG F n _ hn (levGL_prodGL hJ) hN
  have g1 := hS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (rationalToAdelicGL₅ F n) _ _
    Γ e _ (((IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily).comap Γ.subtype id fun _ _ => rfl) _ id
    sp Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) g0
  let L : Level ℂ (GLa F n) := Level.triv ℂ (prodGL J)
  obtain ⟨a', h1, h2⟩ := hB Λ (MvPolynomial (IxG n S) Λ) (GLq F n) (GLa F n) (δ → Λ) _ Unit (fun _ => l.δ → ℂ) (rationalToAdelicGL₅ F n) _ _
    Γ e _ _ a (matRep W) (fun _ => L) (fun _ => matRep Wl)
    (LinearMap.pi fun _ : Unit => u) sp (hwa _ (levGL_prodGL hJ)) g1 hfl (baseUnit u hu)
    inferInstance inferInstance (fun _ => rfl) (fun _ _ _ => rfl) (fun _ γ h v => by
      show u (W γ *ᵥ v) = (((1 : ℂˣ)⁻¹ : ℂˣ) • (Wl γ.1 *ᵥ u v))
      rw [inv_one, one_smul, hWl, hWu])
  obtain ⟨k, x, -, hk, hx, hev'⟩ := hA F n l.a _ (matRep Wl) L S _ (a' ()) hn (SphericalHeckeSystem.isWt_of l Wl hWl)
    ⟨⟨_, hJ, rfl, hJS⟩, ⟨_, hJ, hJS, fun _ _ => rfl⟩⟩ P y hw fun w => ⟨(hy w).1, fun z h => by
      have h' := mem_prod.1 h w
      rw [cmp_loc] at h'
      show _ = (1 : ℂ) • _
      rw [one_smul]
      exact (hy w).2 z h'⟩
  have hker : (sphericalLevelOverRing Λ n S).χ.ker.FiniteIndex := by
    show (1 : (sphericalLevelOverRing Λ n S).K →* Λˣ).ker.FiniteIndex
    rw [MonoidHom.ker_one]
    infer_instance
  obtain ⟨β, hβ⟩ := h2 k
  refine ⟨k, deg_le F n k hk, ((hF Λ _ _ _ _ _ _ a (matRep W) _ _ _ g1 (by first | exact hker | rfl) k).2.2 hcoh inferInstance inferInstance).1,
    ev_of (algebraMap Λ ℂ) (β ()) (hβ.act ()) (hβ.sca ()) (hβ.span ()) _ x hx fun i => ?_⟩
  have hf := orb_fin i.1.1 _ (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne (N := n) i.1.1 i.2.1 i.2.2)
  refine hev' (X (X i)) i.1.1 _ _ ?_ (hev i)
  have h3 := h1 () (X i) _ (ha i) fun g hg => by
    erw [dbl_map _ _ _ hf] at hg
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by simpa [MonoidAlgebra.mapDomain] using hg))
    exact e_loc he i.1.2.1 z
  erw [map_dbl _ _ _ _ hf, dbl_map _ _ _ hf] at h3
  exact h3

end EigenclassGeneralLevel
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace NeatProductLevel
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

def localLevelSubgroup₃ (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin n → ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) ⊓ (if w = a ∨ w = cP a then TameTaylorWilesSystems.Par w (o w) else ⊤) else SymplecticTransfer.IntegralGLSubgroup w (Fin n)

theorem mem_lev {S : Finset (Pl F)} {a : Pl F} (m : Pl F → ℕ) (o : Pl F → Fin n → ℕ) (ha : a ∈ S)
    (hc : cP a ∈ S) (γ : GLq F n) :
    γ ∈ lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅ ↔ ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ localLevelSubgroup₃ S m a o w := by
  simp only [lev, WeightedShifting.cong, AutomorphicCohomology.standardParabolic, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, localLevelSubgroup₃]
  constructor
  · rintro ⟨h1, h2⟩ w hw
    rw [if_pos hw]
    refine ⟨h1 w hw, ?_⟩
    split_ifs with h
    · exact h2 w h
    · exact Subgroup.mem_top _
  · intro h
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have := h w hw
      rw [if_pos hw] at this
      exact this.1
    · have hS : w ∈ S := by rcases hw with rfl | rfl <;> assumption
      have := h w hS
      rw [if_pos hS, if_pos hw] at this
      exact this.2

theorem Km_le_integralGL₂ (w : Pl F) (k : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n k ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem par_le (w : Pl F) (b : Fin n → ℕ) : TameTaylorWilesSystems.Par w b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  exact (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral (v := w) b).trans (ParahoricLevelNormality.par_zero w n).le

theorem isLev (S : Finset (Pl F)) (m : Pl F → ℕ) (a : Pl F) (o : Pl F → Fin n → ℕ) : IsLev (localLevelSubgroup₃ S m a o) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w hw => by_contra fun h => hw (if_neg h)⟩
  unfold localLevelSubgroup₃
  split_ifs with h1 h2
  · exact ⟨Subgroup.isOpen_mono le_rfl (((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).1.inter (TameTaylorWilesSystems.A2.par_open (v := w) (o w))),
      inf_le_left.trans (Km_le_integralGL₂ w _)⟩
  · refine ⟨?_, inf_le_left.trans (Km_le_integralGL₂ w _)⟩
    rw [inf_top_eq]
    exact ((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).1
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩

theorem natCast_notMem_asIdeal_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p) {w : Pl F} (hw : (q : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 F) ∉ w.asIdeal := by
  intro h
  have hc : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 hpq
  have e0 := Nat.gcd_eq_gcd_ab q p
  rw [hc.gcd_eq_one] at e0
  have e1 := congrArg (Int.cast : ℤ → 𝓞 F) e0
  push_cast at e1
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, e1]
  exact add_mem (Ideal.mul_mem_right _ _ hw) (Ideal.mul_mem_right _ _ h)

theorem neat_prodGL_of_le_congruence (hC : IntegralDuality.CongruenceTorsionFree) {q : ℕ} (hq : q.Prime) {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} {w : Pl F}
    (hw : (q : 𝓞 F) ∈ w.asIdeal) {k : ℕ} (hJ : J w ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n k) (hk : 2 * Module.finrank ℚ F ≤ k) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL J) := by
  intro g γ h hf
  have h1 := hJ (WeightedShifting.LocalHeckeOperators.mem_prod.1 h w)
  have h2 := ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  have h3 := hC F (Fin n) w q _ hq hw (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    refine le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) hk) ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (AutomorphicCohomology.CongruenceLevelIdempotent.norm_p w hq hw) 2)))
    ((localComponentGL w).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ F n).isOfFinOrder hf)
      simpa using this))
  have h4 : localComponentGL w (rationalToAdelicGL₅ F n γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  refine Units.ext (Matrix.ext fun i j => (algebraMap F (Fv F w)).injective ?_)
  have := congrArg (fun x : GL (Fin n) (Fv F w) => x.val i j) h4
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]

end NeatProductLevel
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LatticeAtBaseLevel
open ComplexEmbedding (conjugate)
open RationalCoefficientCongruence AutomorphicCohomology.TensorUniformDenominator
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

abbrev idxQ (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) : Type := ∀ i : {i // Q i}, Fin (l.d i) × Fin (l.d' i)

variable {ι} in
theorem ovB_conjugate {a : Pl F} {τ : F →+* ℂ} (h : OvB ι a τ) : OvB ι a (conjugate τ) := by
  rcases h with h | h
  · exact Or.inr (NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.over_conjugate h)
  · have := NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.over_conjugate h
    rw [UnitaryLift.conjPlace_conjPlace₆] at this
    exact Or.inl this

def complexPointsHom : GLq F n →* ((F →+* ℂ) → GL (Fin n) ℂ) := MonoidHom.pi fun τ => Matrix.GeneralLinearGroup.map τ

theorem complexPointsHom_apply (γ : GLq F n) : complexPointsHom γ = cpt γ := rfl

def padicPartialFactor (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (Γ : Subgroup (GLq F n)) : Γ →* Matrix (idxQ l Q) (idxQ l Q) (Ql p) :=
  (ι.symm.toRingHom.mapMatrix (m := idxQ l Q)).toMonoidHom.comp ((weightPartialFactor l Q).comp (complexPointsHom.comp Γ.subtype))

theorem padicPartialFactor_apply (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (Γ : Subgroup (GLq F n)) (γ : Γ) (u v) :
    padicPartialFactor ι l Q Γ γ u v = ι.symm (weightPartialFactor l Q (cpt γ.1) u v) := rfl

theorem fin_cos {I : Type} [Fintype I] (w : I → Pl F) (Γ : Subgroup (GLq F n))
    (hΓ : ∀ i, ∀ γ ∈ Γ, localComponentGL (w i) (rationalToAdelicGL₅ F n γ) ∈ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) (K : ℕ) :
    ∃ T : Finset Γ, ∀ h : Γ, ∃ t ∈ T, ∀ i, localComponentGL (w i) (rationalToAdelicGL₅ F n (t⁻¹ * h).1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (w i) n K := by
  let G : ∀ i, Subgroup (GL (Fin n) (Fv F (w i))) := fun i => SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)
  have cs : ∀ i, CompactSpace (G i) := fun i => isCompact_iff_compactSpace.mp SymplecticTransfer.integralGLSubgroup_compact
  let U : ∀ i, Subgroup (G i) := fun i => (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (w i) n K).subgroupOf (G i)
  have hU : ∀ i, IsOpen (U i : Set (G i)) := fun i => (AutomorphicCohomology.PrincipalCongruenceOpen.isOpen_congruenceSubgroup₅ n K).preimage continuous_subtype_val
  have fin : ∀ i, Finite (G i ⧸ U i) := fun i => Subgroup.quotient_finite_of_isOpen (U i) (hU i)
  let f : Γ → ∀ i, G i ⧸ U i := fun h i => ((⟨localComponentGL (w i) (rationalToAdelicGL₅ F n h.1), hΓ i _ h.2⟩ : G i) : G i ⧸ U i)
  have hf : (Set.range f).Finite := Set.toFinite _
  choose g hg using fun q : Set.range f => q.2
  have : Fintype (Set.range f) := hf.fintype
  refine ⟨Finset.univ.image g, fun h => ⟨g ⟨f h, h, rfl⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun i => ?_⟩⟩
  have e := congrFun (hg ⟨f h, h, rfl⟩) i
  have := QuotientGroup.eq.1 e
  rw [Subgroup.mem_subgroupOf] at this
  simpa [map_mul, map_inv] using this

theorem cmpGL_mem_integralGL_of_mem_lev0 {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin n → ℕ} {w : Pl F} (hw : w ∈ S) (γ : GLq F n)
    (hγ : γ ∈ maximalLevel n S a o) : localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  have h1 := (Subgroup.mem_inf.1 hγ).1
  simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at h1
  exact NeatProductLevel.Km_le_integralGL₂ w 0 (h1 w hw)

theorem exists_lev0_lattice_padicPartialFactor (l : AutomorphicCohomology.GeneralLinearWeight F n) (S : Finset (Pl F)) (a : Pl F) (o : Pl F → Fin n → ℕ) (ha : a ∈ S) (hc : cP a ∈ S) :
    ∃ (W : maximalLevel n S a o →* Matrix (idxQ l fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) (idxQ l fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) (Ol p))
      (G G' : Matrix (idxQ l fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) (idxQ l fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) (Ql p)),
      G * G' = 1 ∧ G' * G = 1 ∧ IsAlgebraicLatticeAt ι a W ∧
      ∀ γ, (W γ).map (fun o : Ol p => (o : Ql p)) = G' * padicPartialFactor ι l (fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) (maximalLevel n S a o) γ * G := by
  set Q : AutomorphicRepresentationsGL.CP F → Prop := fun i => OvB ι a (AutomorphicRepresentationsGL.coE i) with hQ
  obtain ⟨C, hC⟩ := weightPartialFactor_congr_one ι l Q
  let ws : Fin 2 → Pl F := ![a, cP a]
  have hws : ∀ i, ws i ∈ S := by intro i; fin_cases i; exacts [ha, hc]
  obtain ⟨T, hT⟩ := fin_cos ws (maximalLevel n S a o) (fun i γ hγ => cmpGL_mem_integralGL_of_mem_lev0 (hws i) γ hγ) (C * Module.finrank ℚ F)
  let N : Subgroup (maximalLevel n S a o) := ⨅ i, (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (ws i) n (C * Module.finrank ℚ F)).comap
    ((localComponentGL (ws i)).comp ((rationalToAdelicGL₅ F n).comp (maximalLevel n S a o).subtype))
  have hTN : ∀ h, ∃ t ∈ T, t⁻¹ * h ∈ N := fun h => by
    obtain ⟨t, ht, h'⟩ := hT h
    exact ⟨t, ht, Subgroup.mem_iInf.2 fun i => h' i⟩
  have hN : ∀ x ∈ N, ∀ u v, padicPartialFactor ι l Q (maximalLevel n S a o) x u v ∈ Ol p := fun x hx u v => by
    have hx' := Subgroup.mem_iInf.1 hx
    obtain ⟨z, hz, -⟩ := hC C x.1 le_rfl (fun τ ⟨i, hi, hτ⟩ => by
      have hB : OvB ι a τ := by rcases hτ with rfl | rfl; exacts [hi, ovB_conjugate hi]
      rcases hB with h | h
      · exact ⟨a, _, h, le_rfl, hx' 0⟩
      · exact ⟨cP a, _, h, le_rfl, hx' 1⟩) u v
    rw [padicPartialFactor_apply, ← hz]
    exact z.2
  obtain ⟨G, G', W, h1, h2, hW⟩ := StableLatticeIntegralConjugate.lattice (padicPartialFactor ι l Q (maximalLevel n S a o)) N T hTN hN
  refine ⟨W, G, G', h1, h2, ?_, hW⟩
  let Gc := G.map ι.toRingHom
  let Gc' := G'.map ι.toRingHom
  have c1 : Gc * Gc' = 1 := by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have c2 : Gc' * Gc = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  let R : ((F →+* ℂ) → GL (Fin n) ℂ) →* Matrix (idxQ l Q) (idxQ l Q) ℂ :=
    { toFun := fun x => Gc' * weightPartialFactor l Q x * Gc
      map_one' := by rw [map_one, Matrix.mul_one, c2]
      map_mul' := fun x y => by
        rw [map_mul]
        calc Gc' * (weightPartialFactor l Q x * weightPartialFactor l Q y) * Gc = Gc' * weightPartialFactor l Q x * (Gc * Gc') * weightPartialFactor l Q y * Gc := by
              rw [c1]; simp [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc] }
  have hrat : ∀ i j, Rat fun x => R x i j := fun i j => by
    show Rat fun x => (Gc' * weightPartialFactor l Q x * Gc) i j
    simp only [Matrix.mul_apply]
    exact rat_sum _ fun k _ => (rat_sum _ fun k' _ => (rat_const _).mul (weightPartialFactor_rational l Q k' k)).mul (rat_const _)
  obtain ⟨m, P, e⟩ := uni_den hrat
  refine ⟨R, m, P, fun x i j => e x i j, fun x hx => ?_, fun γ => ?_⟩
  · show Gc' * weightPartialFactor l Q x * Gc = 1
    rw [weightPartialFactor_eq_one l Q x fun i hi => ⟨hx _ hi, hx _ (ovB_conjugate hi)⟩, Matrix.mul_one, c2]
  · show (W γ).map (fun o : Ol p => ι (o : Ql p)) = Gc' * weightPartialFactor l Q (cpt γ.1) * Gc
    have e1 : (W γ).map (fun o : Ol p => ι (o : Ql p)) = ((W γ).map (fun o : Ol p => (o : Ql p))).map ι.toRingHom := by
      rw [Matrix.map_map]; rfl
    have e2 : (padicPartialFactor ι l Q (maximalLevel n S a o) γ).map ι.toRingHom = weightPartialFactor l Q (cpt γ.1) := by
      ext u v
      simp [padicPartialFactor_apply]
    rw [e1, hW, Matrix.map_mul, Matrix.map_mul, e2]

end LatticeAtBaseLevel
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LatticeCongruenceLevel
open ComplexEmbedding (conjugate)
open RationalCoefficientCongruence LatticeAtBaseLevel
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

theorem cmpGL_mem_Km_of_mem_lev {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F} {o : Pl F → Fin n → ℕ} {w : Pl F} (hw : w ∈ S) (γ : GLq F n)
    (hγ : γ ∈ lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅) : localComponentGL w (rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) := by
  have h1 := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hγ).1).1
  simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at h1
  exact h1 w hw

variable {ι} in
theorem not_ovB_conjugate {a : Pl F} {τ : F →+* ℂ} (h : ¬ OvB ι a τ) : ¬ OvB ι a (conjugate τ) := fun h' => by
  have := ovB_conjugate h'
  rw [show conjugate (conjugate τ) = τ from star_star τ] at this
  exact h this

theorem exists_integral_complement_factor_congr_one (l : AutomorphicCohomology.GeneralLinearWeight F n) (S : Finset (Pl F)) (a : Pl F) (o : Pl F → Fin n → ℕ) (hov : UnitaryTraceFormula.ovP F p ⊆ S) :
    ∃ C : ℕ, ∀ (k : ℕ) (m₀ m : Pl F → ℕ), Deep p a k m₀ m → C ≤ k →
      ∃ W : ↥(lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅) →* Matrix (idxQ l (pairPredicateCompl fun i => OvB ι a (AutomorphicRepresentationsGL.coE i))) (idxQ l (pairPredicateCompl fun i => OvB ι a (AutomorphicRepresentationsGL.coE i))) (Ol p),
        (∀ γ, (W γ).map (fun o : Ol p => (o : Ql p)) = padicPartialFactor ι l (pairPredicateCompl fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) _ γ) ∧
        ∀ γ i j, (W γ - 1) i j ∈ Ideal.span {(p : Ol p) ^ (k - C)} := by
  set Q : AutomorphicRepresentationsGL.CP F → Prop := pairPredicateCompl fun i => OvB ι a (AutomorphicRepresentationsGL.coE i) with hQ
  obtain ⟨C, hC⟩ := weightPartialFactor_congr_one ι l Q
  obtain ⟨Wp, -, hWp, -, -⟩ := NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.data (k := F) ι
  refine ⟨C, fun k m₀ m hD hk => ?_⟩
  have key : ∀ γ : ↥(lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅), ∀ u v, ∃ z : Ol p, (z : Ql p) = ι.symm (weightPartialFactor l Q (cpt γ.1) u v) ∧
      z - (1 : Matrix (idxQ l Q) (idxQ l Q) (Ol p)) u v ∈ Ideal.span {(p : Ol p) ^ (k - C)} := fun γ =>
    hC k γ.1 hk fun τ ⟨i, hi, hτ⟩ => by
      have hB : ¬ OvB ι a τ := by rcases hτ with rfl | rfl; exacts [(pairPredicateCompl_iff _ i).1 hi, not_ovB_conjugate ((pairPredicateCompl_iff _ i).1 hi)]
      have hw := hWp τ
      have hov' : Wp τ ∈ UnitaryTraceFormula.ovP F p := NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.mem_placesOver_of_over hw
      have h1 : Wp τ ≠ a := fun e => hB (Or.inl (e ▸ hw))
      have h2 : Wp τ ≠ cP a := fun e => hB (Or.inr (e ▸ hw))
      exact ⟨Wp τ, m (Wp τ), hw, hD.2.2.2 _ hov' h1 h2, cmpGL_mem_Km_of_mem_lev (hov hov') γ.1 γ.2⟩
  choose z hz1 hz2 using key
  have hint : ∀ γ u v, ∃ y : Ol p, (Ol p).subtype y = padicPartialFactor ι l Q (lev n S m a o ⊓ AutomorphicCohomology.standardParabolic F n ∅) γ u v :=
    fun γ u v => ⟨z γ u v, hz1 γ u v⟩
  refine ⟨AutomorphicCohomology.MatrixRepresentationTensor.restr (Ol p).subtype Subtype.val_injective (padicPartialFactor ι l Q _) hint, fun γ => ?_, fun γ u v => ?_⟩
  · ext u v
    exact AutomorphicCohomology.MatrixRepresentationTensor.restr_apply (Ol p).subtype Subtype.val_injective (padicPartialFactor ι l Q _) hint γ u v
  · have e : AutomorphicCohomology.MatrixRepresentationTensor.restr (Ol p).subtype Subtype.val_injective (padicPartialFactor ι l Q _) hint γ u v = z γ u v :=
      Subtype.val_injective ((AutomorphicCohomology.MatrixRepresentationTensor.restr_apply (Ol p).subtype Subtype.val_injective (padicPartialFactor ι l Q _) hint γ u v).trans
        (hz1 γ u v).symm)
    rw [Matrix.sub_apply, e]
    exact hz2 γ u v

end LatticeCongruenceLevel
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace KroneckerCoefficientBaseChange
open RationalCoefficientCongruence LatticeAtBaseLevel
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

def kroneckerRepHom {Γ α β R : Type} [Group Γ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R]
    (f : Γ →* Matrix α α R) (g : Γ →* Matrix β β R) : Γ →* Matrix (α × β) (α × β) R where
  toFun x := f x ⊗ₖ g x
  map_one' := by rw [map_one, map_one, Matrix.one_kronecker_one]
  map_mul' x y := by rw [map_mul, map_mul, Matrix.mul_kronecker_mul]

theorem kroneckerRepHom_apply {Γ α β R : Type} [Group Γ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R]
    (f : Γ →* Matrix α α R) (g : Γ →* Matrix β β R) (x : Γ) (i j) : kroneckerRepHom f g x i j = f x i.1 j.1 * g x i.2 j.2 := rfl

def splitQ (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) : l.δ ≃ idxQ l (pairPredicateCompl Q) × idxQ l Q where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun q i := if h : Q i then q.2 ⟨i, h⟩ else q.1 ⟨i, (pairPredicateCompl_iff Q i).2 h⟩
  left_inv x := by
    funext i
    by_cases h : Q i <;> simp [h]
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [dif_neg ((pairPredicateCompl_iff Q i.1).1 i.2)]
    · simp [dif_pos i.2]

theorem kron_inv {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X Y : Matrix β β ℂ) (h : X * Y = 1) :
    ((1 : Matrix α α ℂ) ⊗ₖ X) * ((1 : Matrix α α ℂ) ⊗ₖ Y) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h, Matrix.one_kronecker_one]

def mulVecLinearEquivOfInverse {α : Type} [Fintype α] [DecidableEq α] (M M' : Matrix α α ℂ) (h1 : M * M' = 1) (h2 : M' * M = 1) :
    (α → ℂ) ≃ₗ[ℂ] (α → ℂ) where
  toFun v := M *ᵥ v
  invFun v := M' *ᵥ v
  map_add' := Matrix.mulVec_add M
  map_smul' c v := Matrix.mulVec_smul M c v
  left_inv v := by simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  right_inv v := by simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

def splitE (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (Gc Gc' : Matrix (idxQ l Q) (idxQ l Q) ℂ) (h1 : Gc * Gc' = 1) (h2 : Gc' * Gc = 1) :
    (idxQ l (pairPredicateCompl Q) × idxQ l Q → ℂ) ≃ₗ[ℂ] (l.δ → ℂ) :=
  (mulVecLinearEquivOfInverse _ _ (kron_inv _ _ h1) (kron_inv _ _ h2)).trans (LinearEquiv.funCongrLeft ℂ ℂ (splitQ l Q))

theorem splitE_apply (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (Gc Gc' : Matrix (idxQ l Q) (idxQ l Q) ℂ) (h1 : Gc * Gc' = 1)
    (h2 : Gc' * Gc = 1) (w : idxQ l (pairPredicateCompl Q) × idxQ l Q → ℂ) (x : l.δ) :
    splitE l Q Gc Gc' h1 h2 w x = (((1 : Matrix (idxQ l (pairPredicateCompl Q)) (idxQ l (pairPredicateCompl Q)) ℂ) ⊗ₖ Gc) *ᵥ w) (splitQ l Q x) := by
  simp [splitE, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, mulVecLinearEquivOfInverse]

theorem ent_eq (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (γ : GLq F n) (x y : l.δ) :
    AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ x y = (weightPartialFactor l (pairPredicateCompl Q) (cpt γ) ⊗ₖ weightPartialFactor l Q (cpt γ)) (splitQ l Q x) (splitQ l Q y) := by
  rw [ent_split l Q γ x y, Matrix.kroneckerMap_apply, mul_comm]
  rfl

theorem reidx (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop) (γ : GLq F n) (w : idxQ l (pairPredicateCompl Q) × idxQ l Q → ℂ) (x : l.δ) :
    ((weightPartialFactor l (pairPredicateCompl Q) (cpt γ) ⊗ₖ weightPartialFactor l Q (cpt γ)) *ᵥ w) (splitQ l Q x) =
      (Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ) *ᵥ fun y => w (splitQ l Q y)) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ent_eq l Q γ]
  exact (Equiv.sum_comp (splitQ l Q) (fun z => (weightPartialFactor l (pairPredicateCompl Q) (cpt γ) ⊗ₖ weightPartialFactor l Q (cpt γ)) (splitQ l Q x) z * w z)).symm

theorem isBaseChange_equiv_comp_compLeft {α β : Type} [Fintype α] [Algebra (Ol p) ℂ] (e : (α → ℂ) ≃ₗ[ℂ] (β → ℂ)) :
    IsBaseChange ℂ ((e.restrictScalars (Ol p)).toLinearMap.comp ((Algebra.linearMap (Ol p) ℂ).compLeft α)) :=
  (IsBaseChange.iff_of_equiv_comm (LinearEquiv.refl (Ol p) _) e (by rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id])).1
    (IsBaseChange.finitePow _ (IsBaseChange.linearMap (Ol p) ℂ))

theorem kronecker_lattice_in_weight_baseChange [Algebra (Ol p) ℂ] (halg : ∀ o : Ol p, algebraMap (Ol p) ℂ o = ι (o : Ql p)) (l : AutomorphicCohomology.GeneralLinearWeight F n) (Q : AutomorphicRepresentationsGL.CP F → Prop)
    {Γ Γ₀ : Subgroup (GLq F n)} (hΓ : Γ ≤ Γ₀) (W : Γ₀ →* Matrix (idxQ l Q) (idxQ l Q) (Ol p)) (G G' : Matrix (idxQ l Q) (idxQ l Q) (Ql p))
    (h1 : G * G' = 1) (h2 : G' * G = 1) (hW : ∀ γ, (W γ).map (fun o : Ol p => (o : Ql p)) = G' * padicPartialFactor ι l Q Γ₀ γ * G)
    (W'' : Γ →* Matrix (idxQ l (pairPredicateCompl Q)) (idxQ l (pairPredicateCompl Q)) (Ol p))
    (hW'' : ∀ γ, (W'' γ).map (fun o : Ol p => (o : Ql p)) = padicPartialFactor ι l (pairPredicateCompl Q) Γ γ) :
    ∃ u : (idxQ l (pairPredicateCompl Q) × idxQ l Q → Ol p) →ₗ[Ol p] (l.δ → ℂ), IsBaseChange ℂ u ∧
      ∀ γ v, u (kroneckerRepHom W'' (W.comp (Subgroup.inclusion hΓ)) γ *ᵥ v) = Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ.1) *ᵥ u v := by
  let Gc := G.map ι.toRingHom
  let Gc' := G'.map ι.toRingHom
  have c1 : Gc * Gc' = 1 := by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have c2 : Gc' * Gc = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  let b := (Algebra.linearMap (Ol p) ℂ).compLeft (idxQ l (pairPredicateCompl Q) × idxQ l Q)
  refine ⟨((splitE l Q Gc Gc' c1 c2).restrictScalars (Ol p)).toLinearMap.comp b, ?_, fun γ v => ?_⟩
  · exact isBaseChange_equiv_comp_compLeft _
  have hA : (W (Subgroup.inclusion hΓ γ)).map (algebraMap (Ol p) ℂ) = Gc' * weightPartialFactor l Q (cpt γ.1) * Gc := by
    have e1 : (W (Subgroup.inclusion hΓ γ)).map (algebraMap (Ol p) ℂ) =
        ((W (Subgroup.inclusion hΓ γ)).map (fun o : Ol p => (o : Ql p))).map ι.toRingHom := by
      rw [Matrix.map_map]; ext i j; exact halg _
    have e2 : (padicPartialFactor ι l Q Γ₀ (Subgroup.inclusion hΓ γ)).map ι.toRingHom = weightPartialFactor l Q (cpt γ.1) := by
      ext u v
      simp [padicPartialFactor_apply]
    rw [e1, hW, Matrix.map_mul, Matrix.map_mul, e2]
  have hB : (W'' γ).map (algebraMap (Ol p) ℂ) = weightPartialFactor l (pairPredicateCompl Q) (cpt γ.1) := by
    ext i j
    have := congrFun (congrFun (hW'' γ) i) j
    simp only [Matrix.map_apply, padicPartialFactor_apply] at this
    rw [Matrix.map_apply, halg, this, ι.apply_symm_apply]
  have hL : (kroneckerRepHom W'' (W.comp (Subgroup.inclusion hΓ)) γ).map (algebraMap (Ol p) ℂ) =
      weightPartialFactor l (pairPredicateCompl Q) (cpt γ.1) ⊗ₖ (Gc' * weightPartialFactor l Q (cpt γ.1) * Gc) := by
    rw [← hA, ← hB]
    ext i j
    simp [kroneckerRepHom_apply, Matrix.kroneckerMap_apply]
  have hM : ((1 : Matrix (idxQ l (pairPredicateCompl Q)) (idxQ l (pairPredicateCompl Q)) ℂ) ⊗ₖ Gc) * (weightPartialFactor l (pairPredicateCompl Q) (cpt γ.1) ⊗ₖ (Gc' * weightPartialFactor l Q (cpt γ.1) * Gc)) =
      (weightPartialFactor l (pairPredicateCompl Q) (cpt γ.1) ⊗ₖ weightPartialFactor l Q (cpt γ.1)) * ((1 : Matrix (idxQ l (pairPredicateCompl Q)) (idxQ l (pairPredicateCompl Q)) ℂ) ⊗ₖ Gc) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c1, Matrix.one_mul]
  have hv : b (kroneckerRepHom W'' (W.comp (Subgroup.inclusion hΓ)) γ *ᵥ v) =
      (kroneckerRepHom W'' (W.comp (Subgroup.inclusion hΓ)) γ).map (algebraMap (Ol p) ℂ) *ᵥ b v := by
    funext i
    exact RingHom.map_mulVec (algebraMap (Ol p) ℂ) _ v i
  funext x
  show splitE l Q Gc Gc' c1 c2 (b _) x = (Matrix.of (AutomorphicCohomology.SphericalLevelStatements.weightEntry l γ.1) *ᵥ fun y => splitE l Q Gc Gc' c1 c2 (b v) y) x
  simp only [splitE_apply]
  rw [← reidx, hv, hL, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]

end KroneckerCoefficientBaseChange
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL dbl)
open WeightedShifting (IxG)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LevelOrderInvariantVector
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

def constantOrIwahoriOrder (n : ℕ) (s : Prop) : Pl F → Fin n → ℕ := fun _ i => if s then 0 else i.val

theorem levO_constantOrIwahoriOrder (s : Prop) (a : Pl F) : IsLevelOrder s a (constantOrIwahoriOrder n s) := fun w _ =>
  ⟨fun h i => by simp [constantOrIwahoriOrder, h], fun h i j e => by simp only [constantOrIwahoriOrder, if_neg h] at e; exact Fin.ext e⟩

theorem par_constantOrIwahoriOrder (s : Prop) (w : Pl F) : TameTaylorWilesSystems.Par w (constantOrIwahoriOrder n s w) = if s then SymplecticTransfer.IntegralGLSubgroup w (Fin n) else AutomorphicRepresentationsGL.Iw w n := by
  by_cases h : s
  · rw [if_pos h, ← ParahoricLevelNormality.par_zero w n]
    congr 1
    funext i
    simp [constantOrIwahoriOrder, h]
  · rw [if_neg h, ← (standardOrderParahorics_holds F w n).2]
    congr 1
    funext i
    simp [constantOrIwahoriOrder, h]

theorem exists_level_fixed_local_eigenvectors (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (S : Finset (Pl F)) (a : Pl F) (s : Prop) (hn : 0 < n)
    (hs : ∀ w ∉ S, (P.loc w).Sph) (hL : LevAt s P a) (ha : a ∈ S) (hc : cP a ∈ S) :
    ∃ (m₁ : Pl F → ℕ) (y : ∀ w, (P.loc w).Y), ∀ m : Pl F → ℕ, (∀ w, w ≠ a → w ≠ cP a → m₁ w ≤ m w) →
      (∀ w, y w ≠ 0 ∧ ∀ z ∈ NeatProductLevel.localLevelSubgroup₃ S m a (constantOrIwahoriOrder n s) w, (P.loc w).π z (y w) = y w) ∧
      ∀ x : IxG n S, (P.loc x.1.1).π.asAlgebraHom (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
        (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) (y x.1.1) = AutomorphicCohomology.SphericalLevelStatements.thC S P x • y x.1.1 := by
  obtain ⟨m₁, y, hy⟩ := AutomorphicCohomology.CongruenceLevelFixedVectors.fixV F n P S hn hs
  have hA : ∀ w, w = a ∨ w = cP a → ∃ v : (P.loc w).Y, v ≠ 0 ∧ ∀ z ∈ TameTaylorWilesSystems.Par w (constantOrIwahoriOrder n s w), (P.loc w).π z v = v := fun w hw => by
    rw [par_constantOrIwahoriOrder]
    by_cases h : s
    · rw [if_pos h]; exact (hL w hw).1 h
    · rw [if_neg h]; exact (hL w hw).2
  choose! v hv0 hv1 using hA
  let y' : ∀ w, (P.loc w).Y := fun w => if h : w = a ∨ w = cP a then v w else y w
  refine ⟨m₁, y', fun m hm => ?_⟩
  let m' : Pl F → ℕ := fun w => if w = a ∨ w = cP a then m₁ w else m w
  have hm' : ∀ w, m₁ w ≤ m' w := fun w => by
    by_cases h : w = a ∨ w = cP a
    · simp only [m', if_pos h, le_refl]
    · simp only [m', if_neg h]; exact hm w (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  obtain ⟨V0, V1, V2, V3⟩ := hy m' hm'
  have off : ∀ w, w ∉ S → y' w = y w := fun w hw => by
    have h : ¬ (w = a ∨ w = cP a) := by rintro (rfl | rfl) <;> contradiction
    simp only [y', dif_neg h]
  refine ⟨fun w => ?_, fun x => ?_⟩
  · by_cases h : w = a ∨ w = cP a
    · simp only [y', dif_pos h]
      refine ⟨hv0 w h, fun z hz => hv1 w h z ?_⟩
      have hS : w ∈ S := by rcases h with rfl | rfl <;> assumption
      simp only [NeatProductLevel.localLevelSubgroup₃, if_pos hS, if_pos h] at hz
      exact hz.2
    · simp only [y', dif_neg h]
      refine ⟨V0 w, fun z hz => ?_⟩
      by_cases hS : w ∈ S
      · simp only [NeatProductLevel.localLevelSubgroup₃, if_pos hS, if_neg h, inf_top_eq] at hz
        refine V1 w hS z ?_
        simpa only [m', if_neg h] using hz
      · simp only [NeatProductLevel.localLevelSubgroup₃, if_neg hS] at hz
        exact V2 w hS z hz
  · rw [off _ x.1.2.1]
    exact V3 x

end LevelOrderInvariantVector
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
open WeightedShifting (Kills)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
open RationalCoefficientCongruence LatticeAtBaseLevel KroneckerCoefficientBaseChange LevelOrderInvariantVector

theorem eigenclassExistenceOfInputs_holds : EigenclassExistenceOfInputs := by
  intro s hA2 hCI _ hBC hFT hShP hPG hGG hPS hNC hCV _ _ _ _ F _ _ p _ ι S a hS hov haP n P wt hn hw hs hL hq
  obtain ⟨q, hq, hqp, hqS⟩ := hq
  have ha : a ∈ S := hov haP
  have hc : cP a ∈ S := (hS a ha).2
  obtain ⟨l, rfl, -, -⟩ := AutomorphicCohomology.wMod_holds F p ι n wt hn fun τ => (hw τ).1
  obtain ⟨W, G, G', h1, h2, hAlg, hWs⟩ := exists_lev0_lattice_padicPartialFactor ι l S a (constantOrIwahoriOrder n s) ha hc
  obtain ⟨CB, hB⟩ := LatticeCongruenceLevel.exists_integral_complement_factor_congr_one ι l S a (constantOrIwahoriOrder n s) hov
  obtain ⟨m₁v, y, hy⟩ := exists_level_fixed_local_eigenvectors P S a s hn hs hL ha hc
  obtain ⟨wq, hwq⟩ := AutomorphicCohomology.CongruenceLevelIdempotent.exists_place_over_prime₂ (F := F) hq
  refine ⟨constantOrIwahoriOrder n s, idxQ l fun i => OvB ι a (AutomorphicRepresentationsGL.coE i), inferInstance, inferInstance, W, n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F),
    fun w => m₁v w + 2 * Module.finrank ℚ F, levO_constantOrIwahoriOrder s a, hAlg, fun m₀ hm₀ => ⟨CB, CB + S.sup m₁v, fun k hk m hD h A hA I hI t ht => ?_⟩⟩
  obtain ⟨W'', hW''s, hW''c⟩ := hB k m₀ m hD (by omega)
  have hdev := CoefficientDevissageProof.pow_smul_mem_prime_pow_smul_of_kills hCI A ((rationalToAdelicGL₅ F n).comp (lev n S m a (constantOrIwahoriOrder n s) ⊓ AutomorphicCohomology.standardParabolic F n ∅).subtype)
    (W.comp (Subgroup.inclusion h)) W'' (kroneckerRepHom W'' (W.comp (Subgroup.inclusion h))) (k - CB) k
    (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) t (Nat.sub_le _ _) (fun γ j i j' i' => rfl) hW''c (fun j hj x => hI j hj t ht x)
  let _ : Algebra (Ol p) ℂ := (AutomorphicCohomology.toC ι).toAlgebra
  obtain ⟨u, hu, hWu⟩ := kronecker_lattice_in_weight_baseChange ι (fun o => rfl) l (fun i => OvB ι a (AutomorphicRepresentationsGL.coE i)) h W G G' h1 h2 hWs W'' hW''s
  have hfr : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨V0, Vev⟩ := hy m fun w hwa hwc => by
    by_cases hwp : w ∈ UnitaryTraceFormula.ovP F p
    · have e1 := hD.2.2.2 w hwp hwa hwc
      have e2 : m₁v w ≤ S.sup m₁v := Finset.le_sup (hov hwp)
      have e3 : k ≤ k * Module.finrank ℚ F := Nat.le_mul_of_pos_right _ hfr
      omega
    · rw [hD.1 w hwp]; have : m₁v w + 2 * Module.finrank ℚ F ≤ m₀ w := hm₀ w; omega
  have hwq' : wq ∉ UnitaryTraceFormula.ovP F p := NeatProductLevel.natCast_notMem_asIdeal_of_prime_ne (Fact.out : p.Prime) hq hqp hwq
  have hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (ArithmeticGroupCohomology.prodGL (NeatProductLevel.localLevelSubgroup₃ S m a (constantOrIwahoriOrder n s))) :=
    NeatProductLevel.neat_prodGL_of_le_congruence hNC hq hwq (k := m wq) (by rw [NeatProductLevel.localLevelSubgroup₃, if_pos (show wq ∈ S from hqS hwq)]; exact inf_le_left)
      (by rw [hD.1 wq hwq']; have : m₁v wq + 2 * Module.finrank ℚ F ≤ m₀ wq := hm₀ wq; omega)
  obtain ⟨j, hjD, hfin, hker⟩ := EigenclassGeneralLevel.eigenclass_at_general_level (AutomorphicCohomology.AbstractCohomologyComparison.bridgeOf hBC hShP hCI) hA2 hFT hPG hGG hPS P l S
    (NeatProductLevel.localLevelSubgroup₃ S m a (constantOrIwahoriOrder n s)) (lev n S m a (constantOrIwahoriOrder n s) ⊓ AutomorphicCohomology.standardParabolic F n ∅) y (Ol p) A _
    (kroneckerRepHom W'' (W.comp (Subgroup.inclusion h))) u hn hw (NeatProductLevel.isLev _ _ _ _) (fun w hw => if_neg hw) hN
    (NeatProductLevel.mem_lev m _ ha hc) V0 Vev (AutomorphicCohomology.ComplexBaseChangeFlat.flat_C ι) (hCV.1 _) hA hu hWu
  obtain ⟨o, ho⟩ := AutomorphicCohomology.FiniteCoefficientAlgebra.algO p _ _ (WeightedShifting.thP p ι n S P) ((p : Ol p) ^ (k - CB)) (t ^ (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1))
    hfin (fun s hs => AutomorphicCohomology.EigensystemFinalAssembly.ev_zero ι (AutomorphicCohomology.SphericalLevelStatements.thC S P) s (hker s hs)) (hdev j hjD)
  rw [← norm_pow, ← map_pow, ho, norm_mul]
  push_cast
  rw [norm_pow]
  exact mul_le_of_le_one_right (by positivity) ((AutomorphicCohomology.RamificationPadicEstimate.mem_padicIntegers_iff p _).1 o.2)

end NonPolarizableAndCovers.J
end
end
