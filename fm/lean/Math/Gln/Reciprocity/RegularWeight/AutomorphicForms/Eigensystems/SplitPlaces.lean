import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.NilpotentIdeal
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace SplitPlaceIsotypicVectors
variable [IwahoriModel.Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def isotypicVectorsAt (L : Level ℂ (UUa E)) {w : Pl E} (e : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E) (σ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) :
    Submodule ℂ σ.Y where
  carrier := {y | IsoAt L e σ y}
  add_mem' ha hb z h := by rw [map_add, ha z h, hb z h, smul_add]
  zero_mem' z h := by simp
  smul_mem' c y hy z h := by rw [map_smul, hy z h, smul_comm]
theorem cmp_eq {w : Pl E} {e : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e) (g : UUa E) :
    unitaryLocalComponent (cP w) (e (unitaryLocalComponent w g)) = unitaryLocalComponent (cP w) g := by
  have h1 : unitaryLocalComponent w ((e (unitaryLocalComponent w g))⁻¹ * g) = 1 := by rw [map_mul, map_inv, he.self, inv_mul_cancel]
  have h2 := SplitPairComponents.component_conjPlace_eq_one h1
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2
theorem mem_prod {J : LocalLevelFamily E} {x : UUa E} : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]
theorem hK {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {w : Pl E} {e : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e)
    (g : UUa E) (hg : g ∈ unitaryProductLevel₂ fun v => if v ∈ S₀ then ⊤ else J v) :
    e (unitaryLocalComponent w g) ∈ unitaryProductLevel₂ fun v => if v ∈ S₀ then ⊤ else J v := by
  rw [mem_prod] at hg ⊢
  intro u
  by_cases h1 : u = w
  · subst h1; rw [he.self]; exact hg u
  by_cases h2 : u = cP w
  · subst h2; rw [cmp_eq he]; exact hg _
  rw [he.other _ _ h1 h2]
  exact one_mem _
theorem iso_iff {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} {w : Pl E} {e : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E} (he : IsLocalUnitaryEmbedding w e)
    (hw : w ∉ S₀) (hc : cP w ∉ S₀) (L : Level ℂ (UUa E)) (hLK : L.K = unitaryProductLevel₂ J)
    (hχ : ∀ k : L.K, (∀ v ∈ S₀, unitaryLocalComponent v k.1 = 1) → L.χ k = 1) (σ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (y : σ.Y) :
    IsoAt L e σ y ↔ y ∈ MonoidAlgebraImageCommute.fx σ.π ((unitaryProductLevel₂ fun v => if v ∈ S₀ then ⊤ else J v).comap e) := by
  have hS : ∀ k, ∀ v ∈ S₀, unitaryLocalComponent v (e k) = 1 := fun k v hv =>
    he.other k v (fun h => hw (h ▸ hv)) (fun h => hc (h ▸ hv))
  constructor
  · intro h k hk
    have hk' : e k ∈ L.K := by
      rw [hLK, mem_prod]
      intro v
      have := (mem_prod.1 hk) v
      by_cases hv : v ∈ S₀
      · rw [hS k v hv]; exact one_mem _
      · simpa [hv] using this
    rw [h k hk', hχ ⟨e k, hk'⟩ (hS k), Units.val_one, one_smul]
  · intro h k hk
    have hk2 : e k ∈ unitaryProductLevel₂ J := hLK ▸ hk
    rw [hχ ⟨e k, hk⟩ (hS k), Units.val_one, one_smul]
    refine h k ?_
    show e k ∈ unitaryProductLevel₂ fun v => if v ∈ S₀ then ⊤ else J v
    rw [mem_prod] at hk2 ⊢
    intro v
    by_cases hv : v ∈ S₀
    · simp [hv]
    · simpa [hv] using hk2 v
end SplitPlaceIsotypicVectors
end AutomorphicCohomology
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DimensionBoundAlgebraImage
theorem fin_of {M : Type} [AddCommGroup M] [Module ℂ M] (D : ℕ)
    (h : ∀ (n : ℕ) (y : Fin n → M), LinearIndependent ℂ y → n ≤ D) :
    FiniteDimensional ℂ M ∧ Module.finrank ℂ M ≤ D := by
  have hr : Module.rank ℂ M ≤ D := by
    refine rank_le fun s hs => ?_
    exact h s.card (fun k => ((s.equivFin.symm k : s) : M)) (hs.comp _ s.equivFin.symm.injective)
  have hf : FiniteDimensional ℂ M := Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hr (Cardinal.natCast_lt_aleph0))
  exact ⟨hf, Module.finrank_le_of_rank_le hr⟩
theorem img_mapDomain_eq_mapRingHom {G 𝒢 Λ : Type} [Group G] [Group 𝒢] [CommRing Λ] (ψ : 𝒢 →* G) (e : G →* 𝒢) (he : ∀ g, ψ (e g) = g)
    (φ : Λ →+* ℂ) (z : MonoidAlgebra Λ G) :
    MonoidAlgebraImageCommute.img ψ φ (MonoidAlgebra.mapDomain e z) = MonoidAlgebra.mapRingHom G φ z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain]
  | add x y hx hy => rw [ModelPolynomialCalculus.monoidAlgebra_mapDomain_hom_add, map_add, hx, hy, map_add]
  | single g c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebraImageCommute.img_single, he, MonoidAlgebra.mapRingHom_single]
end DimensionBoundAlgebraImage
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open MvPolynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace SplitPlaceFixedVectors
variable [Rank]
theorem core (hN : JointEigenvalueNilpotence) (hU : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime]
    {S₀ : Finset (Pl E)} {J : LocalLevelFamily E} (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀) (ι : Ql p ≃+* ℂ) {T : Type} [CommRing T]
    [Algebra (Ol p) T] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (Lj : Level ℂ (UUa E)) (hLK : Lj.K = unitaryProductLevel₂ J)
    (hχ : ∀ k : Lj.K, (∀ v ∈ S₀, unitaryLocalComponent v k.1 = 1) → Lj.χ k = 1) (sg : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w))
    (hne : ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt Lj e (sg w) y)
    {P : Type} {X : P → Type} (pl : P → Pl E) (s : (Σ b, X b) → T)
    (z : ∀ b, X b → MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) (pl b)))
    (D : P → ℕ) (F : Finset P) (Q : MvPolynomial (Σ b, X b) (Ol p))
    (hloc : ∀ b x, pl b ∉ S₀ ∧ LocOp a (pl b) (z b x) (s ⟨b, x⟩)) (hF : ∀ b ∉ F, D b ≤ 1) (hsp : ∀ b, cP (pl b) ≠ pl b)
    (hD : ∀ b e (n : ℕ) (y : Fin n → (sg (pl b)).Y), IsLocalUnitaryEmbedding (pl b) e → (∀ k, IsoAt Lj e (sg (pl b)) (y k)) →
      LinearIndependent ℂ y → n ≤ D b)
    (hQ : ∀ c : (Σ b, X b) → ℂ, (∀ b, ∃ e y, IsLocalUnitaryEmbedding (pl b) e ∧ y ≠ 0 ∧ IsoAt Lj e (sg (pl b)) y ∧
        ∀ x, (sg (pl b)).π.asAlgebraHom (zC ι (z b x)) y = c ⟨b, x⟩ • y) → MvPolynomial.eval₂ (toC ι) c Q = 0) :
    ∃ n : ℕ, (p : T) ^ n * MvPolynomial.aeval s Q ^ (1 + ∑ b ∈ F, (D b - 1)) ∈ Ideal.span {t : T | ∃ w z, w ∉ S₀ ∧
      LocOp a w z t ∧ ∀ e y, IsLocalUnitaryEmbedding w e → IsoAt Lj e (sg w) y → (sg w).π.asAlgebraHom (zC ι z) y = 0} := by
  have hE : ∀ b, ∃ e, IsLocalUnitaryEmbedding (pl b) e := fun b => (hU _ (pl b) (hsp b)).exists
  choose e he using hE
  have huniq : ∀ b e', IsLocalUnitaryEmbedding (pl b) e' → e' = e b := fun b e' h => (hU _ (pl b) (hsp b)).unique h (he b)
  let V : ∀ b, Submodule ℂ (sg (pl b)).Y := fun b => SplitPlaceIsotypicVectors.isotypicVectorsAt Lj (e b) (sg (pl b))
  have hfin : ∀ b, FiniteDimensional ℂ (V b) ∧ Module.finrank ℂ (V b) ≤ D b := fun b =>
    DimensionBoundAlgebraImage.fin_of (D b) fun n y hy => hD b (e b) n (fun k => (y k : (sg (pl b)).Y)) (he b) (fun k => (y k).2)
      (hy.map' (V b).subtype (Submodule.ker_subtype _))
  have hS : ∀ b x, pl b ∉ S₀ ∧ cP (pl b) ∉ S₀ := fun b x => ⟨(hloc b x).1, fun h => (hloc b x).1 ((hcj _).1 h)⟩
  have hop : ∀ b x, a.op (s ⟨b, x⟩) - MonoidAlgebra.mapDomain (e b) (z b x) ∈ (unitaryLevelAwayFrom (Ol p) S₀ J).ideal := fun b x => by
    obtain ⟨_, j', hj', h⟩ := (hloc b x).2
    rw [← huniq b j' hj']; exact h
  have hmem : ∀ b x (y : (sg (pl b)).Y), y ∈ V b ↔
      y ∈ MonoidAlgebraImageCommute.fx (sg (pl b)).π ((unitaryProductLevel₂ fun v => if v ∈ S₀ then ⊤ else J v).comap (e b)) :=
    fun b x y => SplitPlaceIsotypicVectors.iso_iff (he b) (hS b x).1 (hS b x).2 Lj hLK hχ (sg (pl b)) y
  have himg : ∀ b x, MonoidAlgebraImageCommute.img (unitaryLocalComponent (pl b)) (toC ι) (MonoidAlgebra.mapDomain (e b) (z b x)) = zC ι (z b x) :=
    fun b x => by rw [DimensionBoundAlgebraImage.img_mapDomain_eq_mapRingHom _ _ (he b).self, ComplexBaseChangeFlat.complexTransport_eq_mapRingHom]
  have hinv : ∀ b x (y : (sg (pl b)).Y), y ∈ V b → (sg (pl b)).π.asAlgebraHom (zC ι (z b x)) y ∈ V b := fun b x y hy => by
    rw [hmem b x] at hy ⊢
    rw [← himg b x]
    exact MonoidAlgebraImageCommute.inv _ (e b) (unitaryLocalComponent (pl b)) (toC ι) _ (fun g hg => SplitPlaceIsotypicVectors.hK (he b) g hg) (he b).self
      (MonoidAlgebraImageCommute.hecke_of (a.mem _) (hop b x)) hy
  let o : ∀ b, X b → Module.End ℂ (V b) := fun b x => ((sg (pl b)).π.asAlgebraHom (zC ι (z b x))).restrict (hinv b x)
  have hcomm : ∀ b x x', o b x * o b x' = o b x' * o b x := fun b x x' => by
    refine LinearMap.ext fun y => Subtype.ext ?_
    have hy := (hmem b x y.1).1 y.2
    have h2 := MonoidAlgebraImageCommute.comm _ (e b) (unitaryLocalComponent (pl b)) (toC ι) (sg (pl b)).π (fun g hg => SplitPlaceIsotypicVectors.hK (he b) g hg)
      (MonoidAlgebraImageCommute.comm_of a (hop b x) (hop b x')) hy
    rw [himg, himg] at h2
    exact h2
  have hA : ∀ b, ∃ Φ : MvPolynomial (X b) ℂ →ₐ[ℂ] Module.End ℂ (V b), ∀ t, Φ t = ArithmeticGroupCohomology.polyOp (o b) t :=
    fun b => ArithmeticGroupCohomology.PolynomialOperatorMap₂.exists_algHom (S := ℂ) (o b) (hcomm b)
  choose A hA using hA
  have hAX : ∀ b x, A b (MvPolynomial.X x) = o b x := fun b x => by rw [hA, ArithmeticGroupCohomology.PolynomialOperatorMap₂.polyOp_X]
  have : ∀ b, FiniteDimensional ℂ (V b) := fun b => (hfin b).1
  have key := hN ℂ P X (fun b => V b) A D F (MvPolynomial.map (toC ι) Q) (fun b => (hfin b).2) hF (by
    intro c hc
    rw [MvPolynomial.eval_map]
    apply hQ c
    intro b
    obtain ⟨y, hy0, hyc⟩ := hc b
    refine ⟨e b, y, he b, fun h => hy0 (Subtype.ext h), y.2, fun x => ?_⟩
    have h3 := congrArg Subtype.val (hyc x)
    rw [hAX] at h3
    exact h3)
  obtain ⟨n, hn⟩ := DenominatorDescent.descentS ι (fun b => RingHom.ker (A b)) (Q ^ (1 + ∑ b ∈ F, (D b - 1)))
    (by rw [map_pow]; exact key)
  refine ⟨n, ?_⟩
  have hev : MvPolynomial.aeval s (C ((p : Ol p) ^ n) * Q ^ (1 + ∑ b ∈ F, (D b - 1))) =
      (p : T) ^ n * MvPolynomial.aeval s Q ^ (1 + ∑ b ∈ F, (D b - 1)) := by
    rw [map_mul, aeval_C, map_pow, map_pow, map_natCast]
  rw [← hev]
  have memG : ∀ b (R : MvPolynomial (X b) (Ol p)), MvPolynomial.map (toC ι) R ∈ RingHom.ker (A b) →
      MvPolynomial.aeval (s ∘ Sigma.mk b) R ∈ Ideal.span {t : T | ∃ w z, w ∉ S₀ ∧ LocOp a w z t ∧
        ∀ e y, IsLocalUnitaryEmbedding w e → IsoAt Lj e (sg w) y → (sg w).π.asAlgebraHom (zC ι z) y = 0} := by
    intro b R hR
    rcases isEmpty_or_nonempty (X b) with hX | hX
    · obtain ⟨y, hy0, hy⟩ := hne (pl b) (e b) (hsp b) (he b)
      have hR0 : R = 0 := by
        rw [CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty R] at hR ⊢
        rw [MvPolynomial.map_C, RingHom.mem_ker] at hR
        have h4 : A b (C (toC ι (coeff 0 R))) = algebraMap ℂ _ (toC ι (coeff 0 R)) := (A b).commutes _
        rw [hR] at h4
        have h5 := congrArg (fun f : Module.End ℂ (V b) => ((f ⟨y, hy⟩ : V b) : (sg (pl b)).Y)) h4
        simp only [LinearMap.zero_apply, Module.algebraMap_end_apply, Submodule.coe_zero, Submodule.coe_smul] at h5
        rcases (smul_eq_zero.1 h5.symm) with h6 | h6
        · have h7 : coeff 0 R = 0 := ComplexBaseChangeFlat.toComplex_injective₂ ι (h6.trans (map_zero _).symm)
          rw [h7, C_0]
        · exact absurd h6 hy0
      rw [hR0, map_zero]
      exact Ideal.zero_mem _
    · have hX' : ∀ x (y : V b), (sg (pl b)).π.asAlgebraHom (MonoidAlgebra.mapRingHom _ (toC ι) (z b x)) y =
          (((A b).toRingHom.comp (MvPolynomial.map (toC ι)) (MvPolynomial.X x)) y : (sg (pl b)).Y) := by
        intro x y
        rw [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hAX, ← ComplexBaseChangeFlat.complexTransport_eq_mapRingHom]
        rfl
      have hC' : ∀ c (y : V b), (((A b).toRingHom.comp (MvPolynomial.map (toC ι)) (C c)) y : (sg (pl b)).Y) =
          toC ι c • (y : (sg (pl b)).Y) := by
        intro c y
        rw [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have h4 : A b (C (toC ι c)) = algebraMap ℂ _ (toC ι c) := (A b).commutes _
        rw [h4, Module.algebraMap_end_apply, Submodule.coe_smul]
      obtain ⟨z', hz1, hz2⟩ := ModelPolynomialCalculus.poly a (e b) (toC ι) (sg (pl b)).π (V b) (fun x => s ⟨b, x⟩) (z b)
        ((A b).toRingHom.comp (MvPolynomial.map (toC ι))) (hop b) hX' hC' R
      refine Ideal.subset_span ⟨pl b, z', (hloc b hX.some).1, ⟨hsp b, e b, he b, hz1⟩, ?_⟩
      intro e' y he' hy
      rw [huniq b e' he'] at hy
      have h8 := hz2 ⟨y, hy⟩
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.mem_ker.1 hR] at h8
      rw [ComplexBaseChangeFlat.complexTransport_eq_mapRingHom, h8]
      rfl
  have hle : (⨆ b, ((RingHom.ker (A b)).comap (MvPolynomial.map (toC ι))).map
      (rename (Sigma.mk b) : MvPolynomial (X b) (Ol p) →ₐ[Ol p] MvPolynomial (Σ b, X b) (Ol p))) ≤
      (Ideal.span {t : T | ∃ w z, w ∉ S₀ ∧ LocOp a w z t ∧
        ∀ e y, IsLocalUnitaryEmbedding w e → IsoAt Lj e (sg w) y → (sg w).π.asAlgebraHom (zC ι z) y = 0}).comap (MvPolynomial.aeval s) := by
    refine iSup_le fun b => ?_
    rw [Ideal.map_le_iff_le_comap]
    intro R hR
    rw [Ideal.mem_comap, Ideal.mem_comap, aeval_rename]
    exact memG b R hR
  exact SetLike.le_def.1 hle hn
end SplitPlaceFixedVectors
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open IwahoriModel (Rank)
noncomputable section
namespace AutomorphicCohomology
theorem nilQ_holds : JointEigenvalueNilpotence := CommutingOperatorsNilpotent.nilQ_of_eigencharacter_of_chineseRemainder jointEigencharacterNilpotence_holds CommutingOperatorsNilpotent.pointIdealChineseRemainder_holds
theorem liftNOf'_holds [Rank] : CommutingOperatorsNilpotent.LiftNOf' := by
  intro hN hU hA d
  obtain ⟨N₁, hN₁⟩ := hA d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hc hq hb
  obtain ⟨bad, hbad⟩ := hN₁ E p S J₀ hc hq hb
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hℓb hsp S₀ J hS hJ ι T N _ _ _ _ a ρ g I _ l L u hg hoff hpa hfr hfi hdec
  obtain ⟨m, i, Pi, h1, h2⟩ := hbad ℓ hℓ hℓb hsp S₀ J hS hJ ι T N a ρ g I l L u hg hoff hpa hfr hfi hdec
  refine ⟨m, i, Pi, h1, ?_⟩
  intro P X pl s z D F Q hloc hF hsp' hD hQ y
  refine h2 _ (fun j => ?_) y
  exact SplitPlaceFixedVectors.core hN hU hS.cj ι a (L (i j)) (hdec.K (i j)) (hdec.off (i j)) (Pi j).loc (h1 j).2.2.2 pl s z D F Q
    hloc hF hsp' (hD j) (hQ j)
theorem liftN'_of [Rank] (hU : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) (hA : LiftAnnihilatorForm) : CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces := liftNOf'_holds nilQ_holds hU hA
end AutomorphicCohomology
end
end
