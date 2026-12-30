import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProductLevelAdmissible
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem e_loc {S₀ : Finset (Pl E)} {e : UUa E →* UUa E}
    (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) (hcj : ∀ w, cP w ∈ S₀ ↔ w ∈ S₀)
    {w : Pl E} (hw : w ∉ S₀) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (g) : e (j g) = 1 :=
  SplitPairComponents.adelicUnitary_ext₂ fun u => by
    rw [he, map_one]
    split_ifs with hu
    · have h1 : u ≠ w := fun h => hw (h ▸ hu)
      have h2 : u ≠ cP w := fun h => hw ((hcj w).1 (h ▸ hu))
      exact hj.other g u h1 h2
    · rfl

theorem spart {p : ℕ} {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E} (h : LevelShape p S₀ S J) (Λ : Type) [CommRing Λ] {e : UUa E →* UUa E}
    (he : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) (hidem : ∀ g, e (e g) = e g)
    (hcomm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryLevelAwayFrom Λ S₀ J).K (unitaryCongruenceSubgroup₂ S₀ J) e := by
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine (CongruenceLevelGeometry.mem_prod _).2 fun w => ?_
    rw [he]; split_ifs
    · exact (CongruenceLevelGeometry.mem_prod k).1 hk w
    · exact (J w).one_mem
  · intro g
    show g ∈ unitaryProductLevel₂ _ ↔ _
    rw [CongruenceLevelGeometry.mem_prod, CongruenceLevelGeometry.mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he]
    split_ifs with hw
    · simp
    · simp
  · intro γ
    rw [CongruenceLevelGeometry.mem_cong, CongruenceLevelGeometry.mem_prod]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · exact hγ w hw
      · exact (J w).one_mem
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw] at this

theorem isLevel_prodUU {p : ℕ} {S₀ S : Finset (Pl E)} {J : LocalLevelFamily E} (h : LevelShape p S₀ S J) : IntegralDuality.IsUnitaryLevel (unitaryProductLevel₂ J) :=
  ⟨fun g hg => (CongruenceLevelGeometry.mem_prod g).2 fun w => h.lev.1 w |>.2 ((CongruenceLevelGeometry.mem_prod g).1 hg w), J, h.lev, le_rfl⟩

end ProductLevelAdmissible

theorem unitaryBridgeImplication_holds [Rank] : CharZeroLiftStatements.UnitaryBridgeImplication := by
  intro hB hU hG hP E _ _ p _ S₀ S J ι T N _ _ _ _ a ρ I _ l L u hE hS hfree hfin hD
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hU E S₀ fun w => hS.cj w
  letI : Algebra (Ol p) ℂ := (toC ι).toAlgebra
  let V : I → Type := fun i => (∀ c, Fin ((l i).d c)) → ℂ
  let u' : N →ₗ[Ol p] ∀ i, V i := LinearMap.pi fun i =>
    { toFun := u i, map_add' := (u i).map_add, map_smul' := fun c v => by rw [(u i).map_smulₛₗ]; rfl }
  have hoff : ∀ i (k : (L i).K), e k.1 = 1 → (L i).χ k = 1 := fun i k hk => hD.off i k fun w hw => by
    have := he k.1 w
    rw [if_pos hw, hk, map_one] at this
    exact this.symm
  have heqv : ∀ i (γ : unitaryCongruenceSubgroup₂ S₀ J) (h : e (rationalToAdelicUnitary₂ E γ) ∈ (L i).K) v,
      u' (ρ γ v) i = (((L i).χ ⟨e (rationalToAdelicUnitary₂ E γ), h⟩)⁻¹ : ℂˣ) • matRep (l i).ρ γ.1 (u' v i) :=
    fun i γ h v => hD.eqv i γ ⟨_, h⟩ (fun w hw => by rw [he, if_pos hw]) v
  obtain ⟨a', h1, h2⟩ := hB (Ol p) T (UUq E) (UUa E) N _ I V (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryLevelAwayFrom (Ol p) S₀ J).K (unitaryCongruenceSubgroup₂ S₀ J) e _
    (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) a ρ L (fun i => matRep (l i).ρ) u'
    (ProductLevelAdmissible.spart hS (Ol p) he hidem hcomm) (hwa _ (ProductLevelAdmissible.isLevel_prodUU hS)) (CongruenceLevelGeometry.geo hG hP hU hE hS (Ol p))
    (ComplexBaseChangeFlat.flat_C ι) (ComplexBaseChangeFlat.baseChange_of_basis u' fun m b => hD.bc m b) hfree hfin hD.K hoff heqv
  refine ⟨a', fun i w z t hw hl => ?_, fun k => h2 k⟩
  obtain ⟨hcw, j, hj, hx⟩ := hl
  refine ⟨hcw, j, hj, ?_⟩
  have h3 := h1 i t (MonoidAlgebra.mapDomain j z) hx fun g hg => by
    have hg' : g ∈ (Finsupp.mapDomain j z.coeff).support := by simpa [MonoidAlgebra.mapDomain] using hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg')
    exact ProductLevelAdmissible.e_loc he (fun w => hS.cj w) hw hj x
  rw [← ComplexBaseChangeFlat.mapRingHom_mapDomain_eq_zC ι j z]
  exact h3

end AutomorphicCohomology
