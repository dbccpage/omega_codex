import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GroupCohomologyStatement
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.Vanishing
import Gln.Reciprocity.RegularWeight.Statements.MiddleDegreeVanishing.ComparisonTheorem
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo IsHecke ProdAt Reps SplitsCompletelyIn)
open _root_.IwahoriModel.VH 
open _root_.ArithmeticGroupCohomology hiding UUq UUa unitaryRationalToAdelic ix4 reindexGLFour unitaryComponent IsUnitaryLocalEmbedding UnitaryLocalEmbeddingExists unitaryProductLevel₃ siegel resSiegel
open CategoryTheory
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure UnitarySimilitudeGroupData₂ : Type 1 where
  Γ : Type
  𝒢 : Type
  [gΓ : Group Γ]
  [g𝒢 : Group 𝒢]
  ι : Γ →* 𝒢
  e : UUq F →* Γ
  ε : UUa F →* 𝒢
  e_inj : Function.Injective e
  ε_inj : Function.Injective ε
  nrm : ε.range.Normal
  sq : ∀ γ, ι (e γ) = ε (rationalToAdelicUnitary₂ F γ)
  K : ℕ → Subgroup 𝒢
  rat : ∀ n γ, ∀ k ∈ K n, ι γ * k ∈ ε.range → γ ∈ e.range
  cof : ∀ (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (m : ℕ), IsLev J → 0 < m →
    ∃ (J' : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (n : ℕ), IsLev J' ∧ 0 < n ∧ m ∣ n ∧
      unitaryProductLevel₂ J' ≤ unitaryProductLevel₂ J ∧ (∀ k ∈ unitaryProductLevel₂ J, ∀ x ∈ unitaryProductLevel₂ J', k * x * k⁻¹ ∈ unitaryProductLevel₂ J') ∧
      ((unitaryProductLevel₂ J').subgroupOf (unitaryProductLevel₂ J)).FiniteIndex ∧ (K n).comap ε ≤ unitaryProductLevel₂ J' ∧
      (∀ k ∈ unitaryProductLevel₂ J', ∀ x ∈ (K n).comap ε, k * x * k⁻¹ ∈ (K n).comap ε) ∧
      (((K n).comap ε).subgroupOf (unitaryProductLevel₂ J')).FiniteIndex
  prd : ∀ n, 0 < n → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ (w : Pl F) (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F),
    (ℓ : 𝓞 F) ∈ w.asIdeal → UnitaryLift.cP w ≠ w → IsLocalUnitaryEmbedding w j → ProdAt (ε.comp j) (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (K n)
attribute [instance] UnitarySimilitudeGroupData₂.gΓ UnitarySimilitudeGroupData₂.g𝒢
variable {F}
instance (g : UnitarySimilitudeGroupData₂ F) (n : ℕ) : MulAction g.Γ (g.𝒢 ⧸ g.K n) := MulAction.compHom _ g.ι
structure UniformisedComplexVariety (g : UnitarySimilitudeGroupData₂ F) (n : ℕ) : Type 1 where
  X : SmallScheme₂
  Xb : SmallScheme₂
  j : X ⟶ Xb
  [op : IsOpenImmersion j]
  f : Xb ⟶ Sp ℂ
  [sm : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (j ≫ f)]
  proj : IsProj f
  D : Type
  [top : TopologicalSpace D]
  [act : MulAction g.Γ D]
  cell : Nonempty (D ≃ₜ (Fin (2 * (Rank.r ^ 2 * Fintype.card (InfinitePlace F))) → ℝ))
  ori : UniformisedCohomology.Orient g.Γ D
  u : D → g.𝒢 ⧸ g.K n → UniformisedCohomology.Pts (j ≫ f)
  unif : UniformisedCohomology.Unif (j ≫ f) g.Γ D (g.𝒢 ⧸ g.K n) u
attribute [instance] UniformisedComplexVariety.op UniformisedComplexVariety.sm UniformisedComplexVariety.top UniformisedComplexVariety.act
def UniformisedComplexVariety.IsHeckeCorrespondence {g : UnitarySimilitudeGroupData₂ F} {n : ℕ} (V : UniformisedComplexVariety g n) (δ : g.𝒢) {C : SmallScheme₂} (c₁ c₂ : C ⟶ V.X) : Prop :=
  IsFinite c₁ ∧ Etale c₁ ∧ IsFinite c₂ ∧ Etale c₂ ∧ ∃ (h : c₂ ≫ V.j ≫ V.f = c₁ ≫ V.j ≫ V.f) (S' : Type)
    (_ : MulAction g.Γ S') (m : g.𝒢 → S') (π₁ π₂ : S' →[g.Γ] (g.𝒢 ⧸ g.K n)) (u' : V.D → S' → UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)),
    Function.Surjective m ∧ (∀ x x', m x = m x' ↔ x⁻¹ * x' ∈ g.K n ∧ δ⁻¹ * (x⁻¹ * x') * δ ∈ g.K n) ∧
    (∀ x, π₁ (m x) = (x * δ : g.𝒢)) ∧ (∀ x, π₂ (m x) = (x : g.𝒢)) ∧ UniformisedCohomology.Unif (c₁ ≫ V.j ≫ V.f) g.Γ V.D S' u' ∧
    (∀ x s, (u' x s).map c₁ rfl = V.u x (π₁ s)) ∧ ∀ x s, (u' x s).map c₂ h = V.u x (π₂ s)
def Pack : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  (1 < Rank.r ∨ 1 < Fintype.card (InfinitePlace F)) → ∃ g : UnitarySimilitudeGroupData₂ F,
  ∀ (p : ℕ) [Fact p.Prime], ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n → ∃ (V : UniformisedComplexVariety g n) (bad : Finset ℕ),
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (ι : Type) [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F), Reps ℓ w →
  (∀ v, IsLocalUnitaryEmbedding (w v) (j v)) →
  ∃ (O K : Type) (_ : CommRing O) (_ : Field K) (_ : Algebra O K) (_ : Trait O K)
    (A : SmoothAmbientOverTrait O K (Rank.r ^ 2 * Fintype.card (InfinitePlace F))) (G : ∀ v, Geo A (w v)) (σ : K →+* ℂ) (b' : V.X ⟶ A.Xe)
    (c : ∀ v i, CorrespondenceBaseChange₂ ((G v).T i).d₁ ((G v).T i).d₂ b'), IsPullback b' (V.j ≫ V.f) A.fe (specMapOfRingHom₂ σ) ∧
    IsUnit (p : O) ∧ Stab G ∧ (∀ b : ℤ, Function.Injective (puL (ZMod p) A.i b)) ∧
    (∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ A.Xs) [IsClosedImmersion i], Set.range i = ⋃ v, (G v).Y →
      ∀ b : ℤ, b < (Rank.r ^ 2 * Fintype.card (InfinitePlace F) : ℕ) → Function.Injective (puL (ZMod p) i b)) ∧
    (∀ v i, (c v i).c₁ ≫ V.j ≫ V.f = (c v i).c₂ ≫ V.j ≫ V.f) ∧
    ∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IsUniformiserDiagonal (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (c v i).c₁ (c v i).c₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (ActPush HeckeCoefficientChange HeckeActionOnGroupCohomology HsLevel ProdAt SimKer SumFib)
open _root_.IwahoriModel.VH 
open _root_.ArithmeticGroupCohomology hiding UUq UUa unitaryRationalToAdelic ix4 reindexGLFour unitaryComponent IsUnitaryLocalEmbedding UnitaryLocalEmbeddingExists unitaryProductLevel₃ siegel resSiegel
open CategoryTheory
def UnitaryLevelProduct : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F],
  (∀ w : Pl F, UnitarySimilitudeShimura.KOs w (2 * Rank.r) = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ∧
  (∀ (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (w : Pl F) (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F),
    J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) → J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)) → UnitaryLift.cP w ≠ w → IsLocalUnitaryEmbedding w j →
    ProdAt j (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (unitaryProductLevel₂ J)) ∧
  ∀ (w w' : Pl F) (j : GL (Fin (2 * Rank.r)) (Fv F w) →* UUa F) (j' : GL (Fin (2 * Rank.r)) (Fv F w') →* UUa F), IsLocalUnitaryEmbedding w j → IsLocalUnitaryEmbedding w' j' →
    w' ≠ w → w' ≠ UnitaryLift.cP w → ∀ a b, Commute (j a) (j' b)
def OrbFin : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (i : ℕ) (δ : GL (Fin (2 * Rank.r)) (Fv E w)), IsUniformiserDiagonal w i δ →
  (MulAction.orbit (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w (2 * Rank.r))).Finite
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite
open _root_.MiddleDegreeVanishing (ProdAt)
open _root_.IwahoriModel.VH 
open _root_.ArithmeticGroupCohomology hiding UUq UUa unitaryRationalToAdelic ix4 reindexGLFour unitaryComponent IsUnitaryLocalEmbedding UnitaryLocalEmbeddingExists unitaryProductLevel₃ siegel resSiegel
open CategoryTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mat_inv {A : Type} [CommRing A] [StarRing A] (a : UnitaryLift.EvenUnitaryGroup Rank.r A) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    UnitaryLift.mat a⁻¹ i j = star (UnitaryLift.mat a j.swap i.swap) := by
  have h : UnitaryLift.mat a * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := a.2
  have e : UnitaryLift.mat a⁻¹ = UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ * UnitaryLift.EvenFormMatrix Rank.r A := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    show UnitaryLift.mat a * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem cmp_apply (u : Pl E) (g : UUa E) (a b : Fin (2 * Rank.r)) :
    (unitaryLocalComponent u g).val a b = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g (ix4.symm a) (ix4.symm b)) := rfl

def tau (a : Fin (2 * Rank.r)) : Fin (2 * Rank.r) := ix4 (ix4.symm a).swap

theorem tau_inj : Function.Injective tau := fun a b h => by
  have := congrArg Sum.swap (ix4.injective h)
  simpa using this

theorem cmp_conj {w u : Pl E} (h : UnitaryLift.cP w = u) (g : UUa E) (a b : Fin (2 * Rank.r)) :
    (unitaryLocalComponent u g).val a b = UnitaryLift.cL h ((unitaryLocalComponent w g⁻¹).val (tau b) (tau a)) := by
  have e := mat_inv g⁻¹ (ix4.symm a) (ix4.symm b)
  rw [inv_inv] at e
  rw [cmp_apply, cmp_apply, e]
  simp only [tau, Equiv.symm_apply_apply]
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _

theorem comp_one {w : Pl E} {g : UUa E} (h : unitaryLocalComponent w g = 1) : unitaryLocalComponent (UnitaryLift.cP w) g = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [cmp_conj rfl, map_inv, h, inv_one]
  by_cases e : a = b
  · subst e; simp
  · have : tau b ≠ tau a := fun x => e (tau_inj x).symm
    simp [one_apply, this, e]

theorem comp_int {w : Pl E} {g : UUa E} (h : unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent (UnitaryLift.cP w) g ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup] at *
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [cmp_conj rfl, UnitaryLift.norm_cL, map_inv]; exact h.2 _ _
  · rw [← map_inv, cmp_conj rfl, UnitaryLift.norm_cL, inv_inv]; exact h.1 _ _

theorem cmp_ext {x y : UUa E} (h : ∀ u, unitaryLocalComponent u x = unitaryLocalComponent u y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => by
    have := congrArg (fun g : GL (Fin (2 * Rank.r)) (Fv E u) => g.val (ix4 i) (ix4 j)) (h u)
    simpa [cmp_apply] using this))

theorem comm_of {x y : UUa E} (h : ∀ u, Commute (unitaryLocalComponent u x) (unitaryLocalComponent u y)) : Commute x y :=
  cmp_ext fun u => by rw [map_mul, map_mul]; exact h u

theorem prod_at (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) (w : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))) (hj : IsLocalUnitaryEmbedding w j) :
    MiddleDegreeVanishing.ProdAt j (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (unitaryProductLevel₂ J) := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
  have mem : ∀ g, g ∈ unitaryProductLevel₂ J ↔ ∀ u, unitaryLocalComponent u g ∈ J u := fun g => by simp [unitaryProductLevel₂, Subgroup.mem_iInf]
  refine ⟨fun h => ⟨fun hm => ?_, fun hm => ?_⟩, fun x hx => ?_⟩
  · have := (mem _).1 hm w
    rwa [hj.self, h1] at this
  · refine (mem _).2 fun u => ?_
    by_cases e : u = w
    · rw [e, hj.self, h1]; exact hm
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', h2]; exact comp_int (by rwa [hj.self])
    · rw [hj.other h u e e']; exact one_mem _
  · have hw : unitaryLocalComponent w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
      have := (mem x).1 hx w
      rwa [h1] at this
    refine ⟨_, hw, fun h => comm_of fun u => ?_⟩
    have y1 : unitaryLocalComponent w (x * (j (unitaryLocalComponent w x))⁻¹) = 1 := by simp [hj.self]
    by_cases e : u = w
    · rw [e, y1]; exact Commute.one_left _
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', comp_one y1]; exact Commute.one_left _
    · rw [hj.other h u e e']; exact Commute.one_right _

theorem comm_loc (w w' : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E) (j' : GL (Fin (2 * Rank.r)) (Fv E w') →* UUa E)
    (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w' j') (h1 : w' ≠ w) (h2 : w' ≠ UnitaryLift.cP w) (a b) :
    Commute (j a) (j' b) := comm_of fun u => by
  by_cases e : u ≠ w ∧ u ≠ UnitaryLift.cP w
  · rw [hj.other a u e.1 e.2]; exact Commute.one_left _
  by_cases e' : u ≠ w' ∧ u ≠ UnitaryLift.cP w'
  · rw [hj'.other b u e'.1 e'.2]; exact Commute.one_right _
  exfalso
  have e1 : u = w ∨ u = UnitaryLift.cP w := by tauto
  have e2 : u = w' ∨ u = UnitaryLift.cP w' := by tauto
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact h1 (e2.symm.trans e1)
  · exact h2 (by rw [← e1, e2, UnitaryLift.conjPlace_conjPlace₆])
  · exact h2 (e2.symm.trans e1)
  · have := congrArg UnitaryLift.cP (e2.symm.trans e1)
    rw [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this
    exact h1 this

theorem orb_fin {E : Type} [Field E] [NumberField E] (w : Pl E) (δ : GL (Fin (2 * Rank.r)) (Fv E w)) :
    (MulAction.orbit (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w (2 * Rank.r))).Finite := by
  have ho : IsOpen (UnitarySimilitudeShimura.KOs w (2 * Rank.r) : Set (GL (Fin (2 * Rank.r)) (Fv E w))) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (UnitarySimilitudeShimura.KOs w (2 * Rank.r) : Set (GL (Fin (2 * Rank.r)) (Fv E w))) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
  have : DiscreteTopology (GL (Fin (2 * Rank.r)) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w (2 * Rank.r)) := QuotientGroup.discreteTopology ho
  have : CompactSpace (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) := isCompact_iff_compactSpace.1 hc
  have hk : IsCompact (MulAction.orbit (UnitarySimilitudeShimura.KOs w (2 * Rank.r)) (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w (2 * Rank.r))) := by
    refine isCompact_range ?_
    show Continuous fun k : UnitarySimilitudeShimura.KOs w (2 * Rank.r) => ((k.1 * δ : GL (Fin (2 * Rank.r)) (Fv E w)) : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ UnitarySimilitudeShimura.KOs w (2 * Rank.r))
    exact continuous_quotient_mk'.comp (continuous_subtype_val.mul continuous_const)
  exact hk.finite_of_discrete

end IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite

theorem IwahoriModel.unitaryLevelProduct_holds : IwahoriModel.UnitaryLevelProduct := fun _ _ _ _ => ⟨fun _ => UnitarySimilitudeShimura.LocalHeckeLift.kos_eq,
  fun J w j h1 h2 _ hj => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.prod_at J w j h1 h2 hj,
  fun w w' j j' hj hj' h1 h2 a b => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.comm_loc w w' j j' hj hj' h1 h2 a b⟩

theorem IwahoriModel.orbFin : IwahoriModel.OrbFin := fun _ _ _ w _ δ _ => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.orb_fin w δ

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory groupCohomology ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps MiddleDegreeVanishing MiddleDegreeVanishing.FunctionModuleTranslation MiddleDegreeVanishing.CosetTrivialization
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IwahoriModel
namespace FiniteProjectiveSwap
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
def FinProj (S V : Type) [CommRing S] [AddCommGroup V] [Module S V] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → V →ₗ[S] S) (e : J → V), ∀ v, ∑ j, c j v • e j = v
theorem finProj_self : FinProj S S :=
  ⟨Unit, inferInstance, fun _ => LinearMap.id, fun _ => 1, fun v => by simp⟩
theorem finProj_retract {V W : Type} [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (p : V →ₗ[S] W)
    (i : W →ₗ[S] V) (h : ∀ w, p (i w) = w) (hV : FinProj S V) : FinProj S W := by
  obtain ⟨J, _, c, e, hs⟩ := hV
  refine ⟨J, inferInstance, fun j => c j ∘ₗ i, fun j => p (e j), fun w => ?_⟩
  have h1 := congrArg p (hs (i w))
  rw [h w, map_sum] at h1
  simpa using h1
theorem finProj_pi {Δ V : Type} [Finite Δ] [AddCommGroup V] [Module S V] (hV : FinProj S V) :
    FinProj S (Δ → V) := by
  classical
  obtain ⟨J, _, c, e, hs⟩ := hV
  have := Fintype.ofFinite Δ
  refine ⟨Δ × J, inferInstance, fun x => c x.2 ∘ₗ LinearMap.proj x.1, fun x => Pi.single x.1 (e x.2), fun f => ?_⟩
  rw [Fintype.sum_prod_type]
  funext d
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
    smul_zero]
  rw [Finset.sum_eq_single d]
  · simpa using hs (f d)
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
theorem fn_sum_val {L : Level S 𝒢} {a : L.Act T} {V J : Type} [AddCommGroup V] [Module S V] (s : Finset J)
    (c : J → Fn a V) (g : 𝒢) : Fn.val (∑ j ∈ s, c j) g = ∑ j ∈ s, Fn.val (c j) g := by
  classical induction s using Finset.induction with
  | empty => rfl
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    rfl
theorem kill_fn {L : Level S 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (V : Type) [AddCommGroup V] [Module S V]
    (hV : FinProj S V) (t : T) (b : ℕ) (hk : ∀ x : coh a S ι b, t • x = 0)
    (x : groupCohomology (coef a V ι) b) : t • x = 0 := by
  obtain ⟨J, _, c₀, e₀, hs⟩ := hV
  let c := fun i => fnMap a ι (c₀ i)
  let e := fun i => fnMap a ι (LinearMap.toSpanSingleton S V (e₀ i))
  let u := fun i => fnMap a ι (LinearMap.toSpanSingleton S V (e₀ i) ∘ₗ c₀ i)
  let d : EquivariantRepMap (MonoidHom.id Γ) (coef a V ι) (coef a V ι) := ⟨LinearMap.id, fun _ _ => rfl⟩
  have h1 := coh_sum Finset.univ d u (fun f => Fn.ext (a := a) fun g => by
    rw [fn_sum_val]
    exact (hs _).symm) b x
  rw [coh_id d (fun _ => rfl) (fun _ => rfl)] at h1
  rw [h1, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← coh_comp (c i) (e i) (u i) (fun _ => rfl) (fun _ => rfl), ← map_smul, hk, map_zero]
section
variable {K' K : Subgroup 𝒢} {Δ : Type} [Group Δ] [Finite Δ] {a' : (Level.triv S K').Act T} {π : K →* Δ}
variable (D : Datum a' π) (ι : Γ →* 𝒢) {t : T} {n : ℕ}
theorem finProj_shift (N : Rep S Δ) (hN : FinProj S (coind1 N).V) : FinProj S (shift N).V := by
  let R := LinearMap.range (toCo N).l
  let w : (coind1 N).V →ₗ[S] (coind1 N).V := LinearMap.id - (toCo N).l ∘ₗ projOne N
  have h0 : ∀ x, projOne N ((toCo N).l x) = x := fun x => by
    show N.ρ 1 x = x
    simp
  have hw : R ≤ LinearMap.ker w := by
    rintro _ ⟨x, rfl⟩
    show (toCo N).l x - (toCo N).l (projOne N ((toCo N).l x)) = 0
    rw [h0, sub_self]
  refine finProj_retract (W := (coind1 N).V ⧸ R) R.mkQ (R.liftQ w hw) (fun q => ?_) hN
  obtain ⟨y, rfl⟩ := R.mkQ_surjective q
  show R.mkQ (w y) = R.mkQ y
  show R.mkQ (y - (toCo N).l (projOne N y)) = R.mkQ y
  rw [map_sub, sub_eq_self]
  exact (Submodule.Quotient.mk_eq_zero R).2 ⟨_, rfl⟩
theorem coh_zero_inj {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Injective φ.l) :
    Function.Injective (φ.coh 0) := fun x y e => cohomologyZeroIncl_injective A (h (by rw [← cohomologyZeroIncl_coh, ← cohomologyZeroIncl_coh, e]))
theorem kill_coind (hk : ∀ b < n, ∀ x : coh a' S ι b, t • x = 0) (N : Rep S Δ) (hN : FinProj S N.V) {b : ℕ}
    (hb : b < n) (x : groupCohomology (equivariantFunctionRep D ι (coind1 N)) b) : t • x = 0 :=
  coh_inj _ (evalOne_bij D ι N) b _ (by rw [map_smul]; exact kill_fn a' ι N.V hN t b (hk b hb) _)
theorem kill_all (hk : ∀ b < n, ∀ x : coh a' S ι b, t • x = 0) (b : ℕ) : b < n → ∀ (N : Rep S Δ),
    FinProj S N.V → ∀ x : groupCohomology (equivariantFunctionRep D ι N) b, t ^ (b + 1) • x = 0 := by
  induction b with
  | zero =>
    intro hb N hN x
    let E := exactM D ι (dimensionShiftShortExact N)
    refine coh_zero_inj E.i E.inj (?_ : E.i.coh 0 _ = E.i.coh 0 0)
    rw [map_zero, zero_add, pow_one, map_smul]
    exact kill_coind D ι hk N hN hb _
  | succ b ih =>
    intro hb N hN x
    let E := exactM D ι (dimensionShiftShortExact N)
    have h1 : E.i.coh (b + 1) (t • x) = 0 := by
      rw [map_smul]
      exact kill_coind D ι hk N hN hb _
    obtain ⟨y, hy⟩ := (E.ex1 b _).1 h1
    have h2 : FinProj S (shift N).V := finProj_shift N (finProj_pi (Δ := Δ) hN)
    rw [pow_succ, mul_smul, ← hy, ← map_smul, ih (by omega) (shift N) h2, map_zero]
include D in
theorem descent (a : (Level.triv S K).Act T) (hop : ∀ s, a.op s = a'.op s) (hk : KillsBelow a' S ι t n) :
    KillsBelow a S ι (t ^ n) n := fun b hb x => by
  refine coh_inj _ (toTriv_bij D ι a hop) b _ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ n from hb)
  have h0 : FinProj S (Rep.trivial S Δ S).V := finProj_self
  rw [map_smul, add_comm, pow_add, mul_smul, kill_all D ι hk b hb _ h0, smul_zero]
end
end FiniteProjectiveSwap
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory groupCohomology ArithmeticGroupCohomology MiddleDegreeVanishing MiddleDegreeVanishing.CoefficientCoordinatePolynomial
noncomputable section
namespace IwahoriModel
namespace FiniteProjectiveSwap
section
variable {S T T' Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group Γ]
  [Group 𝒢] {K : Subgroup 𝒢}
def swapFn (a : (Level.triv S K).Act T) (a' : (Level.triv S K).Act T') : Fn a' S →+ Fn a S where
  toFun f := ⟨f.val, f.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
variable {a : (Level.triv S K).Act T} {a' : (Level.triv S K).Act T'}
theorem swap_op {t : T} {t' : T'} (h : a'.op t' - a.op t ∈ (Level.triv S K).ideal) (f : Fn a' S) :
    swapFn a a' (t' • f) = t • swapFn a a' f := Fn.ext fun g => by
  show transl S (a'.op t') f.val g = transl S (a.op t) f.val g
  rw [Level.Act.congr S h (show f.val ∈ (Level.triv S K).sub S from f.2)]
theorem swap_poly {I : Type} {t : I → T} {t' : I → T'} (h : ∀ i, a'.op (t' i) - a.op (t i) ∈ (Level.triv S K).ideal)
    (Q : MvPolynomial I ℤ) : ∀ f : Fn a' S, swapFn a a' (MvPolynomial.aeval t' Q • f) =
      MvPolynomial.aeval t Q • swapFn a a' f := by
  induction Q using MvPolynomial.induction_on with
  | C n =>
    intro f
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  | add p q hp hq =>
    intro f
    simp only [map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    intro f
    simp only [map_mul, MvPolynomial.aeval_X, mul_smul, hp, swap_op (h i)]
end
end FiniteProjectiveSwap
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open MonoidAlgebra
open scoped Classical
noncomputable section
namespace IwahoriModel
open _root_.IwahoriModel.VH 
open _root_.ArithmeticGroupCohomology hiding UUq UUa unitaryRationalToAdelic ix4 reindexGLFour unitaryComponent IsUnitaryLocalEmbedding UnitaryLocalEmbeddingExists unitaryProductLevel₃ siegel resSiegel
open CategoryTheory
namespace DoubleCosetOrbits
open _root_.MiddleDegreeVanishing.HeckeGeneratorAction (act_of_comm push_ideal push_mem)
open _root_.MiddleDegreeVanishing.QuotientMapOrbitPush (dbl_eq cosetRepresentativeSum₂ dsum_commutator_mem_ideal cosetRepresentativeSum_mem_hecke orbit_stable push_comm)
open UnitarySimilitudeShimura UnitarySimilitudeShimura.LocalHeckeLift
section loc
variable {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} {i i' : ℕ}

theorem mem_Tset_of_isUniformiserDiagonal {δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E w)} (h : IsUniformiserDiagonal w i δ) : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i := by
  obtain ⟨ϖ, h1, h2⟩ := h
  refine ⟨1, (mem_kos _).1 (one_mem _), 1, (mem_kos _).1 (one_mem _), ϖ, h1, ?_⟩
  simp [h2]

theorem orbit_eq {δ : GLw w (2 * Rank.r)} (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) :
    MulAction.orbit (KOs w (2 * Rank.r)) (δ : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)) = {x | x.out ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w (2 * Rank.r)) (k.1 * δ)
    have e0 : (k • (δ : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))) = ((k.1 * δ : GLw w (2 * Rank.r)) : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)) := rfl
    show (k • (δ : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))).out ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i
    rw [e0, e]
    exact mul_mem_Tset_right hc (mul_mem_Tset_left k.2 h)
  · intro hx
    obtain ⟨u, hu, v, hv, e⟩ := exists_eq_mul_mul_of_mem_Tset hx h
    refine ⟨⟨u, hu⟩, ?_⟩
    show ((u * δ : GLw w (2 * Rank.r)) : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)) = x
    rw [← QuotientGroup.out_eq' x, e]
    exact (QuotientGroup.mk_mul_of_mem _ hv).symm

theorem orbit_fin {δ : GLw w (2 * Rank.r)} (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) :
    (MulAction.orbit (KOs w (2 * Rank.r)) (δ : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))).Finite := by
  rw [orbit_eq h]
  exact (heckeFunction_heckeIndicator (w := w) (N := 2 * Rank.r) i).2.subset fun x hx => by simp [HeckeIndicator₂, Set.indicator, show x.out ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i from hx]

theorem Tj_eq_indicator {δ : GLw w (2 * Rank.r)} (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) (hf : (MulAction.orbit (KOs w (2 * Rank.r)) (δ : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))).Finite)
    (g : GLw w (2 * Rank.r)) : HeckeIndicator₂ w (2 * Rank.r) i g = if (g : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)) ∈ hf.toFinset then 1 else 0 := by
  have e : (g : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)) ∈ hf.toFinset ↔ g ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i := by
    rw [Set.Finite.mem_toFinset, orbit_eq h]
    obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w (2 * Rank.r)) g
    show (g : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r)).out ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i ↔ _
    rw [e]
    exact ⟨fun h => by simpa using mul_mem_Tset_right (inv_mem hc) h, fun h => mul_mem_Tset_right hc h⟩
  by_cases hg : g ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i
  · simp [HeckeIndicator₂, hg, e]
  · simp [HeckeIndicator₂, hg, e]

theorem loc_comm (S : Type) [CommRing S] {δ δ' : GLw w (2 * Rank.r)} (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) (h' : δ' ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i') :
    cosetRepresentativeSum₂ S (orbit_fin h).toFinset * cosetRepresentativeSum₂ S (orbit_fin h').toFinset -
      cosetRepresentativeSum₂ S (orbit_fin h').toFinset * cosetRepresentativeSum₂ S (orbit_fin h).toFinset ∈ (Level.triv S (KOs w (2 * Rank.r))).ideal :=
  dsum_commutator_mem_ideal (heckeFunction_heckeIndicator i) (heckeFunction_heckeIndicator i') (Tj_eq_indicator h _) (Tj_eq_indicator h' _) (conv_comm (heckeFunction_heckeIndicator i) (heckeFunction_heckeIndicator i'))

theorem dbl_congr (S : Type) [CommRing S] {G : Type} [Group G] (j : GLw w (2 * Rank.r) →* G) {δ δ' : GLw w (2 * Rank.r)}
    (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) (h' : δ' ∈ HeckeDoubleCoset₂ w (2 * Rank.r) i) : dbl S j (KOs w (2 * Rank.r)) δ = dbl S j (KOs w (2 * Rank.r)) δ' := by
  unfold dbl
  rw [orbit_eq h, orbit_eq h']
end loc

section prod
variable {E ι : Type} [Field E] [NumberField E] [DecidableEq ι] (w : ι → AdelicSymplecticBasics.Pl E)

abbrev LocalGLProduct : Type := ∀ v, GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))
abbrev MaximalCompactProduct : Subgroup (LocalGLProduct w) := Subgroup.pi Set.univ fun v => KOs (w v) (2 * Rank.r)
abbrev jProd (v : ι) : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v)) →* LocalGLProduct w :=
  MonoidHom.mulSingle (fun v => GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))) v

theorem jProd_mem (v : ι) : ∀ k ∈ KOs (w v) (2 * Rank.r), jProd w v k ∈ MaximalCompactProduct w := fun k hk u _ => by
  by_cases e : u = v
  · subst e
    simpa using hk
  · simp [Pi.mulSingle_eq_of_ne e, one_mem]

theorem jProd_comm (v : ι) : ∀ x ∈ MaximalCompactProduct w, ∃ k ∈ KOs (w v) (2 * Rank.r), ∀ h, Commute (x * (jProd w v k)⁻¹) (jProd w v h) := by
  intro x hx
  refine ⟨x v, hx v trivial, fun h => ?_⟩
  funext u
  by_cases e : u = v
  · subst e
    simp [Commute.eq]
  · simp [Commute.eq, Pi.mulSingle_eq_of_ne e]

theorem jProd_commute {v v' : ι} (e : v ≠ v') (a : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))) (b : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v'))) :
    Commute (jProd w v a) (jProd w v' b) := by
  funext u
  by_cases h : u = v
  · subst h
    simp [Pi.mulSingle_eq_of_ne e]
  · simp [Pi.mulSingle_eq_of_ne h]

variable (S : Type) [CommRing S] {w}

theorem dbl_mem {v : ι} {i : ℕ} {δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))} (h : IsUniformiserDiagonal (w v) i δ) :
    dbl S (jProd w v) (KOs (w v) (2 * Rank.r)) δ ∈ (Level.triv S (MaximalCompactProduct w)).hecke := by
  rw [dbl_eq _ (orbit_fin (mem_Tset_of_isUniformiserDiagonal h))]
  exact push_mem _ (jProd_mem w v) (jProd_comm w v) (cosetRepresentativeSum_mem_hecke (orbit_stable _))

theorem dbl_comm {v v' : ι} {i i' : ℕ} {δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v))} {δ' : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv E (w v'))}
    (h : IsUniformiserDiagonal (w v) i δ) (h' : IsUniformiserDiagonal (w v') i' δ') :
    dbl S (jProd w v) (KOs (w v) (2 * Rank.r)) δ * dbl S (jProd w v') (KOs (w v') (2 * Rank.r)) δ' -
      dbl S (jProd w v') (KOs (w v') (2 * Rank.r)) δ' * dbl S (jProd w v) (KOs (w v) (2 * Rank.r)) δ ∈ (Level.triv S (MaximalCompactProduct w)).ideal := by
  rw [dbl_eq _ (orbit_fin (mem_Tset_of_isUniformiserDiagonal h)), dbl_eq _ (orbit_fin (mem_Tset_of_isUniformiserDiagonal h'))]
  by_cases e : v = v'
  · subst e
    rw [← map_mul, ← map_mul, ← map_sub]
    exact push_ideal _ (jProd_mem w v) (loc_comm S (mem_Tset_of_isUniformiserDiagonal h) (mem_Tset_of_isUniformiserDiagonal h'))
  · rw [push_comm (jProd w v) (jProd w v') (jProd_commute w e), sub_self]
    exact zero_mem _
end prod
end DoubleCosetOrbits
open DoubleCosetOrbits

theorem actLoc : ActLoc := by
  intro S _ E _ _ ι _ _ w
  let D : ι × ℕ → MonoidAlgebra S (LocalGLProduct w) := fun p =>
    if h : ∃ δ, IsUniformiserDiagonal (w p.1) p.2 δ then dbl S (jProd w p.1) (UnitarySimilitudeShimura.KOs (w p.1) (2 * Rank.r)) h.choose else 0
  have hD : ∀ p, D p ∈ (Level.triv S (MaximalCompactProduct w)).hecke := fun p => by
    by_cases h : ∃ δ, IsUniformiserDiagonal (w p.1) p.2 δ
    · simpa only [D, dif_pos h] using dbl_mem S h.choose_spec
    · simpa only [D, dif_neg h] using zero_mem _
  have hc : ∀ p q, D p * D q - D q * D p ∈ (Level.triv S (MaximalCompactProduct w)).ideal := fun p q => by
    by_cases h : ∃ δ, IsUniformiserDiagonal (w p.1) p.2 δ
    · by_cases h' : ∃ δ, IsUniformiserDiagonal (w q.1) q.2 δ
      · simpa only [D, dif_pos h, dif_pos h'] using dbl_comm S h.choose_spec h'.choose_spec
      · simp [D, dif_neg h']
    · simp [D, dif_neg h]
  obtain ⟨a, ha⟩ := MiddleDegreeVanishing.HeckeGeneratorAction.act_of_comm (MaximalCompactProduct w) D hD hc
  refine ⟨a, fun v i δ _ hδ => ?_⟩
  have h : ∃ δ, IsUniformiserDiagonal (w (v, i).1) (v, i).2 δ := ⟨δ, hδ⟩
  have e : D (v, i) = dbl S (jProd w v) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) δ := by
    simp only [D, dif_pos h]
    exact dbl_congr S _ (mem_Tset_of_isUniformiserDiagonal h.choose_spec) (mem_Tset_of_isUniformiserDiagonal hδ)
  simpa only [e] using ha (v, i)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory EtaleCohomologyTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (CorrespondenceCompactification HeckeActionOnGroupCohomology SumFib KillsBelow IsHecke ProdAt)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
open _root_.ArithmeticGroupCohomology (Level dbl)
namespace GenericCohomologyBaseChange

theorem map_genV {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (q : ℕ) (t : ℕ → R) :
    f (UnitaryVanishing.genericHeckeElement₂ q t) = UnitaryVanishing.genericHeckeElement₂ q (f ∘ t) := by
  have h : f (MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres (2 * Rank.r) q)) = MvPolynomial.aeval (f ∘ t) (UnitarySimilitudeShimura.CC.Pres (2 * Rank.r) q) :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℤ) t f.toIntAlgHom) _
  simp only [UnitaryVanishing.genericHeckeElement₂, map_mul, map_prod, map_sub, map_pow, map_natCast, map_one, h]

theorem genV_congr {R : Type} [CommRing R] (q : ℕ) {t t' : ℕ → R} (h : ∀ i ≤ 2 * Rank.r, t i = t' i) :
    UnitaryVanishing.genericHeckeElement₂ q t = UnitaryVanishing.genericHeckeElement₂ q t' := by
  have hp : UnitarySimilitudeShimura.hpoly (2 * Rank.r) q t = UnitarySimilitudeShimura.hpoly (2 * Rank.r) q t' :=
    Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.1 hi; omega)]
  unfold UnitaryVanishing.genericHeckeElement₂
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, hp]

theorem coef_zmod_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : EtaleCohomologyTheory.Coef (ZMod (p ^ k)) p k := ⟨hp, hk, ⟨RingEquiv.refl _⟩⟩

theorem step_one (hM : UnitaryVanishing.MainZ) (hD : HeckeActionOnGroupCohomology) (hS : SumFib) (hCpt : CorrespondenceCompactification) {F : Type} [Field F] [NumberField F]
    [IsCMField F] (g : UnitarySimilitudeGroupData₂ F) (n : ℕ) (V : UniformisedComplexVariety g n) (p k : ℕ) [EtaleCohomologyTheory.Coef (ZMod (p ^ k)) p k] (ℓ : ℕ) {ι : Type}
    [Fintype ι] (w : ι → Pl F) (j : ∀ v, GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F) (C : ι → ℕ → SmallScheme₂)
    (c₁ c₂ : ∀ v i, C v i ⟶ V.X)
    (hcor : ∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IsUniformiserDiagonal (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (c₁ v i) (c₂ v i))
    (N₀ : ℕ)
    (hN : ∀ b : ℤ, b < (Rank.r ^ 2 * Fintype.card (InfinitePlace F) : ℕ) → ∀ (R : Type) [CommRing R]
      (ρ : R →+* Module.End (ZMod (p ^ k)) (EtaleHypercohomology (done (ZMod (p ^ k)) V.X) b)) (t : ι → ℕ → R), (∀ v, t v 0 = 1) →
      (∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → IsHecke (ZMod (p ^ k)) (c₁ v i) (c₂ v i) b (ρ (t v i))) →
      ρ ((∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ (t v)) ^ N₀) = 0)
    (hP : ∀ v, ProdAt (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (g.K n))
    (a : (Level.triv (ZMod (p ^ k)) (g.K n)).Act (MvPolynomial (ι × ℕ) (ZMod (p ^ k))))
    (ha : ∀ v i δ, 1 ≤ i → i ≤ 2 * Rank.r → IsUniformiserDiagonal (w v) i δ → a.op (MvPolynomial.X (v, i)) -
      dbl (ZMod (p ^ k)) (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) δ ∈ (Level.triv (ZMod (p ^ k)) (g.K n)).ideal) :
    KillsBelow a (ZMod (p ^ k)) g.ι ((∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ fun i => if i = 0 then 1 else MvPolynomial.X (v, i)) ^ N₀)
      (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) := by
  have hO := fun (v : ι) (δ : GL (Fin (2 * Rank.r)) (Fv F (w v))) => IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.orb_fin (w v) δ
  obtain ⟨β, hβ⟩ := hM (ZMod (p ^ k)) p k (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) V.X V.Xb V.j V.f g.Γ V.D
    (g.𝒢 ⧸ g.K n) V.u V.proj V.cell V.ori V.unif
  intro b hb
  obtain ⟨e, -, he⟩ := hD (ZMod (p ^ k)) (MvPolynomial (ι × ℕ) (ZMod (p ^ k))) g.Γ g.𝒢 g.ι (g.K n) a b
  refine _root_.MiddleDegreeVanishing.IdealConjugateAction.smul_eq_zero_of_conj (p ^ k) e (β b).toAddEquiv (hN b (by exact_mod_cast hb) _ _ _
    (fun v => by simp) fun v i hi1 hi4 => ?_)
  simp only [if_neg (show i ≠ 0 by omega)]
  obtain ⟨δ, hδ, hf1, he1, hf2, he2, h, S', _, m, π₁, π₂, u', hm, hmm, hπ₁, hπ₂, hU, hu1, hu2⟩ := hcor v i hi1 hi4
  have := hf1; have := he1; have := hf2; have := he2
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral (Λ := ZMod (p ^ k)) (c₂ v i) (done (ZMod (p ^ k)) (C v i))
  obtain ⟨τ, hτ, -⟩ := exists_isTr (c₂ v i) hφ
  have hf₂ := _root_.MiddleDegreeVanishing.IdealConjugateAction.fib_fin (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (g.K n) δ (hO v δ) (hP v) m hm
    hmm π₁ π₂ hπ₁ hπ₂
  have hf₁ := _root_.MiddleDegreeVanishing.IdealConjugateAction.fib_fin_one (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) (g.K n) δ (hO v δ⁻¹) (hP v)
    m hm hmm π₁ π₂ hπ₁ hπ₂
  obtain ⟨σ, hσ⟩ := hS (ZMod (p ^ k)) g.Γ S' (g.𝒢 ⧸ g.K n) π₂ hf₂
  obtain ⟨Cb, jC, _, cb₁, cb₂, hpr, heq, hpb₁, hpb₂⟩ := hCpt ℂ V.X V.Xb (C v i) V.j V.f (c₁ v i) (c₂ v i) V.proj h
  refine ⟨P, φ, hφ, τ, hτ, LinearMap.ext fun x => (β b).injective ?_⟩
  rw [_root_.MiddleDegreeVanishing.IdealConjugateAction.conj_apply, LinearMap.comp_apply, hβ (C v i) (c₁ v i) (c₂ v i) h S' u' π₁ π₂ hU hu1 hu2 hf₁
    hf₂ Cb jC cb₁ cb₂ hpr heq hpb₁ hpb₂ P φ hφ τ hτ σ hσ]
  have := he (MvPolynomial.X (v, i)) _ (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) (2 * Rank.r)) δ S' m π₁ π₂ σ
    (ha v i δ hi1 hi4 hδ) (hO v δ) (hP v).1 (hP v).2 hm hmm hπ₁ hπ₂ hσ (e.symm (β b x))
  simpa using this

theorem push_dbl {S H₀ L B : Type} [CommRing S] [Group H₀] [Group L] [Group B] (f : L →* B) {K₁ : Subgroup L}
    {K : Subgroup B} (h1 : ∀ k ∈ K₁, f k ∈ K) (i : H₀ →* L) (j₀ : H₀ →* B) (hij : f.comp i = j₀) (KH : Subgroup H₀)
    (δ : H₀) (hO : (MulAction.orbit KH (δ : H₀ ⧸ KH)).Finite) {x : MonoidAlgebra S L} {y : MonoidAlgebra S B}
    (hx : x - dbl S i KH δ ∈ (Level.triv S K₁).ideal) (hy : y = MonoidAlgebra.mapDomain f x) :
    y - dbl S j₀ KH δ ∈ (Level.triv S K).ideal := by
  have := _root_.MiddleDegreeVanishing.IdealConjugateAction.ideal_map f h1 hx
  rw [map_sub, _root_.MiddleDegreeVanishing.IdealConjugateAction.dbl_map _ _ _ _ hO, hij] at this
  rw [hy]
  exact this

theorem aeval_gen {R : Type} [CommRing R] {ι : Type} [Fintype ι] (ℓ M : ℕ) (s : ι × Fin (2 * Rank.r + 1) → R)
    (u : ι → ℕ → R) (h : ∀ v (i : Fin (2 * Rank.r + 1)), s (v, i) = u v i) :
    MvPolynomial.aeval s ((∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ fun i =>
      if h : i < 2 * Rank.r + 1 then MvPolynomial.X (v, ⟨i, h⟩) else 0) ^ M :
      MvPolynomial (ι × Fin (2 * Rank.r + 1)) ℤ) = (∏ v, UnitaryVanishing.genericHeckeElement₂ ℓ (u v)) ^ M := by
  rw [map_pow, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  change (MvPolynomial.aeval s).toRingHom _ = _
  rw [map_genV]
  refine genV_congr ℓ fun i hi => ?_
  simp only [Function.comp_apply, dif_pos (show i < 2 * Rank.r + 1 by omega)]
  exact (MvPolynomial.aeval_X s _).trans (h v ⟨i, by omega⟩)

end GenericCohomologyBaseChange
end IwahoriModel
end
end
