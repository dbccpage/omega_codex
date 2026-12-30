import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.HeckeSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open ChangeOfWeight CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl localToAdelicGL localComponentGL GLa)
open NormFunctor (opS LvJ)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SphericalOperatorLevel
open Classicality HeckeSumVanishing
section lev
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem loc_lev (hG : GeneralLinearGlobalData 𝒬 J ix) (n : ℕ) (i : 𝒬.I n) (k : GL (Fin m) (Fv L (ix n i).1))
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m)) : localToAdelicGL (ix n i).1 k ∈ (𝒬.D n).lev ⊥ := by
  obtain ⟨ho, hJ, hne, -, -⟩ := hG.ops n i
  refine ⟨?_, ?_⟩
  · show localToAdelicGL (ix n i).1 k ∈ 𝒬.K
    rw [hG.K]
    show localToAdelicGL (ix n i).1 k ∈ ⨅ w, _
    rw [Subgroup.mem_iInf]
    intro u
    rw [Subgroup.mem_comap]
    by_cases h : u = (ix n i).1
    · subst h
      rw [WeightedShifting.LocalParabolicEmbedding.cmp_loc_self]
      dsimp only
      rw [if_neg ho, hJ]
      exact hk
    · rw [WeightedShifting.LocalParabolicEmbedding.cmp_loc_ne h]
      exact one_mem _
  · show (𝒬.D n).p (localToAdelicGL (ix n i).1 k) ∈ (⊥ : Subgroup _)
    rw [Subgroup.mem_bot]
    funext a
    rw [hG.proj]
    exact WeightedShifting.LocalParabolicEmbedding.cmp_loc_ne (fun h => hne a h.symm) k
end lev

section pk
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {J : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {A : Type} [CommRing A] {J' : Ideal A} {Γ Z : Type} [Group Γ] [MulAction (GLa L m) Z] [MulAction Γ Z] {h : ℕ}
  {η : Fin h → A} {O : Type} [CommRing O] [Algebra O A] {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J' Γ Z η c)

theorem e_op (n : ℕ) (X : ModuleCat.{0} A) (i : 𝒬.I n) (x : ((Pk.𝒞.F n).obj X).V) :
    Pk.e n X (𝒬.op J' n i • x) = hs Z (CoefficientReduction Λ J' n X) (opS ℤ (𝒬.X n i)) (Pk.e n X x) := by
  funext z
  rw [Pk.hC.operatorDatum, heckeAction_multisetSum]

theorem e_inv (n : ℕ) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) :
    ∀ k ∈ (𝒬.D n).lev ⊥, ∀ z, Pk.e n X x (k • z) = Pk.e n X x z := fun k hk z =>
  (Pk.hC.rng n X _).1 ⟨x, rfl⟩ k ((inf_le_inf_left _ (Subgroup.comap_mono bot_le)) hk) z

omit [MulAction (GLa L m) Z] in
theorem ops_at (hG : GeneralLinearGlobalData 𝒬 J ix) (n : ℕ) (i : 𝒬.I n) {w : Pl L} {k : ℕ} {b : Bool} (hix : ix n i = (w, k, b)) :
    opS ℤ (𝒬.X n i) - dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (if b then UnitaryTraceFormula.tk w m k else (UnitaryTraceFormula.tk w m k)⁻¹) ∈
      (Level.triv ℤ ((𝒬.D n).lev ⊥)).ideal ∧ (∀ k' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), localToAdelicGL w k' ∈ (𝒬.D n).lev ⊥) ∧ k ≤ m := by
  obtain ⟨-, -, -, hk, ho⟩ := hG.ops n i
  have hl := SphericalOperatorLevel.loc_lev hG n i
  revert ho hl hk
  rw [hix]
  intro hk ho hl
  exact ⟨ho, hl, hk⟩

theorem op_zero (hG : GeneralLinearGlobalData 𝒬 J ix) {n : ℕ} {i : 𝒬.I n} {w : Pl L} {b : Bool} (hix : ix n i = (w, 0, b))
    (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) : 𝒬.op J' n i • x = x := by
  obtain ⟨o1, hl, -⟩ := ops_at hG n i hix
  apply Pk.hC.inj n X
  rw [e_op, hs_congr (e_inv Pk n X x) o1, hs_congr (e_inv Pk n X x) (glob_zero w (localToAdelicGL w) _ hl b), map_one]
  rfl

theorem op_rel (hG : GeneralLinearGlobalData 𝒬 J ix) {n : ℕ} {i i' i'' : 𝒬.I n} {w : Pl L} {k : ℕ} (h1 : ix n i = (w, k, false))
    (h2 : ix n i' = (w, m, true)) (h3 : ix n i'' = (w, m - k, true)) (X : ModuleCat.{0} A) (x : ((Pk.𝒞.F n).obj X).V) :
    𝒬.op J' n i • 𝒬.op J' n i' • x = 𝒬.op J' n i'' • x := by
  obtain ⟨o1, hl, hk⟩ := ops_at hG n i h1
  obtain ⟨o2, -, -⟩ := ops_at hG n i' h2
  obtain ⟨o3, -, -⟩ := ops_at hG n i'' h3
  simp only [Bool.false_eq_true, ↓reduceIte] at o1 o2 o3
  apply Pk.hC.inj n X
  rw [e_op Pk n X i, hs_congr (e_inv Pk n X _) o1, e_op Pk n X i' x, hs_congr (e_inv Pk n X x) o2,
    ← Module.End.mul_apply, ← map_mul, hs_congr (e_inv Pk n X x) (glob_rel w (localToAdelicGL w) _ hl hk),
    ← hs_congr (e_inv Pk n X x) o3, e_op Pk n X i'' x]

theorem eliminationClass_smul₂ {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J')} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J' n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J') P)
    (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J' n) (x : ((𝒞.F n).obj X).V) : eliminationClass hE n X (r • x) = r • eliminationClass hE n X x := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J' n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n) • ⊤ : Submodule (𝒬.R J' n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk (r • x)) = r • cast hT (Submodule.Quotient.mk x) := by
    rintro G rfl hT; rfl
  exact key _ (hE.F n) _

theorem eliminationClass_zero {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J')} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J' n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J') P)
    (n : ℕ) (X : ModuleCat.{0} A) : eliminationClass hE n X 0 = 0 := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J' n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n) • ⊤ : Submodule (𝒬.R J' n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk 0) = 0 := by
    rintro G rfl hT; rfl
  exact key _ (hE.F n) _

theorem eliminationClass_surjective {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J')} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J' n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J') P)
    (n : ℕ) (X : ModuleCat.{0} A) (y : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass hE n X x = y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J' n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n) • ⊤ : Submodule (𝒬.R J' n) ((𝒞.F n).obj X).V)) = (G.obj X).V)
      (y : (G.obj X).V), ∃ x, cast hT (Submodule.Quotient.mk x) = y := by
    rintro G rfl hT y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (show (((𝒞.F n).obj X).V ⧸
      (NormFunctor.diamondEliminationIdeal (𝒬.δ J' n) (P n) • ⊤ : Submodule (𝒬.R J' n) ((𝒞.F n).obj X).V)) from y)
    exact ⟨x, hx⟩
  exact key _ (hE.F n) _ y

theorem d_kill (n : ℕ) (s : 𝒬.WeylInvariantLevelRing J' n) (hs : ∀ X (x : ((Pk.𝒞.F n).obj X).V), InvariantRing.val _ _ s • x = 0) (X : ModuleCat.{0} A)
    (v : ((Pk.𝒟.F n).obj X).V) : s • v = 0 := by
  apply Pk.hD.inj n X
  rw [Pk.hD.lin, map_zero]
  obtain ⟨x, hx⟩ := eliminationClass_surjective Pk.hE n X (Pk.i n X v)
  rw [← hx, ← eliminationClass_smul₂, hs X x, eliminationClass_zero]
end pk
end SphericalOperatorLevel
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace ConeAnnihilation
open Classicality
section cpx
variable {S : Type} [CommRing S]

theorem cone_kill (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (s : S) (h : ∀ j (v : C.X j), s • v = 0) (j : ℕ) (v : (C.cone φ).X j) :
    s • v = 0 := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact h k b

theorem hc_kill (C : NonnegCochainComplex S) (s : S) (j : ℕ) (h : ∀ v : C.X j, s • v = 0) (x : ComplexCohomology C j) : s • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (Submodule.Quotient.mk (s • v) : C.H j) = 0
    rw [show s • v = 0 from Subtype.ext (h v.1)]
    rfl
end cpx
section tw
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem ind_kill (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (n : ℕ) (s : R n) (hs : ∀ X (v : ((𝒳.F n).obj X).V), s • v = 0)
    (M : FiniteCoefficientModule A P.Δ) (g : Ind P (𝒳.F n) M) : (MvPolynomial.C s : MvPolynomial σ (R n)) • g = 0 := by
  apply Subtype.ext
  funext p
  show (indA P (𝒳.F n) M (MvPolynomial.C s) g).1 p = 0
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  exact hs _ _

theorem cone_kil_of_kills_induced (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (θ : ∀ n, MvPolynomial σ (R n))
    (b : ∀ n, MvPolynomial σ (R n)) (hb : ∀ n (N : FiniteCoefficientModule A P.Δ) (g : Ind P (𝒳.F n) N), b n • g = 0) (j : ℕ) :
    ((𝒳.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b := by
  intro i
  refine Filter.Eventually.of_forall fun n x => hc_kill _ _ j (cone_kill _ _ _ (fun j' f => ?_) j) x
  apply Subtype.ext
  funext y
  exact hb n _ _

theorem cone_kil_C_of_kills_objects (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (θ : ∀ n, MvPolynomial σ (R n))
    (s : ∀ n, R n) (hs : ∀ n X (v : ((𝒳.F n).obj X).V), s n • v = 0) (j : ℕ) :
    ((𝒳.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j (fun n => MvPolynomial.C (s n)) := by
  intro i
  refine Filter.Eventually.of_forall fun n x => hc_kill _ _ j (cone_kill _ _ _ (fun j' f => ?_) j) x
  apply Subtype.ext
  funext y
  exact ind_kill 𝒳 P n (s n) (hs n) _ _
end tw
end ConeAnnihilation
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SphericalOperatorRelation
open Classicality
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]

theorem zeta_eq_zero_of_kills_cones (X : GLmLevelInput l E L Λ 𝒬) {J : LvJ L Rank.r} (hX : X.Ok J)
    (b : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n))
    (hb : ∀ (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ) θ j,
      ((X.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone θ).KillsCohomology₂ U j b) : X.ζ b = 0 := by
  obtain ⟨C, η₀, 𝔟, M₀, -, -, j, hj⟩ := hX.occ
  by_contra hne
  exact hj fun x => ⟨b, fun h => hne (RingHom.mem_ker.1 h), (Classicality.twLaw_holds _ U).2.2.2.1 _ j b (hb M₀ _ j) x⟩

theorem zeta_C (X : GLmLevelInput l E L Λ 𝒬) {J : LvJ L Rank.r} (hX : X.Ok J) (s : ∀ n, 𝒬.WeylInvariantLevelRing X.I n)
    (hs : ∀ n Y (v : ((X.Pk.𝒞.F n).obj Y).V), InvariantRing.val _ _ (s n) • v = 0) : X.ζ (fun n => MvPolynomial.C (s n)) = 0 :=
  zeta_eq_zero_of_kills_cones X hX _ fun M₀ θ j =>
    ConeAnnihilation.cone_kil_C_of_kills_objects _ _ _ _ _ _ _ (fun n Y v => SphericalOperatorLevel.d_kill X.Pk n (s n) (hs n) Y v) j

theorem val_eval_X_eq_op (X : GLmLevelInput l E L Λ 𝒬) (n : ℕ) (i : 𝒬.I n) :
    InvariantRing.val _ _ (𝒬.tW X.I n (MvPolynomial.X i)) = 𝒬.op X.I n i := rfl
end

section gen
variable {σ : Type} {R : ℕ → Type} [∀ n, CommRing (R n)] {K : Type} [CommRing K]

theorem map_C_sub_one (f : (∀ n, MvPolynomial σ (R n)) →+* K) (a : ∀ n, R n) :
    f (fun n => MvPolynomial.C (a n - 1)) = f (fun n => MvPolynomial.C (a n)) - 1 := by
  have e : (fun n => (MvPolynomial.C (a n - 1) : MvPolynomial σ (R n))) = (fun n => MvPolynomial.C (a n)) - 1 := by
    funext n
    simp only [Pi.sub_apply, Pi.one_apply, map_sub, map_one]
  rw [e, map_sub, map_one]

theorem map_C_mul_sub (f : (∀ n, MvPolynomial σ (R n)) →+* K) (a b c : ∀ n, R n) :
    f (fun n => MvPolynomial.C (a n * b n - c n)) =
      f (fun n => MvPolynomial.C (a n)) * f (fun n => MvPolynomial.C (b n)) - f (fun n => MvPolynomial.C (c n)) := by
  have e : (fun n => (MvPolynomial.C (a n * b n - c n) : MvPolynomial σ (R n))) =
      (fun n => MvPolynomial.C (a n)) * (fun n => MvPolynomial.C (b n)) - fun n => MvPolynomial.C (c n) := by
    funext n
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul]
  rw [e, map_sub, map_mul]
theorem kil_of_eventually_eq_zero {U : Ultrafilter ℕ} (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) (hb : ∀ᶠ n in (U : Filter ℕ), b n = 0) :
    T.KillsCohomology₂ U j b := fun i => hb.mono fun n hn y => by rw [hn, zero_smul]
end gen

theorem opRel : T.OpRel := by
  intro l q _
  refine ⟨fun _ => 0, ?_⟩
  intro Rk E L _ _ U _ Λ 𝒬 X J S ix hSl hr hX hG hJ hS hΛ hix w k i i' i''
  refine ⟨fun b hb => ?_, fun h => ?_, fun b hb => ?_⟩
  · have hz := zeta_C X hX (fun n => 𝒬.tW X.I n (MvPolynomial.X (i n)) - 1) fun n Y v => by
      rw [map_sub, map_one, sub_smul, one_smul, val_eval_X_eq_op, SphericalOperatorLevel.op_zero X.Pk hG (hb n), sub_self]
    rw [map_C_sub_one, sub_eq_zero] at hz
    exact hz
  · have hz := zeta_C X hX (fun n => 𝒬.tW X.I n (MvPolynomial.X (i n)) * 𝒬.tW X.I n (MvPolynomial.X (i' n)) -
        𝒬.tW X.I n (MvPolynomial.X (i'' n))) fun n Y v => by
      rw [map_sub, map_mul, sub_smul, mul_smul, val_eval_X_eq_op, val_eval_X_eq_op, val_eval_X_eq_op,
        SphericalOperatorLevel.op_rel X.Pk hG (h n).1 (h n).2.1 (h n).2.2, sub_self]
    rw [map_C_mul_sub, sub_eq_zero] at hz
    exact hz
  · exact zeta_eq_zero_of_kills_cones X hX b fun M₀ θ j => kil_of_eventually_eq_zero _ j b hb
end SphericalOperatorRelation
end NonPolarizableAndCovers
end
end
section

open scoped Classical

namespace NonPolarizableAndCovers
namespace DigitIndicator

theorem digits_uniq (B : ℕ) : ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, a i < B) → (∀ i, b i < B) →
    ∑ i, a i * B ^ (i : ℕ) = ∑ i, b i * B ^ (i : ℕ) → a = b := by
  intro k
  induction k with
  | zero => intro a b _ _ _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro a b ha hb h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e1 : ∀ c : Fin (k + 1) → ℕ, ∑ i : Fin k, c i.succ * (B ^ (i : ℕ) * B) = B * ∑ i : Fin k, c i.succ * B ^ (i : ℕ) := by
      intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e1 a, e1 b] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at this
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    rw [h0] at h
    have h2 := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) h2
    funext i
    refine Fin.cases h0 (fun j => congrFun this j) i

def finsetIndicator {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ J then 1 else 0

theorem dir_holds : Classicality.T.DirEx := by
  intro m hm
  refine ⟨fun i => ((2 * m + 1 : ℕ) : ℤ) ^ (i : ℕ), ?_, ?_, ?_⟩
  · intro i j hij
    exact pow_lt_pow_right₀ (by push_cast; omega) hij
  · intro n hn hs
    have hlt : ∀ i, n i < 2 * m + 1 := fun i => by
      have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hs' : ∑ i, n i * (2 * m + 1) ^ (i : ℕ) = ∑ i, (fun _ : Fin (2 * m) => 1) i * (2 * m + 1) ^ (i : ℕ) := by
      have : ((∑ i, n i * (2 * m + 1) ^ (i : ℕ) : ℕ) : ℤ) = ((∑ i, (fun _ : Fin (2 * m) => 1) i * (2 * m + 1) ^ (i : ℕ) : ℕ) : ℤ) := by
        push_cast; simpa using hs
      exact_mod_cast this
    have := digits_uniq (2 * m + 1) (2 * m) n _ hlt (fun _ => by omega) hs'
    rw [this]; rfl
  · intro I hI h
    have hne : I.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hne
    have key : ∀ J : Finset (Fin (2 * m)), ((∑ i ∈ J, ((2 * m + 1 : ℕ) : ℤ) ^ (i : ℕ)) : ℤ) =
        ((∑ i, finsetIndicator J i * (2 * m + 1) ^ (i : ℕ) : ℕ) : ℤ) := by
      intro J
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
      simp only [finsetIndicator, Finset.filter_mem_eq_inter, Finset.univ_inter]
      push_cast
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => i ∉ J)) (fun i hi => by
          rw [Finset.mem_filter] at hi; rw [if_neg hi.2, zero_mul]), add_zero]
      exact Finset.sum_congr rfl (fun i hi => by rw [if_pos hi, one_mul])
    rw [key I, key Iᶜ] at h
    have h' := digits_uniq (2 * m + 1) (2 * m) (finsetIndicator I) (finsetIndicator Iᶜ) (fun i => by unfold finsetIndicator; split_ifs <;> omega)
      (fun i => by unfold finsetIndicator; split_ifs <;> omega) (by exact_mod_cast h)
    have := congrFun h' x
    simp only [finsetIndicator, hx, if_true, Finset.mem_compl, not_true_eq_false, if_false] at this
    exact one_ne_zero this

end DigitIndicator
end NonPolarizableAndCovers
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace GaloisLinearExtension
variable {l : ℕ} [Fact l.Prime]

theorem lin_ext {K : Type} [Field K] [Algebra ℚ_[l] K] {d : ℕ} (Ov : ValuationSubring K) (bs : Module.Basis (Fin d) ℚ_[l] K)
    (hint : ∀ x, x ∈ Ov ↔ ∀ i, ‖bs.repr x i‖ ≤ 1) (ψ : K →+* Ql l) (hψ : ∀ x ∈ Ov, ‖ψ x‖ ≤ 1) (c : ℚ_[l]) :
    ψ (algebraMap ℚ_[l] K c) = algebraMap ℚ_[l] (Ql l) c := by
  have hb : ∀ c : ℚ_[l], ‖c‖ ≤ 1 → ‖ψ (algebraMap _ K c)‖ ≤ 1 := fun c hc => hψ _ ((hint _).2 fun i => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ hc (norm_nonneg _) ((hint 1).1 Ov.one_mem i))
  by_contra hne
  have hpos : 0 < ‖ψ (algebraMap _ K c) - algebraMap ℚ_[l] (Ql l) c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have hl0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hl1
  obtain ⟨r, hr⟩ := Padic.rat_dense l c (pow_pos hl0 n)
  have hln : ((l : ℚ_[l]) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hd : ‖(c - r) / (l : ℚ_[l]) ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hr.le (pow_nonneg (norm_nonneg _) _)
  have h1 := hb _ hd
  have e1 : ψ (algebraMap _ K (c - r)) = (l : Ql l) ^ n * ψ (algebraMap _ K ((c - r) / (l : ℚ_[l]) ^ n)) := by
    conv_lhs => rw [show c - r = (l : ℚ_[l]) ^ n * ((c - r) / (l : ℚ_[l]) ^ n) by field_simp]
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
  have nl : ‖(l : Ql l)‖ = ‖(l : ℚ_[l])‖ := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)) l]; exact PadicAlgCl.norm_extends (p := l) _
  have n1 : ‖ψ (algebraMap _ K (c - r))‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
    rw [e1, norm_mul, norm_pow, nl]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1
  have n2 : ‖algebraMap ℚ_[l] (Ql l) (c - r)‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
    rw [PadicAlgCl.norm_extends]; exact hr.le
  have e2 : ψ (algebraMap _ K c) - algebraMap ℚ_[l] (Ql l) c =
      ψ (algebraMap _ K (c - r)) - algebraMap ℚ_[l] (Ql l) (c - r) := by
    rw [map_sub, map_sub, map_sub, map_ratCast, map_ratCast, map_ratCast]
    ring
  have n3 : ∀ a b : Ql l, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
  have := lt_of_le_of_lt (le_trans (n3 _ _) (max_le n1 n2)) hn
  rw [← e2] at this
  exact lt_irrefl _ this

theorem ext_gal {A : Type} [Field A] [Algebra ℚ_[l] A] (σ σ' : A →ₐ[ℚ_[l]] Ql l) :
    ∃ δ : PadicHodge.Γ l, ∀ y, δ (σ y) = σ' y := by
  let ϕ : σ.fieldRange →ₐ[ℚ_[l]] σ'.fieldRange :=
    ((AlgEquiv.ofInjectiveField σ).symm.trans (AlgEquiv.ofInjectiveField σ')).toAlgHom
  let φ : Ql l →ₐ[ℚ_[l]] Ql l := ϕ.liftNormal (Ql l)
  refine ⟨AlgEquiv.ofBijective φ (φ.normal_bijective ℚ_[l] (Ql l) (Ql l)), fun y => ?_⟩
  have := ϕ.liftNormal_commutes (Ql l) (AlgEquiv.ofInjectiveField σ y)
  refine this.trans ?_
  show ((AlgEquiv.ofInjectiveField σ') ((AlgEquiv.ofInjectiveField σ).symm (AlgEquiv.ofInjectiveField σ y)) : Ql l) = σ' y
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem exists_residueCard_eq_prime_pow {L : Fld} [NumberField L] (w : Pl L) (h : (l : NumberField.RingOfIntegers L) ∈ w.asIdeal) :
    ∃ f, UnitarySimilitudeShimura.qw w = l ^ f := by
  have := w.isMaximal
  let _ : Field (NumberField.RingOfIntegers L ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hne : Nat.card (NumberField.RingOfIntegers L ⧸ w.asIdeal) ≠ 0 := by
    show UnitarySimilitudeShimura.qw w ≠ 0
    intro h0
    exact w.ne_bot (Ideal.absNorm_eq_zero_iff.1 ((NonPolarizableAndCovers.UniformiserPowerNorm.absNorm_w w).trans h0))
  have : Finite (NumberField.RingOfIntegers L ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hne
  let _ := Fintype.ofFinite (NumberField.RingOfIntegers L ⧸ w.asIdeal)
  have : CharP (NumberField.RingOfIntegers L ⧸ w.asIdeal) l :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 (by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact h)
  obtain ⟨n, -, hn⟩ := FiniteField.card (NumberField.RingOfIntegers L ⧸ w.asIdeal) l
  refine ⟨n, ?_⟩
  rw [← hn]
  exact Nat.card_eq_fintype_card

end GaloisLinearExtension
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace CompletionEmbeddingExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem span_eq (hloc : Classicality.IsLoc Lc pv κ) (v : Lc.V) (φ φ' : Lc.K v →ₐ[ℚ_[l]] Ql l)
    (h : ∀ x : L, φ ((κ v).symm (algebraMap L _ x)) = φ' ((κ v).symm (algebraMap L _ x))) : φ = φ' := by
  obtain ⟨b, -, -, hb⟩ := hloc.bas
  ext z
  obtain ⟨c, hc, -⟩ := hb (Function.update 0 v z)
  have hz : z = ∑ i, c i • (κ v).symm (algebraMap L _ (b i)) := by
    have := congrFun hc v
    rw [Function.update_self] at this
    rw [this]
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, h]

theorem exists_completion_embedding_extension (hloc : Classicality.IsLoc Lc pv κ) (v : Lc.V) (V : UnitarySimilitudeShimura.Over L (pv v)) {j : Qb →+* Ql l} (hj : PadicHodge.Ind j V.P) :
    ∃ (e : Fv L (pv v) →+* Ql l) (σ : Lc.K v →ₐ[ℚ_[l]] Ql l), Continuous e ∧
      (∀ x : L, e (algebraMap L _ x) = j (algebraMap L Qb x)) ∧ (∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1) ∧
      ∀ y, σ y = e (κ v y) := by
  obtain ⟨e, hc, he, h3⟩ := AutomorphicCohomology.ValuationExtensionNorm.ex_ext l (pv v) (j.comp (algebraMap L Qb))
    (fun x => by rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_w V hj]; rfl)
  let ψ : Lc.K v →+* Ql l := e.comp (κ v).toRingHom
  have lin := NonPolarizableAndCovers.GaloisLinearExtension.lin_ext (Lc.Ov v) (Lc.bs v) (Lc.int v) ψ (fun x hx => (h3 _).1 ((hloc.int v x).1 hx))
  exact ⟨e, { ψ with commutes' := lin }, hc, he, h3, fun y => rfl⟩

theorem embEx_holds : Classicality.T.EmbEx := by
  intro _ l _ E _ L _ _ Lc pv κ v₀ V₀ j _ hloc hj
  have hl : (l : NumberField.RingOfIntegers L) ∈ (pv v₀).asIdeal := (hloc.mem (pv v₀)).2 ⟨v₀, Or.inl rfl⟩
  obtain ⟨f, hf⟩ := NonPolarizableAndCovers.GaloisLinearExtension.exists_residueCard_eq_prime_pow (pv v₀) hl
  obtain ⟨e0, σ₀, -, he0, -, hσ⟩ := exists_completion_embedding_extension hloc v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he0]
  have hδ : ∀ δ : PadicHodge.Γ l, ∃ e, Lc.pl e = v₀ ∧ ∀ y : ∀ u, Lc.K u, LocalEmbeddingIndexing.embeddingToAlgClosure Lc e (y (Lc.pl e)) = δ (σ₀ (y v₀)) :=
    fun δ => LocalEmbeddingIndexing.exists_emb Lc v₀ ((δ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀)
  choose em hem1 hem2 using hδ
  have hsur : ∀ e, ∃ δ, Lc.pl e = v₀ → em δ = e := by
    intro e
    by_cases he : Lc.pl e = v₀
    · obtain ⟨μ, hμ⟩ := LocalEmbeddingIndexing.all_match Lc v₀
      obtain ⟨δ, hδ⟩ := NonPolarizableAndCovers.GaloisLinearExtension.ext_gal σ₀ (μ ⟨e, he⟩)
      refine ⟨δ, fun _ => LocalEmbeddingIndexing.emb_eq Lc ((hem1 δ).trans he.symm) fun y => ?_⟩
      rw [hem2, hδ, hμ]
    · exact ⟨1, fun h => absurd h he⟩
  choose g hg using hsur
  refine ⟨f, em, (Finset.univ.filter (Lc.pl · = v₀)).image g, hf, ⟨hem1, fun δ x => ?_, ?_⟩⟩
  · have := hem2 δ (fun u => (κ u).symm (algebraMap L (Fv L (pv u)) x))
    rw [LocalEmbeddingIndexing.embeddingToAlgClosure_apply] at this
    rw [this, hσ₀]
    rfl
  · refine ⟨fun δ _ => hem1 δ, fun δ₁ h₁ δ₂ h₂ e => ?_, fun e he => ?_⟩
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1 h₂
      rw [hg e₁ (Finset.mem_filter.1 he₁).2, hg e₂ (Finset.mem_filter.1 he₂).2] at e
      rw [e]
    · exact ⟨g e, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩, hg e he⟩

end CompletionEmbeddingExistence
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb G Gal)
open AutomorphyLiftingStatement (Ql)

noncomputable section
namespace NonPolarizableAndCovers
namespace LocalUniformizer
variable {l : ℕ} [Fact l.Prime]

theorem iter_pow (n : ℕ) (x : Ql l) : (fun y : Ql l => y ^ l)^[n] x = x ^ (l ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

theorem q_lt {g : ℕ} (hg : 0 < g) : 1 < l ^ g ∧ ‖((l ^ g : ℕ) : Ql l)‖ < 1 := by
  refine ⟨Nat.one_lt_pow hg.ne' (Fact.out : l.Prime).one_lt, ?_⟩
  rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ hg.ne'

theorem min_div {H : Subgroup (PadicHodge.Γ l)} {f f' : ℕ} (hf : 0 < f) (hfix : ∀ g ∈ H, ∀ ζ : Ql l, ζ ^ (l ^ f) = ζ → g ζ = ζ)
    (h' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f') : f ∣ f' := by
  obtain ⟨q1, q2⟩ := q_lt (l := l) hf
  have per : ∀ ζ : Ql l, ζ ^ (l ^ f) = ζ → ζ ^ (l ^ f') = ζ := by
    intro ζ hζ
    have n1 := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.norm_root q1 hζ
    have h2 := h'.2 ζ (fun g hg => hfix g hg ζ hζ) n1
    by_contra hne
    refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.root_far q1 q2 (a := ζ ^ l ^ f') (b := ζ) ?_ hζ hne h2
    rw [← pow_mul, mul_comm, pow_mul, hζ]
  set g := Nat.gcd f f' with hgd
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ hf
  have pg : ∀ ζ : Ql l, ζ ^ (l ^ f) = ζ → ζ ^ (l ^ g) = ζ := by
    intro ζ hζ
    have a1 : Function.IsPeriodicPt (fun y : Ql l => y ^ l) f ζ := by
      show (fun y : Ql l => y ^ l)^[f] ζ = ζ; rw [iter_pow]; exact hζ
    have a2 : Function.IsPeriodicPt (fun y : Ql l => y ^ l) f' ζ := by
      show (fun y : Ql l => y ^ l)^[f'] ζ = ζ; rw [iter_pow]; exact per ζ hζ
    have := a1.gcd a2
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iter_pow] at this
    exact this
  obtain ⟨g1, g2⟩ := q_lt (l := l) g0
  have sub : NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX l (l ^ f) ⊆ NonPolarizableAndCovers.FiniteFieldPolynomialRoots.RootsXPowSubX l (l ^ g) := fun ζ hζ =>
    (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self g1).2 (pg ζ ((NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_roots_iff_pow_eq_self q1).1 hζ))
  have cle := Finset.card_le_card sub
  rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX q1 q2, NonPolarizableAndCovers.FiniteFieldPolynomialRoots.card_roots_XPowSubX g1 g2] at cle
  have hle : f ≤ g := (Nat.pow_le_pow_iff_right (Fact.out : l.Prime).one_lt).1 cle
  have hge : g ≤ f := Nat.le_of_dvd hf (Nat.gcd_dvd_left _ _)
  have : g = f := le_antisymm hge hle
  rw [← this]
  exact Nat.gcd_dvd_right _ _

theorem mem_localSubgroup_of_fixes {L : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) {γ : PadicHodge.Γ l}
    (h : ∀ x : L, γ (j (algebraMap L Qb x)) = j (algebraMap L Qb x)) : γ ∈ PadicHodge.localGaloisComap j L P := by
  show PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc L P
  refine Subgroup.mem_inf.2 ⟨LarsenPink.res_dec hj γ, (mem_fixingSubgroup_iff _).2 fun x hx => ?_⟩
  apply j.injective
  rw [AlgEquiv.smul_def, PadicHodge.res_spec]
  exact h ⟨x, hx⟩

theorem unif_real {a b : ℝ} {k : ℤ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hk : b = a ^ k) : b = a := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast] at hk
    rcases n with _ | _ | n
    · rw [pow_zero] at hk; rw [hk] at hb; exact absurd hb (lt_irrefl _)
    · rw [hk, pow_one]
    · exfalso
      have : a ^ (n + 2) ≤ a ^ 2 := pow_le_pow_of_le_one ha.le ha1.le (by omega)
      have : a ^ 2 < a := by rw [sq]; exact mul_lt_of_lt_one_left ha ha1
      linarith
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have : a ^ n ≤ 1 := pow_le_one₀ ha.le ha1.le
    have : 1 ≤ (a ^ n)⁻¹ := one_le_inv₀ (pow_pos ha n) |>.2 this
    linarith

end LocalUniformizer
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace EmbeddingOfField
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}
  {v₀ : Lc.V} {j : Qb →+* Ql l} {em : PadicHodge.Γ l → Lc.Emb} {T : Finset (PadicHodge.Γ l)}

theorem full (hloc : Classicality.IsLoc Lc pv κ) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) (δ : PadicHodge.Γ l) (y : ∀ u, Lc.K u) :
    LocalEmbeddingIndexing.embeddingToAlgClosure Lc (em δ) (y (Lc.pl (em δ))) = δ (σ₀ (y v₀)) := by
  obtain ⟨μ, hμ⟩ := LocalEmbeddingIndexing.all_match Lc v₀
  have key : μ ⟨em δ, hM.pl δ⟩ = (δ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ := by
    apply CompletionEmbeddingExistence.span_eq hloc v₀
    intro x
    have h1 := hμ ⟨em δ, hM.pl δ⟩ (fun u => (κ u).symm (algebraMap L (Fv L (pv u)) x))
    refine h1.trans ((hM.val δ x).trans ?_)
    show δ (j _) = δ (σ₀ _)
    rw [hσ₀]
    rfl
  have h1 := hμ ⟨em δ, hM.pl δ⟩ y
  rw [key] at h1
  exact h1.symm

theorem same_of_em (hloc : Classicality.IsLoc Lc pv κ) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) {δ γ : PadicHodge.Γ l} (he : em δ = em γ)
    (z : Lc.K v₀) : δ (σ₀ z) = γ (σ₀ z) := by
  obtain ⟨y, hy⟩ : ∃ y : ∀ u, Lc.K u, y v₀ = z := ⟨Function.update 0 v₀ z, Function.update_self _ _ _⟩
  rw [← hy, ← full hloc hM σ₀ hσ₀ δ y, ← full hloc hM σ₀ hσ₀ γ y]
  exact congrArg (fun e => LocalEmbeddingIndexing.embeddingToAlgClosure Lc e (y (Lc.pl e))) he

theorem emb_of_L (hloc : Classicality.IsLoc Lc pv κ) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) {δ₁ δ₂ : PadicHodge.Γ l}
    (h : ∀ x : L, δ₁ (j (algebraMap L Qb x)) = δ₂ (j (algebraMap L Qb x))) : em δ₁ = em δ₂ := by
  apply LocalEmbeddingIndexing.emb_eq Lc ((hM.pl δ₁).trans (hM.pl δ₂).symm)
  intro y
  rw [full hloc hM σ₀ hσ₀ δ₁ y, full hloc hM σ₀ hσ₀ δ₂ y]
  have : (δ₁ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ = (δ₂ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ :=
    CompletionEmbeddingExistence.span_eq hloc v₀ _ _ fun x => by
      show δ₁ (σ₀ _) = δ₂ (σ₀ _)
      rw [hσ₀]
      exact h x
  exact congrArg (fun φ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l => φ (y v₀)) this

end EmbeddingOfField
end NonPolarizableAndCovers
end
end
